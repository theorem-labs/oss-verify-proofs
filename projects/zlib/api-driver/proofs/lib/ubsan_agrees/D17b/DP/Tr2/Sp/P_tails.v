(*                    D17b/DP/Tr2/Sp/P_tails.v = 11-15 D17b/DP/Sp/P_tails.v retargeted to the r2 vocabulary (RULING      same
   module and lemma names). Proves the machine statements of                               (row P_H1_ACCT): cnt_ok, cnt_skip,
   cnt_liberr, tail_rc0, tail_rc0_s3 (NEW r2), tail_rc1, tail_rc2, tail_generic, each [Lemma <name> : <name>_r2_stmt].
   ROUTE: the 11-15 proofs (l.47-176) step for step, at the r2 offsets (symbol + offset only): the accounting tail
   target_run+0x3acc .. +0x3b28 (V = SPF+520; the prime LOADED from SPF+272, so the generic tail and rc1 / rc2 read prime_cell),
   counters +0x3af8 / +0x3b08 / +0x3b18, rc pieces +0x1f90 / +0x1f70 / +0x2a6c / +0x247c. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites Require Import acct_tailK_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_P_tails () := KReplay.lz_vm "#$LTI4ELinuxProcessSemantics?!s<2>Riscv!sE+=machine_state00I47Corelib7Numbers7BinNums1Z00I99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees7DslSpec7VmCells3vmc00C!t}:5!tm$7Prelude5bvmapK!tb=N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv!vDi6vmc_wf!wW/4Init9Datatypes6option00C!w[gVATC:!snU4D17b2DP5DPImg5psegsC56Stdlib6ZArith6BinInt1Z3addC;!t3]3Tr28PSpFrame7P_V_OFF!swl=set_digest_rc!s}l;acc!s~'!wpg9mv!st&!{}>Z02!t:W3Lib5!u+$5munchC<!u{a5Sites=!ux$tailK_r27tail_fp!tnbwmono!sj[3Mem7mem_inv!uZw5!s/$C!}p15Logic6eq_ind!~4<4list!~T>4prod00K!sfA2K!sfA1!sfB1!v4c2Sp7P!v-$s;!x_&_lit!|dl8!w6$vmc!xq[4Exec3evt!sg[6MState2MS!uKl6plregsC!#9X?7Z_to_bv!tDl:P_ARM_EXITK!#9bB!#3\[8PropExec7seg_rom!#5af;wf_n_liberr!svg4zu64!tghmv!tg`!vP$StepFast;sf_evt_ste!#63a3mkR!#={d<PDSL_STATIC!{bm;P_FNV_BASISK!#BAC1!|2AD!|2&_obligation_1K!#EH?5Instr5instr06!sRHmsize04!#6I<bool0!tFB!#Fh&4tree02!sSO1!}eD!sH3!#9y$2eq01I!s@;!#Hh;!#JgA:fetch_wor!#:{=!v0$0!vPB2!tPZ8is_ecallI!xXM!#KNBDecodeC:d!s-$_any!~-d?sf_install_load!{1A6bv_add!#MEH4sext!v|<3na!#>X>!sE$!|gB:bv_extrac!#ET>N01!x1K6BvBase@le_bytes_to!yY$K!xqY>!#R+&result01!xyA3Sem4core00K!sOJ1!wPI9bvmap_set!yFhload8_directI!#8RZ!#;&$cell00K!skf1!#;qf7mv_prog!#<ejprog_len!svg5mv_pc!spg9mv_op_off!stg<mv_frame_end!swg6mv_cf!wJh:!sq%_len!yzg2!tbkrepeats!sug8mv_terse!zrkstep_max!z$kbudget!uaksteps!~Ikn_ok!u]kn_skip!stg=mv_saw!#Jim8!tn$ch!ucnfail!stkfailed!vYkalloc_ba!{xi<mv_out!#>N$!swg>!sw&writt!#8hh6mv_rng!y@karena!|qklive!#6yf5!vGhh!x5l4mv_h!vCkbi!#8Zln!ssk:mv_scratc!u^X!#Dd/=sf_addr_ztobv!#kY;6of_nat!#c178eq_tran!#]#A;bv_unsign!#3XX!#[e/9b_addsex!#G^[4StepD!t_'_!#U`&add!vrd6!vr$1!snd7sf_refl!w<<ind_r!vjd6!ul$iC!#LHC2w0!xQA9bv_!vn%!#n2?!v8\!#dz%6w0_lit!u#E5alu64!#ZCGaluop!th]!vk+8alu!vm$!#\5M8!y@d8sf_congT!tDN7!#Y5Y<write_to_mem!u0[3Mem2wa!se_3le!vWe@!#Y[,store!#W7Q=Z_to_!#W<&!t]h!tU$!#Ts'!#Y|?0!#5S_>rw_cells_bou!#sq3!#3l$3and00!#8e;2le!tQ[!#?%$:!tO%size!#~M<pow!#84`!#wi%!vy%_c!wr$!#cy74True!~d]!t<$A!vu+!t=%!#L7X!vA,5c!v<$!sj`7cell_at!sla6c!{L`!z32write!sr`8!sr'!uMa8!v;$up!#>7[3TacA!x[%lb_of!|^%C!#k<;length!t<fu!t<<!$#'+sym!|h<9add_assoc!t[_5dfact!sh_?!}O&tx_introK!sr^4ibnd!#o893and!#o99!~X%0!ve87f_equal!vC`ib!~h^3Tac9!vC+!sl_6wds_okI!uA_wdesc!#gB\!sj-1!uA_>munch!#3N$_w!}t\!#{:$;wmono!#4C%!#s^Y!#8>'!#EoDlow3!$%[[!#A4%4C3!#H[$7tactics<!zf&_help!#6X_=wa_of!#M'&!sq`D!#;U3!#9~]!#99$!so%!#rf$4'!sr[!#Ra/!sy%goal!#}iM3!#81;3app!|,W!#U@23vmc01C5!#Mc'!#M[%6PosDef3Pos3eqbC!t9f:mv_la!$?z$!#Bh;eqb!uj=orb!$;'v<P_CNT_LIBERR!t/wBcnt!#fQ%_r2_stmt".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** the tail's footprint with the V offset folded *)
Lemma tail_fp_lit : forall SPF, tail_fp SPF = [(SPF + 608, SPF + 640); (SPF + 680, SPF + 688)].
Proof. intros SPF. unfold tail_fp, P_V_OFF. f_equal; [f_equal; lia| f_equal; f_equal; lia]. Qed.

Local Ltac unf := unfold prime_cell, plregs, P_FNV_PRIME, P_VH_OFF, P_VH_END, P_V_OFF, P_PRIME_OFF, P_ARM_EXIT,
  P_TAIL_GENERIC, P_CNT_OK, P_CNT_SKIP, P_CNT_LIBERR, P_TAIL_RC0, P_TAIL_RC0_S3, P_TAIL_RC1, P_TAIL_RC2 in *.

(** 11-15 D17b/DP/Sp/P_mut_lib.v l.66 (RULING      a pure lemma restated, same name; P_mut_lib is image-dependent) *)
Lemma land_ones64' : forall x, Z.land x 18446744073709551615 = x mod 2^64.
Proof. intros x. change 18446744073709551615 with (Z.ones 64). apply Z.land_ones. lia. Qed.

(** P_FNV_PRIME ^ 2 mod 2^64 as the r2 code builds it at target_run+0x1f78 .. +0x1f88 *)
Lemma fold0_sq : forall d op, 0 <= d -> 0 <= op ->
  (Z.lxor d op * 956575116354345) mod 18446744073709551616 = acct_digest d op 0.
Proof.
  intros d op Hd Hop. unfold acct_digest, P_FNV_PRIME. rewrite Z.lxor_0_r.
  rewrite Z.mul_mod_idemp_l by lia. rewrite <- Z.mul_assoc.
  replace 956575116354345 with ((1099511628211 * 1099511628211) mod 18446744073709551616) by reflexivity.
  rewrite Z.mul_mod_idemp_r by lia. reflexivity.
Qed.

(** *** the three counter blocks *)
Lemma cnt_ok : cnt_ok_r2_stmt.
Proof.
  unfold cnt_ok_r2_stmt. intros Q SPF cfg cfg_len v F fc WF.
  intros until m0. intros V MU WM MI K. unfold tailK in K. rewrite tail_fp_lit in MU, K. unf.
  pose proof (wf_n_ok v WF) as R1. unfold zu64 in R1.
  vat_open V. unfold set_digest_rc in V. vmcbn_in V.
  zstep. zstep. zstep. zstep.
  eapply K; [| exact MU| exact WM| exact MI].
  unfold acct_vmc. cbn [Z.eqb orb]. vat_close. exact V.
Qed.

Lemma cnt_skip : cnt_skip_r2_stmt.
Proof.
  unfold cnt_skip_r2_stmt. intros Q SPF cfg cfg_len v F fc WF.
  intros until m0. intros V MU WM MI K. unfold tailK in K. rewrite tail_fp_lit in MU, K. unf.
  pose proof (wf_n_skip v WF) as R1. unfold zu64 in R1.
  vat_open V. unfold set_digest_rc in V. vmcbn_in V.
  zstep. zstep. zstep. zstep.
  eapply K; [| exact MU| exact WM| exact MI].
  unfold acct_vmc. cbn [Z.eqb orb]. vat_close. exact V.
Qed.

Lemma cnt_liberr : cnt_liberr_r2_stmt.
Proof.
  ltac2:(KReplay.run1z (kr_t_P_tails ()) [] "#&e7p%1p%2p%3p%4p%5p%6p%7p'2g0000S10p-0pB1000g0017S11Q!s%$g001Ug002_g003KS12g003iS13g004NS14g0053S15O1O1S16O1S17g005XS18Q12Q14!s%4!sR&9O1S1:!s2%;O1S1<O1S1=O1S1>O2Q!se&!s@$?O1S1@g006;f2O1Q1>g007HS1A!sM'!sn&BO1!u=%S1C!u8$>!s%gCg007jS1Dg0092S1EfIg00::S1FfPg00:WS1GO2g00;hfMg00=?S1Hg00>TS1IfMO1fHg00?bS1J!uu%3Q!s0+O4g00@@S1Kg00ADS1LfQO1f1fJO3g00B`S1MQ1Ef2fK!s7$CdS1NQ1EfL!t@$DhfUfTfSfRfQfPfOf4fL!t''fKfJfIfHfGfFfEfDf@f?f>f=f<f;f:f9f8f7f6f5ONg00FBS1Og00F^S1Pg00G>S1Q!xt%O2S1RO1S1SQ1LfUO1Q1SQ1Kf0f6fOO3i201lpB0120f3g00G^S1TQ1Rg00H>S1U!sk%Q1FfU!th$!x}23!s%$9!x/%VO1S1WO1!s$'S1XO2!sa<!s%%!z3$Y!sZ,!s^%ZO2O4Q!tW$Q!tR>3!s+'YO1S1[O1S1\!sm/]!tM;3Q1[!t@1^O2!x;$H^S1_Q!vP%`O3O3S1ag00I>S1bfUO1O6Q1KQ1af5fNO3Q1O!vm$LfV!vw&C!z9-DQ1Ef3Q1Ff[Q!yz&JUS1cfXfS!yZ/Q1Kf5f<f4O3Q!yF%=f5O3Q!yA%6O2S1dg00KgS1eQ1Ef`g00LhS1fg00MjS1gf_f^f]fV!yd26f5f4!y^4CfBfAf@OJf[g00O:S1hQ1=g00O`O2S1ifZg00Q4S1jQ1>O1S1kf7g00QVS1lQ1EO1O7O3!}_%!s+5i213y12pB1121i223y11!s3$2i233y10!s3$3i242m'!s2$4!z;&1!x]6VQ!yX'VQ!y&<VQ!xV'VQ!x5%Q!x$%Q1bfV!wx%!w\9Z!w\$Q1cfWfR!wW2!t76[!t\+[!t\=[!t\+[!t\1f;!xN-<!xN%dQ!x?%_Q1fQ1g!x3$\!x32N!x5&!x38f?OJfZQ1ifYQ1kf7Q!wiF!wb%!w[%!wT%!wN%g00R_fTfQ!zg$Sog00U8S1mfTO1O1g00VHS1nQ1EfYg00WUfOQ!yP$fXO2S1ofNfMfL!z+;f?f>!sU%Q1FfX!}}7!s/%!~n$p!~n3qO2O2S1r!si'!wq&2S1s!tS&WO2S1t!t1H:!t+1O1S1u!t-%vQ!{r'X!sv$w!s6+YfO2S1x!t;&VO2S1y!#72+OOfT!ti-!#5<43!s+1!s52!#<B%z!tf3O1S1{O1S1|O1S1}!s=+2S1~fSQ1kfQ!x_'g00[;S20Q1?!tQ$3!ui-!tWD4!sS=W!tT$2!t[%22!th-23!t{424!s955g00[^S26Q1?Q25O2O3S27g00\Qg00]=S28g00]iS29Q20Q17!u5$YO1S2:Q26!s7&!t$$!sa$;!sL-!#?u'2<!sQ-3!sQ%!sN$!#@Q$!vw$S2!wc$22O1S2>Q26Q2=Q2>!s|%?O5S2@!s{$9O1S2AQ1fg00^IS2BQ1>Q!s+@g00_6!#6&$2Cg00_cS2DQ1>f9O2Q2CO4Q!s5%BO2S2E!s8/JO2S2F!sr'C!s<%Q1v!s^&!sN+NO2S2G!tH1!sT&f>!sS&S2H!s8&FO2S2I!sN3=!sN+J!t$-OO2S2K!uP7!s^'@!s^+L!s8&HO2S2M!u+4x!sO+N!t,+LO2S2O!t#8Q1sO2S2P!sZ&Q!sX&DO2S2R!tS3;!t&+SO4!u5$1k!w[=!s\'A!s\+T!s8&IO2S2U!tX4w!sO+V!u1+MO2S2W!u1:r!xH1EO2S2X!tM3<!s|+Y!w8,Q1oO2S2Z!u-??!s_+[!s['!#3b$mfU!~]$2\O2!tb4y!yL3KO2S2]!u8:t!t2+^!sU&CO2S2_!tZ3:!sN+`!w@%O4!#5B53Q!#4M/2a!#4M1O7S2bg00`ES2cQ1AQ1@O1S2d!t3$@Q27O2S2eO2g00`_S2fQ2dg00a9S2gQ1EQ1~O2Q2eO3dQ2cg00b;S2hg00b[S2iO2S2jQ2fQ!s9$c;S2kQ27O1Q2i!sW%!t>$Qg00d;S2l!#G9$2mO1S2nQ2DQ2mQ1UQ!s?$Q2@Q2AO4O2S2oO2!s{$ng00dgS2p!s{&oO3dg00eX!tg$!uU%fQg00fiS2q!v5$og00gNS2rQ2=Q1=Q2?O3S2sO3S2tg00h9S2uQ!s%7g00hX!#6:+v!s1,wQ1PQ1BO1S2xg00i7!#:5$i`!s-%j>f0O1O4i252bspB0125Q2\!#4K$k>S2y!ux%lFS2zQ1!xY${!um$z!#M8$loS2|g00mXQ17!xo$;f0!|p=!s+%`Q2_!{m&]!yw4!#<w&YQ!#<L$!z\+S2}Q!#3y+!{H&fGO2S2~Q2H!{#-PO2S3!tT2TQ2UQ!#3h$!}S+QQ2XQ!|s%S31O4S32!~~C!#7,$S33Q2FQ!~T%!#6^8!u?0q!u?-Q2IQ!#6I$S34!sR/fYO2S35O2S36!sy1LQ2MQ2^O4Q!#5j5Z!t`&7Q2RQ2SO4S38!}$&5fUQ!yq&~!t^&2AO2S39O3fTQ1kO5fRO4O2i261x!xl$6Q2yQ10Q2bO2S3:g00nHQ1EfQ!#AR8;!#=I,3;O2S3<Q1Tg00oYS3=g010^S3!uV&g011cS3?!#4:$O1Q1TQ3=Q!sE-2oS3@!sE=4?S3A!sE=5IS3B!sE=6WS3C!sE=7hS3D!sE=93S3E!sE1g01:BS3F!sJ+;GS3G!si3!sE,<VS3H!t0==cS3I!sE=?3S3J!sE=@AS3K!sE=ANS3L!sE52\O1S3M!sV5BZS3N!uA=ChS3O!sE6sO1S3P!su5E:S3Q!tl=FGS3R!t<=GUS3S!sE=HcS3T!t'=J5S3U!sE=KFS3V!sE:Q1HQ1!wZ$fP!#OM,!sn8LYS3W!t5=MdS3X!sE=O1S3Y!sE1g01P=S3ZQ!#8B9!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%1wO1!s$~!s$6S3[!sKE!s$AS3\!sIE]!sIC!s$~!s$~!s$~!s$~!s$~!s$\S3^g01QBS3_g01RMS3`fU!sA$2!#?V4SVS3a!#?u<TbS3b!sE3ZQ3[g01UoS3c!sB%Q1_Q3=O1O3!s$_Q3\Q2\Q2tf7!#Qg%3=O1Q2D!tD$MO2O2g01W>S3dQ2t!#I:$2>O2S3eQ1FQ3<g01XMS3fQ3\O1S3g!sV$XmS3hQ1>!sY$!#A?$Fg01YKS3i!#Q_$O2!#^A$2!sF&3e!s_$Z5S3jQ1oQ2!#Qs$g01[@S3k!tD&O6g01\RS3l!s7$Q3;!u6$cQ11!td&mO5O5O:g01]ZS3nQ3:O1O;g01^cS3oQ1>g01_AS3pg01`IS3qg01`nS3r!t@$0Q2!#fb'!#`7%!#fp'O3S3sO2S3tO2!uQ$fQ1>f0Q1sO3i271bpB0127S3uQ!t7$!x>+aVS3vO2S3w!s]+Q3pf0Q!sp%sO3!s`%!s]/!vz$v!sH$O2Q3u!uZ$!#]P$!sG-!vj$3wO2!sO&S3xQ3k!s_+6!t;'x!t4$e!tJ+Q3w!tK,eQ!u{$b4!v{$c:S3yg01cbS3zQ3qQ!#VJ'3sO3S3{O3S3|g01dNS3}!sG$!sA%!t<,|Q1sQ1>eO3Q!#k|$!#\a&!#R{-34Q!#Q[5!#\a0VO1O2S3~O2!#Qr'!#QP$S40O4fUQ2afTQ1kfR!#X]&Q!#hV8!s//3!s814Q1<!~%24!~<542Q!#gn$42!xw$43g01eXS44Q3z!#g>,pO1S45!#g9+!sq$!#g9&7Q3v!sA,1;!sA&3sO4S46Q2AQ1f!#V36!#W[1P!#WQ&30Q31O4S47Q1kQ40O4S48fU!v^'!#So1|O1S49!uJ+2S4:!v[2O!~`$!#^Y'43O2S4;!#\{%dQ!#^O$2aO2Q4;O3dQ!#^:&Q2kQ43!#^5-!#]u4!uV$O4O2S4<!#]u&Q2p!s^%4<O3dg01fDS4=!xp$>!#VC%!v/9!s+/SQ2R!#Xd%O!#Wz,!#Y70Z!#[P34>Q!#Z~+!#h,&0O2S4?Q2[!#[P,QO2S4@!tB0!#ZY%N!#ZY/Q!#Z4,4A!#gMD!#]U,VO4Q!#j$2!u97!#[J0!#]H&S4B!#[J/Z!~g$4C!sv1T!|j3W!xr%DO2Q37!#]j/!tO'36!t8&!#]x$S4E!#e[%VQ4:fUQ1kfS!#xD,2i281tpB0128!~b%f0O5!~`+!zX$!z14!}fC4!}f74Q1!#C93S4F!s95G!}k'G!}k%HQ!}f/!#rD-!sd$!}^,!sA/!t:$!}^,I!}^0!}1%!y,&!#5$CF!#5'%!#9J,2S4J!#553O4S4K!~#63Q!}w1L!}wBHO2S4M!}w24:O2Q4M!}w4H!}wBI!}w+N!}w0HO1Q4NO3dQ!}rG!}-3P!||'4@Q4AO4S4O!vp,4BQ!{-54?!zo+!zP/L!zP6!zK'yQ3zQ3~Q3{O3S4PQ4JQ!#@+$4P!#<;3~O2!we/!sR$}Q3~!#;,&Q3k!x456!{O/KfUQ!wa4Q!#{g;!{@2!#{gC3Q2!{C$QO1S4R!{U/S!{h3!s$3S4T!{x'T!{x%Ug01gNS4VQ28!{b'!#zp,!sy$!{}9!tI$!sA$?O4S4W!{}&!zv8!u>+{!tT%!#n#'O2S4Y!vH$g01h:S4ZfRg01i>S4[!|=$FfYQ3;O2S4\Q3gO2S4]O1g01j=Q4JO1O3S4^!#rH,4_!{g1UO2S4`!{g3LO2Q4`!{g4U!{gBW!{g+a!{g0UO1Q4a!#:`$k=S4b!#qU-R!#j]%35Q2sO3S4cQ2wg01lOS4dQ2w!z5&4J!z'%^Q1CQ2yQ!#p1,Q2|!{u'!|%C!#3s4W!#3s2e!#8>,!|M-!ts%4LQ39O3!|X$O5f0O4!|R&!#lB&4_O2S4fg01mLQ1EfRQ4\!#cx23?!#C>$!#d:43@!s@<A!s@<B!s@<C!s@<D!s@<E!s@3!#N4%Q3G!s@<H!st<I!s@<J!s@<K!s@<L!s@53~O1S4g!sQ4N!t{<O!s@3!#jj2Q3Q!tP<R!s}<S!s@<T!st<U!s@<V!s@;!#jL$VO1fQQ!#jL>Q3W!t'<X!s@<Y!s@3ZQ3^Q3_Q3`!s@$!#TZ4Q3a!uo<b!st6[Q3c!s=%!#TKhS4hQ3\Q4gQ4cQ4Jf8!#TQ44g!#DB$cg01n^S4iQ2wO2Q3dQ4c!#6>$2>O2S4jQ4]!#;<&c!w5'!#;<'5!#T=24jO2Q3jQ35!#T8&Q3k!ss&O6Q3l!s2$!#T-%!#S{%<Q3nQ4f!#Sv%o=S4k!#3''4hf8O5g020IS4lg020dS4mQ3vQ4\O2Q4mQ1FQ4\Q3fg021@S4nQ4h!wZ%g022IQ2<!y$$<O1O2S4o!#W>$22fS4pQ1EfSQ!#9$'Z!#9$%qQ3gO2O1S4rQ3>Q4eO1S4sf6g0248S4tg024TS4u!se&q!yF4?!#GK$!y`6@!s@<A!s@<B!s@<C!s@<D!s@<E!s@3!#4w,!s@;H!st<I!s@<J!s@<K!s@<L!s@54DO1S4v!sQ4N!t{<O!s@3!#4w6!tP;R!s}<S!s@<T!st<U!s@<V!s@;!#4w$WO1!$Hl/!si7W!t'<X!s@<Y!s@3!#4w,W!#4w;!uo;b!st6[Q3c!s=%!#4wjwQ3\Q4vg025cS4xQ4sO1f9!#4~5vO2S4y!#B@$!sA&g026gS4zQ!sl$O2Q4yO3eQ2cQ4iQ4xQ4v!u7$:O7!$Q/$Q4ZfSQ4rg027mS4{!t;$O3O2g0292S4|Q1EfT!$LX$!#32$}!w&4?fX!wD:@!s@<A!s@<B!s@<C!s@<D!s@<E!s@3!~[-!s@;H!st<I!s@<J!s@<K!s@<L!s@;1m!s@'S4~!s]4N!u/<O!s@3!~g7!t\;R!s}<S!s@<T!st<U!s@<V!ul<!~g$XO1!$Y-/!si7W!t'<X!s@<Y!s@3!~g-X!~g<!uo;b!st6!~g$!s=$!~gj50!~g$~!vA-F!y2&!#Kp-O1S51f:!~~6~O2S52!~~0Q4zQ!s~$O2Q52!~y1~!u2$4tO;g02:>S53!#3#%T!#>p%4}!#>f%Q4{Q51O1O3Q4}g02;DS54!s~%Q5!$d`%2<KS55Q1Ff\!#3@$56Q3f!#{oT!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%23^!#\s4!s$~!s$~!s$~!s$~!s$~!s$\S57Q3g!#OO$=YS58Q1BQ4{!#8^2Y!#8^2!#:9$f2Q2cQ2hQ29O2S59O6Q!#PU$1FQ56!#7p$2g02>9S5:Q1Ff]!#7N%;Q!tF'Q!tA;Z!tA9S5<f3Q!t9'1F!t9$;!t9$Q5<O2Q4o!tA$?GS5=!$jj%^Q1FQ3!sK%S5>O2!#QR%^!t\$!s=&?g02?cS5@!s=$Q3g!#9Z%@FS5AQ2fQ11Q5?!s]%!$`}$O1Q1j!$rA$5BQ1A!s1&Cg02AHS5D!t4&`!t4/E!ui?]!ui;Ff`g02BTS5GQ2D!$&=&!s1&!#fX5VO1S5H!xT/IO2!t{$1!u'&1O1Q5BO5S5Jf3f2g02CWS5K!u^'E!u/%2>O2S5LO3Q4l!sA&1FQ5EQ5FO2S5M!sL%5IO2O3S5NQ4lg02D2S5OQ4lQ5OQ5OO2S5PO2S5QO2f1Q5KQ5NQ5QQ3h!st,1JQ1:O1S5R!wa%5LQ5RO2S5S!t/%1FQ2>!s9&TO2S5Ug02DNS5V!$p>&!xU$0!sI$!#m}$S5W!tv$Lf1O6Q!xx%5UQ5SQ5@!uO$Q5RO3O4O6!ta$OQ5PQ4t!s2'OQ4tQ4tO4S5XO4S5YO4!xz$DkS5Zf`!t$$MQ5JO4eO7g02EmS5[!v6%f`!s>$Q!#?~$a!{V&\!{VE^!|q:7Q!|f2!#kB$O2Q!|a%b!t1&]!t1E_!yv;^f8!|a3]!|a&^!|a&Q!|\+cQ!|Q-c!{C/_Q5@!s8$!|L&Q!|G,_!sS%!|G+5BQ5CQ!|2+e!sm/`!u:?b!u:;afeQ!{3%Q!{-,`!t'%!{-%b!{-3`Q5aO2S5c!sL%!{-'dQ!zk-d!zk1`Q!zc+b!zP&e!sd&!zX$fQ!zS+5W!sU$b!z@/fQ5eQ5@!ta$!z@-!$fV$5Zfe!sY$c!yq'Q5[!tt%!uR$O4Q5K!u8/ffQ1XO2S5gQ5gO3S5h!sD3ZO2S5iQ5iO3S5jQ!}@%kO2Q4l!sQ3]O2S5lQ5lO3S5m!sD3^O2S5nQ5nO3S5o!so&pO2S5q!~C$!vJ$hQ5k!$7e%5g!s:&jQ5P!s:'iO2Q5X!ub%KQ!s`$!s/$mQ5p!sJ'l!s^&o!s^-n!s^,4t!}A&G3S5rffQ!$|$15gQ5i!$|?45lQ5n!$}g,Tg02H6S5sg02I:S5t!#6J&X!#6U+Z!#614!t#%5sQ!sW,]!sW,^!sW9_Q5!#X?$3S5uO3S5veQ5vg02J>S5wQ!$~94g!$~^'g!$~^<g!$~^'g!$~^0S5xfG!#63$!sC$!|g-y!|^6d!|^5S5zfgQ5JQ5uf1f0fAQ59O<Q1KQ5xfGQ4Zf`Q4[Q5yO1Q5zO3O3g02KIS5{Q1EfHfa!#f|+h!tM,O1S5|!tO6e!tO7}fEO6!%$r%HQ4ZfaQ5|Q5}!x+$4Zfb!t1,i!t1/!t-6f!#3753Q1C!ys$Cf0O2S5~!{R$Cf0Q4Zfc!t&,j!t&Bg!t&7O3!$>9%3p!sS%fkO2S60Q!$?|2!#=H,5HO1S6!#=F+62!$@>%6!$:@$63O2S64O2S65Q1!$?]$AQ1CO1S66Q2hQ66g02LSS67Q1Ef2f0Q2v!$5L%CQ4Z!s8$4dQ2vQ3iQ1?g02MSQ1s!u-%S68O3!z{&!sy$9n010!s#$20100!sm-!v:,l!#9n$6:Q3fQ3]O1S6;O2O1g02N;!$a1$6<O3S6=O2S6>!$AM&S6?!$AP1fkQ64O2O2Q!sA%2xQ6<Q2xQ2fQ!uS'Q!uN&!s[,l!v9%2S6@!ua3Q6@f0!uG$!u?4!tV+0!t8$hQ29!s+$!t8,f!ud06@Q!u;%A!st@7g02O;S6BQ2x!sb&1!vH,k!vH&CQ6!s-$DO1S6EO2!sM%!u}/!uF$FO2S6GO2Q6<!s%$!$#6$xQ1C!%?|%6!{x$1O1!s,'6EQ6G!{6$>Q6H!sL%!sB&!#=O%>Q6GQ6Eg02OXS6IQ6DQ6F!#:u%!s2%6F!#=x+kQ!#GV$!t}%JO2Q6DQ5@!u?$Q6;O3O4S6K!sV&!sb%!#7P$!u2%LO4O6O3O4O8Q2c!x>%O2O8!|s%!ul%6E!vw&M!s6&G!s6$!%:h%CQ6=!}Y$!w^%D!}_&!w`,3!v|,m!v|&N!t}$O1S6O!sq%2O3i291o!wh$9Q2c!y^$>O2Q6Af0O6i2:1HpB212:!yu&!tU$2vO4g02Pc!s8&C!#`v3?fh!#?[$!s@4@!s@<A!s@<B!s@<C!s@<D!s@<E!s@3!#h[,!s@;H!st<I!s@<J!s@<K!s@<L!s@;!#6K$h!#6K2!sg4N!u9<O!s@'S6!#h_'!#hh6!ti;R!t$<S!s@<T!st<U!s@<V!uy<HQ1!w4$fc!#hhC!t';X!s@<Y!s@3!#hh,h!#Gi$!uU4a!uo<b!st6[Q3c!s=%!#hhi6QQ3]Q6PQ2vQ6Gf?!#hJ46PO2S6R!#hJ3!s`$O2Q6R!#hJ+2v!sM%!s1$Q4xQ6PO1O3e!#5s&EQ6GQ6IQ6FQ6D!#5n&F!s5&6L!#5A&!#6$$K!#56'<O6Q68g02R5!#<;$6!{8,!$'R$60O2!#:}%S6SQ3k!#;4&6!#:}51Q6S!#:k1!s9$!#=5%!#=,96MO2S6T!$Uh%!sy55!sy55!sy<!sn&q!u2%!$V,+6!wZ$UO3S6VQ3j!sB$!s<%!u@'g02SA!tA&V!w|$8O5S6WQ!ti/!s5$Q66!$VL+m!$E,5!s+6CQ2W!%5@-VO2S6X!s8/^O2S6Y!sV-!$N00l!$PC2!s]&bO2S6Z!t;4!sB$R!sS&S6!$TW$!sD'4@!s=&\!so-cO2S6]!u2:!sH$T!su+!%5A&\O2Q!%:D,`O2S6!%5P'!%:$&XO2S6`!ss-K!sl&aO!%9yLU!tJ+b!s8&]O2S6cQ!%9`,aO2S6d!sf8!vf0!$Qp0!sa$YO2S6e!s[,30!t<&f!v@,!sj%flO2S6gO2S6h!u#?S!u#+i!tQ2Q1mfi!#8z0S6jO2!u%8fj!xa5_O2S6k!u^9!}f$!tF%l!sU&WO2S6m!sO-G!sG&n!wF%O4S6ofhQ4YfgQ1kf2!$JDV!$Rv1!sS14QO1S6!%KS,S6q!s3,!s$9S6r!$J<%6r!#Ja$sQ4Vg02TP!$J95!sv$!$J9+!$^3-!tF$2O3Q63O4S6t!$J9%!ui$!wY&!$R1-X!tQ+2!v,$Q6=!$II,6uQ!$II-6sO2S6!#7B%!$II+YO2Q6v!$II26s!$II@!ti$O4O2S6wO!$II,!s^$6wO3dQ!$ID02!#5>&gQ6UO3!#4b$!#EP&!$I+9!s+;6nQ6m!{x%!yq,!|K4m!#433!#38'6iQ2PQ6!$]C-d!{:,!sI%bQ6c!#36$!}],QQ6eQ!|u%!~iD!#6/&6Y!~U%!#5N9!t~0!~K6ZO2Q!#5Q-!|x&m!sN%!u#/^!}q6j!}q3xO2Q6lO4Q!#5Q+!u#+h!u#&`Q!#5D&O4fi!$LO&Y!$LO$h!$LO:6uO2S6yf0Q3nQ6yO1O;Q!$@T$2Q6:!#A\3?fi!#Av9@!s@<A!s@<B!s@<C!s@<D!s@<E!s@3!#IN,!s@;H!st<I!s@<J!s@<K!s@<L!s@56j!sN6N!tx<O!s@3!#I26!tM;R!s}<S!s@<T!st<U!s@<V!s@;!#I2$iO1fd!#I2C!t';X!s@<Y!s@3!#I2,i!#6g$!uU4a!uo<b!st6[Q3c!s=%!#I2jzf@O5Q4l!#nt%6:!$J3'!#[u$4nQ6!%\T$!#ms$O2Q!$Io$3Q6OQ3PfBQ4tQ!$IC$3Q6N!v34?fj!vM:@!s@<A!s@<B!s@<C!s@<D!s@<E!s@3!}a-!s@;H!st<I!s@<J!s@<K!s@<L!s@56x!sN6N!tx<O!s@'S6{!sC'!}d7!tP;R!t$<S!s@<T!st<U!s@<V!s@;!}d%jO1fe!}dD!t';X!s@<Y!s@3!}d-j!}d<!uo;b!st6!}d$!s=$!}dk|Q3]Q6{Q4xQ3PO1fA!#Sr5{O2S6}O!#Sr3|!#Sr%}!$=>/6{!u,$!$I9/!~9$4{!t1$S6~O3O2Q!$I2$4Q1Ffn!#`U$70!vq4?fk!w3:@!s@<A!s@<B!s@<C!s@<D!s@<E!s@3!~J-!s@;H!st<I!s@<J!s@<K!s@<L!s@;!#Bf$kO!#_UD!u9;O!s@'S7!sC+!~c7!ti;R!t$<S!s@<T!st<U!s@<V!uy<!~c$kO1ff!~cD!t';X!s@<Y!s@3!~c-k!~c<!uo;b!st6!~c$!s=$!~cj72Q3]Q71!#<k$!~^471O2S73!~^4!s]$O2Q73!~^07!#=q%tO;Q!$Hq'4!#kz%70!#kp%Q6~O3Q70Q54!so%Q3P!$+e$5Q1Ffo!~p&4Q57Q6;!$+C+6~!z9%5f2!$/B174!t%%!$/B&p!si&6!si&75!$8J376!sY$Q75!$-g3qQ6J!$-g'q!#xY$6!sv$7Q5@!s8$!#ot%!$-g+77!s`&2!$-g8s!sm/8Q75fsQ!$7;'62O!$7;43Q!#xf,79O!$7-97:!$-y078!t=%62O2S7;!$-y1!tI$O2S7<!sL%79O2O3S7=!$-y,!s3$!$-y+78Q2A!v,%7;!%a-$7>!sd%1FQ62!s9&?O2S7@Q!$6Y32A!$6Y'7A!tN$;!$/?,7@Q7>Q5@!u#$Q2A!$/?3s!sY$<Q7:!$/?'!v]'7:!yI+t!x^&B!x^,!$5U27B!y91u!sY&C!sY,!$4z27C!y9<v!y9/v!xJ/DQ5@!s8$!y95D!s`&!y9:x!sm/EQ75fxQ!xL4E!sP%!xL%F!xL3E!xL&G!sL%!xL'H!xL/H!xL1E!xL,F!x9&I!sd&!xA$J!xA,7A!t0$F!x-/JQ7IQ5@!ta$!x-7x!sY$G!x-0!uR+!$4G4y!$4G$7KQ7KO3S7L!sD3ZO2S7MQ7MO3S7N!$3V$7O!$4G4y!$4G$7PQ7PO3S7Q!sD3^O2S7RQ7RO3S7S!so&TO2S7U!$4G'7LQ7O!#{%%7K!s:&N!$3g+7M!$4G/!s`$!s/$QQ7T!sJ'P!s^&S!s^-R!$4G2Q5rfyQ!$1d17KQ7M!$1{47PQ7R!$4B+5uO3S7VeQ7VQ!$2u7z!$2u'z!$2u<z!$2u'z!$2u17WfZf@!zb&z!zb/XQ6~fzQ7:!$2O&B!$2O'7WfZQ4Zf@Q4[Q7X!#8B%O3Q!$2J$[fA!#}_+{!sz,O1S7YQ6~fB!$1|'[Q4ZfAQ!s=$O!$1|%B!sc,|!sc/!#9O$1CQ!$1O0C!sU,}!sU4O3fW!$&l,Q1mf{!#AX-S7ZO2Q1sfkf?!#:r$f!vO$~!#3F%[g02U<Q3=!#>L3?g02UYS7\Q3?!sz$3@!s,%A!s,%B!s,%C!s,%D!s,%E!s,%G!s,%H!s,%I!s,%J!s,%K!s,%L!s,$2hQ11g02VcQ15Q1!~\$]Q7Z!u>&!#rD,000!sT%Q7]Q3N!u\%F!s0+!uf,^!s[;!sJ&Q3O!t%6!sC+Q!tm%R!s,%S!s,%T!s,%U!s,%V!tA%HQ1!uP$fv!#Bj+S7_Q3W!sM%X!s,%Y!s,%`!s,%a!s,%b!s,%cf{O1OOS7`!#Bq9@Q!sA<A!sA=B!sA=C!sA=D!sA=E!sA4!#JO+!sA=H!sw=I!sA=J!sA=K!sA=L!sA<1m!s\=N!u3=O!sA;g02W!vI>Q!sA=R!t<=S!sA=T!sw=U!sA=V!v-=!wB>W!sA=X!sA=Y!sA-!#IL^!t#'!#K=+!t#%!#K>7!vO=b!sA4!#K@%!s>&!ts64e!&En%1Q7[Q7`!s73!#5Zx!#5S&XSS7a!#40+vO2S7bQ1F!#5{&!#53'!s7&!#578!sh,!#5c,c!#6J@g02Y0Q7bQ7cO2!#6J&!#6@:c!#6@r!#6&W!wa21cf{!#7#-O4ef3f2f@O8i2;4HeqmpB212;i2<1!s1%<i2=2WM!s2$=i2>2MU!s2$>i2?3dWD!s3$?i2@3dSC!s3$@i2A9diet_hull!s9$Ai2B3dHd!s3$Bi2C3dH!s@%Ci2D3dHa!s3$!ss%@!sY%!sR%!sK%!sD%i2E2C!$<{$Ei2F2MI!s2$Fi2G2H!sP%GOBi2H3sfE!s5$!sS%;i2I2m1!s2$!sY%=!s+$>!s+$?!tCA!sDF!t:%F!s+$GOBOBO!sJ%HOBi2J2R!tH%J!&MU%X!&MU%WfVfU!&KND!&Y:-OJfS!#6U'YMO2fRQ1kfP!&M_-ei2K1K!t@$!s+%>pB0!s2$0!tr$0!ut$0!x/$L1V!s1$Li2M2m0!s2$Mi2N3x31!s3$Ni2O3x3!s@%Oi2P3x29!s3$Pi2Q3x28!s3$Qi2R3x27!s3$Ri2S3x1!sM%Si2T3x1!sM%Ti2U3x1!sM%Ui2V3x16!s3$Vi2W3x15!s3$Wi2X3x1!&Sq$Xi2Y3x1!$Gh$Yi2Z3x1!#Pq$Zi2[3x1!tw%[i2\3x1!tw%\i2]2x!tO%]i2^2x!tN%^i2_2x!tM%_i2`2x!tL%`i2a2x!tK%ai2b2x!tJ%bi2c2x!tI%ci2d2x!t;%di2e2op!s2$e!s+$<i2f2W!v|%fi2g2fc!s2$gi2h1!s=%hi2i1v!s1$ii2j7cfg_len!s7$ji2k3cfg!s3$ki2l3SP!s\%li2m1Q!s1$mg02Zneo").
Qed.

(** *** tail_rc0 +0x1f90: [sw zero,last_rc; sd a0,digest; j +0x3af8] with a0 = the final digest *)
Lemma tail_rc0 : tail_rc0_r2_stmt.
Proof.
  unfold tail_rc0_r2_stmt. intros Q SPF cfg cfg_len v F fc WF.
  intros until x31. intros V MI K.
  pose proof (munch_refl (tail_fp SPF) m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (acct_digest_range (mv_digest v) op 0) as R0.
  pose proof (cnt_ok Q SPF cfg cfg_len v F fc WF) as CNT. unfold cnt_ok_r2_stmt in CNT.
  rewrite tail_fp_lit in MU. unfold tailK in K, CNT. rewrite tail_fp_lit in K, CNT. unf.
  vat_open V.
  zstep. zstep. zstep.
  eapply CNT; [| exact MU| exact WM| exact MI| exact K].
  unfold set_digest_rc. vat_close. exact V.
Qed.

(** *** NEW r2: tail_rc0_s3 +0x1f70: [ld a0,digest; xor a0,a0,s3; a1 = prime^2 (li/sll/add/sll/add); mul a0,a0,a1], then
    tail_rc0 *)
Lemma tail_rc0_s3 : tail_rc0_s3_r2_stmt.
Proof.
  unfold tail_rc0_s3_r2_stmt. intros Q SPF cfg cfg_len v F fc WF.
  intros until x31. intros OB V MI K.
  pose proof (wf_digest v WF) as R0. unfold zu64 in R0.
  pose proof (tail_rc0 Q SPF cfg cfg_len v F fc WF m op) as RC0. unfold tail_rc0_r2_stmt in RC0.
  pose proof V as V0. unf. vat_open V0.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  replace (Z_to_bv 64 (acct_digest (mv_digest v) op 0) : word) with (Z_to_bv 64 (Z.lxor (mv_digest v) op * 956575116354345) : word) in RC0
    by (rewrite <- fold0_sq by lia; symmetry; apply Z_to_bv_mod64').
  eapply RC0; [exact V| exact MI| exact K].
Qed.

(** *** tail_rc1 +0x2a6c: [li a1,1; ld a2,prime; mul; xor 1; mul; sw a1,last_rc; sd a0,digest; j +0x3b18] *)
Lemma tail_rc1 : tail_rc1_r2_stmt.
Proof.
  unfold tail_rc1_r2_stmt. intros Q SPF cfg cfg_len v F fc WF.
  intros until x31. intros OB V PR MI K.
  pose proof (munch_refl (tail_fp SPF) m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (wf_digest v WF) as R0. unfold zu64 in R0.
  pose proof (cnt_liberr Q SPF cfg cfg_len v F fc WF) as CNT. unfold cnt_liberr_r2_stmt in CNT.
  rewrite tail_fp_lit in MU. unfold tailK in K, CNT. rewrite tail_fp_lit in K, CNT. unf.
  vat_open V.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  eapply CNT; [| exact MU| exact WM| exact MI| exact K].
  unfold set_digest_rc, acct_digest, P_FNV_PRIME. vat_close. rewrite ?Z_to_bv_mod64'.
  rewrite ?land_ones64' in V. change (2^64) with 18446744073709551616 in V. rewrite ?Z_to_bv_mod64' in V. exact V.
Qed.

(** *** tail_rc2 +0x247c: [li a1,2; ld a2,prime; mul; xor 2; mul; sw; sd; ld s8,256(sp); li s5,1; add s4,sp,712; j +0x3b08] *)
Lemma tail_rc2 : tail_rc2_r2_stmt.
Proof.
  unfold tail_rc2_r2_stmt. intros Q SPF cfg cfg_len v F fc WF.
  intros until x31. intros OB V PC MI K.
  pose proof (munch_refl (tail_fp SPF) m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (wf_digest v WF) as R0. unfold zu64 in R0.
  pose proof (cnt_skip Q SPF cfg cfg_len v F fc WF) as CNT. unfold cnt_skip_r2_stmt in CNT.
  rewrite tail_fp_lit in MU. unfold tailK in K, CNT. rewrite tail_fp_lit in K, CNT.
  destruct PC as [PCA PCB]. unfold const_cells, P_BAND_OFF in PCA. unf. unfold PDSL_STATICS in *.
  vat_open V.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  eapply CNT; [| exact MU| exact WM| exact MI| exact K].
  unfold set_digest_rc, acct_digest, P_FNV_PRIME. vat_close. rewrite ?Z_to_bv_mod64'.
  rewrite ?land_ones64' in V. change (2^64) with 18446744073709551616 in V. rewrite ?Z_to_bv_mod64' in V. exact V.
Qed.

(** *** tail_generic +0x3acc: [ld digest; xor op; li a1,1; ld a2,prime; mul; xor rc; mul; sw last_rc; sd digest], then
    [beq rc,1 -> +0x3b18; bnez rc -> +0x3b08; else +0x3af8] *)
Lemma tail_generic : tail_generic_r2_stmt.
Proof.
  unfold tail_generic_r2_stmt. intros Q SPF cfg cfg_len v F fc WF.
  intros until x31. intros OB RB V PR MI K.
  pose proof (munch_refl (tail_fp SPF) m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (wf_digest v WF) as R0. unfold zu64 in R0.
  pose proof (cnt_ok Q SPF cfg cfg_len v F fc WF) as CNT0. unfold cnt_ok_r2_stmt in CNT0.
  pose proof (cnt_liberr Q SPF cfg cfg_len v F fc WF) as CNT1. unfold cnt_liberr_r2_stmt in CNT1.
  pose proof (cnt_skip Q SPF cfg cfg_len v F fc WF) as CNT2. unfold cnt_skip_r2_stmt in CNT2.
  rewrite tail_fp_lit in MU. unfold tailK in K, CNT0, CNT1, CNT2. rewrite tail_fp_lit in K, CNT0, CNT1, CNT2. unf.
  vat_open V.
  (* ld digest ; xor op ; li 1 ; ld prime ; mul ; xor rc ; mul ; sw last_rc ; sd digest *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  (* beq rc,1 -> cnt_liberr ; bnez rc -> cnt_skip ; else cnt_ok *)
  zstep. destruct (Z.eq_dec rc 1) as [E1|N1].
  { br_t Br1. clear Br1. subst rc.
    eapply CNT1; [| exact MU| exact WM| exact MI| exact K].
    unfold set_digest_rc, acct_digest, P_FNV_PRIME. vat_close. rewrite ?Z_to_bv_mod64'.
    rewrite ?land_ones64' in V. change (2^64) with 18446744073709551616 in V. rewrite ?Z_to_bv_mod64' in V. exact V. }
  br_f Br1. clear Br1.
  zstep. destruct (Z.eq_dec rc 0) as [E0|N0].
  { br_f Br0. clear Br0. subst rc.
    eapply CNT0; [| exact MU| exact WM| exact MI| exact K].
    unfold set_digest_rc, acct_digest, P_FNV_PRIME. vat_close. rewrite ?Z_to_bv_mod64'.
    rewrite ?land_ones64' in V. change (2^64) with 18446744073709551616 in V. rewrite ?Z_to_bv_mod64' in V. exact V. }
  br_t Br0. clear Br0. assert (E2 : rc = 2) by lia. subst rc.
  eapply CNT2; [| exact MU| exact WM| exact MI| exact K].
  unfold set_digest_rc, acct_digest, P_FNV_PRIME. vat_close. rewrite ?Z_to_bv_mod64'.
  rewrite ?land_ones64' in V. change (2^64) with 18446744073709551616 in V. rewrite ?Z_to_bv_mod64' in V. exact V.
Qed.
