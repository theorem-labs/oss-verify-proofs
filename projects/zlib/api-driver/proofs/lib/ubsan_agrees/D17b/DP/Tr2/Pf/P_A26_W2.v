(*                       ARM 26 (OP_CHECKSUM) of the r2 PLAIN pin (api         ,            ), machine pieces 2: after the
   twenty checksum calls.                 11-15                            (agree_wordO l.452-466, op26_agree l.468-493,
   op26_n2 l.498-514, op26_n3 l.519-537, op26_s7 l.542-559), with the r2 offsets and register roles (symbol + offset):
     target_run+0x1e00 the agree word ; the first note's arguments ; jal dsl_note                      (op26_agree_r2)
     target_run+0x1e50 the second note's arguments ; jal dsl_note                                       (op26_n2_r2)
     target_run+0x1e70 the third note's arguments ; s8 := 256(sp) (statics) ; jal dsl_note              (op26_n3_r2)
     target_run+0x1e9c s10 := 80(sp) (cfg_len) ; s6 := 208(sp) (pk_cfg: R6) ; s5 := 1 ; s4 := sp + 712 ; s3 := 264(sp) ;
              j target_run+0x1f70 (the shared rc 0 digest piece,       's tail_rc0_s3_r2, row P_H1_ACCT) (op26_s7_r2)
   At target_run+0x1e00 (after the twentieth call): s0 = gen, s1 = cut, s2 = ac, s3 = a, s4 = cg, s5 = c2, s6 = az, s8 = cc,
   s10 = c1, s11 = n; the frame words [SP+48, SP+80) = a2, a1, cz, c. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sp Require Import PA_a26.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_P_A26_W2 () := KReplay.lz_vm "##u`I4ELinuxProcessSemantics?!s<2>Riscv!sE+=machine_state00I47Corelib7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3!tw,4Init9Datatypes6option00C!v0:5!ux$7Prelude5bvmap!tAG1C56Stdlib6ZArith6BinInt1Z2le!um>Z02!s`<3add!sC=pow!u]25Logic3and!w0@Z!t{@tC99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees3Lib4Step8rw_cellsC:!slU4D17b2DP5DPImg5psegsK!x8;4list02I!t|Z5Cells4cell00K!skf1C!{e@7Z_to_bv!uFB1!wD\Exec3ev!x,\6MState2MS!sh[5Frame3mkRC<!xk]3Tr22Pf8P_A26_W2:P26_RET_N1!s}o8P26_FMT!{q=3b2z!t@dSp6PA_a266!sC$3!u9tNOTEK!#5DB2!xA[8PropExec7seg_rom!so\StepFast;sf_evt_stepK!#9#C!|cBD!|c&_obligation_1K!#8$?5Instr5instr08!sRHaluop0!s~B!#9$&4tree02!sSO1!x-D!sH3!#87$2eq01I!s@;!#;$;!#>2A:fetch_word!#<4;4bool!#9Z-!sF82!tPZ8is_ecall!tN=prod00I!xXM!tz>!sr$1!#>NADecodeC:d!s-$_any!{pd8sf_congTK!vEY>!#B{&result!u9C3Sem5alu64!#A1H4sextC!yt78eq_trans!}SA;bv_unsigned!#4-c8alu_addi!#@+_D!t^'_!#3?&add!uZ87f_equal!#8l;7add_0_r!v@<ind_r!und5v_xor!tT<4lxo!t3\7ZBridgeBinr64!wr+_lit!syc6zr!sm$!u-;>pow_pos_nonneg!#4s74True00!sj<:pow!sf+!sJ&9micromega:ZM!s1';!s_%!u=$!#L2-!#B_70K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKin!#7E=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE2K!v>A!t8J5!t8E7!wo<8B!uq&C!z`@CZ!sT$Checker_sound!#<KA1!sxA=!sx0C!zt<4find!#A<M6!#Dxdalu_xor!#C,M:!sRN6!sRHmsize04!#=Zc?sf_install_load!#;X@6!#9g$!xH<3nat!zu>!sE$!#G8A:bv_extract!#UX=N!#>k<!#?[26BvBase@le_bytes_to!#DJ%!#?SB4core00K!sOJ1!#?}H9bvmap_set!x'hload8_direc!swe=sf_addr_ztobv!#:W;6of_nat!|Xd9b_addsex!u0e6!u0$1!snd7sf_refl!uRd4v_!#A,=3l!#A+d7zr_l!#46J!#5S$9!uMd6alu_!u2e6zr_!uy^!#72+v_sltiu!#3Z@9bv_!#I=%!wW=tb!#^>Abv_wrap!#GV76!#GV$!v5c;!uE&_b2z!xEN5!}@ealu!vh&!wYfauipc!#3D<shift!|p\4!}a$!#Lv6_r!xuEconc!#4he7b!u[%!#=nM2!#iG?3!ta[!#c|%;lit!uz$lit!tcN3!#6/c:sf!#SR$MR!srd!#VO&!#7mhbtgt!#c4n;!sE$_wordO!#JtE!#dXo9P26_AGREE".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition P26_AGREE : Z := (addr! (AddrP.f_target_run + 0x1e00)).    (** after the twentieth call: mv a4,s3 *)
Definition P26_RET_N1 : Z := (addr! (AddrP.f_target_run + 0x1e50)).   (** ra of the first jal dsl_note *)
Definition P26_RET_N2 : Z := (addr! (AddrP.f_target_run + 0x1e70)).   (** ra of the second *)
Definition P26_RET_N3 : Z := (addr! (AddrP.f_target_run + 0x1e9c)).   (** ra of the third *)
Definition P26_TAIL_RC0_S3 : Z := (addr! (AddrP.f_target_run + 0x1f70)).                                                
Definition P26_NOTE : Z := AddrP.f_dsl_note.
Definition P26_FMT1 : Z := AddrP.a_target_run_33.   (** "checksum n=%lu cut=%lu adler=%08lx crc=%08lx agree=%d\n" *)
Definition P26_FMT2 : Z := AddrP.a_target_run_34.   (** "  adler_z=%08lx a1=%08lx a2=%08lx comb=%08lx\n" *)
Definition P26_FMT3 : Z := AddrP.a_target_run_35.   (** "  crc_z=%08lx c1=%08lx c2=%08lx comb=%08lx gen=%08lx op=%08lx\n" *)

(** the agreement flag of the model: PA_a26.agree3 (       twin,     switch) *)

Ltac c26_probe tag :=
  idtac "S7-PROBE26"; idtac tag;
  lazymatch goal with |- evt _ _ (MS ?r _ ?pc _ _ _ _) => idtac r; idtac pc | |- ?G => idtac G end; fail 1.

(* ===================================================================== *)
(** ** target_run+0x1e00: the agree word ; the first note's arguments     *)
(* ===================================================================== *)
(** the word identity in THIS image's grouping: ((a^az | c^cz) | a^ac) | (c^cc | c^cg), with az = a and cz = c
    (11-15 P_cksumO_head.agree_wordO; the r2 code groups the same way) *)
Lemma agree_wordO : forall a c ac cc cg : Z, 0 <= a -> 0 <= c -> 0 <= ac -> 0 <= cc -> 0 <= cg ->
  (Z.lor (Z.lor (Z.lor (Z.lxor a a) (Z.lxor c c)) (Z.lxor a ac)) (Z.lor (Z.lxor c cc) (Z.lxor c cg)) <? 1)
  = agree3 a c ac cc cg.
Proof.
  intros a c ac cc cg Ha Hc Hac Hcc Hcg. unfold agree3.
  set (x := Z.lor _ _).
  assert (NN : 0 <= x) by (subst x; repeat (apply Z.lor_nonneg; split); apply Z.lxor_nonneg; lia).
  assert (IFF : x = 0 <-> (a = ac /\ c = cc /\ c = cg)).
  { subst x. replace (Z.lxor a a) with 0 by (symmetry; apply Z.lxor_nilpotent).
    replace (Z.lxor c c) with 0 by (symmetry; apply Z.lxor_nilpotent).
    rewrite !Z.lor_0_l. rewrite !Z.lor_eq_0_iff, !Z.lxor_eq_0_iff. tauto. }
  destruct (Z.eqb_spec a ac) as [E1|N1]; destruct (Z.eqb_spec c cc) as [E2|N2]; destruct (Z.eqb_spec c cg) as [E3|N3]; cbn [andb].
  1: { apply Z.ltb_lt. enough (x = 0) by lia. apply IFF. tauto. }
  all: apply Z.ltb_ge; enough (x <> 0) by lia; intros E; apply IFF in E; tauto.
Qed.

Lemma op26_agree_r2 : forall (Q : machine_state -> Prop) (SP n cut a c a1 a2 c1 c2 ac vcc vgen vcg : Z)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x23 x25 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 ->
  0 <= a < 2^32 -> 0 <= c < 2^32 -> 0 <= ac < 2^32 -> 0 <= vcc < 2^64 -> 0 <= vcg < 2^64 ->
  rw_cells psegs m (SP + 48) [C8 (Z_to_bv 64 a2); C8 (Z_to_bv 64 a1); C8 (Z_to_bv 64 c); C8 (Z_to_bv 64 c)] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P26_RET_N1) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 vgen) (Z_to_bv 64 cut)
                   (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 P26_FMT1) (Z_to_bv 64 n) (Z_to_bv 64 cut) (Z_to_bv 64 a) (Z_to_bv 64 c)
                   (Z_to_bv 64 (Z.b2z (agree3 a c ac vcc vcg))) x17
                   (Z_to_bv 64 ac) (Z_to_bv 64 a) (Z_to_bv 64 vcg) (Z_to_bv 64 c2) (Z_to_bv 64 c) x23
                   (Z_to_bv 64 vcc) x25 (Z_to_bv 64 c1) (Z_to_bv 64 n) x28 x29 x30 x31)
        F (Z_to_bv 64 P26_NOTE) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 vgen) (Z_to_bv 64 cut) x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 ac) (Z_to_bv 64 a) (Z_to_bv 64 vcg) (Z_to_bv 64 c2) (Z_to_bv 64 a) x23
                   (Z_to_bv 64 vcc) x25 (Z_to_bv 64 c1) (Z_to_bv 64 n) x28 x29 x30 x31)
        F (Z_to_bv 64 P26_AGREE) fc None m (seg_rom psegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_P_A26_W2 ()) [] "#&mQp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2g0000S10p-0pB1000g0017S11Q!s%Fg001US12g0028S13g002VS14Q!s%1g003;S15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<g003`S1=Q12Q13Q17!s\%>O1!tn%S1?g004BQ!t=$4nS1@!t4$!t+&AO1S1BQ1<O2!sh'!t0$CO1S1DQ1<!s%\g005SS1Eg005oS1FQ!u^4!s%7@!s+'!s/+!tw&GO1S1HO1S1IO1S1JO1!s$=fSO2Q!tH$6MS1KfTQ!tM3!t/+4Q!uy%LO1S1MO1S1N!sr02g006jS1O!si'!t]&P!s6$!wN$QO2S1R!sP$7GS1S!tH%7bS1Tf!s=%8@S1UfRQ1OQ!s_&!w&$VO2S1WO2O2S1XQ1XQ!sb$Q1TfNO2S1YQ1UfNQ!sH%!sB$!s8'R!s8+!sT$MO2Q1UfM!s?&g008\g009bS1ZfMQ1KfZ!uw1!vj$[O1S1\O1S1]O1S1^!s_$:jS1_g00;JS1`g00<OS1ag00=TS1bQ1;fTO2S1cO1Q1_Q1`Q1aQ!s>%UO2S1d!s>5!uZ$eO1S1f!sA'fg00>:S1gQ1`O1O3!s$&4g00>ZS1hQ1Zf\g00?[S1ig00@]S1j!su%g00A_O2!t&&[O2S1kfJfIfHfGfF!s=&PO2S1l!s3&YO2S1m!s3%Q1Kf[!v$1@!wQ$!s$%S1nO1S1o!v{%!t=&C6!t=+ZO2S1pQ!st'fXO2S1q!s3&WO2S1r!s]+DKS1sg00DhS1tfXfWfRfQfOO5O1O2f>!s[&RO2S1uQ!sk+O!t:+SO2S1vQ1rf=!s8&!y|$wf<Q1cQ1pf;f:f9f8OOfM!tC+F9O2fLg00GNS1xQ1<O1S1yfNg00H0S1zQ1ZO1O7O3g00I9S1{Q1Zf]Q1jfL!t3&\O2S1|fK!vr'Q1wQ1pfFfEfDfCfBfAf@f?Q1v!u|$l!tZ$mf>Q1uf=Q1dQ1kf<!ti%OOS1}fN!w?'!w:24!}5-!}M2[!wQ%~!w\+20!s,%!s4&2!}Q,S23fMQ1yfOQ!uS&g00JFS24Q1C!tB$!~E/@!t61@!tQ4!s8%6O1S25O1S26O1!s$1S27!s958g00JiS29Q1CQ28O2O3S2:g00K\S2;g00LHS2<Q24Q1B!u~'@!#5/,2=!s,%>Q29!sI&!t5$2O3!s[,2!td$?!sI&2?!sD+3!vO$S2@Q1TQ29Q!s/$!tR%AO4S2!tA%!sd$CQ!|\$M4S2DQ1<Q!s+@g00Ma!yX%2Eg00NNS2FQ1<f9O2Q2EO4Q!s5%AO2S2G!s8/GO2S2H!sr'E!s<&>!s]&S2I!sP+KO2S2J!tJ1!sV&Q1mO2S2K!sZ&L!sX&EO2S2M!sR4kO2S2N!sR&OO4!t0+LO2S2P!uZ7!tf'?!tf+Q!st'pO2S2R!sO3=!sO+S!t,+IO2S2T!u7:cO2S2U!sZ&V!sX&CO2S2W!t&3;!t&+XO4!u5$1y!we=!s\'@!s\+Y!tB'wO2S2Z!tY4uO2S2[!sS&\!u5+JO2S2]!u5:l!xV1DO2S2^!tQ3<!tQ+_!w<,Q1|O2S2`!u2>Q1vO2S2a!sc&b!su&FO2S2c!sR4dO2S2d!sR&e!ta+HO2S2f!sT'LQ2K!tm3:!tm+g!vv%O4S2h!#4C5@Q!#3]0i!#3]1O7g00O0S2jQ1=Q1DO1S2k!t3$DQ2:O2S2lO2g00OJS2mQ2kg00OdS2nQ1ZQ23O2Q2lO3dQ2jg00PfS2og00QFS2!z%$qQ2mQ!s9%fS2rQ2:O1Q2p!sW%Q1=g00RfS2sg00SFS2tQ1!tr$uO1S2vQ2FQ2ug00T2S2wQ!sD$Q2BQ2CO4O2S2xO2!t,$vg00TRS2y!t,&xO3dg00UCS2zQ!#C5&VMS2{Q10Q1i!z==!s+%g!w%&BO2S2|!y@&fQ2QO4S2}Q!}'3EQ2R!wQ&~Q!xQ0`!s=%30O4S31!xK+MO2S32!sk1YQ2NQ!#3F$!zt+eQ2^Q!z<%S33O4S3!|KD!#4\$S35Q2[Q2bO4Q!#435Z!uI&MQ2S!t'%6!zM'bQ1;f]O2S37O2S38!sb1VQ!#5S3Q1eO2S39!tF&:O4S3;Q!#3?+~!uj&0O2S3<Q!~c'O4fOQ2ifNQ1yfP!zI,O2i201tpB0120g00WUS3=Q2<Q1mg00X=S3>Q2@Q1;Q2AO3S3?O3S3@!sD&hS3AQ1<Q3@!#AI+YQ1TO2S3BO2S3CQ1mQ!sJ4g00YFS3D!s4$mO2S3E!#9^$2Q3Cg00Z0S3FQ1mQ2@!tD$g00[:S3G!t&&O6g00\LS3HQ11!vc+O1S3IQ3BfYg00\iS3JfYO1O6O6S3KO5Q!#@-&!}i$!}J4Q!#=|A!#>9:!s5%AO1S3LO1S3MO1S3!#Ij01S3OO!#>#23PQ!#=z$3PO2O3S3QQ2;Q!#=p'!#=3'1FQ!sd$!#=V/!t4%R!sI&3R!sh%SQ2AO4S3TQ2C!}&$h!#Ag8!#4P$!tS$UO1S3V!#4Z,3W!#4Z3Q2jQ!#4M'3QO2S3X!~e&kQ!#4C%iO2Q3XO3dQ!#4-&Q2rQ3Q!#4%-!#3d&Q!#3_'!tx$O4O2S3Y!#3_&Q2y!s^%3Y!s^$!#3U%Q!#3P>!#3#63<!|-&ZQ2cQ30O4O4Q32Q33!#;V-36Q!}$+!|S3R!|I$S3[!}g%\!|O$3W!|O6!|J%!{G$mQ3KO5g00]JS3]!#5^$]hS3^Q1m!{Q&_!t/$m!}Y$!#H:'^oS3`fZfZO2O2S3aO3i211b!t$$1Q3]Q11fYQ11!s_%!xD&3`f0f0!|E%!sX$21z!sX$2Q2j!sM0YfY!t#%bO2Q3Eg00_MS3c!|9$``S3d!s0$agS3eQ1PQ1VO2S3fQ1UQ1TQ1PO2S3g!#P+$!sB$!s?'WO2!#Ul$!#Ur%3h!sK'!sY$ig00bOS3jg00bkS3k!t&%f1O3pB0000i232Ha!u%$3S3lQ3iQ3j!si'!t'/!sF$mQ!tl&!zB$nQ!ta,Q!ta,R!ta3o!s|&!tL&Q!tL,!tF'p!tF1R!tF3qQ11Q1gg00cOS3rO1g00d;S3sQ!s3'[Q11f!|M$tg00e9S3uQ11!sB$eWS3vg00f;S3w!s;'ffS3xg00gES3yQ3yg00geS3zg00hES3{Q!sQ&Q3xQ!sG$Q!sB%iS3|!sB:iMS3}!#[Z$j8S3~!u&$TO2g00j[g00kB!s8$5O2S40O4g00keS41O7S42Q!s|9Q!sw$Q40g00lES43g00llS44!}r$!t0%PO2S45Q1CO3O4Q41O7O7Q1xQ3yO1Q!u?9Q!t?EQ43Q!t5%45Q1;!t&-O8g00mO!sd,zO2S46g00n1f0f!{_$2og00ncS47!#3[%og00oCf0f2O2Q47!#@:$oo!vA%f1O3O4S48i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!y\$7S49!su$!#Y:&0O2S4:Q1Uf0!#Yh-!sB$1O2S4;Q1Uf1!#YY%!z--7S4<f0f^f;O2i287__arith!tB$8i297__sat32!s7$9i2:!s7&3!s7$:i2;!s7&4!s7$;i2<!s7&5!s7$<O2O2O6!#3N1Q3EQ3E!#3P$bO3S4=eQ4=e!sL&3_!s<$eQ3=g010NS4>!#4}%3S4?g011:S4@!#58&O6S4A!s`&4?Q3bQ1<eO3S4B!#<q%!#In&!#B:$!#6W:!#=#<!#<v1!#T71!#T=,!#<v&S4CO1S4D!#<s34E!s95F!#=-%4FO2O3S4Gg012CS4HQ4>!#S},LO1S4I!#=;+!sq$!#=;+!#T--!tG$2O3Q3SO4S4J!#=5&!u{-!#:+4!#D-+F!sA$aO2S4KQ3:O4S4LQ2TQ!#:7$O4S4MfO!#KJ5!#=n/4N!#:V3!#=n/4GO2S4O!#=n13WO2Q4O!#=n24G!#=n@!uY$O4O2S4P!#=n-!s^$4P!#=nK!s+/XQ2W!#Gk%TQ2Y!#=c$!sB&O!#GK/38!#>8$4QO4S4R!#Iz'NO2S4S!s|035Q2`Q2Q!#I'-3:!#Hu,4TO4S4U!#IzB!#Kx$S4VQ2aQ2VO4!#?w,\Q2cQ2I!su%W!#Il/^O2S4XO2S4Y!sy1eQ3!t,/!sY%rO2S4!#Jg$S4[!#K}/OQ2NQ2_O4S4\!#Ib%PQ4NfOQ1yfQ!#@96=Q4>Q1pQ1pO3S4]Q3af0!#GJ'^Q!yi$!yJ4!}I:!#G21!}:1!}O0!s%%:!|}/^!}85_!s95`!}K'`!}K%ag012oS4bg013[S4cQ47!}0&!#G='1FQ!sq$!sW$d!}q'P!sD-^!}i,2@Q1Q!#^0&Q!sZ%eO5S4f!}dH!}H%!wT&L!#Dj&!xb%gO4S4h!}Y6!}\%UO1S4i!uc+2S4j!}a4S4k!}d1!~l$l!}d24NO2Q4l!}d4a!}dBf!}d+m!}d0aO1Q4mO3dg014GS4!t3$!tb&fPg015XS4oQ1;Q37Q!#P4'4eO3O3S4pg016=S4qQ!s%7g016\!xV5rQ3sQ1>O1g017;Q1;g017d!s-%8Bf0O1O4i2=2bs!{/$=S4sQ1m!w<${Q2sg019BS4tQ1?O2S4!u[$!s4$g019kS4vg01:TS4w!xp$<Q4df0!x0'!~C-4WQ!}H5!}o-Q3`f[f[O2S4xO2S4yO2S4zQ4[O4S4{Q2]Q!}='O5fPQ!vB%4!#NJ&2CO2S4|O3!}U$O5fQO4O2i2>1x!uK$>!#5j%4kO2S4}g01;DS4~Q1ZfPQ1Kf]Q1^O2S50!#p&,r!#p8/q!s40mO1S5!s7'51Q!#p71S52Q!wk:Q4r!wi453Q1mQ4p!#BI$1=!sr$!v;$`Q51O2O2S54g01<US55Q4p!u$&QO2S56Q1KQ50g01=dS57Q53O1O2!#Uu%4p!#Uu'Q!#Up$37O2S58!}F%!#o0%Q56O2g01>DS59Q37Q2@!z0$Q3G!t5&O6g01?OS5:!s7$Q1^Q53!tz$1!sF%5O5O:g01@WS5;Q4}O1O;!#5O+hfOQ!}84!#5OB@!#5F0!#V&=!s%$25O1S5<O1S5=O1S5>O1S5?!w%,@!w<5A!s95B!#5j%5BO2O3S5CQ4bQ!#5`-!t}%2!t1$DO1S5E!#5R+!sw$!s]$F!#5p5!tP$!#5p,FQ!tr%G!#5x%5G!sb%HO5S5I!#5x/!s+<gQ!#kF%!#`g&Q2PQ31!#TD04gO4!#@[7!#5x/5J!#5x45K!#5x/5CO2S5L!#5x2jO2Q5L!#5x25C!#5x@!uY$O4O2S5M!#5x-!s^$5MO3dQ!#5s1Q!#5n45H!||%NQ4rQ!#4e-!#4U,Q4vQ!#4K'5F!#4KC!#3s$!w#&~!#>C&O4O4S5O!#4+0jQ!#3y3!#3t/5KO2S5PQ!#3o&50Q!~w>!}p$!zN2QQ1mQ5Nf2Q54Q55Q5N!~Z%5GO2S5R!~Z%Q57Q5Q!~U-5!#]9'KQ58!yp%!~J+RO2Q!~E+5H!~E'!sK$6Q!~@$5G!~@$Q!~@&!sA$!~@$Q5;Q5P!~;$4AQ!#KC'_!zfCX!#h&&!#E?&S5SQ32Q4RO4Q4SQ4T!zi%5OO4fPQ5J!#BD1!#K~B!s//!#3G04CO1S5T!vx5U!s95V!~['V!}@%WQ!#Kg13LO1S5X!~2-U!#Kg/!~k0T!#Kg-5Y!~/<!v$%!s8&OQ4KQ4QO4!v68!#bV8!ud'20O1S5ZO1S5[O1S5\O1S5]!uW+2S5^!#F;3!~>1WO2S5_!~>25JO2Q5_!~>4W!~>BY!~>+`!~>0WO1Q5`!#KvW_Q!#y9%Q2]Q35O4S5aQ!#KE'30!#IX/4Y!#IM$5bO!#yd+OO2S5c!s|04VQ38!#Ll$!#K#'4[!#K#,5d!#x<D!#M]$S5eQ2UQ2eO4S5f!xE-bQ2HQ2Q!tW,!#Ks%_O2S5gO2S5h!sy03:!#AQ2\f\O2S5iO2S5jO2S5k!tL-!sQ%qO2S5l!tW&m!#pB/OQ2`!#N=&5nO4S5oO4fQQ5^fPQ1yfR!#L=5!#L/+3]!tb$^Q1k!#x8$5p!s|$!#eE-!tr%V!#@:$qO3!#e;/[Q!#e;5!#?w%1eO2S5rO2O2Q!s_+2!s_&U!s_6\!#et%!sS-!#eo1[fU!tV%sO2!t4'!u,$tQ3cfUQ3dfUQ3fQ3hQ3lQ3mQ3nQ3oQ3pQ3qQ49Q4<f0fZf;O!#[W$8!#[]$!#[R$!#[G$!#[</!t0&kO2S5uQ3cf[Q3df[!t0D`f=!t0ES5v!#\I65uQ5t!u}%sO3S5weQ5w!#\I&5p!s<$e!#QH&!w|$3S5xQ4@!x2'!sy+5xQ5s!#\<$!#7t%!#~T6!|v24zQ!|e&5cQ5dO4S5yQ1yQ!ym;!#\fE!s58!#D5,5=!#7O+z!#7b4{!s95|!#7u&|!#7u$}!#7u21[O1S5~!#7Z,{!#\^;!tB$!#s6/5<O1S60!sI&60O2O3O4S61!#88/!v6%!vi0!~w2!}s$5qO2!#3#&5hQ5nO4!vh$!#C;4!#7x/62!}v4!#7x0}O2S63!#7x2^O2Q63!#7x3}!#7x@!uP$O4O2S64!#7x/}O1Q64!#7xWS!$#D&Q2JQ4V!yg%!sB%4QQ!#5;-5h!#50$65!#7u,PO2S66!v}1eQ4YQ35!#]c-5m!#6~+O4S67!#7uB^!t:&8Q2d!#aU$69!{g,2VQ3<Q2Y!#7u3`O2O2S6:!sv04[!#7r2]f]O2S6;O2S6<O2S6=Q2L!#9u-30Q38Q2IO4S6>O4S6?!x}$RQ62fQQ1yfS!#\m<|Q1eO3S6@Q5q!#7d+g01A`S6AQ5jQ4yO2S6B!tp$!#v001BfS6CQ6;Q5i!uA%D!#7p0Q5i!#7826C!#7q'5jO2S6!#ih$!s`+!#7q%Q4x!s`5Q6;!#7s%!sU-!#7s-6CQ5iQ4x!t[%F!#7u'!u9%GQ3cQ4xg01CCS6Hf[f[Q5vQ5vO4O2O6Q6EQ3cQ5iQ6Hf\f\Q3df\!#7<Caf>!#7<E6IQ6I!t5&!uJ3EQ6!#H?$6FO3S6JeQ6J!#7A&6B!s<$!#ld%DKS6K!wY&3S6Lg01E7S6M!wl'!t'+6LQ6F!#7K/a!yA&!{25!zh2!z:4!$KS$6NO2S6O!{+&S6PQ6:Q!y~=Q!#mOS!#Ha1@Q3M!#7A'6Q!#7T36R!s95S!#7g%6SO2O3S6TQ4HQ6K!#7%%!#m?-!sd$!#7D+!sA0Q!#Hq0!#I4&5X!#7W&U!#7W/!vo/!v4%!~'86DO2!}l+6>!#3`$fR!#7W3!#7Z$\O1S6!#mQ-6W!~#4!#7_/6TO2S6XO2S6Y!#7b/6!yo$!$+D36T!#7b&S6Z!#7e9U!#7e'[!#7e-!sa$6[!sa$\!#7hTI!#m2&Q2PQ5eO4S6]Q!#7:'5bQ6=!sQ'E!vl$EO4S6^!#7k,QO2S6!#PQ068Q5h!#8^$!{2,LQ2f!zn+`O4S6a!#7nBM!t=&bQ39Q4[!#9U-!#b\4^f!w6$cO2S6dO2S6eQ35!t<%f!#85/a!|P%g!t=05mQ3<Q2~!#9n-4QQ4Y!$;w$6h!y9&SQ6WfRQ1yfT!#7k86KQ6<Q5jO3Q6D!#HN1|!#GU$6i!tF$!#7c%6N!#H=1\!#H=>rO2!u5%j!s_,!#H=&V!s_6]!#7H&N!#7H15qO2Q5rQ3cfVQ3dfVf7!#G70|O2S6kQ3cf\Q6I!#FD66kQ!#Ip,S6leQ6l!#6%'i!s<$eQ6@Q4@!ur'!#5i+@Q5q!#5i/b!yS'!y,-6fQ!wn5!xf/6C!xi%^O2S6mQ!#='$nO2S6oO2!x=+!x+%S6p!x/9!#WE\!s%,!#C]'S6q!#5a4!#gZ46s!#5t&s!#5t$t!#F]/!#WL-!sd$!#WL8!t:$!#FU/1\O1S6u!#FU&u!#5|&v!#Wg;!~N3OQ!~=&6_Q6`!#SB$!vX&!#FM4!#5l0w!|$4!#5l0tO2S6x!#FM16WO2Q6x!#5i3t!#FMAv!#5f'y!#5f/tO1Q6y!#FMWQ!#Vt&!yK$8O4S6zQ!#52'65!#WG/6g!#4L%{O4S6|!#5f'RO2S6}!w%1bQ6:Q5e!#4o/~Q2T!#4P'~!#WJDc!t=%70Q4ZQ5mO4!w},!#Vn4_fYO2S71O2S72O2S73Q4V!t9$7!#Fr0bO!sE$5!t=1L!|s6_f_O2S76Q6mO2S77O2S78O2Q2O!#85-5bQ5h!#aZ$79!t?%:O4fTQ6wfSQ1yfU!#Fz;37Q1rO3Q6N!#65,6AQ6oQ6dO2S7;!tj$!#Fr-Q6CQ77Q7!#ps$7<!#Fm16n!#Fm=!v6%=O2O2Q!s`+!#Fm&6c!#Fm577!#6K%!sU-!#Fm16nQ6c!t[%>!#Fm'!u4%?Q3cQ6cQ6Hf^fXQ3df^!#FLCcf@!#FLE7@Q3dfX!stD]!#GBF!#G<%!u0&oO2S7A!u0$ng01F?S7BQ6mQ6;!u>%^Q7@Q7@O4Q6Hf]f]Q3df]!tWDbf?!uMGCQ7CO4!#Hu87AQ7?!wS%>O3S7DeQ7D!#9r&7;!s<$e!#<~&!yW$3S7EQ6M!ye'!sy+7EQ7>!#:$/c!}86!~g26eQ6{!#5|$}Q6~O4S7FQ1yQ!{S;!#HOe1!#~Z%S7GO1S7H!#9I37I!s95J!#9\%7JO2O3S7K!#HR;!sd$!#HR8!t:$!#9w,!#Yi&5~!s{%LO4S7M!#9W/!v+%!s2&4Q!#3f:7<!#3G,!#36$!v^$!#HU5!#HX$[O1S7NO1S7!$Oe+2S7P!#3b3!#9o/7KO2S7Q!#9o2wO2Q7Q!#9o27K!#9o@!u`$O4O2S7R!#9o-!s^$7R!#9oWY!#Xn&Q4SQ6b!ym%!z'&^Q73!sN'E!vh$EO4S7S!#HQ,SO2S7!$cl070Q6gQ68!#8u-2OQ2]!#8V%O4S7!$7&CH!t:&VQ5lQ2!xU$W!{m,!#Xh4`fZO2S7XO2S7YO2S7ZQ5e!t:%!sR0f!#5y%\!t@1~Q3<Q30!#;l-65Q6:!#mB$7]!y5&UQ7PfTQ1yfV!#HQ;78Q72O3Q7<!#HQ04X!#HQ$7^!t@$m!#iy1_fWO2S7_O2S7`!#He1^!#8`+6jQ!sE+!#HK>_!#8~&`!#ib:^!#k:%7a!#H\28!#H\/4!vr$bQ3cf^Q7@!#H\67b!#H\&7aO3S7ceQ7c!#5h'^!s<$!#gz&!u}%3S7dQ4@!v3'!#5h+dQ7a!#5h/d!yl'!yI-7[Q!x/5!#>u1!#>x$`f`O2S7eQ76O2Q7X!#L1$!xX+7]O4S7f!xJ;!#hKZ!s%/4Q1M!#5m-g!#6$4h!s95i!#6;&i!#5>$j!#Hq0!#hH,!sd$!#Hq8!t:$!#Hq0MO1S7k!sI&7k!#Hq%7l!#6@0!}T4!}287`O2!|s&Q7\Q!ve+!#6@2@Q!#600m!|P4!#600jO2S7n!#6017PO2Q7n!#603j!#60Al!#60'o!#60/jO1Q7o!#60V35!#W3&!yX$0O4S7pQ!#5Z'6{Q7!$ps,7\!#4w%q!#63,TO2S7r!w$1VQ75!#6~%!w0'30Q2J!#4u'sO4S7t!#66Bf!t=&uQ2KQ2~O4S7v!#7x+!#Vi$68O!#hN2d!~i%w!sv1O!|c9afaO2S7xQ7eO2S7y!s:%[O2S7zO2S7{O2S7|O2Q4Q!#8R-6^Q6g!#J&'}!yD$VQ7mfUQ1yfW!#Hk;5g!#Hk$7`!#Hk072!zA$S7~!t{$!#Hk3X!~_%XO2S80O2S81O2S82!#Hw171!#Hw=!s7%!sd%3!#3B%!sh+!#I#&7_!#I#6X!#7#%!sU-!#I#171Q7_!w>$84!#I#'!uH$85Q3cQ7_Q6Hf_fWQ3df_!#FXCdfA!#FXE86Q3dfWf9!#H='7=!t;$1!t;%YQ!sH%Yf:!sH+!uQ3=Q85!uR%4O3S87eQ87!#8<'~!s<$!#F~&!wj%3S88Q6M!wx'!sy+88Q84!#8</e!{u'!{O4!{,2!zW%83O2!{5'7wQ7}O4S89!yn9!#YaT!#7j&7GO1S8:!#7L38;!s95<!#7_%8<O2O3S8=!#Ft/!#YR-!sd$!#h,51FQ!t:$2O3Q7LO4S8>!#Y7;!#4#1!v3&2O2Q!#3v%7rQ7s!#U7$!v6&!#7D2!#7G$NO1S8!$@B'O2S8@!}M4!#7L/8=O2S8A!#7L2mO2Q8A!#7L28=!#7L@!uX$O4O2S8B!#7L-!s^$8B!#7LV4V!#Xt&Q66Q7VO4S8CQ!#6s'7S!#YG/7w!#65$8D!#7L,UO2S8E!w61uQ7\Q70!#GL-4QQ2P!zC&S8F!#YDDT!t:&GQ2R!#KH$7!$P{-!#FV0afYO2S8H!|~$6b!t3%I!#7b/eO2S8JO2S8K!t:030!#7e8bfbO2S8LQ7xO2!s7%\O2S8MO2S8NO2S8OO2Q5!#:%/6{Q75!#kk$8P!tS%QO4fWQ8@fVQ1yfX!#G6<YQ83O3Q82!#7e1|!zh$S8R!u%$!#7e28NQ6CQ7zQ8HO2S8SO2S8TO2S8U!#7g2{!#7gD!sd$V!#7g&U!#7g18!#8Q5Q8N!#7g&U!#7g;{Q8!#[E$8W!#7g'!uJ%XQ3cQ81Q7BQ7XQ80Q6Hf`fZQ3df`!#7pCefB!#7pFYQ3d!$33$!#XR$`fXQ!s;%X!#7c%!#YF-7|O2S8ZQ3cQ7{!tf$yQ7z!s/$xQ7eQ6HfafaQ3dfa!toDffC!toG[Q8[!ti'`Q8YQ8!$%/$!t9$[Q8!$4\KA!#\&G!#:K78ZQ8X!x6%WO3S8\eQ8\!#:K&8R!s<$!#:K'!zP$3S8]Q6M!z^'!#:K+]Q8W!#:K/f!~?6!#3k1!#78%VO2Q!#3b%8EQ8FO4S8^Q1yQ!|T;Q6TQ!#yU1!sW%!s2&IQ!~K;8U!}s-!}b%!t1$!#8F2@Q!#8>0_!}~4Q!#y718@!#y7'6ZQ!#x@U5e!#VB&Q6_Q7u!v+%!vJ&q!#4[28M!#4J$ZO2S8`O2S8a!x6$!sx&E!ux$EO4S8!$BE-VO2S8!#_+08GQ7wQ7V!#6g-5bQ3!#6N&O4S8d!#7[B]!t:&eQ2N!#PM$!#I7+!#Q208`!#Rh$0O4S8fO4S8g!#7U/fO2S8hO2S8!vN14QQ3<Q65!#9R-7SQ7\!#l}$8j!x9&XQ8_fWQ1yfY!#6r;8OQ8VO3Q8U!$1?/GFS8kQ8Ug01HOS8lQ2@Q!$Uj'15O1Q!$da%!s4%!#@P$m!uE$1!#7I21sg01I7S8n!#9P%!#9S$cfcO2S8oQ8LO2S8p!s:%]O2S8qO2S8rQ8aO2S8s!t3,S8t!s,%u!#8$&S8v!#8v%!t:'Q8n!#6^&UO2g01IT!{5'!sj&wO2!s/%xQ8vQ!$[g%!sE'!u2$!s6+Q8wO3S8ydQ8yg01J:!sB/!#8X1!tI/!#<6-!ud%dfdO2Q8o!#<6$df^O2S8zO2!z~$q!ur%[O2S8{O2S8|O2S8}O2S8~O2f0!u#%!t608}!wB-1O2S90!#:J2s!tp8f0!s_1Q!s_-!#:T$8u!$Ei+!zf%sO2S91O2Q3cQ8sQ7BQ!wd$!s/$pQ8q!s/$oQ8LQ6HfcfcQ3dfc!#7TChfE!#8jE92Q9!#:U%bfbQ3dfb!t$DgfD!t$G3Q93!#9]&cf]Q92!#m0JC!#9]H!v6$MQ8`!u4%\Q93Q3df\f=!#<x&bfZ!s;&Zf!#::&!#:<$8wf0O6i2?1H!sy$?!#9S&x!xv1T!xv34O3eQ!}s$!s@,g01JV!s80O6!$8,$KbS95Q8U!$]F+8mO3S96O3S97g01LNQ8UQ2@!s>$!#;%'97Q9!#NN0!$%8&!#5w-8gQ!#4i4!#58$!ye$!#4q&8jO4S98!#4c:!#NN<4!s%4@!sJ4LO1S99O1S9!#NV49!#NV49!#NV&9!#NV$9=Q2;Q95!#^Y,8!#5U$!s4%9!#N[0!#nQ-9!#N[&8mO4S9!#N[0!#9?DF!}C+2EO4!#9D-8fO4Q8iQ!vQ+!#=I2!v,-5ZO1S9?O1S9@O1S9!$gw'S9BO2S9C!#8p3!#N|/9=O2S9D!#N|18_O2Q9D!#N|29!#N|A9!#N|'9E!#N|-!s^$9E!#N|V68!#^w&!y_$GO4S9FQ!#=n'8D!#<`0|!#>W1i!#=C$9G!#>W,WO2S9H!t408eQ8KQ7uO4S9I!#=f+65Q4SQ70O4O4S9JO4S9K!xD93ZQ2`!#]|$!#P7+!#^s08{!#>L$VO4S9L!#_\1gO2S9MO2S9N!s~05!$N[&8~O2Q6^!#@H-7qQ7wQ6bO4S9OO4S9P!yD$YQ9CfXQ1yfZ!#>T895Q91Q96O3Q8u!#>T&2oQ1tfcfbf]f\fZO5!s8$hQ1Zfh!wl,!uu;!w7+!ug/1sf0!|/$!{G'!v?,!uv$9NQ!u%@!#OC-<g01MYQ9Cg01NbQ8lQ13!#i:$9QQ24Q9Q!|+1@!s%H5!%2X3!s$3S9RO1S9SQ29Q9QQ9!$D4$9TO2Q5~O2S9UO2S9V!ut$!#AK0F!#4i9!s;5!%`{'S9W!tR9XO2S9Y!#AJ'9Z!#AJ0KQ9UQ9B!w0$9Z!#=|%9Y!#?8+!sG$!#>0$9C!#RZ$S9[g01OBQ9BQ9U!#LK,9[Q9YO3!#M/&9V!s5&!$n,$9CQ3>Q1C!$Ni$PVQ1CQ9QQ2@Q9TQ1bQ!%aN&5O3O3S9\g01Q>Q9CQ9T!t2/\Q9Y!#9T/h!ywYQ1tfdfcf^f]f[!%ik$!z+2S9]!z/'S9^!z2A!#9~3!#a<14!s809!$JL,S9!%-Z49!%-Z&9!%-Z$9ag01RG!#9>6!%-L%!vC$S9b!#9>/!v0/!u7%!~~89YO2S9c!#3%'9O!#4c$dO4S9efY!zU4@Q!#8y+O2S9f!}74!#8v0aO2S9g!#8v19CO2Q9g!#8v3!%,pA!uY$!#8v$h!#8v/aO1Q9h!#8vWb!#`I&Q7TQ8eO4S9iQ!#85'8bQ!#Pc2z!#Hw$\O2S9j!#[W%!y}+9!%fe%9k!#9/,!}=$l!zV:J!sW&mQ8i!#:F%n!#8Z+6^Q5cQ7!#oX$9o!%eQH!{M0efdf_f^f\!{M138Q5bO4S9p!#;[+!#`}1!uT%Q7u!tK%!#Se/fh!~k%!#;8'|!#;D+8DQ8K!#Qt$9s!sb%tO4fZQ9ffYQ1yf[!#9V5!~9$!%9%,hQ!z<$!yu4!#CzB!}48!}:41@!}U4~!};1u!s3/vO!}[4w!s95x!}n'x!}n%y!%Yw/!#kd-!sd$!#DJ9v!sA,!#SN$9uO1S9z!#S_%9z!t'%{O4S9|!#lE;!#@z=1!%<\@!v;+8!uX3!s$-2S9}O2S9~Q!#AX$S:0Q9HQ9JO4S:1Q1yQ9dO4S:2!#3G5!#3J$@O1S:!$~s+2S:4!#3OAyO2S:5!#3O2fO2Q:5!#3O3y!#3OA|!#3O&:6!#3O/yO1Q:6!#3OJ!#3013<Q!~V&9lQ!}c19qQ9!#}E065Q9cQ6{!#I0$!|7%!|4$:4!|4=!%dw$9Y!#NT+9{O3O3S:7Q9}!%%x%:7!#=V+!#=S%YO2g01S3!xP1!s2%!$<:1S:8!#ZM$!#>A'XQ!s9&3FQ9Y!zC${O3Q3G!sA+6!}m-!xb$!x;4!#NiE!}mA!s%%n!tv/9!u/1O1S:!#O04:;!}L&:;!|G$:<!}L0!}1/::!}L0!%4n-!t:$!}L-o!#]}&o!s{%=O4S:!#O-0!{m%!xl&!#<n<!w,'fg!ss%2S:?!#I$,9OO4S:@!|r%A!#<}7!|T1B!|TA:<O2S:C!|T2:4O2Q:C!|T3:<!|TA:!#Nu':D!|T/!s^$:D!|TZ9~!|T&S:E!|W'S:FQ1yQ!#9>%:B!|0DM!|0,:=!|0%GQ:?!|0'G!|04MO2!wG&!sM$FQ9MQ2@!sc$Q3G!wd'!{O0AfYQ!w64!#W:H!#6~1!&8;1S:!$F^4:I!{-'I!z1%J!#9T0!$76,:!$F001FQ1IO1S:K!sI&:K!sD%AO4S:L!zs<!wc&]!#QO/8i!#?s%Q9NQ:@O4S:MO4S:N!#878!#8:$?O1S:OO1S:P!zi/Q!ziBJO2S:R!zi3BO2Q:R!zi4J!ziBL!zi+S!zi0JO1Q:S!zi?:F!v24!#Aj03<!#AZ%!#815!~C2h!yz&O2!#8H/S:T!#8K&Q!{AC8hQ3?O3S:U!s1$!{6%!$;9'Kff!%v+$:VO2S:W!sJ8!#i~&hO2!%u|&:WQ3FQ8hQ!%uw%Q3G!sp&O6Q!%um'3IQ:VffQ3Jff!%u`$!{v/NfYQ!xC4!#C6E!{v'!%F0,:X!{g5Y!{g'Y!{g%Z!{g01FQ1H!#_f-!si$!{l025O1S:[!{l'[!{l-\!#B#5!#@a$!x`&!#Z{0!#F]%!xb$1yQ:MO4!#7A8!{V+S:]O2S:^!{YBZO2S:!%9{2:QO2Q:!%9{3:Z!{YB\!{Y+!%9{/!s^$:!%9{E!#6}$!uw&!#KZ03<!~e&!#KW4!|'29N!|'-:TO4S:a!{P%^!{PDJ!{P&b!s1$!{+%b!{P,e!{P&cO2S:d!sJ8!{P'J!{P-d!{P$J!{P/e!{P8cfeQ3Jfe!{P+!#Y31:]Q2CO!#u18!#Fl0:!%}E-2S:e!#]:'!#Yj$:eO2!#Xw%:^Q4|O3S:fg01SQ!t3+!#XQ&:fQ:e!#XQ/!w{L!#7b'S:g!zw&!wQ:!#Ww6!#Dg4!#:o14!s;6!#]/8!s$'S:!$K>4:!$K>&:!$K>$:jg01T\!~D-5!~D0!$KB-3Q99O1S:k!#9{5!s2,N!tW7lQ29Q:kQ:l!tD%mO2S:n!~t7!#Sj&:eO2S:oQ!vj/S:pfZ!~f6!tZ3!#5T-!$]N3!te/qO2S:r!|74S:s!#3>0jO2S:t!#3>2^O2Q:t!#3>3!$KwA!um$!#3>$u!#3>/jO1Q:u!%`M$UH!#3:;!v=&fO2Q!y~2!{H+3>Q:k!s2$m!#Bz$v!~j6!t/,!vt$!sJ?:sO2!#[@S70!$+-&Q7rQ9m!#Nu$!|H&GQ9~!sT'EQ9r!sN$!|J%w!$=N,!s+/EQ2P!su%9NQ8eO4!#5^+6{!#5^+S:x!#ZdUffef`f_f]!#Zd04Y!#v&$!#:G'4QQ9rQ8!#nu,!sm%fi!#]>-!tc%^!#@+2i!#@++7S!#nP-8b!#3C+O4S:yO4f[Q:vfZQ1yf\!#7h5:fQ:ef0O5g01VTQ!w\;:wQ:oQ!v0'!s~%f0!s}6i2@1y!t&$@Q:vQ:rg01W^Q:]Q:q!}n$mQ!$'7$:qO2O5O4O5f<OBi2A3sfEpB212AOB!s$'!s6%Q8tg01Xg!#n|+!#}x:p-0Q11Q1gQ3rO1Q!&'/%Q3tQ!&&v%Q3v!&#f8!&$?:g01Z?!sB7f3O6!&%$,42O8Q46Q4!$#8$!%|r$!%|g$6!v,$7i2B4__p!%~u$BS:z!t{'SQ4:f1O2Q4;!%~M-!s+$BS:{f0Q1UfhQ1WO2fhfEO3!$$I@!$%5;:zQ!st'g!st%gfD!stgb!st%bfC!stgaQ1RO2fafB!stg_!st%_fA!stCO:O6!z1'!s-e!z},OBOB!#vh%]Q1iQ!&W5+g01ZcO2!&<#3O3ei2C1K!yA$Ci2D2FR!s2$Di2E3Rcg!s3$Ei2F3Rcc!s3$Fi2G3Ra!s3%Gi2H2R!s2%Hi2I2R!&6%$Ii2J3SPB!s3$Ji2K3SP!&4{$Ki2L3x3!z[%Li2M3x3!s@%Mi2N3x29!s3$Ni2O3x28!s3$Oi2P3x25!s3$Pi2Q3x2!#Ae$Qi2R3x17!s3$Ri2S3x1!{l%Si2T3x1!sZ%Ti2U3x14!s3$Ui2V3x1!sg%Vi2W3x1!#4S$Wi2X3x1!tj%Xi2Y3x1!tj%Yi2Z2x!t5%Zi2[2x!t4%[i2\2x!t3%\i2]2x!t2%]i2^2x!t1%^i2_2!&1;%_i2`2f!vN%`i2a1F!s1$ai2b1m!s1$bi2c3v!w?&ci2d4vgen!s4$di2e3v!wM&ei2f2!wL&fi2g2c!u:%gi2h2c!t<%hi2i2a!s>%ii2j2a!s>%ji2k1!sa%ki2l1!wz%li2m3cu!&H5$mi2n1!tE%ni2o2SP!s2$oi2p1Q!s1$po").
Qed.

(* ===================================================================== *)
(** ** target_run+0x1e50: the second note's arguments                     *)
(* ===================================================================== *)
Lemma op26_n2_r2 : forall (Q : machine_state -> Prop) (SP a1 a2 c : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 ->
  rw_cells psegs m (SP + 48) [C8 (Z_to_bv 64 a2); C8 (Z_to_bv 64 a1); C8 (Z_to_bv 64 c); C8 (Z_to_bv 64 c)] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P26_RET_N2) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9
                   (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 P26_FMT2) x19 (Z_to_bv 64 a1) (Z_to_bv 64 a2) x18 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P26_NOTE) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P26_RET_N1) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB FR K.
  unfold P26_RET_N1, P26_RET_N2, P26_NOTE, P26_FMT2 in *.
  (* auipc a0 ; add a1,a0,fmt ; add a0,sp,520 ; mv a2,s3 ; ld a3,56(sp) ; ld a4,48(sp) ; mv a5,s2 ; jal dsl_note *)
  do 8 zstep. exact K.
Qed.

(* ===================================================================== *)
(** ** target_run+0x1e70: the third note's arguments ; s8 back from band A *)
(* ===================================================================== *)
Lemma op26_n3_r2 : forall (Q : machine_state -> Prop) (SP : Z) (k : pconst) (af rp : Z) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> PCONSTS m SP k af rp ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P26_RET_N3) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9
                   (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 P26_FMT3) x22 x26 x21 x24 x8 x20
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P26_NOTE) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P26_RET_N2) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB PC K.
  unfold P26_RET_N2, P26_RET_N3, P26_NOTE, P26_FMT3 in *.
  unfold PCONSTS in PC. destruct PC as [PCa PCb].
  unfold const_cells, P_BAND_OFF, P_PRIME_OFF, PDSL_STATICS in PCa, PCb. unfold PDSL_STATICS in K.
  (* auipc a0 ; add a1,a0,fmt ; add a0,sp,520 ; mv a2,s6 ; mv a3,s10 ; mv a4,s5 ; mv a5,s8 ; ld s8,256(sp) ;
     mv a6,s0 ; mv a7,s4 ; jal dsl_note *)
  do 11 zstep. exact K.
Qed.

(* ===================================================================== *)
(** ** target_run+0x1e9c: the restores ; to the shared rc 0 digest piece target_run+0x1f70 *)
(* ===================================================================== *)
(** (11-15 op26_s7 l.542-559, ending at P_T201C; r2: ends at acct_tailK_r2.P_TAIL_RC0_S3 = target_run+0x1f70,       's
    shared piece tail_rc0_s3_r2, row P_H1_ACCT: not walked here, RULING R3.5) *)
Lemma op26_s7_r2 : forall (Q : machine_state -> Prop) (SP op : Z) (k : pconst) (af rp : Z) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= op < 2^64 ->
  PCONSTS m SP k af rp -> rw_cells psegs m (SP + 264) [C8 (Z_to_bv 64 op)] ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 op) (Z_to_bv 64 (SP + 712)) (Z_to_bv 64 1) (Z_to_bv 64 (pk_cfg k)) x23 x24 x25
                   (Z_to_bv 64 (pk_cfg_len k)) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P26_TAIL_RC0_S3) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P26_RET_N3) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB OPR PC OPC K.
  unfold P26_RET_N3, P26_TAIL_RC0_S3 in *.
  unfold PCONSTS in PC. destruct PC as [PCa PCb].
  unfold const_cells, P_BAND_OFF, P_PRIME_OFF, PDSL_STATICS in PCa, PCb.
  (* ld s10,80(sp) ; ld s6,208(sp) ; li s5,1 ; add s4,sp,712 ; ld s3,264(sp) ; j target_run+0x1f70 *)
  do 6 zstep. exact K.
Qed.
