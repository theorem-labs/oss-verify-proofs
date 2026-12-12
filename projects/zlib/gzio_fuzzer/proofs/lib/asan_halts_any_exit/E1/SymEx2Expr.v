(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: comments removed. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/E1/SymEx2Expr.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 4 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require Import PropExec.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_SymEx2Expr () := KReplay.lz_vm "#$$wI:9OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit2E1:SymEx2Expr3FXG4expr00C!s{p8expr_indI47Corelib4Init5Logic2eq00!s@29Datatypes4bool!t_yeqbK!tEA1!te,7Numbers7BinNums1Z00K!wAv1!vB83and00C56Stdlib6ZArith6BinInt1Z3eqb!sC<6eqb_eqC!s~78eq_ind_rK!w`;1!w`<3nat!uzy2!tz86!tz%!wyB2!v^85False!y}4!sC%4True00K!sB=1!t_89!s{$!tb$!u{v3!s{w4!s{w5!s{w6!s{w7!s{w8!s{w9!s{w:!s{w;!s{w<!s{w=!s{w>!s{w?I4ELinuxProcessSemantics5Riscv5Instr5aluop!#7$x@!s{wA!uLHmul!uL{B!s{wC!#<g'5Arith8PeanoNat3Nat!#=//!sF6!#=28!#:r+9andb_propC35stdpp7tactics<f_equal_help!sf<4andb!#Arp9!z5$_eq!s~r<!s~+_eq!u%r!yj$!u%v!s~+!u%t2ed!#CW;4lxo!#C7,!#Ep5!#F6=8positiv!#A#/!si62!sD@3!udrvv!ud<8lxor_0_r!#F|<ad!vK=3su!#GA<3mul!w,>an!s~>lo!t`>powK!wIF2!sKG3!t5=di!vV=6modulo!woq6szwrap!v4>t!|rr3vf1!sxt2!sxq4zalu!syq5zaluw!uorzmd!uosmdwC;!uopSmart5mkXor!t$zLtbI4!#<<$9bitvector;definitions2bv!#5t?N0!yWr2z!vdr3Sem8sem_!y\$!#BU?7Prelude4sext!sQA3Sem5alu32!sNFlow3!vEr5mkAddK!#GBL1!#VG;sym!tjq7zw_add!}ir8!uh$_e!}nsmkSx!uvrmkSx!twt5mkSub!x`N2!xDusub!xDuSub!vKxhl!vKN!#?@<=mod_pos_bou!#_Y>list01I4!sm&9micromega:ZM!s1';!t&%!uU$!#fg>!sr$0K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eK!#iC4!u@-uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!sXA=!sX0C!xO<4fi!#H]=2lt!sB>e!~tvll!~tvhl_e!vN79SatDivModCZ_mod_nonneg!s,&!up<7div_mod!#;M73not!~_Aneg!~_%!sM+5!t\$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!~?@2!}yF8!{QI3!|CE2!{t<6option!#9Evopqw!#7JM4!sRN5!sRN6!#9rur!#@4sZx!uIN7!~Dvr!~Ds7mkZ!#A^t8!wE$_e!#GCN8!vMwa!{BO9!sRN:".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.


Section FXG. Context {fx : OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.PropExec.FPState}.
Inductive expr : Type :=
| ELit  (z : Z)
| EVar  (n : nat)
| EAdd  (a b : expr)
| ESub  (a b : expr)
| EMul  (a b : expr)
| EAnd  (a b : expr)
| EOr   (a b : expr)
| EXor  (a b : expr)
| EShl  (a : expr) (k : Z)
| EShr  (a : expr) (k : Z)
| EZx   (k : Z) (a : expr)
| ESx   (k : Z) (a : expr)
| ELtb  (a b : expr)
| EApp1 (f : nat) (a : expr)
| EApp2 (f : nat) (a b : expr)
| EOpq  (op : aluop) (a b : expr)
| EOpqw (op : aluop) (a b : expr)
| EMdq  (op : mulop) (a b : expr)
| EMdqw (op : mulop) (a b : expr).

Record venv : Type := VEnv {
  vv  : nat -> Z;
  vf1 : nat -> Z -> Z;
  vf2 : nat -> Z -> Z -> Z
}.

Definition szwrap (k a : Z) : Z := (a + 2 ^ (k - 1)) mod 2 ^ k - 2 ^ (k - 1).

Definition zw (a : Z) : word := Z_to_bv 64 a.

Definition zalu (op : aluop) (a b : Z) : Z := bv_unsigned (alu64 op (zw a) (zw b)).
Definition zaluw (op : aluop) (a b : Z) : Z :=
  bv_unsigned (sext 64 (alu32 op (low32 (zw a)) (low32 (zw b)))).
Definition zmd (op : mulop) (a b : Z) : Z := bv_unsigned (mul_div op (zw a) (zw b)).
Definition zmdw (op : mulop) (a b : Z) : Z :=
  bv_unsigned (sext 64 (mul_div op (low32 (zw a)) (low32 (zw b)))).

Fixpoint ed (E : venv) (e : expr) : Z :=
  match e with
  | ELit z => z
  | EVar n => vv E n
  | EAdd a b => ed E a + ed E b
  | ESub a b => ed E a - ed E b
  | EMul a b => ed E a * ed E b
  | EAnd a b => Z.land (ed E a) (ed E b)
  | EOr a b => Z.lor (ed E a) (ed E b)
  | EXor a b => Z.lxor (ed E a) (ed E b)
  | EShl a k => ed E a * 2 ^ k
  | EShr a k => ed E a / 2 ^ k
  | EZx k a => (ed E a) mod 2 ^ k
  | ESx k a => szwrap k (ed E a)
  | ELtb a b => if ed E a <? ed E b then 1 else 0
  | EApp1 f a => vf1 E f (ed E a)
  | EApp2 f a b => vf2 E f (ed E a) (ed E b)
  | EOpq op a b => zalu op (ed E a) (ed E b)
  | EOpqw op a b => zaluw op (ed E a) (ed E b)
  | EMdq op a b => zmd op (ed E a) (ed E b)
  | EMdqw op a b => zmdw op (ed E a) (ed E b)
  end.

Definition aluop_eqb (a b : aluop) : bool :=
  match a, b with
  | ALU_ADD, ALU_ADD | ALU_SUB, ALU_SUB | ALU_SLL, ALU_SLL | ALU_SLT, ALU_SLT
  | ALU_SLTU, ALU_SLTU | ALU_XOR, ALU_XOR | ALU_SRL, ALU_SRL | ALU_SRA, ALU_SRA
  | ALU_OR, ALU_OR | ALU_AND, ALU_AND => true
  | _, _ => false
  end.

Definition mulop_eqb (a b : mulop) : bool :=
  match a, b with
  | M_MUL, M_MUL | M_MULH, M_MULH | M_MULHSU, M_MULHSU | M_MULHU, M_MULHU
  | M_DIV, M_DIV | M_DIVU, M_DIVU | M_REM, M_REM | M_REMU, M_REMU => true
  | _, _ => false
  end.

Fixpoint expr_eqb (x y : expr) {struct x} : bool :=
  match x, y with
  | ELit a, ELit b => Z.eqb a b
  | EVar a, EVar b => Nat.eqb a b
  | EAdd a1 a2, EAdd b1 b2 => expr_eqb a1 b1 && expr_eqb a2 b2
  | ESub a1 a2, ESub b1 b2 => expr_eqb a1 b1 && expr_eqb a2 b2
  | EMul a1 a2, EMul b1 b2 => expr_eqb a1 b1 && expr_eqb a2 b2
  | EAnd a1 a2, EAnd b1 b2 => expr_eqb a1 b1 && expr_eqb a2 b2
  | EOr a1 a2, EOr b1 b2 => expr_eqb a1 b1 && expr_eqb a2 b2
  | EXor a1 a2, EXor b1 b2 => expr_eqb a1 b1 && expr_eqb a2 b2
  | EShl a k, EShl b j => expr_eqb a b && Z.eqb k j
  | EShr a k, EShr b j => expr_eqb a b && Z.eqb k j
  | EZx k a, EZx j b => Z.eqb k j && expr_eqb a b
  | ESx k a, ESx j b => Z.eqb k j && expr_eqb a b
  | ELtb a1 a2, ELtb b1 b2 => expr_eqb a1 b1 && expr_eqb a2 b2
  | EApp1 f a, EApp1 g b => Nat.eqb f g && expr_eqb a b
  | EApp2 f a1 a2, EApp2 g b1 b2 => Nat.eqb f g && expr_eqb a1 b1 && expr_eqb a2 b2
  | EOpq o a1 a2, EOpq p b1 b2 => aluop_eqb o p && expr_eqb a1 b1 && expr_eqb a2 b2
  | EOpqw o a1 a2, EOpqw p b1 b2 => aluop_eqb o p && expr_eqb a1 b1 && expr_eqb a2 b2
  | EMdq o a1 a2, EMdq p b1 b2 => mulop_eqb o p && expr_eqb a1 b1 && expr_eqb a2 b2
  | EMdqw o a1 a2, EMdqw p b1 b2 => mulop_eqb o p && expr_eqb a1 b1 && expr_eqb a2 b2
  | _, _ => false
  end.

Lemma aluop_eqb_eq : forall a b, aluop_eqb a b = true -> a = b.
Proof. intros [] []; cbn; intros; congruence. Qed.

Lemma mulop_eqb_eq : forall a b, mulop_eqb a b = true -> a = b.
Proof. intros [] []; cbn; intros; congruence. Qed.

Lemma expr_eqb_eq : forall x y, expr_eqb x y = true -> x = y.
Proof.
  ltac2:(KReplay.run1z (kr_t_SymEx2Expr ()) [] "#+hCp%1p%2p%3p'2g0000S10g001EQ10Q!s1$2\S11g0036S12g003VS13f1f0O2g004mS14O3Q11Q10f2f1O3pB1000i201ypB1120S15i211xpB0121g005MS16!t/$1Q12Q13g005kS17f1O!t#$Q!sz%!sG,Q17f3!sB01!sE$7f4O1f1O3i221H!t=$2f1Q16!s`04O1Q17f0O1!se+6Q16g007@S18!sR%g007[S19f!t426!uL/S1:!s;&1f0!sG&2Q19!sJ$!s[%S1;!sR%Q1;!sR&3f2!sg'g0088!t1%f1n20010!s#$12!s-%0i231m!vH$3i241n!s1$4S1<!u&%Q1:!u\$3!s+$4S1=f0f!tq&S1>!t?&6f2O3g008XS1?!tP$!v1'0!v#&!v5&O3i251z!t3$5g0096S1@!sL&3O1O2f7f0O6pB2122i262H0!s2$6!sX$2i272z0!s2$!s|$g009PS1A!wD3g009oS1B!wI-g00;D!w=%;`!sS$2p-0f0g00<@S1Cg00<]i281bn01128000!vA$i291e!t@$9g00=9Q14f0O6S1DQ!s[$=US1E!ua,6O1Q1Bf2O1O3f0O2!u4/!vy%!v+%0!z+36!u+$>4S1F!wu%S1G!y,+DQ1CQ!t5/8O1Q1F!xW$2S1H!t:5i2:2y!t@%:i2;2y1!s2$;!z+'!tN:?IS1I!tN'J!tNBI!tN'K!ub::!tBH@^S1L!tB'M!tBBL!tB'N!tB`B3S1O!tB'P!tBBO!tB'Q!tB`CHS1R!tB'S!tBBR!tB'T!tB`D]S1U!tB'V!tBBU!tB'W!tBL6!tB6F2S1X!tB'Y!tBBX!tB'Z!{&7<1k!s1$<!s+$0!tGBGGS1[!tG'\!tGB[!tG']!uc:!tB26!w#9H\S1^!tB'_!tBB^!tB'`!tB:!#51$<!tBBJ1S1a!tB'b!tBBa!tB'c!tBI!y_:KFS1d!tB'e!tBBd!tB'f!y_IA!tB9L[S1g!tB'h!tBBg!tB'i!u^;i2=1f!s1$=!tG1!tJ18!tJ$N0S1jf2!sO$3S1k!tL=:O1Q1jf4!#<d$S1l!ujA!tO&!t$&g00OES1m!tV<P1S1n!tV,o!tVBn!tV,p!tVAi2>2op!s2$>!t-'Q!tW>QFS1q!tW,r!tWBq!tW,s!v/F>!v/-R[S1t!tV<SGS1u!tV,v!tVBu!tV,w!tVOQ!tQ>T\S1x!tQ,y!tQBx!tQ,z!tQOi2?1an01129000C11125101242012?128!s-R<!s-/<12?!s-/!sN'=12?3!s-&1283012>!s1Jf0O1!uJ-!#3^$5!~<4B!#HC=B!#HC7B!#HC&!#H>8B!#H>6!wQ2B!#Bw$7!#Bw=5!#Bw$A!t$5!#Du-!sG$AQ!#I;,V1S1{f!u+2A!#I;0|!s;&1!#I;-{!#I;/}!#I;&}!sR&3!#I;/VQ!t1%!#I;8!u7$3!s+$4S1~!ts'|!#I1/20Q!#I#%A!#I#$Q1?!t7$!uk'0!ua&!uo&O!sw&Q!#Hp%B!#Hp4!#=D0@2n!tX%@!#Fb7!wJ&!#FT;B!#7o$H!#A#W!t'&J!t'BK!t'_M!t'BN!t'_P!t'BQ!t'_S!t'BT!t'_V!t'B!#D|X!t'&Y!t'BZ!t':!#D`@!t'&\!t'B!#DIX!t'&_!t'B!#D2X!t'&b!t'B!#CsX!t'&e!t'B!#C\X!t'&h!t'Bi!u0@!#C@=!sf&!#C0;B!#<|$!#B}O!#AG6!t6&o!t6Bp!#?TP!t6<r!t6B!#B<O!#@d6!t6&v!t6Bw!t6jy!t6B!#AYO!#AT,012511!#AT~!#ATu4!up$5!s+-!vM+Ff4f2O2f!#A_8Ff6f4!sD0!vc%Ff7f5O2S2!#Af<2!#AbBFf9f7O2S22!#AgR2!#Ac3!t%122Q!#^ZT22!#>r+g00W4S23Q13f:f2O2S24Q13f8f1O2S!t`$3S26!#B}'Q24!v=,2Q25!s4$S2!uU$8!sM,13f;f3!t3&S29!s=,9!t4%:!s@&;!vC,<f:O2!wn%3O2O3f!u&,f=f5!ss+<!s=,<!s=-=g00WWS2>!uf'Ff?O1!x0$O1f=f6Q!sA,0!#DJ&F!sM$f7!#Bq&!sB,!#E@%2?Q1FO2f>f7!v1%@O8f<f6f0O2S2AO8!w-$!w:&!#6J$!#D~82!wZ'!#=B:!wh2!#BW;Ff;f9O2S2B!#B\Y22!#BX<2B!#BTY22!#BP<2B!#BLY22!#BH<2B!#BDY22!#B@<2B!#B<Y22!#B8<2B!#B4Y22!#B0<2B!#B+Y22!#B$<2B!#A|Y22!#Ax<2B!#AtY22!#Ap<2B!#AlY22!#Ah<2B!#Ad\2B!#A`=Ff=f;O2S2C!#Aed2B!#Aa<2C!#A]d2B!#AY<2C!#AUd2B!#AQ<2C!#AMd2B!#AI<2C!#AEa012421!#AE~!#AEki2A4IHx!s4%Ai2B2!s2&Bi2C4IHx!sT%Ci2D2!s2&D!vg$!#As7I!#As?I!#As9I!#As&D!#As<D!#AsAI!#As&E!#AsSD!#AsAE!#AsVE!#Yg=I!#=1&F!#YlY2E!#>7,26Q!#B1$29Q!#A^+I!#A^&I!#A^,2<Q2=!#@n,I!#A1$I!#A1>I!sM$!#A1$2?Q1IO2Q2@O8Q!#@d{E!#?^=F!#?^ZE!#?^=F!#?^ZE!#?^=F!#?^ZE!#?^=F!#?^ZE!#?^=F!#?^ZE!#?^=F!#?^ZE!#?^=F!#?^ZE!#?^=F!#?^ZE!#?^=F!#?^ZE!#?^=F!#?^]F!#?^=I!#?^&G!#?^eF!#?^=G!#?^eF!#?^=G!#?^eF!#?^=G!#?^eF!#?^=G!#?^f!#>f&1!#?^~!#?^c!s+$A!s+$B!s+$C!s+$!#?B=L!#?B?L!#?B9L!#?B&H!#?B<H!#?BAL!#?B&I!#?BSH!#?BAI!#?BVI!#?B=L!#?B&J!#?BZI!#VS<2J!#VJZI!#=j,!#@?8L!#@?&L!#@?=L!#@?$L!#@?>L!sM$!#@?+L!#@?~!uS'P!vP>Q!vP[S!s{>T!s{[V!s{>!#?BXI!#?B=J!#?BZI!#?B=J!#?BZI!#?B=J!#?BZI!#?B=J!#?BZI!#?B=J!#?BZI!#?B=J!#?B]J!#?B=L!#?B&K!#?BeJ!#?B=K!#?BeJ!#?B=K!#?BeJ!#?B=K!#?BeJ!#?B=K!#?Bn!#?JP!#?B~!#?BhO!#?B?O!#?B9O!#?B&L!#?B<L!#?BAO!#?B&M!#?BSL!#?BAM!#?BVM!#?B=O!#?B&N!#?BZM!#?B=N!#?BZM!#V-=N!#V-ZM!#=j,!#@?8O!#@?&O!#@?=O!#@?$O!#@?>O!sM$!#@?+O!#@?~!uS'S!vP>T!vP[V!s{>!#?BXM!#?B=N!#?BZM!#?B=N!#?BZM!#?B=N!#?BZM!#?B=N!#?BZM!#?B=N!#?BZM!#?B=N!#?B]N!#?B=O!#?B&O!#?BeN!#?B=O!#?BeN!#?B=O!#?BeN!#?B=O!#?BeN!#?B=O!#?Bv!#?JH!#?B~!#?BhR!#?B?R!#?B9R!#?B&P!#?B<P!#?BAR!#?B&Q!#?BSP!#?BAQ!#?BVQ!#?B=R!#?B&R!#?BZQ!#?B=R!#?BZQ!#?B=R!#?BZQ!#V-=R!#V-ZQ!#=j,!#@?8R!#@?&R!#@?=R!#@?$R!#@?>R!sM$!#@?+R!#@?~!uS'V!vP>!#?BXQ!#?B=R!#?BZQ!#?B=R!#?BZQ!#?B=R!#?BZQ!#?B=R!#?BZQ!#?B=R!#?BZQ!#?B=R!#?B]R!#?B=R!#?B&S!#?BeR!#?B=S!#?BeR!#?B=S!#?BeR!#?B=S!#?BeR!#?B=S!#?B~!#?J@!#?B~!#?BhU!#?B?U!#?B9U!#?B&T!#?B<T!#?BAU!#?B&U!#?BST!#?BAU!#?BVU!#?B=U!#?B&V!#?BZU!#?B=V!#?BZU!#?B=V!#?BZU!#?B=V!#?BZU!#V-=V!#V-ZU!#=j,!#@?8U!#@?&U!#@?=U!#@?$U!#@?>U!sM$!#@?+U!#@?w6!uS1Y!vP>!#?BXU!#?B=V!#?BZU!#?B=V!#?BZU!#?B=V!#?BZU!#?B=V!#?BZU!#?B=V!#?B]V!#?B=U!#?B&W!#?BeV!#?B=W!#?BeV!#?B=W!#?BeV!#?B=W!#?BeV!#?B=W!#?B~!#?B&!#?J8!#?B~!#?BV!$nm1Xf3f1!#??;Xf5f3!#??5X!#?W$S2X!#??<X!#??AXf8f6O2S2Y!#??SX!#??AY!#??VY!#??=Xf:f8O2S2Z!#??ZY!#??=Z!#??ZY!#??=Z!#??ZY!#??=Z!#??ZY!#??=Z!#??ZY!#V'=Z!#V'ZY!#=g,23Q2:Q19!$f&&[f0O3S2\Q18!#@L&2Q2[!sS$O2S2]!$i#/:!$i#,^!s='9f8f2!s=+_!yw,;f9O2Q1X!#A8-=!s\,;!$hh,`Q1<Q1=f0f=!th$3S2a!sP$6f=f7O3S2bQ!%Nd$8!uR'!t1$A!ug%Xf:f9O2!%+l%<Q2>!~t'Xf@O1Q1Xf9O1f8f8!#BA&6!#BA,X!sM$f9!$iX&6!$iX3cQ1XO2f?f9f!v4$dO8!sS$6!|Q%eO8f>!%,x'6i2E2H1!s2$E!t_$!wq&!we%!#C$/1!#C$4i2F2k!#5J$F!s+$0!xE=\!yB>!#B1:!s{26!z?4_!s{>!#B1@F!s{=b!s{>c!s{I!|95e!s{>!#B1XY!#B1=Z!#B1]Z!#B1=X!#JI$S2f!#B1eZ!#B1=f!#B1eZ!#B1=f!#B1eZ!#B1=f!#B1eZ!#B1=f!#B1~!#B12!#B90!#B1~!#B1;<i2G3IH!%bR$G!s+$!zP%!#B24[!#B2?[!#B29[!#B2&g!#B2<g!#B2A[!#B2&h!#B2Sg!#B2Ah!#B2Vh!#B2=[!#B2&i!#B2Zh!#B2=i!#B2Zh!#B2=i!#B2Zh!#B2=i!#B2Zh!#B2=i!#B2Zh!#B2=i!#B2Zh!#Xs=i!#Xs<!#=h@h!#=h,2\Q!#B[$2^Q!#B3+[!#B3&[!#B30!#Aw&Q2aQ!#Aa7[!#Aa&[!#Aa;[!#Aa$[!#Aa>[!sM$!#Aa$2cQ1[O2Q2dO8Q!#A:2!s+$!#A4U!vD76!x>4_!wA>!#@1Xh!#@1=i!#@1Zh!#@1=i!#@1Zh!#@1=i!#@1]i!#@1=[!#@1&j!#@1ei!#@1=j!#@1ei!#@1=j!#@1ei!#@1=j!#@1ei!#@1=j!#@1~!#@1:!#@%&1!#@1~!#@19!s+$!#@&'!}k%!#sO1`f!#?|8^f5!#sI7^f6!#sI$k!#?|<k!#?|A^f8!#sI$l!#?|Sk!#?|Al!#?|Vl!#?|=^!#8@$S2m!#?|Zl!#?|=m!#?|Zl!#?|=m!#?|Zl!#?|=m!#?|Zl!#?|=m!#?|Zl!#?|=m!#?|Zl!#?|=m!#?|Zl!#Vf=m!#VfZl!#=[,23Q19!%F4&nQ!%G9&o!%G9,n!sP&!}&$p!#]&,9!#]&/q!#w$,^f;!#w$$^!%Fl49!%FU/rQ2=!#\n'?f8f2O3S2s!sS$6f?f8O3S2t!#B3%9!#B3,^f0f@O2Q2m!#B,/!xX%^f9O1!s,&f?f8!%F~'!#B&&!s@$O2f>!#^~$S2uO8f@!%c/1!#AyZ!#@|@l!#@|=m!#@|Zl!#@|=m!#@|Zl!#@|=m!#@|]m!#@|=^f<!#u:$v!#@|em!#@|=v!#@|em!#@|=v!#@|em!#@|=v!#@|em!#@|=v!#@|~!#@|B!#A+,!#@|~!#@|-!#@v%!s+$<!#@|9cf!#@|8a!#@|9a!#@|&w!#@|<w!#@|Aa!#@|&x!#@|Sw!#@|Ax!#@|Vx!#@|=a!#@|&y!#@|Zx!#@|=y!#@|Zx!#@|=y!#@|Zx!#@|=y!#@|Zx!#@|=y!#@|Zx!#@|=y!#@|Zx!#@|=y!#@|Zx!#@|=y!#@|Zx!#WY=y!#WYZx!#=[,2oQ!#AM$!#A9/a!#A9&a!#[t-!#@}+Q2sQ!#@g7a!#@g&y!#@g5a!#@g$a!#@g;!s@$O2Q!#@_~!yv5e!w#>!#?bXx!#?b=y!#?b]y!#?b=a!#?b&z!#?bey!#?b=z!#?bey!#?b=z!#?bey!#?b=z!#?bey!#?b=z!#?b~!#?bJ!#?Z&1!#?b~!#?b7!$N4:d!$N4?d!$N49d!$N4&{!#?k<{!#?kAd!$N4&|!#?kS{!#?kA|!#?kV|!#?k=d!$N4&}!#?kZ|!#?k=}!#?kZ|!#?k=}!#?kZ|!#?k=}!#?kZ|!#?k=}!#?kZ|!#?k=}!#?kZ|!#?k=}!$L\Z|!#?k=}!$L\Z|!#?k=}!$L\Z|!#VH=}!$L\Z|!#=d,!$R}8d!$R}&d!$R}=d!$R}$d!$R}>d!sM$!$R}+d!$R}tA!uS4h!vP>!#?<[}!#?<=d!$N4&~!#?<e}!#?<=~!#?<e}!#?<=~!#?<e}!#?<=~!#?<e}!#?<=~!#?<~!#?<R!#?D,!#?<z!$N47!zz%!#??1if!#?98g!#W~9g!#W~%30!#?9;30!#?9Ag!#W~%3!&M=S30!#?9@3!&j0V3!&JH>g!#W~%32!#?9Y3!&JI=32!#?9Y3!&JA=32!#?9Y3!&J9=32!#?9Y3!&J1=32!#?9Y3!&J%=32!#?9Y3!&Iy=32!#?9Y3!&Iq=32!#?9Y3!&Ii=32!#?9Y3!&Ia=32!#?9Y3!&IY=32!#UwY3!&IQ-23Q1{!#ts%33!#ts%!#tW+33!sM&7O2!#tm,{!#tm,!#@m,g!#ZW&g!#tj4{!#tj,Q2=Q1~Q20Q!#t]%A!#t]$!&X4%9!#4b&!sy$!#Zq$3!$7a&!#A`-g!#Zq$g!#Zq;g!#Zqwi2H2f!w~%H!w%1!w+/2!#@g=g!#X}%34!#@gHH!#?_=32!#@g<34!#@gd32!#@g<34!#@gd32!#@g<34!#@gd32!#@g<34!#@g~!#@gZ!sN'1!#X}~12=!#@a0!#@g1jf5f4f!}y$!v[+!sF17f6f4!sF0!{C%jf8f7f5O3S35!#@s<5!#@sAjf:f9f7O3S36!#@uS5!#@uA6!#@uV6!#@u=jf<f;f9O3S37!#@wZ6!#@w=7!#@wZ6!#@w=7!#@wZ6!#@w=7!#@wZ6!#@w=7!#@wZ6!#@w=7!#@wZ6!#@w=7!#@wZ6!#@w=7!#@wZ6!#@w=7!#@wZ6!#@w=7!#@wZ6!#@w=7!#@wZ6!#WZ<37!#WZB!#=q=7!#=q,23g00X4S38Q1{f=!#AM$3f<!#B0$9O2S3:!$mZ$1O2S3;!#B>1:!#69+2Q3;!s4$S3<O!#BL,!t$%>f4!t$%!t1$S3=O!#6t,!s?$;!$nM+3!&sC$0Q1jf?f>f<O!#7x'3O3O!#Bu+!t&%@f6!t&%?!#QR$?!t&4>!$9-+3@!#Dc%Bf8O2S3AQ13fA!#QG$Bf1!uT0A!uT0B!sg&CO!#Dz0C!$U2$!t?0!t'$!sV&D!uC,DfCfA!uC%:f9f8!uC01{fEf;!sq4!s:,S3E!#EN$f0fHf>!&vW$1Q1AfHf>O!#EU&?!#EU,jf0fIfG!t@%@f?f>O3!#E_5jf?fHO2!w5&O2fFf=!#`E6j!#`i$!s,$fHf>!#`M&!s7$O2fG!tc$2O8fEf=f7!s0$I!'A\-I2H!zn%I!tR$!#FA$!#F;H6!sRN!|k0!{t&!#DP=7!&k&=jf>f=f;O3S3F!#Ece7!#Ec=F!#Ece7!#Ec=F!#Ece7!#Ec=F!#Ec~!#Ecb!#_L&1!#_L~D!s+$=!xg'!#Eo7n!#EoAn!#Eo;n!#Eo+G!#Eo<G!#EoAn!#Eo+H!#EoSG!#EoAH!#EoVH!#Eo=n!#Eo+I!#EoZH!#Eo=I!#EoZH!#Eo=I!#EoZH!#Eo=I!#EoZH!#Eo=I!#EoZH!#Eo=I!#EoZH!#Eo=I!#EoZH!#Eo=I!#EoZH!#Eo=I!#EoZH!#Eo=I!#EoZH!#Eo=I!#EoZH!#Eo=I!#vK\3I!#\b=n!#<w+J!#vMd3I!#>2,23Q38g00XRS3K!#G&%!#Fy$LQ!#Fp$S3M!#DE,L!s]%3<O2S3N!#Fh/3K!#Fh%!#F_'S3OQ!#FN+n!#FN+n!#FN83K!#FN%!#FE'S3PQ!#F4$3K!#F4&QQ!#F'$S3R!tN-Q!tg&CO2S3S!s?-K!#E{,S3TQ!#Ej+n!#Ej+n!#Ej53K!#EV/UQ3Eg00YjfGf=!tN%V!sP$mfGf=O3S3WQ1?Q1mf>!w;$!t2'0fHfF!t2%?f>f=!#E\'>!#E=,nf>fGO2!xY&O2fEf<!#E\6nf>O1!s,&fGf=!#E\&!s7$!#F;$!#Ks$XO8fDf<f6O2S3YO8fH!#dq-!#EV~!#EV-i2J3op!{b%J!zQB!#DJ;J!#DJHJ!#CB>I!#DJ=J!#DJH!t-Cy!t->z!t-O!#DJ~!#DJ;!#c/,1!#DJy>!#DJ?q!#DJAq!#DJ;q!#DJ+Z!#DJ<Z!#DJAq!#DJ+[!#DJSZ!#DJA[!#DJV[!#DJ=q!#DJ+\!#DJZ[!#DJ=\!#DJZ[!#DJ=\!#DJZ[!#DJ=\!#DJZ[!#DJ=\!#DJZ[!#DJ=\!#DJZ[!#DJ=\!#DJZ[!#DJ=\!#DJZ[!#DJ=\!#DJZ[!#DJ=\!#DJZ[!#DJ=\!#DJZ[!#DJ=\!#DJ]\!#DJ=q!#DJ+]!#DJe\!#z0=]!#[KHJ!t-B!#>#'3MQ!#Dq$!#DU/q!#DU+q!#DU/!#D9$3RQ!#Ce$!#CQ/q!#CQ+q!#CQ/3UQ3EQ3VQ!#B|7q!#B|+q!#B|=q!#B|&q!#B|@q!#B|$q!#B|2!s7$O2Q3XO8Q!#Bl~!#Bl@!wd3t!wd7v!xl>!#A]c\!#A]=]!#A]~!#A]u!#AG,1!#A]q!vW%!#A]7u!#A]Au!#A];u!#A]+^!#A]<^!#A]Au!#A]+_!#A]S^!#A]A_!#A]V_!#A]=u!#A]+`!#A]Z_!#A]=`!#A]Z_!#A]=`!#A]Z_!#A]=`!#A]Z_!#A]=`!#A]Z_!#A]=`!#A]Z_!#A]=`!#A]Z_!#A]=`!#A]Z_!#A]=`!#A]Z_!#A]=`!#A]Z_!#A]=`!#A]Z_!#A]=`!#A]]`!#A]=u!#A]+a!#A]e`!#A]=a!#A]e`!#X^=a!#X^e`!#>#,!#a9&[ES3b!#a9/c!#a9'd!#_7,c!s]%!#a9$e!#a90b!#a94f!#Cb,u!#Cb+u!#a99b!#a94g!#a9&b!#a9&h!#a9'i!tN-h!tg&CO2S3j!s?-b!#a9/k!#Df,u!#Df+u!#a96b!#a9/l!#a9$\]!#a9+!#Dy$t!#a9&nQ1?Q1tf!#=[$!t2'!#E;'u!#E;=u!#E;&u!#E;@u!#E;$u!#E;2u!#E;~!#E;n`!#D3=a!#D3~!#D3~!#D>D!#D3mx!#D3Ax!#D3;x!#D3+o!#D3<o!#D3Ax!#D3+p!#D3So!#D3Ap!#D3Vp!#D3=x!#D3+q!#D3Zp!#D3=q!#D3Zp!#D3=q!#D3Zp!#D3=q!#D3Zp!#D3=q!#D3Zp!#D3=q!#D3Zp!#D3=q!#D3Zp!#D3=q!#D3Zp!#D3=q!#D3Zp!#D3=q!#D3Zp!#D3=q!#D3Zp!#D3=q!#D3]q!#D3=x!#D3+r!#D3eq!#D3=r!#D3eq!#D3=r!#D3eq!#[4=r!#[4eq!#>#,3dQ!#DZ$!#D>/x!#D>+x!#`z0gQ3@Q3iQ!#CN$!#C:/x!#C:+x!#`z0lQ3EQ3mQ!#Be7x!#Be+x!#Be=x!#Be&x!#Be@x!#Be$x!#Be2x!#Be~!#BeZ!#A]~!#A]\!#Ah7!#A]Pf0O!vm%1o").
Qed.

Lemma ed_eqb : forall E x y, expr_eqb x y = true -> ed E x = ed E y.
Proof. intros E x y H. apply expr_eqb_eq in H. subst. reflexivity. Qed.


Definition bounds : Type := list (nat * Z).

Fixpoint blookup (l : bounds) (n : nat) : option Z :=
  match l with
  | [] => None
  | (m, b) :: rest => if Nat.eqb m n then Some b else blookup rest n
  end.

Definition vars_ok (E : venv) (vb : bounds) : Prop :=
  forall n b, blookup vb n = Some b -> 0 <= vv E n < b.

Definition funs_ok (E : venv) (fb : bounds) : Prop :=
  forall f b x, blookup fb f = Some b -> 0 <= vf1 E f x < b.

Definition pow2_above (b : Z) : Z := 2 ^ (Z.log2_up b).

Lemma pow2_above_ge : forall b, 1 <= b -> b <= pow2_above b.
Proof.
  intros b Hb. unfold pow2_above.
  destruct (Z.eq_dec b 1) as [->|Hne]; [cbn; lia|].
  apply Z.log2_up_spec. lia.
Qed.

Definition omin (x y : option Z) : option Z :=
  match x, y with
  | Some a, Some b => Some (Z.min a b)
  | Some a, None => Some a
  | None, Some b => Some b
  | None, None => None
  end.

Fixpoint ebound (vb fb : bounds) (e : expr) : option Z :=
  match e with
  | ELit z => if 0 <=? z then Some (z + 1) else None
  | EVar n => blookup vb n
  | EAdd a b => match ebound vb fb a, ebound vb fb b with
                | Some x, Some y => Some (x + y - 1) | _, _ => None end
  | ESub _ _ => None
  | EMul a b => match ebound vb fb a, ebound vb fb b with
                | Some x, Some y => Some ((x - 1) * (y - 1) + 1) | _, _ => None end
  | EAnd a b => omin (ebound vb fb a) (ebound vb fb b)
  | EOr a b | EXor a b =>
      match ebound vb fb a, ebound vb fb b with
      | Some x, Some y => Some (pow2_above (Z.max x y)) | _, _ => None end
  | EShl a k => if 0 <=? k then
                  match ebound vb fb a with
                  | Some x => Some ((x - 1) * 2 ^ k + 1) | None => None end
                else None
  | EShr a k => if 0 <=? k then
                  match ebound vb fb a with
                  | Some x => Some ((x - 1) / 2 ^ k + 1) | None => None end
                else None
  | EZx k a => if 0 <=? k then
                 match ebound vb fb a with
                 | Some x => Some (Z.min x (2 ^ k)) | None => Some (2 ^ k) end
               else None
  | ESx _ _ => None
  | ELtb _ _ => Some 2
  | EApp1 f _ => blookup fb f
  | EApp2 _ _ _ => None
  | EOpq _ _ _ | EOpqw _ _ _ | EMdq _ _ _ | EMdqw _ _ _ => Some (2 ^ 64)
  end.

Lemma land_upper : forall a b, 0 <= a -> 0 <= Z.land a b <= a.
Proof.
  intros a b Ha.
  assert (H0 : 0 <= Z.land a b) by (apply Z.land_nonneg; left; exact Ha).
  split; [exact H0|].
  assert (E : a = Z.lor (Z.land a b) (Z.ldiff a b)).
  { apply Z.bits_inj'. intros i Hi.
    rewrite Z.lor_spec, Z.land_spec, Z.ldiff_spec.
    destruct (Z.testbit a i), (Z.testbit b i); reflexivity. }
  assert (Hd : 0 <= Z.ldiff a b) by (apply Z.ldiff_nonneg; left; exact Ha).
  assert (Hdis : Z.land (Z.land a b) (Z.ldiff a b) = 0).
  { apply Z.bits_inj'. intros i Hi.
    rewrite Z.land_spec, Z.land_spec, Z.ldiff_spec, Z.bits_0.
    destruct (Z.testbit a i), (Z.testbit b i); reflexivity. }
  pose proof (Z.add_nocarry_lxor _ _ Hdis) as Hx.
  rewrite Z.lxor_lor in Hx by exact Hdis.
  lia.
Qed.

Lemma lor_lxor_bound : forall a b n, 0 <= a < 2 ^ n -> 0 <= b < 2 ^ n -> 0 <= n ->
  0 <= Z.lor a b < 2 ^ n /\ 0 <= Z.lxor a b < 2 ^ n.
Proof.
  intros a b n Ha Hb Hn.
  assert (Hta : forall k, n <= k -> Z.testbit a k = false).
  { intros k Hk. destruct (Z.eq_dec a 0) as [->|]; [apply Z.bits_0|].
    apply Z.bits_above_log2; [lia|].
    apply Z.lt_le_trans with n; [|lia]. apply Z.log2_lt_pow2; lia. }
  assert (Htb : forall k, n <= k -> Z.testbit b k = false).
  { intros k Hk. destruct (Z.eq_dec b 0) as [->|]; [apply Z.bits_0|].
    apply Z.bits_above_log2; [lia|].
    apply Z.lt_le_trans with n; [|lia]. apply Z.log2_lt_pow2; lia. }
  assert (Hor0 : 0 <= Z.lor a b) by (apply Z.lor_nonneg; lia).
  assert (Hxor0 : 0 <= Z.lxor a b) by (apply Z.lxor_nonneg; lia).
  split; split; try assumption.
  - destruct (Z.eq_dec (Z.lor a b) 0) as [->|Hnz]; [lia|].
    destruct (Z_lt_le_dec (Z.lor a b) (2 ^ n)) as [|Hge]; [assumption|]. exfalso.
    assert (Ht : Z.testbit (Z.lor a b) (Z.log2 (Z.lor a b)) = true)
      by (apply Z.bit_log2; lia).
    assert (Hl : n <= Z.log2 (Z.lor a b)).
    { apply Z.log2_le_pow2 in Hge; lia. }
    rewrite Z.lor_spec, Hta, Htb in Ht by lia. discriminate.
  - destruct (Z.eq_dec (Z.lxor a b) 0) as [->|Hnz]; [lia|].
    destruct (Z_lt_le_dec (Z.lxor a b) (2 ^ n)) as [|Hge]; [assumption|]. exfalso.
    assert (Ht : Z.testbit (Z.lxor a b) (Z.log2 (Z.lxor a b)) = true)
      by (apply Z.bit_log2; lia).
    assert (Hl : n <= Z.log2 (Z.lxor a b)).
    { apply Z.log2_le_pow2 in Hge; lia. }
    rewrite Z.lxor_spec, Hta, Htb in Ht by lia. discriminate.
Qed.

Lemma ebound_sound : forall E vb fb e b,
  vars_ok E vb -> funs_ok E fb ->
  ebound vb fb e = Some b -> 0 <= ed E e < b.
Proof.
  intros E vb fb e. induction e; intros bb Hv Hf Hb; cbn [ebound ed] in Hb |- *.
  - destruct (Z.leb_spec 0 z); [|discriminate]. injection Hb as <-. lia.
  - exact (Hv _ _ Hb).
  - destruct (ebound vb fb e1) as [x|] eqn:E1; [|discriminate].
    destruct (ebound vb fb e2) as [y|] eqn:E2; [|discriminate].
    injection Hb as <-.
    specialize (IHe1 x Hv Hf eq_refl). specialize (IHe2 y Hv Hf eq_refl). lia.
  - discriminate.
  - destruct (ebound vb fb e1) as [x|] eqn:E1; [|discriminate].
    destruct (ebound vb fb e2) as [y|] eqn:E2; [|discriminate].
    injection Hb as <-.
    specialize (IHe1 x Hv Hf eq_refl). specialize (IHe2 y Hv Hf eq_refl).
    split; [apply Z.mul_nonneg_nonneg; lia|].
    assert (ed E e1 * ed E e2 <= (x - 1) * (y - 1)) by (apply Z.mul_le_mono_nonneg; lia).
    lia.
  - destruct (ebound vb fb e1) as [x|] eqn:E1; destruct (ebound vb fb e2) as [y|] eqn:E2;
      cbn [omin] in Hb; try discriminate; injection Hb as <-.
    + specialize (IHe1 x Hv Hf eq_refl). specialize (IHe2 y Hv Hf eq_refl).
      pose proof (land_upper (ed E e1) (ed E e2) ltac:(lia)).
      pose proof (land_upper (ed E e2) (ed E e1) ltac:(lia)).
      rewrite Z.land_comm in H0. lia.
    + specialize (IHe1 x Hv Hf eq_refl).
      pose proof (land_upper (ed E e1) (ed E e2) ltac:(lia)). lia.
    + specialize (IHe2 y Hv Hf eq_refl).
      pose proof (land_upper (ed E e2) (ed E e1) ltac:(lia)).
      rewrite Z.land_comm in H. lia.
  - destruct (ebound vb fb e1) as [x|] eqn:E1; [|discriminate].
    destruct (ebound vb fb e2) as [y|] eqn:E2; [|discriminate].
    injection Hb as <-.
    specialize (IHe1 x Hv Hf eq_refl). specialize (IHe2 y Hv Hf eq_refl).
    pose proof (pow2_above_ge (Z.max x y) ltac:(lia)) as Hp.
    assert (Hn : 0 <= Z.log2_up (Z.max x y)) by apply Z.log2_up_nonneg.
    destruct (lor_lxor_bound (ed E e1) (ed E e2) (Z.log2_up (Z.max x y))) as [H1 H2];
      unfold pow2_above in *; try lia.
  - destruct (ebound vb fb e1) as [x|] eqn:E1; [|discriminate].
    destruct (ebound vb fb e2) as [y|] eqn:E2; [|discriminate].
    injection Hb as <-.
    specialize (IHe1 x Hv Hf eq_refl). specialize (IHe2 y Hv Hf eq_refl).
    pose proof (pow2_above_ge (Z.max x y) ltac:(lia)) as Hp.
    assert (Hn : 0 <= Z.log2_up (Z.max x y)) by apply Z.log2_up_nonneg.
    destruct (lor_lxor_bound (ed E e1) (ed E e2) (Z.log2_up (Z.max x y))) as [H1 H2];
      unfold pow2_above in *; try lia.
  - destruct (Z.leb_spec 0 k); [|discriminate].
    destruct (ebound vb fb e) as [x|] eqn:E1; [|discriminate].
    injection Hb as <-. specialize (IHe x Hv Hf eq_refl).
    assert (0 < 2 ^ k) by (apply Z.pow_pos_nonneg; lia).
    split; [apply Z.mul_nonneg_nonneg; lia|].
    assert (ed E e * 2 ^ k <= (x - 1) * 2 ^ k) by (apply Z.mul_le_mono_nonneg_r; lia).
    lia.
  - destruct (Z.leb_spec 0 k); [|discriminate].
    destruct (ebound vb fb e) as [x|] eqn:E1; [|discriminate].
    injection Hb as <-. specialize (IHe x Hv Hf eq_refl).
    assert (0 < 2 ^ k) by (apply Z.pow_pos_nonneg; lia).
    split; [apply Z.div_pos; lia|].
    assert (ed E e / 2 ^ k <= (x - 1) / 2 ^ k) by (apply Z.div_le_mono; lia).
    lia.
  - destruct (Z.leb_spec 0 k); [|discriminate].
    assert (0 < 2 ^ k) by (apply Z.pow_pos_nonneg; lia).
    pose proof (Z.mod_pos_bound (ed E e) (2 ^ k) ltac:(lia)).
    destruct (ebound vb fb e) as [x|] eqn:E1; injection Hb as <-; [|lia].
    specialize (IHe x Hv Hf eq_refl).
    destruct (Z_lt_le_dec (ed E e) (2 ^ k)).
    + rewrite Z.mod_small by lia. lia.
    + lia.
  - discriminate.
  - injection Hb as <-. destruct (ed E e1 <? ed E e2); lia.
  - exact (Hf _ _ _ Hb).
  - discriminate.
  - injection Hb as <-. unfold zalu. apply u64_range.
  - injection Hb as <-. unfold zaluw. apply u64_range.
  - injection Hb as <-. unfold zmd. apply u64_range.
  - injection Hb as <-. unfold zmdw. apply u64_range.
Qed.

Definition ebelow (vb fb : bounds) (e : expr) (B : Z) : bool :=
  match ebound vb fb e with Some x => x <=? B | None => false end.

Lemma ebelow_sound : forall E vb fb e B,
  vars_ok E vb -> funs_ok E fb -> ebelow vb fb e B = true -> 0 <= ed E e < B.
Proof.
  intros E vb fb e B Hv Hf H. unfold ebelow in H.
  destruct (ebound vb fb e) as [x|] eqn:Eb; [|discriminate].
  apply Z.leb_le in H. pose proof (ebound_sound E vb fb e x Hv Hf Eb). lia.
Qed.


Lemma two64 : bv_modulus 64 = 2 ^ 64.
Proof. reflexivity. Qed.

Lemma u_zw : forall a, bv_unsigned (zw a) = a mod 2 ^ 64.
Proof. intro a. unfold zw. rewrite Z_to_bv_unsigned. reflexivity. Qed.

Lemma u_zw_small : forall a, 0 <= a < 2 ^ 64 -> bv_unsigned (zw a) = a.
Proof. intros a H. rewrite u_zw. apply Z.mod_small. exact H. Qed.

Lemma zw_mod : forall a, zw (a mod 2 ^ 64) = zw a.
Proof.
  intro a. unfold zw. apply bv_eq. rewrite !Z_to_bv_unsigned.
  unfold bv_wrap. rewrite two64. apply Z.mod_mod. lia.
Qed.

Lemma zw_eq_iff : forall a b, zw a = zw b <-> a mod 2 ^ 64 = b mod 2 ^ 64.
Proof.
  intros a b. split.
  - intro H. rewrite <- !u_zw, H. reflexivity.
  - intro H. rewrite <- (zw_mod a), <- (zw_mod b), H. reflexivity.
Qed.

Lemma zw_eqm : forall a b, a mod 2 ^ 64 = b mod 2 ^ 64 -> zw a = zw b.
Proof. intros a b H. apply zw_eq_iff. exact H. Qed.

Lemma zw_u : forall w : word, zw (bv_unsigned w) = w.
Proof. intro w. unfold zw. apply Z_to_bv_bv_unsigned. Qed.

Lemma szwrap_bv : forall (n : N), (0 < n)%N -> forall a,
  szwrap (Z.of_N n) a = bv_swrap n a.
Proof.
  intros n Hn a. unfold szwrap, bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  assert (Hh : 2 ^ Z.of_N n `div` 2 = 2 ^ (Z.of_N n - 1)).
  { replace (Z.of_N n) with (Z.of_N n - 1 + 1) at 1 by lia.
    rewrite Z.pow_add_r by lia. change (2 ^ 1) with 2.
    rewrite Z.div_mul by lia. reflexivity. }
  rewrite Hh. reflexivity.
Qed.

Lemma szwrap64 : forall a, szwrap 64 a = bv_swrap 64 a.
Proof. intro a. exact (szwrap_bv 64 ltac:(lia) a). Qed.
Lemma szwrap32 : forall a, szwrap 32 a = bv_swrap 32 a.
Proof. intro a. exact (szwrap_bv 32 ltac:(lia) a). Qed.
Lemma szwrap16 : forall a, szwrap 16 a = bv_swrap 16 a.
Proof. intro a. exact (szwrap_bv 16 ltac:(lia) a). Qed.
Lemma szwrap8 : forall a, szwrap 8 a = bv_swrap 8 a.
Proof. intro a. exact (szwrap_bv 8 ltac:(lia) a). Qed.

Lemma s_zw : forall a, bv_signed (zw a) = szwrap 64 a.
Proof.
  intro a. unfold zw. rewrite Z_to_bv_signed, szwrap64. reflexivity.
Qed.


Lemma szwrap_small : forall k a, 0 < k -> - 2 ^ (k - 1) <= a < 2 ^ (k - 1) -> szwrap k a = a.
Proof.
  intros k a Hk Ha. unfold szwrap.
  assert (2 ^ k = 2 * 2 ^ (k - 1)).
  { replace k with (k - 1 + 1) at 1 by lia. rewrite Z.pow_add_r by lia. lia. }
  rewrite Z.mod_small by lia. lia.
Qed.

Lemma szwrap_mod : forall k a, 0 < k -> szwrap k (a mod 2 ^ k) = szwrap k a.
Proof.
  intros k a Hk. unfold szwrap.
  assert (0 < 2 ^ k) by (apply Z.pow_pos_nonneg; lia).
  rewrite Zplus_mod_idemp_l. reflexivity.
Qed.

Lemma szwrap_eqm : forall k a, 0 < k -> (szwrap k a) mod 2 ^ k = a mod 2 ^ k.
Proof.
  intros k a Hk. unfold szwrap.
  assert (0 < 2 ^ k) by (apply Z.pow_pos_nonneg; lia).
  rewrite Zminus_mod_idemp_l.
  replace (a + 2 ^ (k - 1) - 2 ^ (k - 1)) with a by lia. reflexivity.
Qed.


Lemma mod_mod_le : forall a j k, 0 <= j <= k -> (a mod 2 ^ k) mod 2 ^ j = a mod 2 ^ j.
Proof.
  intros a j k Hjk. apply Z.mod_mod_divide.
  exists (2 ^ (k - j)). rewrite <- Z.pow_add_r by lia. f_equal. lia.
Qed.


Lemma testbit_mod_pow2 : forall a n i, 0 <= n -> 0 <= i ->
  Z.testbit (a mod 2 ^ n) i = if i <? n then Z.testbit a i else false.
Proof.
  intros a n i Hn Hi. destruct (Z.ltb_spec i n).
  - apply Z.mod_pow2_bits_low. lia.
  - apply Z.mod_pow2_bits_high. lia.
Qed.

Lemma land_mod : forall a b n, 0 <= n ->
  (Z.land a b) mod 2 ^ n = Z.land (a mod 2 ^ n) (b mod 2 ^ n).
Proof.
  intros a b n Hn. apply Z.bits_inj'. intros i Hi.
  rewrite Z.land_spec, !testbit_mod_pow2, Z.land_spec by lia.
  destruct (i <? n); reflexivity.
Qed.

Lemma lor_mod : forall a b n, 0 <= n ->
  (Z.lor a b) mod 2 ^ n = Z.lor (a mod 2 ^ n) (b mod 2 ^ n).
Proof.
  intros a b n Hn. apply Z.bits_inj'. intros i Hi.
  rewrite Z.lor_spec, !testbit_mod_pow2, Z.lor_spec by lia.
  destruct (i <? n); reflexivity.
Qed.

Lemma lxor_mod : forall a b n, 0 <= n ->
  (Z.lxor a b) mod 2 ^ n = Z.lxor (a mod 2 ^ n) (b mod 2 ^ n).
Proof.
  intros a b n Hn. apply Z.bits_inj'. intros i Hi.
  rewrite Z.lxor_spec, !testbit_mod_pow2, Z.lxor_spec by lia.
  destruct (i <? n); reflexivity.
Qed.


Lemma zw_add : forall a b, alu64 ALU_ADD (zw a) (zw b) = zw (a + b).
Proof.
  intros a b. rewrite alu_add. unfold v_add. rewrite !u_zw. apply zw_eqm.
  rewrite <- Zplus_mod. reflexivity.
Qed.

Lemma zw_sub : forall a b, alu64 ALU_SUB (zw a) (zw b) = zw (a - b).
Proof.
  intros a b. rewrite alu_sub. unfold v_sub. rewrite !u_zw. apply zw_eqm.
  rewrite <- Zminus_mod. reflexivity.
Qed.

Lemma zw_and : forall a b, alu64 ALU_AND (zw a) (zw b) = zw (Z.land a b).
Proof.
  intros a b. rewrite alu_and. unfold v_and. rewrite !u_zw. apply zw_eqm.
  rewrite <- land_mod by lia. apply Z.mod_mod. lia.
Qed.

Lemma zw_or : forall a b, alu64 ALU_OR (zw a) (zw b) = zw (Z.lor a b).
Proof.
  intros a b. rewrite alu_or. unfold v_or. rewrite !u_zw. apply zw_eqm.
  rewrite <- lor_mod by lia. apply Z.mod_mod. lia.
Qed.

Lemma zw_xor : forall a b, alu64 ALU_XOR (zw a) (zw b) = zw (Z.lxor a b).
Proof.
  intros a b. rewrite alu_xor. unfold v_xor. rewrite !u_zw. apply zw_eqm.
  rewrite <- lxor_mod by lia. apply Z.mod_mod. lia.
Qed.

Lemma mod64_mod64_64 : forall b, (b mod 2 ^ 64) mod 64 = b mod 64.
Proof.
  intro b. apply (Z.mod_mod_divide b (2 ^ 64) 64). exists (2 ^ 58). reflexivity.
Qed.

Lemma zw_sll : forall a b, alu64 ALU_SLL (zw a) (zw b) = zw (a * 2 ^ (b mod 64)).
Proof.
  intros a b. rewrite alu_sll. unfold v_sll. rewrite !u_zw, mod64_mod64_64.
  pose proof (Z.mod_pos_bound b 64 ltac:(lia)).
  rewrite Z.shiftl_mul_pow2 by lia. apply zw_eqm.
  apply Z.mul_mod_idemp_l. lia.
Qed.

Lemma zw_srl : forall a b, alu64 ALU_SRL (zw a) (zw b) = zw ((a mod 2 ^ 64) / 2 ^ (b mod 64)).
Proof.
  intros a b. rewrite alu_srl. unfold v_srl. rewrite !u_zw, mod64_mod64_64.
  pose proof (Z.mod_pos_bound b 64 ltac:(lia)).
  rewrite Z.shiftr_div_pow2 by lia. reflexivity.
Qed.

Lemma zw_sra : forall a b, alu64 ALU_SRA (zw a) (zw b) = zw (szwrap 64 a / 2 ^ (b mod 64)).
Proof.
  intros a b. rewrite alu_sra. unfold v_sra. rewrite s_zw, u_zw, mod64_mod64_64.
  pose proof (Z.mod_pos_bound b 64 ltac:(lia)).
  rewrite Z.shiftr_div_pow2 by lia. reflexivity.
Qed.

Lemma zw_slt : forall a b,
  alu64 ALU_SLT (zw a) (zw b) = zw (if szwrap 64 a <? szwrap 64 b then 1 else 0).
Proof.
  intros a b. rewrite alu_slt. unfold v_slt, c_lts, bv_lts. rewrite !s_zw.
  destruct (szwrap 64 a <? szwrap 64 b); reflexivity.
Qed.

Lemma zw_sltu : forall a b,
  alu64 ALU_SLTU (zw a) (zw b) = zw (if a mod 2 ^ 64 <? b mod 2 ^ 64 then 1 else 0).
Proof.
  intros a b. rewrite alu_sltu. unfold v_sltu, c_ltu, bv_ltu. rewrite !u_zw.
  destruct (a mod 2 ^ 64 <? b mod 2 ^ 64); reflexivity.
Qed.

Lemma wrap32_u_zw : forall a, bv_wrap 32 (bv_unsigned (zw a)) = a mod 2 ^ 32.
Proof.
  intro a. rewrite u_zw. unfold bv_wrap. change (bv_modulus 32) with (2 ^ 32).
  apply mod_mod_le. lia.
Qed.

Lemma swrap32_of_mod64 : forall a, bv_swrap 32 (a mod 2 ^ 64) = bv_swrap 32 a.
Proof.
  intro a. apply bv_swrap_congr. unfold bv_wrap. change (bv_modulus 32) with (2 ^ 32).
  apply mod_mod_le. lia.
Qed.

Lemma mod32_mod64_32 : forall b, (b mod 2 ^ 64) mod 32 = b mod 32.
Proof.
  intro b. apply (Z.mod_mod_divide b (2 ^ 64) 32). exists (2 ^ 59). reflexivity.
Qed.

Lemma zw_addw : forall a b,
  sext 64 (alu32 ALU_ADD (low32 (zw a)) (low32 (zw b))) = zw (szwrap 32 (a + b)).
Proof.
  intros a b. rewrite w_addw. unfold v_addw. rewrite !u_zw, szwrap32. unfold zw. f_equal.
  rewrite <- (swrap32_of_mod64 (a + b)), Zplus_mod, swrap32_of_mod64. reflexivity.
Qed.

Lemma zw_subw : forall a b,
  sext 64 (alu32 ALU_SUB (low32 (zw a)) (low32 (zw b))) = zw (szwrap 32 (a - b)).
Proof.
  intros a b. rewrite w_subw. unfold v_subw. rewrite !u_zw, szwrap32. unfold zw. f_equal.
  rewrite <- (swrap32_of_mod64 (a - b)), Zminus_mod, swrap32_of_mod64. reflexivity.
Qed.

Lemma zw_sllw : forall a b,
  sext 64 (alu32 ALU_SLL (low32 (zw a)) (low32 (zw b))) = zw (szwrap 32 (a * 2 ^ (b mod 32))).
Proof.
  intros a b. rewrite w_sllw. unfold v_sllw. rewrite !u_zw, mod32_mod64_32, szwrap32.
  pose proof (Z.mod_pos_bound b 32 ltac:(lia)).
  rewrite Z.shiftl_mul_pow2 by lia. unfold zw. f_equal.
  rewrite <- (swrap32_of_mod64 (a mod 2 ^ 64 * _)), Z.mul_mod_idemp_l, swrap32_of_mod64 by lia.
  reflexivity.
Qed.

Lemma zw_srlw : forall a b,
  sext 64 (alu32 ALU_SRL (low32 (zw a)) (low32 (zw b)))
  = zw (szwrap 32 ((a mod 2 ^ 32) / 2 ^ (b mod 32))).
Proof.
  intros a b. rewrite w_srlw. unfold v_srlw. rewrite wrap32_u_zw, u_zw, mod32_mod64_32, szwrap32.
  pose proof (Z.mod_pos_bound b 32 ltac:(lia)).
  rewrite Z.shiftr_div_pow2 by lia. reflexivity.
Qed.

Lemma zw_sraw : forall a b,
  sext 64 (alu32 ALU_SRA (low32 (zw a)) (low32 (zw b)))
  = zw (szwrap 32 (szwrap 32 a / 2 ^ (b mod 32))).
Proof.
  intros a b. rewrite w_sraw. unfold v_sraw. rewrite !u_zw, mod32_mod64_32, !szwrap32.
  pose proof (Z.mod_pos_bound b 32 ltac:(lia)).
  rewrite Z.shiftr_div_pow2 by lia. rewrite swrap32_of_mod64. reflexivity.
Qed.

Lemma zw_mul : forall a b, mul_div M_MUL (zw a) (zw b) = zw (a * b).
Proof.
  intros a b. rewrite m_mul. unfold v_mul. rewrite !u_zw. apply zw_eqm.
  rewrite <- Zmult_mod. reflexivity.
Qed.

Lemma zw_mulhu : forall a b,
  mul_div M_MULHU (zw a) (zw b) = zw ((a mod 2 ^ 64) * (b mod 2 ^ 64) / 2 ^ 64).
Proof.
  intros a b. rewrite m_mulhu. unfold v_mulhu. rewrite !u_zw.
  rewrite Z.shiftr_div_pow2 by lia. reflexivity.
Qed.

Lemma zw_mulh : forall a b,
  mul_div M_MULH (zw a) (zw b) = zw (szwrap 64 a * szwrap 64 b / 2 ^ 64).
Proof.
  intros a b. rewrite m_mulh. unfold v_mulh. rewrite !s_zw.
  rewrite Z.shiftr_div_pow2 by lia. reflexivity.
Qed.

Lemma zw_mulhsu : forall a b,
  mul_div M_MULHSU (zw a) (zw b) = zw (szwrap 64 a * (b mod 2 ^ 64) / 2 ^ 64).
Proof.
  intros a b. rewrite m_mulhsu. unfold v_mulhsu. rewrite s_zw, u_zw.
  rewrite Z.shiftr_div_pow2 by lia. reflexivity.
Qed.

Lemma zw_mulw : forall a b,
  sext 64 (mul_div M_MUL (low32 (zw a)) (low32 (zw b))) = zw (szwrap 32 (a * b)).
Proof.
  intros a b. rewrite w_mulw. unfold v_mulw. rewrite !u_zw, szwrap32. unfold zw. f_equal.
  rewrite <- (swrap32_of_mod64 (a * b)), Zmult_mod, swrap32_of_mod64. reflexivity.
Qed.

Lemma zw_opq : forall op a b, alu64 op (zw a) (zw b) = zw (zalu op a b).
Proof. intros. unfold zalu. symmetry. apply zw_u. Qed.
Lemma zw_opqw : forall op a b,
  sext 64 (alu32 op (low32 (zw a)) (low32 (zw b))) = zw (zaluw op a b).
Proof. intros. unfold zaluw. symmetry. apply zw_u. Qed.
Lemma zw_mdq : forall op a b, mul_div op (zw a) (zw b) = zw (zmd op a b).
Proof. intros. unfold zmd. symmetry. apply zw_u. Qed.
Lemma zw_mdqw : forall op a b,
  sext 64 (mul_div op (low32 (zw a)) (low32 (zw b))) = zw (zmdw op a b).
Proof. intros. unfold zmdw. symmetry. apply zw_u. Qed.



Section Smart.
Variables (vb fb : bounds).

Definition lin (e : expr) : expr * Z :=
  match e with
  | ELit k => (ELit 0, k)
  | EAdd a (ELit k) => (a, k)
  | _ => (e, 0)
  end.

Definition is_lit0 (e : expr) : bool := match e with ELit Z0 => true | _ => false end.

Definition relin (c : expr) (k : Z) : expr :=
  if is_lit0 c then ELit k else if Z.eqb k 0 then c else EAdd c (ELit k).

Definition mkAdd (a b : expr) : expr :=
  let (ca, x) := lin a in
  let (cb, y) := lin b in
  let c := if is_lit0 ca then cb else if is_lit0 cb then ca else EAdd ca cb in
  relin c (x + y).

Definition mkSub (a b : expr) : expr :=
  let (ca, x) := lin a in
  let (cb, y) := lin b in
  let c := if is_lit0 cb then ca
           else if expr_eqb ca cb then ELit 0
           else match ca with
                | EAdd ca1 ca2 =>
                    if expr_eqb ca1 cb then ca2
                    else if expr_eqb ca2 cb then ca1 else ESub ca cb
                | _ => ESub ca cb
                end in
  relin c (x - y).

Definition shl1 (a : expr) (k : Z) : expr :=
  match a with
  | EShl a' j => if 0 <=? j then EShl a' (j + k) else EShl a k
  | _ => EShl a k
  end.

Definition mkShl (a : expr) (k : Z) : expr :=
  if Z.eqb k 0 then a else
  match a with
  | ELit z => ELit (z * 2 ^ k)
  | EAdd a' (ELit x) => EAdd (shl1 a' k) (ELit (x * 2 ^ k))
  | _ => shl1 a k
  end.

Definition mkMul (a b : expr) : expr :=
  match a, b with
  | ELit x, ELit y => ELit (x * y)
  | _, ELit y => if Z.eqb y 0 then ELit 0 else if Z.eqb y 1 then a
                 else match lin a with
                      | (c, x) => if Z.eqb x 0 then EMul a b
                                  else EAdd (EMul c b) (ELit (x * y)) end
  | ELit x, _ => if Z.eqb x 0 then ELit 0 else if Z.eqb x 1 then b else EMul a b
  | _, _ => EMul a b
  end.

Fixpoint stripw (k : Z) (e : expr) {struct e} : expr :=
  match e with
  | EZx j a => if k <=? j then stripw k a else e
  | ESx j a => if k <=? j then stripw k a else e
  | EAdd a b => mkAdd (stripw k a) (stripw k b)
  | ESub a b => mkSub (stripw k a) (stripw k b)
  | EMul a b => mkMul (stripw k a) (stripw k b)
  | EShl a j => if 0 <=? j then mkShl (stripw k a) j else e
  | _ => e
  end.

Definition mkZx (k : Z) (a : expr) : expr :=
  if 0 <? k then
    let a' := stripw k a in
    if ebelow vb fb a' (2 ^ k) then a'
    else match a' with
         | ELit z => ELit (z mod 2 ^ k)
         | _ => EZx k a'
         end
  else EZx k a.

Definition mkSx (k : Z) (a : expr) : expr :=
  if 0 <? k then
    let a' := stripw k a in
    if ebelow vb fb a' (2 ^ (k - 1)) then a'
    else match a' with
         | ELit z => ELit (szwrap k z)
         | _ => ESx k a'
         end
  else ESx k a.

Definition mask_width (m : Z) : option Z :=
  if (0 <=? m) && (Z.eqb (2 ^ (Z.log2 (m + 1))) (m + 1)) then Some (Z.log2 (m + 1)) else None.

Definition mkAnd (a b : expr) : expr :=
  match a, b with
  | ELit x, ELit y => ELit (Z.land x y)
  | _, ELit y => match mask_width y with Some k => mkZx k a | None => EAnd a b end
  | ELit x, _ => match mask_width x with Some k => mkZx k b | None => EAnd a b end
  | _, _ => EAnd a b
  end.

Definition mkOr (a b : expr) : expr :=
  match a, b with
  | ELit x, ELit y => ELit (Z.lor x y)
  | _, ELit Z0 => a
  | ELit Z0, _ => b
  | _, _ => EOr a b
  end.

Definition mkXor (a b : expr) : expr :=
  match a, b with
  | ELit x, ELit y => ELit (Z.lxor x y)
  | _, ELit Z0 => a
  | ELit Z0, _ => b
  | _, _ => EXor a b
  end.

Definition mkShr (a : expr) (k : Z) : expr :=
  if Z.eqb k 0 then a else
  match a with
  | ELit z => ELit (z / 2 ^ k)
  | EShr a' j => if 0 <=? j then EShr a' (j + k) else EShr a k
  | EShl a' j => if (0 <=? j) && (j <=? k) then (if Z.eqb j k then a' else EShr a' (k - j))
                 else if (0 <=? k) && (k <=? j) then mkShl a' (j - k)
                 else EShr a k
  | EZx 64 (EShl a' j) =>
      if (0 <=? j) && (j <=? k) && (k <=? 64) then
        let a2 := mkZx (64 - j) a' in
        if Z.eqb j k then a2 else EShr a2 (k - j)
      else EShr a k
  | EZx 64 (EAdd (EShl a' j) (ELit c)) =>
      if (0 <=? j) && (j <=? k) && (k <=? 64) && (Z.eqb (c mod 2 ^ j) 0) then
        let a2 := mkZx (64 - j) (mkAdd a' (ELit (c / 2 ^ j))) in
        if Z.eqb j k then a2 else EShr a2 (k - j)
      else EShr a k
  | EAdd (EShl a' j) (ELit c) =>
      if (0 <=? j) && (j <=? k) && (Z.eqb (c mod 2 ^ j) 0) then
        let a2 := mkAdd a' (ELit (c / 2 ^ j)) in
        if Z.eqb j k then a2 else EShr a2 (k - j)
      else EShr a k
  | _ => EShr a k
  end.

Definition mkLtb (a b : expr) : expr :=
  match a, b with
  | ELit x, ELit y => ELit (if x <? y then 1 else 0)
  | _, _ => ELtb a b
  end.


Context (E : venv) (Hv : vars_ok E vb) (Hf : funs_ok E fb).

Lemma lin_ed : forall e, ed E e = ed E (fst (lin e)) + snd (lin e).
Proof.
  intro e. destruct e; cbn [lin fst snd ed]; try lia.
  destruct e2; cbn [fst snd ed]; lia.
Qed.

Lemma is_lit0_ed : forall e, is_lit0 e = true -> ed E e = 0.
Proof. intros e H. destruct e; cbn in H; try discriminate. destruct z; try discriminate. reflexivity. Qed.

Lemma relin_ed : forall c k, ed E (relin c k) = ed E c + k.
Proof.
  intros c k. unfold relin. destruct (is_lit0 c) eqn:H0.
  - rewrite (is_lit0_ed c H0). cbn. lia.
  - destruct (Z.eqb_spec k 0); [subst; lia|]. cbn [ed]. lia.
Qed.

Lemma mkAdd_ed : forall a b, ed E (mkAdd a b) = ed E a + ed E b.
Proof.
  intros a b. unfold mkAdd.
  destruct (lin a) as [ca x] eqn:La. destruct (lin b) as [cb y] eqn:Lb.
  rewrite relin_ed.
  rewrite (lin_ed a), (lin_ed b), La, Lb. cbn [fst snd].
  destruct (is_lit0 ca) eqn:Ha; [rewrite (is_lit0_ed ca Ha); lia|].
  destruct (is_lit0 cb) eqn:Hb; [rewrite (is_lit0_ed cb Hb); lia|].
  cbn [ed]. lia.
Qed.

Lemma mkSub_ed : forall a b, ed E (mkSub a b) = ed E a - ed E b.
Proof.
  intros a b. unfold mkSub.
  destruct (lin a) as [ca x] eqn:La. destruct (lin b) as [cb y] eqn:Lb.
  rewrite relin_ed.
  rewrite (lin_ed a), (lin_ed b), La, Lb. cbn [fst snd].
  destruct (is_lit0 cb) eqn:Hb; [rewrite (is_lit0_ed cb Hb); lia|].
  destruct (expr_eqb ca cb) eqn:Heq.
  - rewrite (ed_eqb E ca cb Heq). cbn [ed]. lia.
  - destruct ca; cbn [ed]; try lia.
    destruct (expr_eqb ca1 cb) eqn:H1; [rewrite <- (ed_eqb E ca1 cb H1); lia|].
    destruct (expr_eqb ca2 cb) eqn:H2; [rewrite <- (ed_eqb E ca2 cb H2); lia|].
    cbn [ed]. lia.
Qed.

Lemma shl1_ed : forall a k, 0 <= k -> ed E (shl1 a k) = ed E a * 2 ^ k.
Proof.
  intros a k Hk. unfold shl1. destruct a; cbn [ed]; try lia.
  destruct (Z.leb_spec 0 k0); cbn [ed]; [|lia].
  rewrite Z.pow_add_r by lia. lia.
Qed.

Lemma mkShl_ed : forall a k, 0 <= k -> ed E (mkShl a k) = ed E a * 2 ^ k.
Proof.
  intros a k Hk. unfold mkShl.
  destruct (Z.eqb_spec k 0) as [->|Hk0]; [rewrite Z.pow_0_r; lia|].
  destruct a; try (apply shl1_ed; exact Hk).
  - reflexivity.
  - destruct a2; try (apply shl1_ed; exact Hk).
    cbn [ed]. rewrite shl1_ed by exact Hk. lia.
Qed.

Lemma mkMul_ed : forall a b, ed E (mkMul a b) = ed E a * ed E b.
Proof.
  intros a b. unfold mkMul.
  destruct a; destruct b;
    try reflexivity;
    try (match goal with
         | |- ed E (if Z.eqb ?y 0 then _ else _) = _ =>
             destruct (Z.eqb_spec y 0) as [->|]; [cbn [ed]; lia|];
             destruct (Z.eqb_spec y 1) as [->|]; [cbn [ed]; lia|]
         end);
    try reflexivity;
    try (match goal with
         | |- ed E (let (c, x) := lin ?a in _) = _ =>
             pose proof (lin_ed a) as HL;
             destruct (lin a) as [c x]; cbn [fst snd] in HL;
             destruct (Z.eqb_spec x 0); [reflexivity|]; cbn [ed]; cbn [ed] in HL; rewrite HL; lia
         end).
Qed.

Lemma eqmod_le : forall x y j k, 0 <= k <= j ->
  x mod 2 ^ j = y mod 2 ^ j -> x mod 2 ^ k = y mod 2 ^ k.
Proof.
  intros x y j k Hk H.
  rewrite <- (mod_mod_le x k j), <- (mod_mod_le y k j) by lia. rewrite H. reflexivity.
Qed.

Lemma stripw_eqm : forall k e, 0 < k -> (ed E (stripw k e)) mod 2 ^ k = (ed E e) mod 2 ^ k.
Proof.
  intros k e Hk. induction e; cbn [stripw]; try reflexivity.
  - rewrite mkAdd_ed. cbn [ed]. rewrite Zplus_mod, IHe1, IHe2, <- Zplus_mod. reflexivity.
  - rewrite mkSub_ed. cbn [ed]. rewrite Zminus_mod, IHe1, IHe2, <- Zminus_mod. reflexivity.
  - rewrite mkMul_ed. cbn [ed]. rewrite Zmult_mod, IHe1, IHe2, <- Zmult_mod. reflexivity.
  - destruct (Z.leb_spec 0 k0); [|reflexivity].
    rewrite mkShl_ed by lia. cbn [ed]. rewrite Zmult_mod, IHe, <- Zmult_mod. reflexivity.
  - destruct (Z.leb_spec k k0); [|reflexivity]. rewrite IHe. cbn [ed].
    symmetry. apply mod_mod_le. lia.
  - destruct (Z.leb_spec k k0); [|reflexivity]. rewrite IHe. cbn [ed].
    apply (eqmod_le _ _ k0 k); [lia|]. symmetry. apply szwrap_eqm. lia.
Qed.

Lemma mkZx_ed : forall k a, ed E (mkZx k a) = (ed E a) mod 2 ^ k.
Proof.
  intros k a. unfold mkZx.
  destruct (Z.ltb_spec 0 k) as [Hk|Hk]; [|reflexivity].
  pose proof (stripw_eqm k a Hk) as Hs.
  destruct (ebelow vb fb (stripw k a) (2 ^ k)) eqn:Hb.
  { pose proof (ebelow_sound E vb fb _ _ Hv Hf Hb). rewrite <- Hs. symmetry. apply Z.mod_small. lia. }
  destruct (stripw k a); cbn [ed]; cbn [ed] in Hs; rewrite <- Hs; reflexivity.
Qed.

Lemma szwrap_of_mod : forall k a b, 0 < k -> a mod 2 ^ k = b mod 2 ^ k -> szwrap k a = szwrap k b.
Proof.
  intros k a b Hk H. rewrite <- (szwrap_mod k a), <- (szwrap_mod k b) by lia. rewrite H. reflexivity.
Qed.

Lemma mkSx_ed : forall k a, ed E (mkSx k a) = szwrap k (ed E a).
Proof.
  intros k a. unfold mkSx.
  destruct (Z.ltb_spec 0 k) as [Hk|Hk]; [|reflexivity].
  pose proof (stripw_eqm k a Hk) as Hs.
  rewrite <- (szwrap_of_mod k _ _ Hk Hs).
  destruct (ebelow vb fb (stripw k a) (2 ^ (k - 1))) eqn:Hb.
  { pose proof (ebelow_sound E vb fb _ _ Hv Hf Hb). symmetry. apply szwrap_small; lia. }
  destruct (stripw k a); cbn [ed]; reflexivity.
Qed.

Lemma mask_width_sound : forall m k, mask_width m = Some k -> 0 <= k /\ m = 2 ^ k - 1.
Proof.
  intros m k H. unfold mask_width in H.
  destruct (Z.leb_spec 0 m); cbn [andb] in H; [|discriminate].
  destruct (Z.eqb_spec (2 ^ Z.log2 (m + 1)) (m + 1)); [|discriminate].
  injection H as <-. split; [apply Z.log2_nonneg | lia].
Qed.

Lemma land_mask : forall a k, 0 <= k -> Z.land a (2 ^ k - 1) = a mod 2 ^ k.
Proof.
  intros a k Hk. replace (2 ^ k - 1) with (Z.ones k).
  - apply Z.land_ones. exact Hk.
  - unfold Z.ones. rewrite Z.shiftl_1_l. lia.
Qed.

Lemma mkAnd_ed : forall a b, ed E (mkAnd a b) = Z.land (ed E a) (ed E b).
Proof.
  intros a b. unfold mkAnd.
  destruct a; destruct b; try reflexivity.
  all: match goal with
       | |- ed E (match mask_width ?m with _ => _ end) = _ =>
           let kk := fresh "kk" in let Hm := fresh "Hm" in
           let Hkk := fresh "Hkk" in let Hm2 := fresh "Hm2" in
           destruct (mask_width m) as [kk|] eqn:Hm; [|reflexivity];
           apply mask_width_sound in Hm as [Hkk Hm2]; rewrite Hm2;
           rewrite mkZx_ed; cbn [ed];
           first [ rewrite land_mask by exact Hkk; reflexivity
                 | rewrite (Z.land_comm (2 ^ kk - 1)), land_mask by exact Hkk; reflexivity ]
       end.
Qed.


Lemma mkOr_ed : forall a b, ed E (mkOr a b) = Z.lor (ed E a) (ed E b).
Proof.
  intros a b. unfold mkOr.
  destruct a; destruct b; try reflexivity;
    try (destruct z; try reflexivity; cbn [ed]; rewrite ?Z.lor_0_r, ?Z.lor_0_l; reflexivity);
    try (destruct z0; try reflexivity; cbn [ed]; rewrite ?Z.lor_0_r, ?Z.lor_0_l; reflexivity).
Qed.

Lemma mkXor_ed : forall a b, ed E (mkXor a b) = Z.lxor (ed E a) (ed E b).
Proof.
  ltac2:(KReplay.run1z (kr_t_SymEx2Expr ()) [] "#+3ip%1p%2p%3p%4p%5p'2g0000S10Q!s%$g002\S11g005MS12g00^8S13p,1E!sH%f0Q12!s-&!s6$2g005kS14g00_IS15f1f0O2O1f3f4!s$:5!s$'i201bi211yi221ni232a0i242b0i251ki261fi272opn01120000C101211012220123124!s-R5!s-/5123!s-/!sN'61233!s-&12430127!s1J!v8&3Q14Q15f2!v-%S16g00D]S17f3f4O2S18Q17f4f5O2S19Q!s%E7f5f6O2S1:Q!s%-!v8~!v8sS1;Q1;i281xi291!xC%800030011129!s'$!yp'!z$'f2Q18Q18i2:1z!sY$:!sY&0129!s'$Q17f2f3O!sP&!s%C!vv0i2;2n0!vd1:1012;!vd~!vd_!yv,!v>&3!u?%!v99S1<!uj5!s%:!yn0i2<2a1i2=2b1!v<6!yz$<12=!s-R5!s-/512<!s-/!sN'612<!v<&<12=!us&!s1HS1=Q!s%3!vN'!v$\>2k0!uz>4!s-R>!s-/>!ur&>!uz,4!uz54!uY,!s1ES1>Q!s%,!uwg?2f!uwo!xsC!sN$?!uw&?!uwU!uh&4!|1+4!#6&,!|16?!uj5!s%:7f6f7O2S1@Q!s%-!|-~!|-8!v91!|-P!v9,!ukM!ub0i2@3op0!~q~!~qK@!s1JS1AQ!s%'i2A1a!u2$A!u2$11281112221!#7C%!s-Q5!s-/5123!s-/!sN'612331!#8;+1!wT$!s1HO2Q15Q!#Ba$f0O2S1B!s4'1O2S1CO2O3f1!{O%Q1!s/%!#C7%!{b$1!#C?+6f1f2!s$:3!s$'!#BG~!#BGx1!#BG%3!#BG$Q17Q14f3O1f2O2!s4&4O1f3O2S1DQ!s%E!sX$5O1!#C+$EQ!s%-!#BK~!#BKsFQ1F!#BA8!yl/Q14f1O!yc$GQ1B!yf$!#BZ$2!yf70!w4&0f1!w4%!s4$!w2$O1S1HQ1H!tB0!#6d'!tB30!tB%IQ1G!tB%g0096S1J!t7$!sP-g00_gS1K!sV%LQ1IO2O2g00`ES1MQ!sW8`jS1N!t1$!s[$O!tF-2!s9%PO2O2pB0129f0O1Q!sp;aH!sm,QQ!s]3!#9G8i2B2z0!sL$Bf0O1g009PS1R!vq;g009oS1Sf1!z}+!s0$S!t{'TQ1T!vt@I!sx+S!x;'U!x8'!uL+L!sK-!wD&VO!|2$!ur/!vJ,!tM+W!vJ?QQ!sF3!v39!sF$2!sf%!#PL$!v'<>4S1Xf2!#58$Y!v0/Xf3f2O2S1ZO2S1[Q1[!v5JYO2S1\!v1$4!v18X!#Qo%2S1]!v3?!tG$^!v/B^!y<IC2b!sL%C!s+$=!tQ%!v=D?IS1_!v='`!v=/_!v='aO2S1bQ1b!v=J`O2S1c!v=>_!v=,d!v=?!tG$e!v=Be!yFL!v7Q@^S1f!v7'g!v7/f!v7'hO2S1iQ1i!v7JgO2S1j!v7>f!v7,k!v7?!tG$l!v7Bl!v7zB3S1m!v7'n!v7/m!v7'oO2S1pQ!#TC1!v7=nO2S1q!v7>m!v7,r!v7?!tG$s!v7Bs!v7zCHS1t!v7'u!v7/t!v7'vO2S1wQ1w!v7JuO2S1x!v7>t!v7,y!v7?!tG$z!v7Bz!v7w!#YE$!v2${!v2/7!v2'|O2S1}Q1}!v2J{O2S1~!v2>7!v2+20!v2?|O2S21!v2A!sF3!v2P2!yC>F2S22!v7&23!v7-22!v7&24O2S25Q25!v7I23O2S26!v7=22!v7,7!v7>!tG%8!v7B8!v7L5!s+$0!v7JGGS29!v7':!v7/9!v7';O2S2<Q2<!v7J:O2S2=!v7>9!v7,>!v7?!tG$?!v7B?!v7[2!#3e@H\S2@!v7'A!v7/@!v7'BO2S2CQ2C!v7JAO2S2D!v7>@!v7,E!v7?!tG$F!v7BF!v7L!#Fm$5!v7JJ1S2G!v7'H!v7/G!v7'IO2S2JQ2J!v7JHO2S2K!v7>G!v7,L!v7?!tG$M!v7BM!v7[!#:/AKFS2N!v7'O!v7/N!v7'PO2S2QQ2Q!v7JOO2S2R!v7>N!v7,S!v7?!tG$T!v7BTO!#6{YR!v7AL[S2U!v7'V!v7/U!v7'WO2S2XQ2X!v7JVO2S2Y!v7>U!v7,Z!v7?!tG$[!v7B[!yHR6!v71!v:?N0S2\f3!v<$3S2]!v</\f4!v>$3S2^O2S2_Q2_!v>J]O2S2`!v>$6!v>8\f!#:=$3O2S2a!v@?!tI$b!v@Bb!yQS!vF&!tS&g00OES2c!vMDP1S2d!vM,e!vM/d!vM,fO2S2gQ2g!vMJeO2S2h!vM>d!vM/i!vM?!tI$j!vMBj!vMX7!tS'Q!vHFQFS2k!vH,l!vH/k!vH,mO2S2nQ2n!vHJlO2S2o!vH>k!vH/p!vH?!tI$q!vHBq!vHag00R[S2r!vMDSGS2s!vM,t!vM/s!vM,uO2S2vQ2v!vMJtO2S2w!vM>s!vM/x!vM?!tI$y!vMBy!yoc!vHET\S2z!vH,!#K+-2z!vH,|O2S2}Q2!#K-I2{O2S2~!vH>z!vH-3!#K0>!tI$3!#K0A31!vHai2D1e!s[$D01!#nK$:!#nK'A120!s-R5!s-/512A!s-/!sN'612A!#nK%A120!#n&%!s1H!u4$:!v$%!#:4$!xL0!#m~&!xT%!#av%!xH$S!#kU&S32Q32!vF9!sP&2O1f1O2Q3!s%F!sX%!#lK&33Q!s%-!t3$!$'X~!$'Xl!{-&U!#kEH!vk$!uq,!|F&O2S34Q34!vz9!t0&!sp&!sh$O2!#jh$3!}G$8XS35Q12g00afS36p,1E!ww%7!tX,!s=&3O2f0O3!x|%!{w&37!t1%37Q1KO2g00c7S38Q37O1O6!u@'W!tT$WQ1LO2O3e!|^1!tk+4!uD%9Q1O!}6>39Q1Q!}6L!zt,!t>+WQ!#iu$!sF$;!sF%!#4e$!t1/]!sI+!#Y77!sQ/d!sQMk!sQMr!sQMy!sQL!#Y\$!sQ:2!sQ17!sQ+!#Ul7!sQ/>!sQ;2!tO4E!sQ+!#PH7!sQ/L!sQ;!uM5S!uM;R!sQ4Z!s|2!#H>4!zX56!zX%:Q!#Fl$!t7/!sj&!#B;4!tB+:Q!#C{$!s\47!s\Bp!s\Cr!s\7x!s\W30!s\A!#:K2!#{F&A120!s-R5!s-/512A!s-/!sN'612A!#6S%A120!#62%!s1H!u/$!#sv/!#:NBZQ17Q1Xf4!#9D$;!#5V$<Q3<!#:O=Z!#:K$<!s%E!t'%5f4O2S3=!t2%>Q!s%-!#:P5!$;l~!$;l^!#9F%\!#:P&!$6$$!#:P93;Q17Q3=!#:H,?Q3?!#:HE3;!#:D,Q!#:?&cYS3@!sI&!ve%A!s4'!wx$BO2S3C!t],!sS,!wA$DQ3A!#:`6C!#:`%CQ1KO2Q38Q3C!#:[-^!tg$^!#:[>3=O2S3E!#:WAE!#:W>1!#:WD^!#:W-2!#:W7E!#:WLE!#:WLE!#:WLE!#:WLE!#:WLE!#:WLE!#:WLE!#:WLE!#:WLE!#:WLE!#:WLE!#:WVXf7f6O!|&$F!#:YWF!#:YWF!#:YWF!#:YWF!#:Y~!#:Y~!#:Y6i2E2a!uA%E!s+$<!yO1!#:gBaQ17Q1_!#:g&G!#5m$HQ3H!#:g=a!#:g$H!s%E!t'%!#:g%I!t2%JQ!s%-!#:g~!#:gxc!#:gHGQ17Q3I!#:g,KQ3K!#:gFGO!#:g5d6S3LQ3AQ!#:Q$M!tG,3LQ!#:F;M!t$%3M!#:F+M!#:F-e!tF$e!#:F?IO2S3N!#:FAN!#:Fae!#:FDN!#:FLN!#:FLN!#:FLN!#:FLN!#:FLN!#:FLN!#:FLN!#:FLN!#:FLN!#:FLN!#:FLN!#:FV_!#:F+O!#:FWO!#:FWO!#:FWO!#:FWO!#My~!#My~!#My;!#:@WhQ17Q1f!#:@&P!#:@$QQ3Q!#:@=h!#:@$Q!s%E!t'%!#:@%R!t2%SQ!s%-!#:@~!#:@xj!#:@HPQ17Q3R!#:@,TQ3T!#:@FPO!#:@6SS3U!#:@+V!tG,3U!#:@<V!t$%3V!#:@+V!#:@-l!tF$l!#:@?RO2S3W!#:@AW!#:@al!#:@DW!#:@LW!#:@LW!#:@LW!#:@LW!#:@LW!#:@LW!#:@LW!#:@LW!#:@LW!#:@LW!#:@LW!#:@Vf!#:@+X!#:@WX!#:@WX!#:@WX!#:@WX!#:@~!#:@~!#:@poQ17Q1m!#:@&Y!#:@$ZQ3Z!#:@=o!#:@$Z!s%E!t'%!#:@%[!t2%\Q!s%-!#:@~!#:@xq!#:@HYQ17Q3[!#:@,]Q3]!#:@FYO!#:@5e0S3^!#:@+_!tG,3^!#:@<_!t$%3_!#:@+_!#:@-s!tF$s!#:@?[O2S3`!#:@A`!#:@as!#:@D`!#:@L`!#:@L`!#:@L`!#:@L`!#:@L`!#:@L`!#:@L`!#:@L`!#:@L`!#:@L`!#:@L`!#:@Vm!#:@+a!#:@Wa!#:@Wa!#:@Wa!#:@Wa!#:@~!#:@~!#:@pvQ17Q1t!#:@&b!#:@$cQ3c!#:@=v!#:@$c!s%E!t'%!#:@%d!t2%eQ!s%-!#:@~!#:@xx!#:@HbQ17Q3d!#:@,fQ3f!#:@FbO!#:@6NS3g!#:@+h!tG,3g!#:@<h!t$%3h!#:@+h!#:@-z!tF$z!#:@?dO2S3i!#:@Ai!#:@az!#:@Di!#:@Li!#:@Li!#:@Li!#:@Li!#:@Li!#:@Li!#:@Li!#:@Li!#:@Li!#:@Li!#:@Li!#:@Vt!#:@+j!#:@Wj!#:@Wj!#:@Wj!#:@Wj!#:@~!#:@~!#:@p|Q17!%K&$3O2S3k!#:@$lQ3l!#:@=|!#:@$l!s%E!t'%!#:@%m!t2%nQ!s%-!#:@~!#:@x~!#:@HkQ17Q3m!#:@,oQ3o!#:@FkO!#:@2!zo$!#:;&p!tB-5!#:;<p!s{%3p!#:;+p!#:;,21Q15!s+$!#:;=mO2S3q!#:;Aq!#:;`21!#:;Dq!#:;Lq!#:;Lq!#:;Lq!#:;Lq!#:;Lq!#:;Lq!#:;Lq!#:;Lq!#:;Lq!#:;Lq!#:;Lq!#:;V7!#:;+r!#:;Wr!#:;Wr!#:;Wr!#:;Wr!#:;~!#:;~!#:;M!s+%!#:;>24Q17Q22!#:;&s!#:;$tQ3t!#:;<24!#:;$t!s%E!t'%!#:;%u!t2%vQ!s%-!#:;=4!s-R!%T~~<!$V^'26!#:;HsQ17Q3u!#:;,wQ3w!#:;FsO!#:;33UQ3Ag00ekS3xQ1Ng00fHg00fmS3yO1O1S3z!x$%{O2S3|!te,!#tO%xQ3z!wD%}!#:h6|!tP%3|!#:h+|!#:h-8!up$8!#:h?uO2S3~!#:hA~!#:ha8!#:hD~!#:hL~!#:hL~!#:hL~!#:hL~!#:hL~!#:hL~!#:h->!s+$0!sQ=>!sQ;2!tO4!#:h2>!sQ=L!sQ;!uM5!#:hJ~!#:hU22!#:h'40!#:hV40!#:hV40!#:hV40!#:hV40!#:h~!#:h~!#:h;!#B1$A!zr1!#:hB;Q17Q29!#:h%4!$jG$42Q4!$jG=2;f1O2Q4!s%F!t'%!#:h$43!t2%4Q!s%-!#:h~!#:hx=!#:hG41Q17Q43!#:h+45Q45!#:hE4!$j<-!#a?'gRS46Q3AQ3{O2S4!$j7,46Q3DQ!#:@74!$j7%47!#:@'4!$j2-2?!uH$?!#:@>4!wz$8!#:@@48!#:@a?!#:@C48!#:@K48!#:@K48!#:@K48!#:@K48!#:@K48!#:@K48!#:@K48!#:@K48!#:@K48!#:@K48!#:@K48!#:@V9!#:@+9!#:@W9!#:@W9!#:@W9!#:@W9!#:@~!#:@~!#:@J!yL+!#:@?BQ17Q2@!#:@&:!#:@$;Q4;!#:@=B!#:@$;!s%E!t'%!#:@%<!t2%=Q!s%-!#:@~!#:@xD!#:@H:Q17Q4<!#:@,>Q4>!#:@F:O!#:@6oS4?Q3BQ3}O2S4@!tG,4?Q3A!#Md%4O2!#:G6@!t/%4@!#:G+@!#:G-F!uO$F!#:G?<O2S4A!#:GAA!#:GaF!#:GDA!#:GLA!#:GLA!#:GLA!#:GLA!#:GLA!#:GLA!#:GLA!#:GLA!#:GLA!#:GLA!#:GLA!#:GV@!#:G+B!#:GWB!#:GWB!#:GWB!#:GWB!#:G~!#:G~!#:G;A!s+$!#hA1!#:GBIQ17Q2G!#:G&C!#:G$DQ4D!#:G=I!#:G$D!s%E!t'%!#:G%!$yr$4FQ!s%-!#:G~!#:GxK!#:GHCQ17Q4!%~',4GQ4G!#:GFCO!#:G5hOS4Hf3!#td$4I!tF,4Hf4!#tc84I!s~%4I!#:>+I!#:>-M!uF$M!#:>?EO2S4J!#:>AJ!#:>aM!#:>DJ!#:>LJ!#:>LJ!#:>LJ!#:>LJ!#:>LJ!#:>LJ!#:>LJ!#:>LJ!#:>LJ!#:>LJ!#:>LJ!#:>VG!#:>+K!#:>WK!#:>WK!#:>WK!#:>WK!#:>~!#:>~!#:>J0!s%'!#:>?PQ17Q2N!#:>&L!#:>$MQ4M!#:>=P!#:>$M!s%E!t'%!#:>%N!t2%OQ!s%-!#:>=!$/x~!$/x\2R!#:>HLQ17Q4N!#:>,PQ4P!#:>FLO!#:>536S4Q!s1%idS4R!$00&Q1NQ3yO1Q1Kn010!s#$!vn$S4S!tk,!sa$Q4R!$0O&!s\<!#;'4S!tk%4S!#;'+S!#;'-T!v3$T!#;'?NO2S4T!#;'AT!#;'aT!#;'DT!#;'LT!#;'LT!#;'LT!#;'LT!#;'LT!#;'LT!$0hK4T!$0hK4T!$0hK4T!$0hK4T!#;'LT!#;'VN!#;'+U!#;'WU!#;'WU!#;'WU!#;'WU!$0h~!$0h~!$0hJ!xK+!#;'?WQ17Q2U!#;'&V!#;'$WQ4W!#;'=W!#;'$W!s%E!t'%!#;'%X!t2%YQ!s%-!#NCm!#;'B!sN$!&[o]!#8<$2Y!#;'HVQ17Q4X!#;',ZQ4Z!#;'FVO!#;'5jAS4[p,1E!#NG$3S4\!tJ,!s@&4Q3AO3!#:F4\!t-%4\!#:F+\!#:F-[!uN$[!#:F?XO2S4]!#:FA]!#:Fa[!#:FD]!#:FL]!#:FL]!#:FL]!#:FL]!#:FL]!#:FL]!#:FL]!#:FL]!#:FL]!#:FL]!#:FL]!#:F4?!#4y3!zT22U!#:F+^!#:F:?!#9h>^!#:FW^!#:FW^!#:FW^!#NK~!#NK~!#NKA!#?k4!#:IB^Q17Q2\f5f4f3O3S4_!#:K$`Q4`!#:K=^!#:K$`!s%E!t,%6f5f4O3S4a!#:M$bQ!s%-!#NR~!#NR6!&l']!#8C$2`!#:M&6!vh$!#:M:_Q17Q4a!#:M,cQ4c!#:MF_O!#:M5kSS4d!#:3'Q3BO4S4e!tM,!sC&!$W]&4!#:S4e!t4%4e!#:S+e!#:S-b!uT$b!#:S?aO2S4f!#:SAf!#:Sab!#:SDf!#:SLf!#:SLf!#:SLf!#:SLf!#:SLf!#:SLf!#:SLf!#:SLf!#:SLf!#:SLf!#:SLf!#:SV\f8f7f6O3O2S4g!#:UWg!#:UWg!#:UWg!#:UWg!#Mu~!#Mu~!#MuB!s+$!#RZ6!#:]BfQ17Q2d!#:]+h!#:]$iQ4i!#:]=f!#:]$i!s%E!t,%!#:]'j!#:]$kQ!s%-!#b1~!#b1I!&|wJ!#:]%h!#:]HhQ17Q4j!#:],lQ4l!#:]Fh!#:]6leS4m!#:Y'3S4n!tI,4m!#:U'!#N&5n!#:U%n!#:U+n!#:U-j!uL$j!#:U?jO2S4o!#:UAo!#:Uaj!#:UDo!#:ULo!#:ULo!#:ULo!#:ULo!#:ULo!#:ULo!#:ULo!#:ULo!#:ULo!#:ULo!#:ULo!#aJVd!#:U-p!#aLWp!#:U:@!s\Bp!s\Cr!s\7x!s\W!#:U9@!#:U~!#:U~!#:U-7!#:UUmQ17Q2k!#:U+q!#:U$rQ4r!#:U=m!#:U$r!s%E!t,%!#:U's!#:U$tQ!s%-!#:U~!#:Uxo!#:UHqQ17Q4s!#:U,uQ4u!#:UFq!#:U6n8S4v!#:U-w!tI,4v!#:U>w!#:U%w!#:U+w!#:U-q!uL$q!#:U?sO2S4x!#:UAx!#:Uaq!#:UDx!#:ULx!#:ULx!#:ULx!#:ULx!#:ULx!#:ULx!#:ULx!#:ULx!#:ULx!#:ULx!#:ULx!#:UVk!#:U-y!#:UWy!#:UWy!#:UWy!#:UWy!#:U~!#:U~!#:UR!uq+!#:UBuQ17Q2s!#:U+!$yp$4{Q4{!#:U=u!#:U${!s%E!t,%!#:U'|!#:U$}Q!s%-!#:U~!#:Uxw!#:UHzQ17Q4|!#:U,~Q4~!#:UFz!#:U6oLS50!#:U,51!tI,50!#:U=51!t+%51!#:U'51!#:U-y!uL$y!#:U?|O2S52!#:U@52!#:Uay!#:UC52!#:UK52!#:UK52!#:UK52!#:UK52!#:UK52!#:UK52!#:UK52!#:UK52!#:UK52!#:UK52!#:UK52!#:UVs!#:U,53!#:UV53!#:UV53!#:UV53!#:UV53!#:U~!#:U~!#:U{|Q17Q2z!#:U'54f2O2S55Q55!#:U=!%M^$!sL$!s%B!t,%!#:U&56f!yw$7Q!s%-!#:U~!#:Ux~!#:UG54Q17Q56!#:U+58Q58!#:UE54!#:U510^S59!#:U-:!tI,59!#:U>:!#:U%:!#:U+:!#:U,31Q15!s+$!#:U<56O2S5;!#:UA;!#:U`3!%MiD5;!#:UL;!#:UL;!#:UL;!#:UL;!#:UL;!#:UL;!#:UL;!#:UL;!#:UL;!#:UL;!#:UL;!#:UVz!#:U-<!#:UW<!#:UW<!#:UW<!#:UW<!#:U~!#:U~!#:UP!u;3!'#S~!'#Sa!#8?/g0121!zh%!#7l%C!#8n%e!uW$!ui%Ao").
Qed.

Lemma shl_mod_shr : forall a j k, 0 <= j <= k -> k <= 64 ->
  (a * 2 ^ j) mod 2 ^ 64 / 2 ^ k = (a mod 2 ^ (64 - j)) / 2 ^ (k - j).
Proof.
  intros a j k Hjk Hk.
  replace (2 ^ 64) with (2 ^ (64 - j) * 2 ^ j)
    by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
  rewrite Z.mul_mod_distr_r by (try apply Z.pow_nonzero; lia).
  replace (2 ^ k) with (2 ^ j * 2 ^ (k - j))
    by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
  rewrite <- Z.div_div by (try apply Z.pow_pos_nonneg; try apply Z.pow_nonneg; lia).
  rewrite Z.div_mul by (apply Z.pow_nonzero; lia). reflexivity.
Qed.

Lemma shl_lit_div : forall x z j k, 0 <= j <= k -> z mod 2 ^ j = 0 ->
  (x * 2 ^ j + z) / 2 ^ k = (x + z / 2 ^ j) / 2 ^ (k - j).
Proof.
  intros x z j k Hjk Hz.
  assert (Hc : z = z / 2 ^ j * 2 ^ j).
  { pose proof (Z.div_mod z (2 ^ j) ltac:(apply Z.pow_nonzero; lia)). lia. }
  rewrite Hc at 1. rewrite <- Z.mul_add_distr_r.
  replace (2 ^ k) with (2 ^ j * 2 ^ (k - j)) by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
  rewrite <- Z.div_div by (try apply Z.pow_pos_nonneg; try apply Z.pow_nonzero; lia).
  rewrite Z.div_mul by (apply Z.pow_nonzero; lia). reflexivity.
Qed.

Lemma shl_lit_mod_shr : forall x z j k, 0 <= j <= k -> k <= 64 -> z mod 2 ^ j = 0 ->
  (x * 2 ^ j + z) mod 2 ^ 64 / 2 ^ k = ((x + z / 2 ^ j) mod 2 ^ (64 - j)) / 2 ^ (k - j).
Proof.
  intros x z j k Hjk Hk Hz.
  assert (Hc : z = z / 2 ^ j * 2 ^ j).
  { pose proof (Z.div_mod z (2 ^ j) ltac:(apply Z.pow_nonzero; lia)). lia. }
  rewrite Hc at 1. rewrite <- Z.mul_add_distr_r. apply shl_mod_shr; lia.
Qed.

Lemma mkShr_ed : forall a k, 0 <= k -> ed E (mkShr a k) = ed E a / 2 ^ k.
Proof.
  intros a k Hk. unfold mkShr.
  destruct (Z.eqb_spec k 0) as [->|Hk0]; [rewrite Z.pow_0_r, Z.div_1_r; reflexivity|].
  destruct a as [z|n|a1 a2|a1 a2|a1 a2|a1 a2|a1 a2|a1 a2|a' j|a' j|j a'|j a'|a1 a2|f a1|f a1 a2|o a1 a2|o a1 a2|o a1 a2|o a1 a2];
    try reflexivity.
  -
    destruct a1 as [| |? ?|? ?|? ?|? ?|? ?|? ?|a'' j|? ?|? ?|? ?|? ?|? ?|? ? ?|? ? ?|? ? ?|? ? ?|? ? ?]; try reflexivity.
    destruct a2 as [c| |? ?|? ?|? ?|? ?|? ?|? ?|? ?|? ?|? ?|? ?|? ?|? ?|? ? ?|? ? ?|? ? ?|? ? ?|? ? ?]; try reflexivity.
    destruct (Z.leb_spec 0 j); cbn [andb]; [|reflexivity].
    destruct (Z.leb_spec j k); cbn [andb]; [|reflexivity].
    destruct (Z.eqb_spec (c mod 2 ^ j) 0) as [Hz|]; cbn [andb]; [|reflexivity].
    cbn [ed]. rewrite (shl_lit_div _ c j k) by lia.
    destruct (Z.eqb_spec j k) as [<-|].
    + rewrite mkAdd_ed. cbn [ed]. rewrite Z.sub_diag, Z.pow_0_r, Z.div_1_r. reflexivity.
    + cbn [ed]. rewrite mkAdd_ed. reflexivity.
  - cbn [ed].
    destruct (Z.leb_spec 0 j); cbn [andb].
    + destruct (Z.leb_spec j k); cbn [andb].
      * destruct (Z.eqb_spec j k) as [->|].
        -- rewrite Z.div_mul by (apply Z.pow_nonzero; lia). reflexivity.
        -- cbn [ed]. replace (2 ^ k) with (2 ^ j * 2 ^ (k - j))
             by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
           rewrite <- Z.div_div, Z.div_mul by (try apply Z.pow_pos_nonneg; try apply Z.pow_nonzero; lia).
           reflexivity.
      * destruct (Z.leb_spec 0 k); cbn [andb]; [|lia].
        destruct (Z.leb_spec k j); cbn [andb ed]; [|lia].
        rewrite mkShl_ed by lia.
        replace (2 ^ j) with (2 ^ (j - k) * 2 ^ k)
          by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
        rewrite Z.mul_assoc, Z.div_mul by (apply Z.pow_nonzero; lia). reflexivity.
    + destruct (Z.leb_spec 0 k); cbn [andb]; [|lia].
      destruct (Z.leb_spec k j); cbn [andb ed]; [lia|reflexivity].
  - cbn [ed]. destruct (Z.leb_spec 0 j); cbn [ed]; [|reflexivity].
    rewrite Z.pow_add_r, Z.div_div by (try apply Z.pow_pos_nonneg; try apply Z.pow_nonzero; lia).
    reflexivity.
  - destruct j; try reflexivity. destruct p; try reflexivity.
    destruct p; try reflexivity. destruct p; try reflexivity. destruct p; try reflexivity.
    destruct p; try reflexivity. destruct p; try reflexivity. destruct p; try reflexivity.
    destruct a' as [| |a1 a2|? ?|? ?|? ?|? ?|? ?|a'' j|? ?|? ?|? ?|? ?|? ?|? ? ?|? ? ?|? ? ?|? ? ?|? ? ?];
      try reflexivity.
    +
      destruct a1 as [| |? ?|? ?|? ?|? ?|? ?|? ?|a'' j|? ?|? ?|? ?|? ?|? ?|? ? ?|? ? ?|? ? ?|? ? ?|? ? ?]; try reflexivity.
      destruct a2 as [c| |? ?|? ?|? ?|? ?|? ?|? ?|? ?|? ?|? ?|? ?|? ?|? ?|? ? ?|? ? ?|? ? ?|? ? ?|? ? ?]; try reflexivity.
      destruct (Z.leb_spec 0 j); cbn [andb]; [|reflexivity].
      destruct (Z.leb_spec j k); cbn [andb]; [|reflexivity].
      destruct (Z.leb_spec k 64); cbn [andb]; [|reflexivity].
      destruct (Z.eqb_spec (c mod 2 ^ j) 0) as [Hz|]; cbn [andb]; [|reflexivity].
      cbn [ed]. rewrite (shl_lit_mod_shr _ c j k) by lia.
      destruct (Z.eqb_spec j k) as [<-|].
      * rewrite mkZx_ed, mkAdd_ed. cbn [ed]. rewrite Z.sub_diag, Z.pow_0_r, Z.div_1_r. reflexivity.
      * cbn [ed]. rewrite mkZx_ed, mkAdd_ed. reflexivity.
    + destruct (Z.leb_spec 0 j); cbn [andb]; [|reflexivity].
      destruct (Z.leb_spec j k); cbn [andb]; [|reflexivity].
      destruct (Z.leb_spec k 64); cbn [andb]; [|reflexivity].
      cbn [ed]. rewrite shl_mod_shr by lia.
      destruct (Z.eqb_spec j k) as [<-|].
      * rewrite mkZx_ed. rewrite Z.sub_diag, Z.pow_0_r, Z.div_1_r. reflexivity.
      * cbn [ed]. rewrite mkZx_ed. reflexivity.
Qed.

Lemma mkLtb_ed : forall a b, ed E (mkLtb a b) = (if ed E a <? ed E b then 1 else 0).
Proof. ltac2:(KReplay.run1z (kr_t_SymEx2Expr ()) [] "#'\kp%1p%2p'2g0000S10Q!s%$g002\S11g005MS12g00^8S13p,1E!sH%f!sP&f2g005kS14g0036S15Q!sU$idS16f1f0O2g00`jS17g00fmS18O1g00_gS19n010!s#$20000!s>$KFS1:f2f3O2S1;Q1:f3f4O2S1<Q!s%E:f4f5O2S1=Q!s%-i201bi211yi221ni232a0i242b0i251ki261fi272opn011!tZ$C101211012220123124!s-R5!s-/5123!s-/!sN'61233!s-&12430127!s1JQ1:f1f2O2Q1;!s%F!vH0i281ai291x!ug$8!ug$1129!ug~!ugdO2Q!ys$Q16Q!zH%f0O2S1>!s4'1O2S1?O2Q17Q18O1Q!yw43f1!sg$0Q1!s/%!{724!t0+f2f0!sp?1Q1:Q14f2O1f1O2!s4&3O!wX$S1@Q!s%E!sX$4O1!{Q%AQ!s%-!zE~!zEs!w\5Q14f1O!v3$>!wSA2!#31$96S1B!si$!so52O!xD$C!s9-0!s9%D!t&?2i2:2z0pB012:f!#3`$9PS1EQ!t83!t$'g009oS1F!t,'G!t,@!t#$2f!xv$!#5_$!u7;4!su%H!t5,>4S1I!#5p$O2S1J!u>B;2b!t=%;i2<2b1!s2$<!sf%!tK:!t;-?IS1K!t;,L!uLE;!t/Q@^S1M!t/,N!t/tB3S1O!t/,P!t/tCHS1Q!t/,R!t/tD]S1S!t/,T!t/W2!t/?F2S1U!t/,V!t/E5!s+$0!t/KGGS1W!t/,X!t/T2!vABH\S1Y!t/,Z!t/E!~:%5!t/KJ1S1[!t/,\!t/T!xS@!#<z$!t&&]!xNTE!u3BL[S1^!t/,_!u3K6!t/1!#4T=6!#4T$`!tB,N0S1af2!sh$3O2S1b!uML!tJ&!sb&g00OES1c!tQ:!tA-P1S1d!tA/e!tAQ7!sb'Q!t<GQFS1f!t</g!t<Zg00R[S1h!tAESGS1i!tA/j!uW\!t<FT\S1k!t</l!t<Zi2=1ei2>1zn0112=01!#?~$>!#?~'8120!s-R5!s-/5128!s-/!sN'6128!#?~%8120!#?]%!s1H!u9$>!#=8$!{e%!#Cx/:Q1Ff1O!|b&!{y5F!#@QM!|e;F!#@L&mQ!#@<A!t{2!su2mQ!#?tAi2?2n!uh%?!#?zDF!#?z&nQ!#?cA!y%/!#5^?nQ!#?@jnQ!#?%jnQ!#>jjnQ!#>SjnQ!#><jnQ!#=}jnQ!#=fjnQ!#=OjnQ!#=8jnQ!#<~jnQ!#<gtF!#<g&oQ!#<N[!#;3<oQ!#<0uoQ!#;o[!#:T<oQ!#;QuoQ!#;8[!#;-%0!#;-~!#;-n!#Q@/!#;15If2!#Xl$p!#;6:pO!#;2D4!sZ$!{09If3f2!#Eu$q!#;4`qQ!#T&iIf5f4!ta%r!#;0kr!#;0kr!#;0kr!#;0kr!#;0kr!#;0kr!#;0kr!#;0kr!#;0kr!#;0kr!#;0kr!#;0uIf7f6!}C%s!#;2vs!#;2vs!#;2vs!#;2vs!#;2~!#;2~!#;2Oi2@2a!uA%@i2A2a!#d;$A!{~1!#;F5K!#;F&t!#;F:tO!#;F`K!#;F+u!#;F`u!#;FjK!#;F+v!#;Fkv!#;Fkv!#;Fkv!#;Fkv!#;Fkv!#;Fkv!#;Fkv!#;Fkv!#;Fkv!#;Fkv!#;Fkv!#;FuK!#;F+w!#;Fvw!#;Fvw!#;Fvw!#;Fvw!#OR~!#OR~!#ORT@!s+$!#;:DM!#;:&x!#;::xO!#;:`M!#;:+y!#;:`y!#;:jM!#;:+z!#;:kz!#;:kz!#;:kz!#;:kz!#;:kz!#;:kz!#;:kz!#;:kz!#;:kz!#;:kz!#;:kz!#;:uM!#;:+{!#;:v{!#;:v{!#;:v{!#;:v{!#;:~!#;:~!#;:|O!#;:&|!#;::|O!#;:`O!#;:+}!#;:`}!#;:jO!#;:+~!#;:k~!#;:k~!#;:k~!#;:k~!#;:k~!#;:k~!#;:k~!#;:k~!#;:k~!#;:k~!#;:k~!#;:uO!#;:'20!#;:u20!#;:u20!#;:u20!#;:u20!#;:~!#;:~!#;:|Q!#;:%21!#;:92!$46F!#;:>Q!#;:'22!#;:_22!#;:jQ!#;:'23!#;:j23!#;:j23!#;:j23!#;:j23!#;:j23!#;:j23!#;:j23!#;:j23!#;:j23!#;:j23!#;:j23!#;:uQ!#;:+4!#;:v4!#;:v4!#;:v4!#;:v4!#;:~!#;:~!#;:|S!#;:&5!#;::5O!#;:`S!#;:+6!#;:`6!#;:jS!#;:+7!#;:k7!#;:k7!#;:k7!#;:k7!#;:k7!#;:k7!#;:k7!#;:k7!#;:k7!#;:k7!#;:k7!#;:uS!#;:+8!#;:v8!#;:v8!#;:v8!#;:v8!#;:~!#;:~!#;:f!s+%!#;:2U!#;:&9!#;::9O!#;:`U!#;:+:!#;:`:!#;:jU!#;:+;!#;:k;!#;:k;!#;:k;!#;:k;!#;:k;!#;:k;!#;:Bi2B2k!{v%B!s+$0!svC!#;@E!sp22!uZ:!#;@KB!spC\!spT!w>;!#;@i;!#;@uU!#;@+<!#;@v<!#;@v<!#;@v<!#;@v<!#;@~!#;@~!#;@T!#Ep$8!~H1!#;@5W!#;@&=!#;@:=O!#;@`W!#;@+>!#;@`>!#;@jW!#;@+?!#;@k?!#;@k?!#;@k?!#;@k?!#;@k?!#;@k?!#OTG!#;:F?!#;:k?!#;:k?!#;:k?!#;:k?!#;:uW!#;:+@!#;:v@!#;:v@!#;:v@!#;:v@!#;:~!#;:~!#;:c!{u+!#;:2Y!#;:&A!#;::AO!#;:`Y!#;:+B!#;:`B!#;:jY!#;:+C!#;:kC!#;:kC!#;:kC!#;:kC!#;:kC!#;:kC!#;:kC!#;:kC!#;:kC!#;:kC!#;:kC!#;:uY!#;:+D!#;:vD!#;:vD!#;:vD!#;:vD!#;:~!#;:~!#;:T8!s+$!#mN1!#;:5[!#;:&E!#;::EO!#;:`[!#;:+F!#;:`F!#;:j[!#;:+G!#;:kG!#;:kG!#;:kG!#;:kG!#;:kG!#;:kG!#;:kG!#;:kG!#;:kG!#;:kG!#;:kG!#;:u[!#;:+H!#;:vH!#;:vH!#;:vH!#;:vH!#;:~!#;:~!#;:c0!s%'!#;:2:!#;:&I!#;::IO!#;:`:!#;:+J!#;:`J!#;:j:!#;:+K!#;:kK!#;:kK!#;:kK!#;:kK!#;:kK!#;:kK!$48kK!$48kK!$48kK!$48kK!#;:kK!#;:u:!#;:+L!#;:vL!#;:vL!#;:vL!#;:vL!$48~!$48~!$48c!z6+!#;:2^!#;:&M!#;::MO!#;:`^!#;:+N!#;:`N!#;:j^!#;:+O!#;:kO!#;:kO!#;:kO!#;:kO!#;:kO!#;:kO!#;:kO!#;:kO!#;:kO!#;:kO!#;:kO!#;:Hi2C2f!th%C!#403!}I;!#;@'P!#;@SC!#:CDP!#;@vP!#;@vP!#;@vP!#OT~!#OT~!#OTZ!#BP4!#;C5af3f2f1O3S2Q!#;E:QO!#;ED6!sZ$!{?9af4f3f2O3O2S2R!#;G`R!#;Gjaf6f5f4!tc%S!#;IkS!#;IkS!#;IkS!#;IkS!#;IkS!#;IkS!#;IkS!#;IkS!#;IkS!#;IkS!#;IkS!#O]M!#;CJaf8f7f6!}E%T!#;EvT!#;EvT!#;EvT!#;EvT!#O_~!#O_~!#O_[!s+$!#Uh6!#;M5d!#;M+U!#;M:UO!#;M`d!#;M-V!#;M`V!#;Mjd!#;M-W!#;MkW!#;MkW!#;MkW!#;MkW!#;MkW!#;MkW!#;MkW!#;MkW!#;MkW!#;MkW!#;MkW!#d+ud!#;M-X!#d-vX!#;MNi2D3op!u9%D!t&H!#;TQD!#:WDX!#;TS!s{Il!s{Z!#;T~!#;T~B!#@`9!#;T5f!#;T+Y!#;T:YO!#;T`f!#;T-Z!#;T`Z!#;Tjf!#;T-[!#;Tk[!#;Tk[!#;Tk[!#;Tk[!#;Tk[!#;Tk[!#;Tk[!#;Tk[!#;Tk[!#;Tk[!#;Tk[!#;Tuf!#;T-\!#;Tv\!#O{SD!s{H!#;Mt\!#;Mv\!#;M~!#;M~!#;Mk!v8+!#;M5i!#;M+]!#;M:!|L$!#;M]i!#;M-^!#;M`^!#;Mji!#;M-_!#;Mk_!#;Mk_!#;Mk_!#;Mk_!#;Mk_!#;Mk_!#;Mk_!#;Mk_!#;Mk_!#;Mk_!#;Mk_!#;Mui!#;M-`!#;Mv`!#;Mv`!#;Mv`!#;Mv`!#;M~!#;M~!#;M~!#;M'k!#;M+a!#;M:aO!#;M`k!#;M-b!#;M`b!#;Mjk!#;M-c!#;Mkc!#;Mkc!#;Mkc!#;Mkc!#;Mkc!#;Mkc!#;Mkc!#;Mkc!#;Mkc!#;Mkc!#;Mkc!#;Muk!#;M-d!#;Mvd!#;Mvd!#;Mvd!#;Mvd!#;M~!#;M~!#;Mi!u;&1!'T'$>1112221!tC&!s-Q5!s-/!u3$!s--!sN'!u;$1!u;,1!t},!s1C!#=</g013!'Js'!|F-?!#=%Be!uv$!v0%8o").
Qed.

End Smart.


Section Sem.
Variables (vb fb : bounds).

Definition sem_alu (op : aluop) (a b : expr) : expr :=
  match op with
  | ALU_ADD => mkAdd a b
  | ALU_SUB => mkSub a b
  | ALU_AND => mkAnd vb fb a b
  | ALU_OR => mkOr a b
  | ALU_XOR => mkXor a b
  | ALU_SLL => match b with
               | ELit k => mkShl a (k mod 64)
               | _ => EOpq ALU_SLL a b end
  | ALU_SRL => match b with
               | ELit k => mkShr vb fb (mkZx vb fb 64 a) (k mod 64)
               | _ => EOpq ALU_SRL a b end
  | ALU_SRA => match b with
               | ELit k => mkShr vb fb (mkSx vb fb 64 a) (k mod 64)
               | _ => EOpq ALU_SRA a b end
  | ALU_SLT => mkLtb (mkSx vb fb 64 a) (mkSx vb fb 64 b)
  | ALU_SLTU => mkLtb (mkZx vb fb 64 a) (mkZx vb fb 64 b)
  end.

Definition sem_aluw (op : aluop) (a b : expr) : expr :=
  match op with
  | ALU_ADD => mkSx vb fb 32 (mkAdd a b)
  | ALU_SUB => mkSx vb fb 32 (mkSub a b)
  | ALU_SLL => match b with
               | ELit k => mkSx vb fb 32 (mkShl a (k mod 32))
               | _ => EOpqw ALU_SLL a b end
  | ALU_SRL => match b with
               | ELit k => mkSx vb fb 32 (mkShr vb fb (mkZx vb fb 32 a) (k mod 32))
               | _ => EOpqw ALU_SRL a b end
  | ALU_SRA => match b with
               | ELit k => mkSx vb fb 32 (mkShr vb fb (mkSx vb fb 32 a) (k mod 32))
               | _ => EOpqw ALU_SRA a b end
  | _ => EOpqw op a b
  end.

Definition sem_md (op : mulop) (a b : expr) : expr :=
  match op with
  | M_MUL => mkMul a b
  | M_MULHU => mkShr vb fb (mkMul (mkZx vb fb 64 a) (mkZx vb fb 64 b)) 64
  | M_MULH => mkShr vb fb (mkMul (mkSx vb fb 64 a) (mkSx vb fb 64 b)) 64
  | M_MULHSU => mkShr vb fb (mkMul (mkSx vb fb 64 a) (mkZx vb fb 64 b)) 64
  | _ => EMdq op a b
  end.

Definition sem_mdw (op : mulop) (a b : expr) : expr :=
  match op with
  | M_MUL => mkSx vb fb 32 (mkMul a b)
  | _ => EMdqw op a b
  end.

Context (E : venv) (Hv : vars_ok E vb) (Hf : funs_ok E fb).

Local Ltac smart :=
  repeat first [ rewrite (mkAdd_ed E) | rewrite (mkSub_ed E) | rewrite (mkMul_ed E)
               | rewrite (mkLtb_ed E) | rewrite (mkOr_ed E) | rewrite (mkXor_ed E)
               | rewrite (mkAnd_ed vb fb E Hv Hf) | rewrite (mkZx_ed vb fb E Hv Hf)
               | rewrite (mkSx_ed vb fb E Hv Hf) ].

Lemma sem_alu_sound : forall op a b,
  zw (ed E (sem_alu op a b)) = alu64 op (zw (ed E a)) (zw (ed E b)).
Proof.
  intros op a b. destruct op; cbn [sem_alu].
  - smart. symmetry. apply zw_add.
  - smart. symmetry. apply zw_sub.
  - destruct b; try (symmetry; apply zw_opq).
    pose proof (Z.mod_pos_bound z 64 ltac:(lia)).
    rewrite (mkShl_ed E) by lia. cbn [ed]. symmetry. apply zw_sll.
  - smart. symmetry. apply zw_slt.
  - smart. symmetry. apply zw_sltu.
  - smart. symmetry. apply zw_xor.
  - destruct b; try (symmetry; apply zw_opq).
    pose proof (Z.mod_pos_bound z 64 ltac:(lia)).
    rewrite (mkShr_ed vb fb E Hv Hf) by lia. smart. cbn [ed]. symmetry. apply zw_srl.
  - destruct b; try (symmetry; apply zw_opq).
    pose proof (Z.mod_pos_bound z 64 ltac:(lia)).
    rewrite (mkShr_ed vb fb E Hv Hf) by lia. smart. cbn [ed]. symmetry. apply zw_sra.
  - smart. symmetry. apply zw_or.
  - smart. symmetry. apply zw_and.
Qed.

Lemma sem_aluw_sound : forall op a b,
  zw (ed E (sem_aluw op a b)) = sext 64 (alu32 op (low32 (zw (ed E a))) (low32 (zw (ed E b)))).
Proof.
  ltac2:(KReplay.run1z (kr_t_SymEx2Expr ()) [] "#$\Yp%1p%2p%3p'2g00OES10g0000S11Q11Q!s4$2\S12g014eg015HS13g00fHS14Q!s%1g00fmS15O1!s$'S16!s,%7O1S18g015fS19g00^8S1:p,1Eg0177S1;f0f2f1O3O2O1g018RS1<Q13Q16O1S1=Q17g019=S1>f0g019eS1?Q19Q!sl%f2O2!t8%@Q!s>01O2S1A!sA%BO3O3O3f2g008XS1Cg005MS1Dg00hOS1Eg00`jS1F!tC&GQ!tq+:Mf1f0O2S1HO2S1IO2Q1DQ12Q18Q19f0O1Q1<Q!tu$Q1>g01;aS1JQ1@Q!tD%S1KO3i201zpB0120Q1CQ!tF$cYS1LQ1A!t~'!t2$MO2S1N!t0/Q1EQ1Gf0O2O1S1OQ1KO3!sp%g01<MS1P!sN$!tQ,Q1JQ1B!v&'M!uw%Q!tY%R!sw+Q1N!w6&<i!tS$MO2O4Q1Ig01>?!v_%f0O3O6!v%,?VS1Sp,2vbp,2fb!sl$HO4O2g01@iS1T!sB,p,1Ep,2Hvp,2Hf!sP&7O6!uM-!s|$Q1;Q1J!t9&2O1Q1RO3e!vB%!tw'!tM'B?!wP'UO2S1V!wPDCSS1W!wP/X!vY'!wK+d6!us'S1Y!su-OQ!sS/!w%5W!w%$!vt&Z!vt-Y!vt&D?!vt/Vg01EU!vt6Q!vo4UO4O2Q!vjBU!vj<W!vj/Z!vj$1!sO51Q11f0!tK3g01FlS1[f3g00goS1\f0Q1GO2S1]O2O4g00QFS1^g01H@S1_f3f1O3Q1^Q1_f4f2O3S1`Q!s%E!sV$5f!vZ$aQ!s%-i211bi221ki231ni242a0i252b0i261fi273op0n01121000C101221012320124125!s-R2!s-/2124!s-/!sN'61243!s-&12530127!s1J!wN%!yP/_!zO$Q!#4?%0!zE$1HlS1b!w3$g01ISS1cg01J3S1d!yc$J_S1eQ!s3&K?Q1D!s0%]S1f!s3'L;S1gg01L_S1h!s;'MJS1ig01MiS1jQ1jg01NIS1kg01NiS1l!tL%OTS1m!{v%_gS1nO2S1og01P7Q!s>$!xr$O4g01P^S1pO7g01Q>Q!t5&Q1kO2S1qg01Q`f0f2g0096g0036S1rg004mS1sO2!zD$rg01RRf0f2O2Q1sO3dg01S>!t3$nf1O3O4S1ti284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:g01S]S1uQ1n!zm&vf0i2;7__arith!sL$;O3S1wg007@S1xg01T9S1y!sY$]O2Q1uQ1]!u_%2S1z!#405Q1[f4Q1\f1!t3&{O2S1|O2S1}!#49@!xc$!#:9-5O2S1~O1O1S20!sA0g005kS21f2O1!#:v%22O3O3S23!#4k4SS24!sz'4O2S25g00ekS26Q1FQ14Q!#=$$S27Q!t|$28O2S29!#5>/!s~/!#5>4!u/'2!so&:!s6%f!#=z$2;O3O3!#5T+29O2O1S2<g01TUQ25f1!#5V$!t;$2<!t&3!su'!w$'21!t#$!un&=!|2%eQ1}g01Uk!u]%Q1{g01WB!wM&Q!x2$f1O2S2>!s3%!s>-Q1\f3!wu%2?O2pB1000!s+%g01X3f2!sC$g01XT!tt$D!x^$nO3S2@O!#67$Df3Q1LQ24!}T$0gRS2A!s{&O2Q2?O2O3!sy%Q1b!s?&Q1vQ1x!tR,4!tR&B!z$%2B!se&!tY,m!sJ&!zG$!tQ$2!sh$!s4%\f5!sh&C!uQ%2C!sI$!sh-YT!sJ&Q2@!uA&2Af6!s{&n!tr'g01Z:!s='!sP+1\f7!s9$f7!uC+2A!s:&!sG&8!s3,!uP&f0O2S2DQ1u!#8v%Q2>f8!sB&!~?$u!v-+DQ1cQ1dO1Q!#4x+Z`Q1Df1O2Q!#4u+[!#3^,iQ1j!s%$kQ1g!s=9l!t$$og01[bg01\I!s6$5!z4%pO7S2Eg01\lQ1jO1Q2EO8Q1qQ1!#3?$8!#3T$!#3K$i2<4__x1!{r$<!v]$DQ2>!yI+12<f0f5f!w:$212;i2=2H5!sU$=i2>1H!s1$>!#@2$n20010!s#$!#:I$000i2?1r!sb$?i2@1q!s1$@i2A2H4!s2$Ai2B2H3!s2$Bi2C2H!t9%Ci2D2H1!s2$Di2E2H0!s2$Ei2F6__sat!s6%FS2FO4!#?B=|!#?BF|O7O6!sv$>!~v%f0O1g009PS2G!#3&>!#47%3O2S2H!}y%I!#5329oS2Jf0O!}f$K!sK%L!#3K'!u,&^Q1_f3Q!sO&!#J6&]NS2MQ1_Q2HQ2KO3O4!tm$3!#6l$!s%%!tk7!#6`4>4!#Dw%2NO2S2O!tU%P!tU85Q2N!#B,%!tL%1~Q2OO3O4i2G2b2!tR$Gi2H2b!yQ%H!t&%!t`Q?I!t`'QO2S2R!t`%S!t`;Q!t`4R!v-+G!tT]@^!tT'TO2S2U!tT%V!tT;T!tT4U!tTgB3!tT'WO2S2X!tT%Y!tT;W!tT4X!tTgC!s\&S2ZO2S2[!tT%\!tT;Z!tT4[!tTgD]!tT']O2S2^!tT%_!tT;]!tT4^!tT>D!tTKF2!tT'`O2S2a!tT%b!tT;`!tT4a!tT+!|>%1!tTWGG!tT'cO2S2d!tT%e!tT;c!tT4d!tT;D!wXNH\!tT'fO2S2g!tT%h!tT;f!tT4g!tT+!#36$2!tTWJ!u2&S2iO2S2j!tT%k!tT;i!tT4j!tT;!z\OKF!tT'lO2S2m!tT%n!tT;l!tT4m!z\:2G!tTNL[!tT'oO2S2p!tT%q!tT;o!tT4p!v&26!tT11!#;:E7O2S2r!tH%s!to3N0f!v}%3S2tO2S2u!sO%v!tq87Q2t!tq02rQ2u!vG3!tw&!s~&Q10!x$@!ta4P1!ta,wO2S2x!ta%y!ta;w!ta4x!ta3i2I2op!s2$I!tgYQ1^!te,zO2S2{!te%|!te;z!te4{!vH8!t_+g00R[S2}!vMQSG!tf,~O2S30!tf$31!tf;~!tf330!tfAQ!taST\!ta+32O2S33!ta%4!ta:32!ta43!taAi2J1ei2K1an0112J010C11120111232112K121!s-R2!s-/212K!s-/!sN'612K3!s-&1213112I!s1J!#^R7_!uG%!uu$!}|3!#`T&O3e!wA5g01^dS35!#`{,36!v{135!t'-2MQ35!#a-%3!#RV'!t[0!sV036!tE;_PS37!tE/8!tE27!tE27!tEB!sV/38!tE;`<S39!tE/:!tE29!tE29!tEB!sV/3:!#bmS`hS3;!s;,g01b<S3<!sM0f!tJ$]O4O4Q1^g01cOS3=!#bz+3=!#bz%3>Q!s%D!sV%!#bz$3?Q!s%-!#bS~!#bS~Q1>Q3=!#bS3Q1wQ!#]}8!w7/Q!w234O4S3@Q1{O4S3AO2S3BO!#^:@3=Q20Q!#][%3C!#][0Q2!#oe&Q3@O2S3DQ28!sw0OQ!sZ41\Q25Q26Q2!#WF$O2S3E!tR/!#\|&Af0!sM'\!#[0%!s$&1S3F!t#0!#6s33=Q2:Q!#]w3AQ3E!tq$!sk%Gg01d;!#^#23G!sq7!#]e'3Dg01eQ!#T3=f4O7O6Q3Bg01fgS3H!sR<!wR$Q2FO8!#UM<3A!#UME3A!#UM6Q!#UH73=Q2IQ!#Tf63=!#Tf1Q2M!sU$!#TaM!yG&P!t+8!#T=03=!#T=+!#:g-f1!#FK?!t0&S!t0;Q!t04R!t0YV!t0;T!t04U!t0YY!t0;W!t04X!t0Y\!t0;Z!t04[!t0Y_!t0;]!t04!#R,R!t0&b!t0;`!t04!#QaR!t0&e!t0;c!t04!#Q=R!t0&h!t0;f!t04!#PqR!t0&k!t0;i!t04!#PMR!t0&n!t0;l!t04!#P%R!t0&q!t0;o!t04!#O]U3=Q2sQ!#Nw63=!#Nw13=!#Nwb!t;&y!t;;w!t;4xO!#K&@!t;E|!t;;z!t;4!#N#A!#L?>!t;%!#MT6!t;%~!t;3!#MT^!t;&4!t;:!#M--!t;&!#M-A!#L|~!#L|~!#L|%3=!u=%!uk$!vG2!#L|0!#HwK!#Da0!sC2!#Hm3h>S3I!#Hm,I!#Hm&JQ!s%D!sV%!#Hm%KQ!s%-!#Hm~!#Hm~!w@$I!#HmZ!w234O4S3L!#Hm%MO2S3N!#HmBI!#Hm-O!#Hm<LO2S3P!#Hm5!sZ3!t|%25O2S3Q!sQ,3F!sQ0!}^5I!#H?:Q!#H?,Rg01hj!#H?3R!sq7!#H?+P!#F{@!#H=&NQ!#H8>L!#H8EM!#H8FM!#H8MI!#H8;I!#H86I!#H8PI!#H8;I!#H82I!#H8XI!#H8;I!#H82I!#H8XI!#H8;I!#H82I!#H8XI!#H8;I!#H82I!#H8XI!#H8;I!#H82I!#H8XI!#H8;I!#H82I!#H8XI!#H8;I!#H82I!#H8XI!#H8;I!#H82I!#H8XI!#H8;I!#H82I!#H8XI!#H8;I!#H82I!#H8XI!#H8;I!#H82I!#H8XI!#H8;I!#H82I!#H8[I!#H8;I!#H82I!#H8cI!#H8;I!#H82I!#H8cI!#H8;I!#H82I!#H8cI!#H8;I!#H82I!#H8cI!#H8;I!#H82I!#H8~!#H8~!#H8N!$1K$!uk%!vG2!#n6Cj@S3S!#kP-T!vq2S!t'-2MQ3S!#kPA!sV/3T!tE<lS3U!tE/V!tE2U!tE2U!tEB!sV/3VO3e!xC$K010:01!s$5!xo$!s+%K!x{%o").
Qed.

Lemma sem_md_sound : forall op a b,
  zw (ed E (sem_md op a b)) = mul_div op (zw (ed E a)) (zw (ed E b)).
Proof.
  intros op a b. destruct op; cbn [sem_md]; try (symmetry; apply zw_mdq).
  - smart. symmetry. apply zw_mul.
  - rewrite (mkShr_ed vb fb E Hv Hf) by lia. smart. symmetry. apply zw_mulh.
  - rewrite (mkShr_ed vb fb E Hv Hf) by lia. smart. symmetry. apply zw_mulhsu.
  - rewrite (mkShr_ed vb fb E Hv Hf) by lia. smart. symmetry. apply zw_mulhu.
Qed.

Lemma sem_mdw_sound : forall op a b,
  zw (ed E (sem_mdw op a b)) = sext 64 (mul_div op (low32 (zw (ed E a))) (low32 (zw (ed E b)))).
Proof.
  intros op a b. destruct op; cbn [sem_mdw]; try (symmetry; apply zw_mdqw).
  smart. symmetry. apply zw_mulw.
Qed.

End Sem.
End FXG.
