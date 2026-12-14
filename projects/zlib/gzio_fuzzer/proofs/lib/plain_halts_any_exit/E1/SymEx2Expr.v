(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: comments removed. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/E1/SymEx2Expr.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit Require Import PropExec.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_SymEx2Expr () := KReplay.lz_vm "#$0aI:9OSSVerify6Proofs4zlib;gzio_fuzzer3libDplain_halts_any_exit2E1:SymEx2Expr3FXG4expr00C!s|q8expr_indI47Corelib4Init5Logic2eq00!s@29Datatypes4bool!t`zeqbK!tFA1!tf,7Numbers7BinNums1Z00K!wDw1!vD83and00C56Stdlib6ZArith6BinInt1Z3eqb!sC<6eqb_eqC!s~78eq_ind_rK!wb;1!wb<3nat!u{z2!t{86!t{%!w{B2!v_85False!z$4!sC%4True00K!sB=1!t_89!s{$!tb$!u|w3!s|x4!s|x5!s|x6!s|x7!s|x8!s|x9!s|x:!s|x;!s|x<!s|x=!s|x>!s|x?I4ELinuxProcessSemantics5Riscv5Instr5aluop!#76y@!s|xA!uNHmul!uN|B!s|xC!#<y'5Arith8PeanoNat3Nat!#=A/!sF6!#=D8!#;'+9andb_propC35stdpp7tactics<f_equal_help!sf<4andb!#B-q9!z:$_eq!t#s<!t#+_eq!u's!yo$!u'w!t#+_eq!#Hprvenv!#G6s6bounds!s|r7vars_ok!s}sfuns_ok!#En;6option!vDue!vE$K!tFC1!#HX;2leK!#Jp>1!u$r2ed!tZ>t!sB<8leb_spec!w&<8BoolSpec!#K[>le!#K[<3add!v&@2!sD=8positive03!wSD!#Jh87!#6%%C5!t2+!t&&6PosDef3Pos3ad!v]=7pos_sub!u:@!tm=4list01I4!t,&9micromega:ZM!s1';!tB%!xv$!#S&>!sr$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eK!#U^4!u@-uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE2K!urA!uRG5!t\I5!t\E3!wo<8B!t<&C!z`@CZ!sT$Checker_sound!sXA=!sX0C!zT<4fin!}4=3su!#3a=opp!}/B2K!ts@!}/02!w5D5Psatz06!sOK!xs=3nat!sEC1!u2N1!~s@3!sD@1!#7#F!#7LG!|pF4!x<=mu!#7MAmul!#ZX73and!#<{=Amul_nonneg!s,&!sQ<Bmul_le_mono!sR&!uIE5!#=cq4omin!tq<4la!#6W=:comparison!#]}3!sL91!sLH2!sLH3!x-@7!sP%e!#Kx;7CompOpp!y9>in!w3r:land_upper!tE<9!sJ$comm!#B#<min!#B#6!#e5%or!#;37!#3;74!z0>3Pol!#91G6!sJF3!#9UH!#F&r:pow2_above!xW>ax!#EE=o!wr=4succ!|K>og2!sD=pre!#D7?w_po!#MSr=!v,,_g!v0=8max!yw$!sH<>log2_up!#5:B7!sN&!u>r>lor_lxor_bou!#=h=>!ve&!tuC3pow!sC<:pow!sgC4lx!y>>D!#884_!sT=3div!#FK<prod!#6l=!sF%!#:><<pos_div_eucl!w}=div!z=$!sG;;div!uH'!#BM59SatDivModCZ!t<$!#;XH!tE$mod!#Mt73no!#Pj<6modulo!sF<=mod!xw$!yFA!sM$neg!sM25!uK$8PreOmega!uu&0_r_ext!sL>mod!sL+4!tA1:!s,%_dec;Z_lt_le_d!#7x36Specif7sum!#zQ%!w2B!u6$!w2H9mod_small!#Wwrszwra!#<F=lt!#^Zr3vf2!#ANrzaluC8!sz^8PropExec9u64_rangeC!#hh?3Sem5alu64!#ZOrzw!sxr5zaluw!uEA7Prelude4sext!#Ww=N02!v6I3!sNGlow3!xzs3zmd!tIE7mul_div!zGtmdw".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.


Section FXG. Context {fx : OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.PropExec.FPState}.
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
  ltac2:(KReplay.run1z (kr_t_SymEx2Expr ()) [] "#+hCp%1p%2p%3p'2g0000S10g001FQ10Q!s1$2^S11g0038S12g003XS13f1f0O2g0050S14O3Q11Q10f2f1O3pB1000i201ypB1120S15i211xpB0121g005PS16!t/$1Q12Q13g005nS17f1O!t#$Q!sz%!sG,Q17f3!sB01!sE$7f4O1f1O3i221H!t=$2f1Q16!s`04O1Q17f0O1!se+6Q16g007DS18!sR%g007_S19f!t426!uL/S1:!s;&1f0!sG&2Q19!sJ$!s[%S1;!sR%Q1;!sR&3f2!sg'g008<!t1%f1n20010!s#$12!s-%0i231m!vH$3i241n!s1$4S1<!u&%Q1:!u\$3!s+$4S1=f0f!tq&S1>!t?&6f2O3g008\S1?!tP$!v1'0!v#&!v5&O3i251z!t3$5g009:S1@!sL&3O1O2f7f0O6pB2122i262H0!s2$6!sX$2i272z0!s2$!s|$g009TS1A!wD3g00:3S1B!wI-g00;I!w=%;e!sS$2p-0f0g00<ES1Cg00<bi281bn01128000!vA$i291e!t@$9g00=>Q14f0O6S1DQ!s[$=ZS1E!ua,6O1Q1Bf2O1O3f0O2!u4/!vy%!v+%0!z+36!u+$>9S1F!wu%S1G!y,+DQ1CQ!t5/8O1Q1F!xW$2S1H!t:5i2:2y!t@%:i2;2y1!s2$;!z+'!tN:?OS1I!tN'J!tNBI!tN'K!ub::!tBH@eS1L!tB'M!tBBL!tB'N!tB`B;S1O!tB'P!tBBO!tB'Q!tB`CQS1R!tB'S!tBBR!tB'T!tB`DgS1U!tB'V!tBBU!tB'W!tBL6!tB6F=S1X!tB'Y!tBBX!tB'Z!{&7<1k!s1$<!s+$0!tGBGSS1[!tG'\!tGB[!tG']!uc:!tB26!w#9HiS1^!tB'_!tBB^!tB'`!tB:!#51$<!tBBJ?S1a!tB'b!tBBa!tB'c!tBI!y_:KUS1d!tB'e!tBBd!tB'f!y_IA!tB9LkS1g!tB'h!tBBg!tB'i!u^;i2=1f!s1$=!tG1!tJ18!tJ$NAS1jf2!sO$3S1k!tL=:O1Q1jf4!#<d$S1l!ujA!tO&!t$&g00OWS1m!tV<PCS1n!tV,o!tVBn!tV,p!tVAi2>2op!s2$>!t-'Q!tW>QYS1q!tW,r!tWBq!tW,s!v/F>!v/-RoS1t!tV<S[S1u!tV,v!tVBu!tV,w!tVOQ!tQ>U1S1x!tQ,y!tQBx!tQ,z!tQOi2?1an01129000C11125101242012?128!s-R<!s-/<12?!s-/!sN'=12?3!s-&1283012>!s1Jf0O1!uJ-!#3^$5!~<4B!#HC=B!#HC7B!#HC&!#H>8B!#H>6!wQ2B!#Bw$7!#Bw=5!#Bw$A!t$5!#Du-!sG$AQ!#I;,VGS1{f!u+2A!#I;0|!s;&1!#I;-{!#I;/}!#I;&}!sR&3!#I;/V!#5_%!#I;8!u7$3!s+$4S1~!ts'|!#I1/20Q!#I#%A!#I#$Q1?!t7$!uk'0!ua&!uo&O!sw&Q!#Hp%B!#Hp4!#=D0@2n!tX%@!#Fb7!wJ&!#FT;B!#7o$H!#A#W!t'&J!t'BK!t'_M!t'BN!t'_P!t'BQ!t'_S!t'BT!t'_V!t'B!#D|X!t'&Y!t'BZ!t':!#D`@!t'&\!t'B!#DIX!t'&_!t'B!#D2X!t'&b!t'B!#CsX!t'&e!t'B!#C\X!t'&h!t'Bi!u0@!#C@=!sf&!#C0;B!#<|$!#B}O!#AG6!t6&o!t6Bp!#?TP!t6<r!t6B!#B<O!#@d6!t6&v!t6Bw!t6jy!t6B!#AYO!#AT,012511!#AT~!#ATu4!up$5!s+-!vM+Ff4f2O2f!#A_8Ff6f4!sD0!vc%Ff7f5O2S2!#Af<2!#AbBFf9f7O2S22!#AgR2!#Ac3!t%122Q!#^ZT22!#>r+g00WJS23Q13f:f2O2S24Q13f8f1O2S!t`$3S26!#B}'Q24!v=,2Q25!s4$S2!uU$8!sM,13f;f3!t3&S29!s=,9!t4%:!s@&;!vC,<f:O2!wn%3O2O3f!u&,f=f5!ss+<!s=,<!s=-=g00WmS2>!uf'Ff?O1!x0$O1f=f6Q!sA,0!#DJ&F!sM$f7!#Bq&!sB,!#E@%2?Q1FO2f>f7!v1%@O8f<f6f0O2S2AO8!w-$!w:&!#6J$!#D~82!wZ'!#=B:!wh2!#BW;Ff;f9O2S2B!#B\Y22!#BX<2B!#BTY22!#BP<2B!#BLY22!#BH<2B!#BDY22!#B@<2B!#B<Y22!#B8<2B!#B4Y22!#B0<2B!#B+Y22!#B$<2B!#A|Y22!#Ax<2B!#AtY22!#Ap<2B!#AlY22!#Ah<2B!#Ad\2B!#A`=Ff=f;O2S2C!#Aed2B!#Aa<2C!#A]d2B!#AY<2C!#AUd2B!#AQ<2C!#AMd2B!#AI<2C!#AEa012421!#AE~!#AEki2A4IHx!s4%Ai2B2!s2&Bi2C4IHx!sT%Ci2D2!s2&D!vg$!#As7I!#As?I!#As9I!#As&D!#As<D!#AsAI!#As&E!#AsSD!#AsAE!#AsVE!#Yg=I!#=1&F!#YlY2E!#>7,26Q!#B1$29Q!#A^+I!#A^&I!#A^,2<Q2=!#@n,I!#A1$I!#A1>I!sM$!#A1$2?Q1IO2Q2@O8Q!#@d{E!#?^=F!#?^ZE!#?^=F!#?^ZE!#?^=F!#?^ZE!#?^=F!#?^ZE!#?^=F!#?^ZE!#?^=F!#?^ZE!#?^=F!#?^ZE!#?^=F!#?^ZE!#?^=F!#?^ZE!#?^=F!#?^]F!#?^=I!#?^&G!#?^eF!#?^=G!#?^eF!#?^=G!#?^eF!#?^=G!#?^eF!#?^=G!#?^f!#>f&1!#?^~!#?^c!s+$A!s+$B!s+$C!s+$!#?B=L!#?B?L!#?B9L!#?B&H!#?B<H!#?BAL!#?B&I!#?BSH!#?BAI!#?BVI!#?B=L!#?B&J!#?BZI!#VS<2J!#VJZI!#=j,!#@?8L!#@?&L!#@?=L!#@?$L!#@?>L!sM$!#@?+L!#@?~!uS'P!vP>Q!vP[S!s{>T!s{[V!s{>!#?BXI!#?B=J!#?BZI!#?B=J!#?BZI!#?B=J!#?BZI!#?B=J!#?BZI!#?B=J!#?BZI!#?B=J!#?B]J!#?B=L!#?B&K!#?BeJ!#?B=K!#?BeJ!#?B=K!#?BeJ!#?B=K!#?BeJ!#?B=K!#?Bn!#?JP!#?B~!#?BhO!#?B?O!#?B9O!#?B&L!#?B<L!#?BAO!#?B&M!#?BSL!#?BAM!#?BVM!#?B=O!#?B&N!#?BZM!#?B=N!#?BZM!#V-=N!#V-ZM!#=j,!#@?8O!#@?&O!#@?=O!#@?$O!#@?>O!sM$!#@?+O!#@?~!uS'S!vP>T!vP[V!s{>!#?BXM!#?B=N!#?BZM!#?B=N!#?BZM!#?B=N!#?BZM!#?B=N!#?BZM!#?B=N!#?BZM!#?B=N!#?B]N!#?B=O!#?B&O!#?BeN!#?B=O!#?BeN!#?B=O!#?BeN!#?B=O!#?BeN!#?B=O!#?Bv!#?JH!#?B~!#?BhR!#?B?R!#?B9R!#?B&P!#?B<P!#?BAR!#?B&Q!#?BSP!#?BAQ!#?BVQ!#?B=R!#?B&R!#?BZQ!#?B=R!#?BZQ!#?B=R!#?BZQ!#V-=R!#V-ZQ!#=j,!#@?8R!#@?&R!#@?=R!#@?$R!#@?>R!sM$!#@?+R!#@?~!uS'V!vP>!#?BXQ!#?B=R!#?BZQ!#?B=R!#?BZQ!#?B=R!#?BZQ!#?B=R!#?BZQ!#?B=R!#?BZQ!#?B=R!#?B]R!#?B=R!#?B&S!#?BeR!#?B=S!#?BeR!#?B=S!#?BeR!#?B=S!#?BeR!#?B=S!#?B~!#?J@!#?B~!#?BhU!#?B?U!#?B9U!#?B&T!#?B<T!#?BAU!#?B&U!#?BST!#?BAU!#?BVU!#?B=U!#?B&V!#?BZU!#?B=V!#?BZU!#?B=V!#?BZU!#?B=V!#?BZU!#V-=V!#V-ZU!#=j,!#@?8U!#@?&U!#@?=U!#@?$U!#@?>U!sM$!#@?+U!#@?w6!uS1Y!vP>!#?BXU!#?B=V!#?BZU!#?B=V!#?BZU!#?B=V!#?BZU!#?B=V!#?BZU!#?B=V!#?B]V!#?B=U!#?B&W!#?BeV!#?B=W!#?BeV!#?B=W!#?BeV!#?B=W!#?BeV!#?B=W!#?B~!#?B&!#?J8!#?B~!#?BV!$nm1Xf3f1!#??;Xf5f3!#??5X!#?W$S2X!#??<X!#??AXf8f6O2S2Y!#??SX!#??AY!#??VY!#??=Xf:f8O2S2Z!#??ZY!#??=Z!#??ZY!#??=Z!#??ZY!#??=Z!#??ZY!#??=Z!#??ZY!#V'=Z!#V'ZY!#=g,23Q2:Q19!$f&&[f0O3S2\Q18!#@L&2Q2[!sS$O2S2]!$i#/:!$i#,^!s='9f8f2!s=+_!yw,;f9O2Q1X!#A8-=!s\,;!$hh,`Q1<Q1=f0f=!th$3S2a!sP$6f=f7O3S2bQ!%Nd$8!uR'!t1$A!ug%Xf:f9O2!%+l%<Q2>!~t'Xf@O1Q1Xf9O1f8f8!#BA&6!#BA,X!sM$f9!$iX&6!$iX3cQ1XO2f?f9f!v4$dO8!sS$6!|Q%eO8f>!%,x'6i2E2H1!s2$E!t_$!wq&!we%!#C$/1!#C$4i2F2k!#5J$F!s+$0!xE=\!yB>!#B1:!s{26!z?4_!s{>!#B1@F!s{=b!s{>c!s{I!|95e!s{>!#B1XY!#B1=Z!#B1]Z!#B1=X!#JI$S2f!#B1eZ!#B1=f!#B1eZ!#B1=f!#B1eZ!#B1=f!#B1eZ!#B1=f!#B1~!#B12!#B90!#B1~!#B1;<i2G3IH!%bR$G!s+$!zP%!#B24[!#B2?[!#B29[!#B2&g!#B2<g!#B2A[!#B2&h!#B2Sg!#B2Ah!#B2Vh!#B2=[!#B2&i!#B2Zh!#B2=i!#B2Zh!#B2=i!#B2Zh!#B2=i!#B2Zh!#B2=i!#B2Zh!#B2=i!#B2Zh!#Xs=i!#Xs<!#=h@h!#=h,2\Q!#B[$2^Q!#B3+[!#B3&[!#B30!#Aw&Q2aQ!#Aa7[!#Aa&[!#Aa;[!#Aa$[!#Aa>[!sM$!#Aa$2cQ1[O2Q2dO8Q!#A:2!s+$!#A4U!vD76!x>4_!wA>!#@1Xh!#@1=i!#@1Zh!#@1=i!#@1Zh!#@1=i!#@1]i!#@1=[!#@1&j!#@1ei!#@1=j!#@1ei!#@1=j!#@1ei!#@1=j!#@1ei!#@1=j!#@1~!#@1:!#@%&1!#@1~!#@19!s+$!#@&'!}k%!#sO1`f!#?|8^f5!#sI7^f6!#sI$k!#?|<k!#?|A^f8!#sI$l!#?|Sk!#?|Al!#?|Vl!#?|=^!#8@$S2m!#?|Zl!#?|=m!#?|Zl!#?|=m!#?|Zl!#?|=m!#?|Zl!#?|=m!#?|Zl!#?|=m!#?|Zl!#?|=m!#?|Zl!#Vf=m!#VfZl!#=[,23Q19!%F4&nQ!%G9&o!%G9,n!sP&!}&$p!#]&,9!#]&/q!#w$,^f;!#w$$^!%Fl49!%FU/rQ2=!#\n'?f8f2O3S2s!sS$6f?f8O3S2t!#B3%9!#B3,^f0f@O2Q2m!#B,/!xX%^f9O1!s,&f?f8!%F~'!#B&&!s@$O2f>!#^~$S2uO8f@!%c/1!#AyZ!#@|@l!#@|=m!#@|Zl!#@|=m!#@|Zl!#@|=m!#@|]m!#@|=^f<!#u:$v!#@|em!#@|=v!#@|em!#@|=v!#@|em!#@|=v!#@|em!#@|=v!#@|~!#@|B!#A+,!#@|~!#@|-!#@v%!s+$<!#@|9cf!#@|8a!#@|9a!#@|&w!#@|<w!#@|Aa!#@|&x!#@|Sw!#@|Ax!#@|Vx!#@|=a!#@|&y!#@|Zx!#@|=y!#@|Zx!#@|=y!#@|Zx!#@|=y!#@|Zx!#@|=y!#@|Zx!#@|=y!#@|Zx!#@|=y!#@|Zx!#@|=y!#@|Zx!#WY=y!#WYZx!#=[,2oQ!#AM$!#A9/a!#A9&a!#[t-!#@}+Q2sQ!#@g7a!#@g&y!#@g5a!#@g$a!#@g;!s@$O2Q!#@_~!yv5e!w#>!#?bXx!#?b=y!#?b]y!#?b=a!#?b&z!#?bey!#?b=z!#?bey!#?b=z!#?bey!#?b=z!#?bey!#?b=z!#?b~!#?bJ!#?Z&1!#?b~!#?b7!$N4:d!$N4?d!$N49d!$N4&{!#?k<{!#?kAd!$N4&|!#?kS{!#?kA|!#?kV|!#?k=d!$N4&}!#?kZ|!#?k=}!#?kZ|!#?k=}!#?kZ|!#?k=}!#?kZ|!#?k=}!#?kZ|!#?k=}!#?kZ|!#?k=}!$L\Z|!#?k=}!$L\Z|!#?k=}!$L\Z|!#VH=}!$L\Z|!#=d,!$R}8d!$R}&d!$R}=d!$R}$d!$R}>d!sM$!$R}+d!$R}tA!uS4h!vP>!#?<[}!#?<=d!$N4&~!#?<e}!#?<=~!#?<e}!#?<=~!#?<e}!#?<=~!#?<e}!#?<=~!#?<~!#?<R!#?D,!#?<z!$N47!zz%!#??1if!#?98g!#W~9g!#W~%30!#?9;30!#?9Ag!#W~%3!&M=S30!#?9@3!&j0V3!&JH>g!#W~%32!#?9Y3!&JI=32!#?9Y3!&JA=32!#?9Y3!&J9=32!#?9Y3!&J1=32!#?9Y3!&J%=32!#?9Y3!&Iy=32!#?9Y3!&Iq=32!#?9Y3!&Ii=32!#?9Y3!&Ia=32!#?9Y3!&IY=32!#UwY3!&IQ-23Q1{!#ts%33!#ts%!#tW+33!sM&7O2!#tm,{!#tm,!#@m,g!#ZW&g!#tj4{!#tj,Q2=Q1~Q20Q!#t]%A!#t]$!&X4%9!#4b&!sy$!#Zq$3!$7a&!#A`-g!#Zq$g!#Zq;g!#Zqwi2H2f!w~%H!w%1!w+/2!#@g=g!#X}%34!#@gHH!#?_=32!#@g<34!#@gd32!#@g<34!#@gd32!#@g<34!#@gd32!#@g<34!#@g~!#@gZ!sN'1!#X}~12=!#@a0!#@g1jf5f4f!}y$!v[+!sF17f6f4!sF0!{C%jf8f7f5O3S35!#@s<5!#@sAjf:f9f7O3S36!#@uS5!#@uA6!#@uV6!#@u=jf<f;f9O3S37!#@wZ6!#@w=7!#@wZ6!#@w=7!#@wZ6!#@w=7!#@wZ6!#@w=7!#@wZ6!#@w=7!#@wZ6!#@w=7!#@wZ6!#@w=7!#@wZ6!#@w=7!#@wZ6!#@w=7!#@wZ6!#@w=7!#@wZ6!#WZ<37!#WZB!#=q=7!#=q,23g00XJS38Q1{f=!#AM$3f<!#B0$9O2S3:!$mZ$1O2S3;!#B>1:!#69+2Q3;!s4$S3<O!#BL,!t$%>f4!t$%!t1$S3=O!#6t,!s?$;!$nM+3!&sC$0Q1jf?f>f<O!#7x'3O3O!#Bu+!t&%@f6!t&%?!#QR$?!t&4>!$9-+3@!#Dc%Bf8O2S3AQ13fA!#QG$Bf1!uT0A!uT0B!sg&CO!#Dz0C!$U2$!t?0!t'$!sV&D!uC,DfCfA!uC%:f9f8!uC01{fEf;!sq4!s:,S3E!#EN$f0fHf>!&vW$1Q1AfHf>O!#EU&?!#EU,jf0fIfG!t@%@f?f>O3!#E_5jf?fHO2!w5&O2fFf=!#`E6j!#`i$!s,$fHf>!#`M&!s7$O2fG!tc$2O8fEf=f7!s0$I!'A\-I2H!zn%I!tR$!#FA$!#F;H6!sRN!|k0!{t&!#DP=7!&k&=jf>f=f;O3S3F!#Ece7!#Ec=F!#Ece7!#Ec=F!#Ece7!#Ec=F!#Ec~!#Ecb!#_L&1!#_L~D!s+$=!xg'!#Eo7n!#EoAn!#Eo;n!#Eo+G!#Eo<G!#EoAn!#Eo+H!#EoSG!#EoAH!#EoVH!#Eo=n!#Eo+I!#EoZH!#Eo=I!#EoZH!#Eo=I!#EoZH!#Eo=I!#EoZH!#Eo=I!#EoZH!#Eo=I!#EoZH!#Eo=I!#EoZH!#Eo=I!#EoZH!#Eo=I!#EoZH!#Eo=I!#EoZH!#Eo=I!#EoZH!#Eo=I!#vK\3I!#\b=n!#<w+J!#vMd3I!#>2,23Q38g00XhS3K!#G&%!#Fy$LQ!#Fp$S3M!#DE,L!s]%3<O2S3N!#Fh/3K!#Fh%!#F_'S3OQ!#FN+n!#FN+n!#FN83K!#FN%!#FE'S3PQ!#F4$3K!#F4&QQ!#F'$S3R!tN-Q!tg&CO2S3S!s?-K!#E{,S3TQ!#Ej+n!#Ej+n!#Ej53K!#EV/UQ3Eg00ZAfGf=!tN%V!sP$mfGf=O3S3WQ1?Q1mf>!w;$!t2'0fHfF!t2%?f>f=!#E\'>!#E=,nf>fGO2!xY&O2fEf<!#E\6nf>O1!s,&fGf=!#E\&!s7$!#F;$!#Ks$XO8fDf<f6O2S3YO8fH!#dq-!#EV~!#EV-i2J3op!{b%J!zQB!#DJ;J!#DJHJ!#CB>I!#DJ=J!#DJH!t-Cy!t->z!t-O!#DJ~!#DJ;!#c/,1!#DJy>!#DJ?q!#DJAq!#DJ;q!#DJ+Z!#DJ<Z!#DJAq!#DJ+[!#DJSZ!#DJA[!#DJV[!#DJ=q!#DJ+\!#DJZ[!#DJ=\!#DJZ[!#DJ=\!#DJZ[!#DJ=\!#DJZ[!#DJ=\!#DJZ[!#DJ=\!#DJZ[!#DJ=\!#DJZ[!#DJ=\!#DJZ[!#DJ=\!#DJZ[!#DJ=\!#DJZ[!#DJ=\!#DJZ[!#DJ=\!#DJ]\!#DJ=q!#DJ+]!#DJe\!#z0=]!#[KHJ!t-B!#>#'3MQ!#Dq$!#DU/q!#DU+q!#DU/!#D9$3RQ!#Ce$!#CQ/q!#CQ+q!#CQ/3UQ3EQ3VQ!#B|7q!#B|+q!#B|=q!#B|&q!#B|@q!#B|$q!#B|2!s7$O2Q3XO8Q!#Bl~!#Bl@!wd3t!wd7v!xl>!#A]c\!#A]=]!#A]~!#A]u!#AG,1!#A]q!vW%!#A]7u!#A]Au!#A];u!#A]+^!#A]<^!#A]Au!#A]+_!#A]S^!#A]A_!#A]V_!#A]=u!#A]+`!#A]Z_!#A]=`!#A]Z_!#A]=`!#A]Z_!#A]=`!#A]Z_!#A]=`!#A]Z_!#A]=`!#A]Z_!#A]=`!#A]Z_!#A]=`!#A]Z_!#A]=`!#A]Z_!#A]=`!#A]Z_!#A]=`!#A]Z_!#A]=`!#A]]`!#A]=u!#A]+a!#A]e`!#A]=a!#A]e`!#X^=a!#X^e`!#>#,!#a9&[]S3b!#a9/c!#a9'd!#_7,c!s]%!#a9$e!#a90b!#a94f!#Cb,u!#Cb+u!#a99b!#a94g!#a9&b!#a9&h!#a9'i!tN-h!tg&CO2S3j!s?-b!#a9/k!#Df,u!#Df+u!#a96b!#a9/l!#a9$]6!#a9+!#Dy$t!#a9&nQ1?Q1tf!#=[$!t2'!#E;'u!#E;=u!#E;&u!#E;@u!#E;$u!#E;2u!#E;~!#E;n`!#D3=a!#D3~!#D3~!#D>D!#D3mx!#D3Ax!#D3;x!#D3+o!#D3<o!#D3Ax!#D3+p!#D3So!#D3Ap!#D3Vp!#D3=x!#D3+q!#D3Zp!#D3=q!#D3Zp!#D3=q!#D3Zp!#D3=q!#D3Zp!#D3=q!#D3Zp!#D3=q!#D3Zp!#D3=q!#D3Zp!#D3=q!#D3Zp!#D3=q!#D3Zp!#D3=q!#D3Zp!#D3=q!#D3Zp!#D3=q!#D3]q!#D3=x!#D3+r!#D3eq!#D3=r!#D3eq!#D3=r!#D3eq!#[4=r!#[4eq!#>#,3dQ!#DZ$!#D>/x!#D>+x!#`z0gQ3@Q3iQ!#CN$!#C:/x!#C:+x!#`z0lQ3EQ3mQ!#Be7x!#Be+x!#Be=x!#Be&x!#Be@x!#Be$x!#Be2x!#Be~!#BeZ!#A]~!#A]\!#Ah7!#A]Pf0O!vm%1o").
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
  ltac2:(KReplay.run1z (kr_t_SymEx2Expr ()) [] "#+e@p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2g00^Rg00_hS10Q10g0000S11g001FQ!s-$5PS12g00a>S13f5f4O2S14g00bUS15f6!s7%6g002^S17g00clS18Q12O1g00dNS19f6f5f3O3g00edS1:Q12f2O2S1;!s:$7DS1<g00fFS1=g00fbS1>g00g@S1?f8!t0%@O2g00hRS1AQ1@f3O2O2pB1000!s+/i201bpB1120S1Bi211epB0121Q12!s%$4Q16Q17Q!tp&Q!tk%g005nS1Cf3O1O3Q!tf&hnS1DQ1>!tO%Eg00iPS1FQ1=!s;+GQ1Af4Q1>!tl$j4S1H!sB&O3S1IQ!s5%5O2S1Jg0038S1KQ!si+6O2S1LQ1Af6!si$S1M!tj0K!s1'f1Q!vT$g00jQS1Nf8g00jnS1Og00kLS1PO1O!vp$Qg00l1S1R!s^$n010!s#$20000!sj%f7O2S1SO3Q1<!tV&9O2S1TQ1Af9f8O2O2i222H!vf%2f1!sL&!s^$U!to0QQ1S!vI$lSS1V!s>,2!s1,8!w@%f0f0!s0&:Q1OQ1PO!wZ+!s4%f;Q!uE$m0f1f0O2S1WO1S1Xg00mQS1Y!s<'Zi231yi242y'n0112300030010124!s'$!s~5Yf0f1O2S1[g00n2S1\Q!t+%]!sh9i251xi262x!t1%5!sG,6!s'$i271oi281zn10112700021012800!z/':!tS$Nf9!tX'O2S1^O2!wM&8O2S1_f0O!zN%2Q1^f8O3!s3'N!vF,O2S1`f9!w/$;IS1a!sG&;!sG,!s8$!x='<O2S1bQ1Af<f0!x=%92bb!tf$9!y\%nPS1cg00o0S1d!}_$o\S1eQ!s3%10<S1fQ12!vS%gg010ZS1h!~3&118S1ig011\S1j!s;'2GS1kg012fS1lQ1lg013FS1mg013fS1nQ!sQ&Q1kQ!sG$Q!sB$4JS1o!tc$155S1p!u@$!{r$qg015XS1rg016?S1s!sA$PO2S1tO4g016bS1uO7S1vQ1RQ1l!tU$7BS1w!t:7Q1vQ!tT9Q!tO$Q1tg017fS1xg018MS1y!s<%Q!tc&!wS,zO3O4Q1uO7O7O8g0190!s~,mO2S1{g019Rf0f2g009:S1|Q1Kg0050S1}O2!xS$Kg01:Df0f2O2Q1}O3dg01;!|4%>f1O3O4S1~i2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<i2=4__x1!x[$=!sr$!y&$0O2S20!y:,1O2S21Q1Af1Q1Nf1!uU,!#6W/12=f0f<f4O2i2>7__arith!t9$>f:f0O6i2?2H!{Z%?f0O1!sB$?!s6$2i2@1H!s1$@f0O!t<$7!xK%22!#3N/!#4\$Q1SO3S23Q1a!sA5!#3V-p-0f0g00<ES24g00<bS25!}?0!s#$S26!}B%S27g00=>S28Q!}%%S29Q!sa$=ZS2:!v5,:O2S2;Q1Af:f9O2O2f0O2!uI/!uD,n200212!t9%021100!#6l$f2O1i2A2b0!s_$A!s+$!wA,Q1?f8Q1Cf4!yc$2<O2Q1AQ2<!#:r$e!vY'B2Hf!s2$Bi2C2Hv!s2$C!}{%!s+$8g009TS!xT&!#:w;:3S2>!#:w,f2f4f3f0!#8O,!ta%2>!ta'?!ta&?!ta0!t[%!tU/i2D1n!s1$DQ11Q1B!s+$2Q13f7f6O2S2@Q15f8!s2%A!tm28f7f3!tc&!tY0:f4O2S2B!tT&B!#>':!#=~%2C!tB&8f7O2S2DQ15f9!s2%E!tB29f8g00>9S2F!#@I$!tN+9f:!s[$3S2G!sX,|!#<p'!|O$H!su2;f:f8O!vk$S2I!#;3&!sI0=f<f:O3S2J!sL%K!t{&@f!w+$5fA!s/%!s[+f4!t`$S2L!v30Cf?O2S2M!v3&M!v3CN!tV0!tg%!t/&2!s61Q19f@f?f!tC$O!#?O&1;OS2P!~z$f0O!#5U,O2!}K'!}$%5!#;A&300!s@:500Q1_!xT0NQ1?fAf=O2S2Q!s2%;O2S2RO2S2S!u[&S!}:%S2T!#?q$i2E4IHe1!s4$Ei2F2E!s2%Ff1!w@5>f=!uJ%U!#<`%!x1$VO3S2W!wK&Af@!wK%B!s/%!sf-!sX$4O2!wS&X!wS0Df@O2S2Y!tv&Y!wSCZ!wS<Q!w8'Q!w3%3!w3O!tr$9O2S2[!{%%Af@f<O3S2\!t-,!zr3B!w=$!zr&]!zr8D!z+$!sI&^!vJ&GfFO2S2_Q15fH!s2%`Q!zc2JfDO2S2aO2S2b!v9$a!v9Cc!zf@!v8-9!v8T!|?$d!z55H!tt%e!s2%BO2S2fO2S2g!x=&gf@!z5%h!z5'G4IHe2!s4$Gi2H2E!s2%H!z57E!y4$3Q!z$%i!v\&HfG!z$%I!s/$!yf2KfEO2S2jO2S2k!tR$j!vVCl!zl4!vF+2!vF3!v+$!zp$mO3Q!#HwJ!s6&;f!#Gw%f5f<Q1XQ1Z!#HE>!sL%[Q!#H%:!#Gv8g01;lS2n!u-+1S2!#Bs$2Q2oQ1Nf<f5O2S2p!tPEQ2oQ2p!tRU!#I@3!#A{$!v|1:f3!v|/S2q!w#+AO2S2r!#IG,2qfA!#IG'!se%;!#3Y$!se'fBO!#@|$!sF$2p!#IG8!zu&LfHO2S2s!s2%!}7$tO2S2u!zu&u!#Ic$!#=1$f:f<fBfA!#:a,!tu&<O2S2vO2O4S2w!zD2GO2S2xO2S2y!sy$x!sT%zO2S2{f4f6fCfB!sy56O2!sv%|!sv,!tj%}!sm$t!sH%S2~!t>0M!t>$30O2S31Q1AQ30f7O2S3!uq4NfJO2S33!s2%HO2S34O2S35!uq%35!v}&?f8!{b1O2f0!t?,OfIO2S36O2S37Q1AQ1?fP!t%%8f:O2S39!to0QfMO2S3!s@$;!t7$:fBO2S3<!to3RfNO2S3=!s2%LO2S3>O2S3!#B$%3?!to&Cf<!to45!t?,SfOO2S3@O2S3A!to&TfPO2S3BfEO2S3C!}R/g01<IS3DQ1dg01<iS3Eg01=US3F!sD%>>S3G!s1&gS3HQ!s%$g01?FS3I!|u$3JO1S3KO2S3LQ!s^$Q!sY$!sQ$I!{J$3M!s9'!v]$NO3S3OO3S3Pg01?eS3QO2Q!tT$Q3E!sj4KO1S3RO2S3S!sB1!w>$TQ!sv%UO3Q!sn$1cQ1dO1O3O3Q!#QG+@QS3V!s\$!s+$!#QS$!xq$Wf2g01@oS3X!zQ$O4S3Yf1!sI&3O2S3ZO4S3[Q!#Qv%Q1i!#Ok8!#P&?s!vd%AMS3\!~Z'3]Q1x!sA%Q3\Q!s?'1S3^O2S3_!#P2%!#QS&!tGYqQ1rQ3]!sr&S3`!suat!u%+g01B2S3a!uD+b!t2+c!t2D!#Sx'Q!#Ss:!uKE!#Sf'3]O3S3d!vM+!sa?3dQ1xg01BWS3e!sf$!sl$3bQ3_O3Q!#TI1!s$%Q1{Q1~!#SG$!#S;$!#S2$pB012=i2I4__x!#66$Ii2J4__x3!s4$Ji2K4__x4!s4$!#I0$!s%+Af1!#8Z$=Q1>f2O2S3fQ1Af!zV&g!s?&!z@$h!#36-f4f5O2S3i!~z&i!~z&6f7!~z3!#>=7!#>C&=!s+$I!s+$J!s+$Kf0f@fGQ1?fV!#3<$j!s2%!}5$kf5f6f1f2O8!#To$i2L2H!un%Li2M2H!#;7$M!#Ih$n2!#R-%001!#SX&!sF$!#Rh$@!sL?212G!s+$EfCf0O!#T5$@!#Uu'@!#P_,G!s+$!#U|$3!#U|$!#B,/CfBf>O3S3l!#Cv&O3S3m!wI$3fF!#5l$nQ15fG!s2%o!sg0!#V=&;O3S3p!#8+/IfCO2S3qO2S3r!wP$q!#BS$S3s!#BV;3t!t,8:Q12f>O2S3uO3S3v!#Wi627Q28Q2df0O6S3wQ24Q2:Q2h!#Va'!v56!#?z&1021112801f0f=f2O3!sX$H!s+$7!s^-E!s+$F!s+$5!vm6<f;f9O3!vj/x!vj&?f>!#Ey$@!s/$!vL2B!uU%y!zs&y!#EvA3zQ23Q29!u\'T!u\8!t|&!u\88!u\+F!u\%!t]0;Q2Ff7f5!wv%{!td&{!#WWA!vy%i2N2e!sD%N!tU%i2O2e!{d%O!#Wp+!#VW$2DQ!#VE9?OS3|!#VE1!xe;!y8%!~k$}!xo%~!v9&!#Ah+PQ1?f<!#@Q$?f<!#Ak%40!uS%40!t7$!#]$+@!v/23|!v/+41!sZ&1!v/H!v%/!u{S@eS42!u{1!#Y7,2HQ!#Xf'2KQ!#W<N!#Rw'1Ng01C:S43Q2P!#c0-Q2Pf0!#HZ,4!#H&/O!#WNf43Q2QQ2RO2S4!#EC%45!#W<%46!#P,$!#W4$!#W--2WQ!#UIG1N!t/$Pf3!u</7Q!u?N2[O3Q!#UE0!#U''2^Q!#SeF!tT+!#ng-48!tTPd!vS3eQ2fO2S49!vS&9!#SZ%4:!vS-G!#SL-2iQ!#R36!tl%48Q2Pf!#N7-4;!tl2!#R:U!s<&;Q!#Pz,!#RBF!sM&!#PoR!}`$!sf%Pf5!uB/<!sA$Og01CWS4=!#uA%4>O1S4?Q1\Q!s1%@!tc@!sl%4@Q4?!tdQ!tV%!v-'!s4&!y%%<!tt/AQ4<O2S4B!v@F!sm+B!#T7s!zn+!#uw-4CQ4!#Au/S4DO2Q!#T>/4D!#T>,!sl+!#vD,S4EQ2Pf4!s8/FO!#T^81N!uR$!s@'!s9$!{g/s!#R`$4G!{g&G!#TL-Q2wQ2{Q2|Q2~g01D8S4H!sb,1?fMfIO2S4IQ3!xw$J!sk&J!u,,>!ts/KQ2Pf7!s8/LO2S4M!|//g01DSS4NQ!s|$Q1<Q31Q3!#F>%Q33O2S4Of0Q37Q!#Re$3;Q3!uH'3=O2S4Pf5Q3AQ!#Q;%!#Ng$!#Nc&Q1g!#MxC!#JT,v!#HeBS4Q!|8$0Q21!#Fs-S4Rf0Q3kf2!#;M%>!sV$L!s+$!#F9cS4S!v844O2S4T!v8<>O2S4U!v8+4QQ!tp%jf6!tpyVO4g01E>Q4IQ4KQ30Q4LQ!u-23!y:$?!xn/!u783=Q2PfC!yP/WO2!xU0!xX5!#T2-2O2S4Xf1Q!#T,+4Y!#Sq`tQ1x!#RP,4Z!yL,!s^CrQ!#O{$3]!#Op/!z%B!s+$IS4[!uf'A!$+]%4\Q1=f1Q4;!#{Y0!#N7$S4]f0fGQ3kf1!#F$%!xXpQ4V!xB14Q2Pf8!wr/^!xE;>Q4A!x6-4[Q!t{$@Q3jf5!t{wO8Q1=Q4JQ4MO2Q1<Q4TQ1AQ34f8O2S4_Q1A!#51%OfKO2S4`Q36O!#7,,@!#6J,4!#`T1!$3I&Q3!ss$a!#^X%Q!sp%bf;O2S4c!tD$P!tD$=fCO2S4d!tD&3@!#_C$MO2S4e!tD/D!vl/fQ2Pf=!tG/!tS06!tS'BO2S4g!tS&UfQO2S4hfFO2S4i!yY'!|G9!#\s_g01EjS4j!{S&3]O3S4kQ1rQ!s:%!{a&b!{a$S4l!s7'_!{r%3S4m!#]$3!|_?4kQ1x!#YV%4m!|_U!s+$J!s+$!#Y11=Q43!|q'nQ43Q4;Q47!w7%AQ43f1!#3^$o!#D+&7Q!#<v0!}E7!#XV1AfHQ1?fW!we%p!s2%SO2S4qf9O5!{h%i2P2H!#[2$P!{t%!{nBM!{t%!#XJA@O4!s-$!#XR\3mQ3tQ3vQ!#U~'4:!#U~~O1Q3xQ!#Tc146!#Tcs42!#QZ+r!x]&r!#QZ~f8g00B;S4s!#QZWg01FMS4tf2Q19f?f>f:O3S4uO2!#P70g01GaS4v!#P<+w!uT&w!#P<$!#P9K4tQ1;Q2OO2!#OBP4tQ1_f2O2!#NK2v!#NK+x!tb&x!#NK$!#NHK4tQ2[Q1;!#M|Lg01H?S4!#f`$2Q4yf;!s-&4g01HeS4zg01IKS4{g01J1S4|!#Jm<4yf5Q4|g01JWS4}!#M4&~Q!s[E{Q!t/$K<Q4~O1S50!#KNNS51f;f;f!sE00000!$C:@g01K]S52!#xz$S53!#KN253!#KN,52!#xc$!#Jy,52!#{4$!v[$!x6/!#Jr%54O2S55Q1AQ54!#Ju=L:S56!#Ie%4S!y'2!#Jz&57O2S58Q1=Q57Q4IO2O2Q56Q34Q33!#=_%4_Q37f1Q4aQ!#<U'4d!sr'eO2S59f6Q4gQ4i!#G#'4p!#G#1!#6`i!u>2!tv$O2S5:O2!u;$:Q34!#9A$!vk$4vQ36Q4`!vm+20Q1=f0Q38!vW+8f0!v1$!#?z$S5;g01MTS5<!sa'O6!tB,5;!t7&;!sT$O2g01N7S5=fAf:!s4%YS5>!sW$A!s:%!xY,!s5$S5?fAO3O!xL&f:fA!sJ,?f:O3!wK%2fBf;!u-+4UQ1AQ3!$Hm$5@!u{1@!wM&!so$AQ5Af!#@B$!#yR,TfNO2S5BO2S5C!#@K'OO2S5D!$99$!#LA'k!sl%3kfGO2S5E!yO1qQ4pO2S5F!t:&F!#7w$f:!t:,XfTO2S5!sd$H!t:&YfUO2S5IfJO2p-0!s%%Q!#>V/!s%$!#y?0g01O3S5J!s1&\!sK$!#w$'5K!#y_,HQ3RO1S5L!sA%MO3S5N!#yi/5LO2S5OQ3UO3!#yf&!#zV15NQ3P!#z&=Q!#y}-3Wf!#Lv&6O2O4f!#M205O2S5Pf3!#M2,5QO4!#D2Ag01P=S5R!#Bx8w!sY;aS5S!sB7f8O6S5T!#vTA]g01QES5UQ!#zU'O7!#x&:!t7:9O6!t4CQ5U!#{v,!#yq%!wt$V!#OU&5W!tI%!#ywA!thP:!thC!#PJ$!th&a!#}`+O2S5X!v--!tcX!$PFDQ1rQ!#|m'O7S5Y!t9D!sw?5XQ1xQ!vq+!sr`3bQ1xQ!$$Z5!ub<4ZO7S5ZO8S5[!#|pH!s+$!#JM/i2Q4__x5!s4$Qi2R4__x!#Gh$Ri2S4__p!#aJ$Si2T4__p!#7n$Ti2U4__p!#IH$U!#3l>5>Q1<f!#=$%f1f3O3S5\O2Q1<f7!s<+5!#71%1<f9Q1=!s8$!s6%Q3fQ1=!#~'$O2Q1Af7f8O2S5]Q1A!#}a$S5^!#67'!~j%_Q1Af5!#r6%5`!#}t=!#LJ=!s+$Q!s+$R!s+$S!s+$!$Fa$U!$4]'4vQ1?f[fWO2S5a!s2%UO2S5bO2S5cO2Q1=fEfL!u3%LfEO2fEQ5bfLQ5af9Q5cf:f;f=f5f1O>!#ME&V2H!w[%Vi2W2H!$%O$W!#=iA!#VaCi2X2z!#JU$X!s+$P!s+$?!s+-@!s+$!#Mgb!#GV1S!#{M'2Q3u!#FWGf9!#D'<_!#}s%!yU&8f?!#Cl&f9f@!#Ce&f!#i;$<!wn0JfFO2S5dQ2aO2S5eO2S5fQ1AQ5e!#Cg-S5gf8f:f@f?!$<44:O2O2O4Q!#N0-IfEO2S5hO2S5i!sv$h!sN%Q56Q!t=$!#@g,d!#=g%df;O2Q2y!yb+2sO2S5jQ1AQ4If>O2!#Ck+`!#e^1!#[oD3Q1<Q5fQ1=Q5e!tC$!|_%2yQ2z!sB$!#FX&=O!#[B-4IO2S5kQ1AQ33!#@?$!#>q8Q3TQ3OO3S5l!#=]1!#=[1!#c>$ZO4S5m!#Z7B!#79a!#6E%]!#6E25Z!#5uPS5n!#4u,!#FK'f2!#44&3f!#4N,Af!$#Y$5oO2S5p!#3d@S5qf0Q1?fPfLO2S5rfAQ4vQ5rQ38O2!~e$5!xW-!#XXI!}g&A!}gI!#Wmk!~G2!$0u&!$U'$9!#HJ$SO3Q4u!#Sd-!s\-2O!$]x$!#Ss$]!w5$3fEfDO2S5sQ15fF!s2%t!$Qz/2f!|R%2f!$/F@!to9!x&%!~'$=O2S5u!#LZ11?fFfBO2S5!s2&!#|B$5!#Vj%5wf>!s7%x!#U1:!tE-3lQ2VO3!z\$nQ3oQ2XQ!$4g<!vp;;!#69M4!#69;3}!#6903!#69,4!#69,5Q5gf3f5!#5W8!#\F$5yO4S5z!{j$!$7=&5!#5I&2aQ5d!|G$!$V]&6O2Q2kf0Q!$K2$30f9!#56,36!#56X!wy+!t?$O2S5{O!#PD${Q2aO!#QU/2jQ2xO!~02Q2tO!#QU12xQ2jO2S5|Q5<!s\'!#QP/|!t2&|!sO$!#6U%!$MY&8!s6%58!yA$7!$hm%2!#ko&6f;O2Q5nQ!~e$4bf=Q4vQ3:Q4b!~\b!#=Q%!~bK!s+$!$=`32\!#=B'3!}C&DfCO2S5}Q15fE!s2%~!$9l2GfAO2S6!$5Y%60!}LW!#>c,2vO!$7J=5u!{%$!#dk$5x!#f-S;!#5?D!#eKXs!#eK'6!$8#%6!$8#~!$8#$CQS6!$8#~2g01QlS63g01SFS64!zK%!wn$1!$7_YS65!vZ+g01ScS66!#fQ'67!vZ&!|J&S68!#6e,!$7gW63Q6!$p[$!u-C2[O3S69!$7Qa!t>%9!t>GdO3S6!$?D,66!#gn'6;!v#&;!#9w%6<!#9f:!$7;9!tV'2!tV&2mO3S6=!$6}L!#h$,!s2&51f;f4f;!#f&2Q4|Q4}Q1Pf0O2!#gX=>g01T@g01T^g01U<Q64!#eo$S6>O1O1O1Q1>!t'4!#t@%g01UZQ1O!$Tr,6?f0O2S6@Q1>i2Y1p!tG3Y!s'$!$4ZA!vG%:!}c$1S6A!#gq'S6B!#;f$Q6AfAO3S6C!s6'3Q6>O1fBO3S6D!#9]%!sn%<!~d$1S6E!v\$!xI/!#h%%6!#`c%6F!#g~=V;Q64f!%1G$6Gg01WXS6H!s7%Q!#d$'!s5%!tb&Gf7!#cw,7!$JH$!sA'>!#Sl%64!$_g$S6I!tn&!$_L$36f9!#:x$!w5&f1O2f!$0n&4bO2Q!#d>$!$^2$3@fD!sU15O2S6Jf7!sX'hO2Q5!uz%!#Jd<5M!s/'J!s+$KQ5OO3S6K!#K+&!$\}'LQ3NO3!s$%!#b38!sq'6KQ5l!sM,!#b>=Yf1Q!#acEQ!#a^O!#KjF!#^-'S6L!#]NC5UQ!#^^/w!#]CX!#^<,!tAG!#^i,!#]tb_!ui0!sr`!$_P%!$`Dg!$aP$!v3-!srA!$`c-!tq@zQ1rQ1t!v]'8!#`-Z!s+$QQ!|O2!~Y%3g!#I/%0f4!~R-4!#LK$!s@&2!#_?&A!$]d%6MQ5_Q!s+&J!#^X^f0fB!#nB$RO2S6NfIQ5Gf9f:!$]U':!#FG,!$4mi!sx$!#]R%O2S6OQ1=Q6GQ63Q6GO1O2S6Pg01X:Q6IO1S6Q!#?J'XbS6R!s<$O2S6Sg01YC!#t8$Q6RQ64f@f9O2S6TO1S6UQ6H!s7'V!#6i+!s8$!#6N&T!#R>&!w=$9!%$#'!sA$@!w>%S6WQ64!#t<%6X!#B'$ZaS6YQ6?Q6Rf0!t]%ZQ1AQ1>Q6?O2S6[!#8~&Rf1!#>}$A!u:%[IS6\!s`&2!s`%]!#H40S6^!sc'!sq$_Q25g01[fS6`!s_&3O1!$;N$0000i2Z2Ha!w<$ZS6aQ!sW$!sh'\!sX,O2S6b!t9-!sU$cQ1<Q59Q1AQ4ef=O2S6dQ1<Q!$6r$3BQ6bO!$77-5DO2S6e!sC$jf@O2S6f!#;d+4qO2S6!sa$4qfHO2S6h!t/$HQ1AQ5G!t^,7!t^%i!t'$;!t''IO2S6j!vJ$?fZfVO2S6kfKO2S6lQ6[f:f0f=O2i2[1!ug%[S6mQ6[!wA'!t+';!t+%n!$'>%[S6o!#iQ5!#9p2!#:Z&3SO3!#:N,UO3O3S6pQ3QO2S6q!s^4OQ6p!#:E%S6r!#u`D!#u8$f2Q5P!#u^,3W!#uT/6s!#:or!#:BB5V!#:B/S6t!#u,S7O6S6u!t5G!#:6l5V!$ql06v!#8QC!$q&N5ZO8S6wO8S6x!#8M\!s+$S!zB6!#4F$5o!#Z_'!z&$yO2Q1<f5!s<+2O3S6z!#8U$=f5f2O2S6{Q3gQ!$oV%GQ6M!~:'S6|!#8WR!s+$Sf0Q1=fGfNO2f<fGfN!|`,<!|`%}Q1?f]fYO2S6~f=f?f2f3!#8s&i2\6__sat!#XL$\!#9'ni2]!t&%!$>+$]!t0'!#9A+!#44,`O2S70Q1AQ4`!u9'UO2S71O2O2eQ6VQ6WQ6XQ12Q6ZQ6^Q6aQ!#5a'!#5W$!$'~$5!#5W,6eQ!#5B$6gQ6!$sl,6N!#I~%NQ!#4~'6jQ6lQ6mQ!#4#=6r!s/'q!#3:DZ!#3555!#35+!#32suQ!~]?!#E|F_!#E|G!~l&_!~lN!~?E!#G>B!#I1/72!su+6w!#Ci^!~BAf5Q!~5&Q1=!#n9%!~0&6{!#n=$5O2Q!}q_AfNfG!}q,!}b&WO2S73!}b$6f7!#CW+!}Xs!}N?!#QR&Q!}8M!#At&3O1!}48!sF'7!sF$!}$0!#h`'!#4f$f>!#hd+!uk~!uk2!tn%UO2eO6S7!#y`$!#VC,!$;F&7!$oP%75!v:&Q!#_:,\JS7!sQ-!#_:%77!sQ&O2S78!t#3!#t2%S7!$l|%79!#7k'Q6XO1O2S7:!sb%;!s_,7!s_-!%RC%7<Q!sO'=!t00!#i^%S7>!sO&>!#Y%%Bf;O2O1S7?O!%7s%!s\/=!$`M$7@!s\&@!tf-4!%6k$O!uM+A!ti0!$<a&7!%Pu%7B!sb0Df=!sb/CQ6HfEf!t;$D!#Io+E!#Y?-4!sG'E!#YH$!}M&>fE!sJ+7EfE!#Ix%7FQ64fFf?O2S7G!zr6!vc,GQ6NO2S7HO2S7I!t{$HQ6]O2S7J!wn1I!$=?$SO2S7KO2S7!$,5$Q7L!#9i&4!s~,6k!#G8$T!u['M!sQ$6Q5aQ5bO2!#=?+5!v#%S7N!t=01?f\fXO2!s/%V!sI%OO2S7P!sp$O!sh,6!sh'Q!sh06~Q73O2S7R!tv&R!#;5&9!t50^fZ!t5%^fX!t|'SQ1A!sE&_f[O2S7T!s2%YO2!u3/9!tI'U!tI,1?f`fZO2S7VO2S7W!tJ$VfJO2S7X!uZ3af!w1$Y!s2%!t8$!sa$[!u&&[Q6n!u&$C!t+,bf\!tC%\Q!#K?$cf]O2fMO2S7]!tV0df`O2S7^O2S7_!sv$^fUO2S7`!tV3efaO2S7a!s2%_O2S7!|A$c!tV&c!uj,?!}J%d!te$H!t;,ff!xt$S7e!te&gfcO2fXO2S7fQ6[fBf0fJ!#bU%[S7g!#Lv5CO!$Z_&!sI$h!#:2&!$^j1!$glD!$g?,6w!$fbI7!$`/&4\Q21Q!$&2<S7jf0!u',D!v/%k!vi&jffO2S7l!s2%dO2S7mO2f:f;!$[@%!#7}%i2^2H!#re$^i2_2H!#v>$_!#81AV!s+$!$6Uc!#;jd!#6$+BQ5BO2S7n!yC&nQ63Q7EO1S7oO!#t7'!taF212[i2`2Hn!s2$`i2a2H!%hZ$a!s+$!$^sn6<f!$^s~!$^s668f!$^sr6!$^s+7p!wF&p!#xN~f8g00DgS7q!#xNM!#vy,Q7!#vt+7!$`u%7r!#vt%7s!|p$!#vt;!#u{B!#u'-7!#u'+7t!t6&t!#u'%7u!t6-!#u'56=Q6BQ6CQ!#ps+!#pe07!#pe+7v!t'&v!#pe:Q6OQ6PQ6QQ6SQ74Q!#A;$7;Q!#@7-7!#@7,!$1j%7wQ!#@%'7AQ7CQ7DQ7FQ!#=i77IQ!#=H-76Q5IQ!#=?$!$`i%7x!#=?+7MQ!#<_$7PQ!#;~-7!#;~,!%<}%7y!#;~+7SQ!#;1$7WQ!#:k-76Q7YQ!#:Y$z!s]&z!#:Y+7\Q!#:8$7_Q!#9r-76Q7aQ!#9`$!%<U%7{Q!#9Q'7eQ7fQ7gQ7hQ7iQ7jf0Q7k!s\$lQ7mO2f>f?!#6S0!wC$^!s+$!#6G~!#6Gu7!#6G,|!v&&|Q!#6?U!s+$`!s+$!#63t7u!#63~!#6377s!#63s7q!#63+}!w2&}!#63a2Q12Q2@Q!%t96g00F=S7~f5!t3$!%CV&EQ1IQ1JQ!&1,%LQ!&0q>!$'z-Q2J!%:`04!#?t$f9O2S8!%iAH500S8!$4T'!&1C2!$g803Q1?f?f;O2S82Q80O2S83!vV%83!&1L$!#6N$f1Q!&1<08!%|g$Q2U!#7\-!v?1?f>f<!%m$%84!u`'!sI0Af@f>!sI'5Q12Q5}Q5~!%m92GfCO2S86!ti&6!%JfA87!t50!w$/!%@O1!w#+?O2S88!w#KQ!$C+1!vf$EfAO2S89Q88O2S8:!t{&:!$B~%8;!vi%i2b3IHe!s3$b!#;P-!v81BfAf?!%m$&8<!v9$sQ5t!%lt/2eO2S8=Q1AQ2e!v3C>!t00!u{/;Q!uq4!$CeIQ1!#\P012f4!%AO/5!%AOH5!%>/TS8?Q!%AR'!x3%BO2S8@!wX$?Q!%A/A!sN&!%A/l4<Q8@O2S8A!%@xM8A!%@xfi2c2e!#:O$c!xH17!v8&!tg$B!xR/S8CO2!$HO/Q8C!$HP+!sg'F!sg&!{A$D!sg/!$Hp+Q1N!u?$!s@'!s9$!|&-5h!sk&!}{$EO2S8!$3x%8!$3x0!$I7$!{6+!#7o$8GQ6Y!sd$!%0%4!#hD$!#PB+!$'qBx!&6U%6!~M$H!#eP&8I!#PV:Q6[f!#<m$>S8JQ1<Q!$YH'6O!%`U&DO2f0Q!%od%s!#7R$K!#a2&fHf@O!$Jk-!$uBD4S8LQ!#SG$!vL%MQ!%Cp-5d!vm&DO2S8NO2S8O!vm&O!w}'LQ!s?%P!~304NQ5dQ8N!vo&!sf$QQ!#~a&f!t:$RQ!#Ti,fFO2S8S!#3\0S8T!#}q%6`Q6?fG!#~@+!uQ$ZS8U!#~:4fGO2S8VO2S8W!#4F,ZS8X!vu$jQ8KQ5kf3Q4OQ1AQ4`f<O2S8YQ6[f6f0fC!#V`'8Z!#V`1fKO2S8[!#V^'8\!$O2+=f3!wE'i2d!#qq$!#?%$d!su$!$c-Ee!s\%!sl%e!sb%S8]Q8QQ8TQ8UQ!u9/8W!u9%8YQ8ZQ8!$tj$!%FtT!{0F!$20&S8^!#nF+!%GIC!sg$A!&=4&8_!%GP1!#XN&fLO2S8`f8O2S8a!z}'!vTM!vJ1bO4g01\hQ5d!zZ%Q8b!v]91=Q4IQ4CO2!ve2!%?t&?Q3!#EO+!ta^cO!z]$8OQ8PO2!{x&!{h$d!{x,!#4U%1>Q!zx%e!{n1f!{n0H!{n5g!{n6HO2S8hO!$-}08i!uy$k!{`$I!$~}$!%?l$3Q8hO!#75'E!s4&!%?H,4Q!#yX$5rf=O2!|<'D!|<'!|9,8`!|/'!#9{&!zX5!$dBD!zX@!%?@-4l!%?T$8j!$:o3!siC!%?#&8j!%?#Z!uX-=Q!%>m&!%%U$!vw$!%>c+!&-w2!#u@:f0f!#m?%fMO2S8kQ3@f8!#Q[/!zF%!%-pE!zF,!s+$M!sl&!$o[$b!$Y&,!&F[3!s+$!&Mk$!%ku<@f?f=O!%ku-8l!v%$3fCfBO2Q15fD!s/$!$Y/-5!#X=%5v!#DwBm!t>0!$X\&vO3S8n!&Gm>!&G@%cS8o!$Y0+S8p!#Ov%8;f!&Fv6!ud&!#Ov7<!#Ov2!s^-!&It$22Q!&IR8!tR%!&Hg%8q!%jv2!#II$@!#9z$r!xg&:O2S8sO2S8!#\f%8t!&I#N1!&I#&1!&I#%!sY$!&Hy6:Q7~!#_l%2S8!&0z%8u!#R$Ai2f1k!s1$f!vX-1!#R#IGSS8v!#R#vg01]VS8wQ44Q!#QzNx!#QzG8wQ!#Qq'!#]o%8y!#Qq@x!#Qq6!#QW'85Q!#PNI!uI&!#PDZ8wQ!#P;'!#_B%8z!#P;&{!u3%!#P448<Q!#O098w!#O0dg01^3S8|!#6>,2Q!s5'O2S8}Q8?g01^SS8~!sH'>Q1>O4!sP$}Q8@Q!s@/4<O4S90g01_3S91f1!#FQ$9!s|,Q8}Q!s?$1O!$EX%93!s=%f0!sq,2nf!$Z+$O4S94!s>/Q1N!%lR/95O1S96!v0$Sf1O2O4S97Q97i2g1rn0112g!$Z/2i2h1qn200112Y00012012h12gi2i2b!&_u$0!s[/11!&BC$!ug%90!uD12!u6+!ty/96Q2P!tb-8Q98!t]9!tX7!t013!s}+f1Q2n!vW$4!s]7!u101!t/&ii2j2a!uM%[!sB,j!s'$f1!sn4!$^3,!tR&!#Qv'w!#RV'99!#RVM99!%lPkc!{h17Q!#RF19:!#RF29:!#RF08wQ4FQ!#R<>99!#R<98wQ5h!{9&!$dO%9;!#R228GQ8LQ!#O+-8w!#NG$O2S9!$-d%9<!tY'!#Nz%9!%\C/g01_Y!#N|%!#KA;e!#KAf!#Jl,8^!%k7C9>!zQ$_!#Jr%1!#Aw0S9?Q!#J\c9@O4g01`:!#J\+9@Q!#I7&9<Q9=!v>$`_S9AQ4^!#=C%!wZ$!xy$!#=g$^!s1+8S!s1,wQ4CQ8V!#A#2Q9AQ2s!sP%5jQ8W!sV,!#H`%!sV2!#J^$GO2!#J[+HO2!#Q[/IO2S9C!s^3!#J_,J!#J_2!#J\5JO2S9D!#J\0g01aPS9EQ4`Q9C!v&$b1S9F!{U'CQ1>O3O!#DU$2Q5r!#F{%9D!zG$rQ9D!yy&bJS9G!s8,O3!t5%g01bjS9H!s@'!uM&!s1%!{q'9GQ3:Q8[O2S9I!{:&I!s6$!t|'g01cQS9J!sN'Q1AQ8[Q1>!sm&AQ8`!sm$=Q8`O2S9K!wn%9K!sJ$!sm-d8S9L!sN'!#]T&`!u]$!s4'wQ3@Q8kO2!s<$!s`,^S9M!sA,!sR%k!sJ$S9N!vP'GQ3!$7@%f!}A$OO2Q3B!sm'!t'$BQ!s<$!sT%4!#]x&OO2S9P!s>&EQ4W!s>&PO2S9QO2Q!w\,Q!tC&R!w_+4f!w_&!sZ%QO2S9S!za$fQ9SO2O!t:%!s3'!t]+9H!s;'!w_'S!w_22PfE!#5i-T!t1&RO2S9UO2S9V!wx&VQ9U!w1,Q9JQ9T!s9$!sD$U!ws/!si%SO2S9W!t3&F!t3/XQ9WO2S9Y!x4&Y!x40Q9LQ!sI&!v0'W!v0&Z!x2,2PfG!sz/[!tD&TO2S9\!xK0Q9MQ9[Q!s<%!sw%\!y$/!tp%H!st/]!st&!ux$^O2Q9]!xR/9]Q!s<$!sc+I!#8T,!s`%VO2S9_O!#8c06~!vM%6~f!%|r$f9Q95O2fD!sG&7T!wq&?f`f\!$7I$f9fGO1!sk$!&}v%!t0%!|N$O2fAfH!sE&!&vc$!sE&\O2S9`!sH$Ff!~B$!#33,]O2O2S9a!#4?%?!wB+6[fGf0fWO!#U{3!s_%_O2S9!$_I$12[S9!$>Z+f8O2S9dQ1Af8Q9b!uU%AQ1`O2f3Q!&o+$;!sl&bO2S9e!zI-fC!sV%C!sG&cO!$g5%EQ1N!&$'-O2f6Q8RQ1Af!#hO&fO2S9f!w0&!$8HV!$MbCr!%<Y5!$N?E!&J&%!%y3U!uA'=!%o=$Q1Af1!y?$!#8',!#W&%f0fBfIfSO!%w+-_!s+$P!$%Ed!#W0'!$$W$Pi2k2H!&H~$ki2l3H1!%M3$li2m3H1!yK%m!#da>n2r!s~%ni2o2q!s2%oi2p3H1!#RU$pi2q3H1!s@%qi2r2H9!s2$r!tF%!s+$^!s+$g!s+$!&xO$_!s+$V!s+$W!t|%!s+$L!s+$!#YL-!$&s-!#YXd8lQ8mQ8nQ!#WU+{!#WU{!#W548wQ8rQ8sO2S9!&gX%9g!#Vzz8v!#Vz'9h!t;&h!$%|F!#Vu12!&w@+6!%hi$5!$&}$!#Qu/9f7f6!&w:89f4O2S9!&Qj%9i!#]/A9jQ!#X0?HiS9k!'8\$!t<+DQ!'5%$!#X-,H!s9&O3!s2&7O2!#XP%!#5O&1>!u;2!#XW<!&w4%9O3!#Kn%52!#k&';O2S9l!#5[$!sB$8sO2!#XY59m!#XYG9G!$'U$:O2S9nQ9lO2S9o!v[&o!#Xb2T!u7/9m!sr%!#FE$;Q8J!#tn'<!%@[+O4!#?G&lO2Q9H!#^a$!u<$p!uI&<O2S9q!sn&<!#G5-=O2S9r!#9]/>!x=3!#G5/?!#G5?88!#G'0Q6[f2f0f5!#:r4!sQ&12[Q9>Q9?f0Q8Bf4O!$YC-ei2s!#rE$!|$%s!s<%!v}29pQ9qO2S9!}?$t!vw$s!s9$O2!#eP&<O3!#\F-1!$-n3!&u^%!y>'!sF0CfB!&u[&Q1!%H2'!$/30IfDO2S9!#aL%9u!%@,L!zX0!#]`'!zO$8E!zE/@O2S9v!#]X5!%xu0!z/%GfBO2!#Rb%!$@/%9w!%x{3!$-i=DfC!&tk'!}x$_Q2`!&t\2J!#O7$xO2S9y!t2$x!uoN!u_'2!u_'!&I/J!%z+-!%xq%Q9BQ4zQ4{!%yAAQ8SQ4|Q!%yiC!sN${Q4{Q!%y`Pf4f4Q9B!sC/0!%y^6!#Xu052f3!#V_%z!%yZ29z!%yZ04Q9B!%y[25!#SE%2!xu3KfFO2S9{!#v%$9!$@9%9|!#X\-f3f5fBfAQ5yO4Q1<Q!x9+5O!#Q8$eDQ!si&g01ekS9}!sG$!s9%Q1=Q8VQ9{!x1$!sA%1?fLfGO2S9~!#ur%=Q8hQ9~O!tp4MfHO2S:0Q9CO2S:1O2S:!ts$:1Q52f8!s>$O!$a$%AQ!sO&g00!#YA%?fNfIO2S:!%Jk$!%N5$Af0Q52f!#RX%:4!uc+8Q5=f9Q9DO2S:5!$`M+!s9%!w',!sI'6!%'I-Q9D!%'e,:6Q9D!$`Q%:7Q:4!#f$$fKS:8Q1?fPfKO2S:9!#S=$:!%vR&:!%;G&>!#RL%!v&-RfMO2S:;Q9OO2S:<!|V1S:=!#7i%!sL$>!#7l+!$s%%1>Q9P!sZ3?!#7e/P!#{U3:@!#7h/9Q!#7h0S:AQ9EQ1?fSfNO2S:B!t2$S:C!#S<,P!#Wr01?fTf!u8$D!#W{&QQ8wQ:D!t,$!#S8$!s3&S:E!#S;+S:FQ9H!sA,G!uL'Q!yN5Uf!tU$HQ9SO2S:!#X'%:I!#T6%!sw'JQ9JQ!sL+K!zv$S!#S7-9U!sw&Vf!tB$LQ9UO2S:M!wb%:M!#S#/S:NQ9LQ!sL+O!uy'U!#X611?fWfRO2S:P!#SU%!#Rr'S:QQ9MQ!s?&S:RQ!#Sc'!tX%Xf!t{$S!#S=$:S!s_,T!ve$!s?%S:U!sY,YfTO2S:VQ9^O2S:W!{r29_O2S:!#7b0[fVO2S:!'4$%:Yf;!|t$I!%bN%!#X?&YO2S:ZO2S:[!se0^!s@%!tW$]!sh$\!}>%^!sM0_f!sb$_!t4&_f!$S%$!$dO,`!#ST$S:`!#3@%af\O2fLO2S:af=fRO1Q1<!#Cl'!td%^!~r%S:bfBf2O!#Sh&9bO2Q2;!vM'cQ6[fC!#SZ-S:d!#S]2aO2S:e!#?s&S:!%37+f;O2S:g!#SD$:eO2S:!&qu-?ff!sc%!#G1%:ifF!uS$2Q9rQ1Af!t0'dO2S:jO2S:k!%tt5!%1f1!%El/N!%E_;6KQ!&{p?!%j7-!%1ct!%0o96!%~vH!%0l,!$~`=!soF!%F0,!$}oD!$|x,!$7F\!%E74!%1-$!$}lYS!s+$T!y+6!$}l$4!~v%f1!%BE$!$~#$5\O!#Z@%1f4!#8H&!#O$$Af3!s/%GQ!%z3_!%z#%!%s=$9ffUO2S:lQ1AfUQ9fO2!s:$fJQ1?fjf!|#$mfKfLfZf8f9O;!#I9&!#X7K!#Um-W!sX$q!s+$r!#Y=A!$&7$!#nrB!#WQ-!#Wc$!#WW:!#WK/i2t2z!#KU$!'Rq$LQ9GQ:3!#>Y%ng01g<!s6%Q:8!s?'!#=}&!&~O'!#jt%!#:Y&!#>O'o!#=@0!#=q%K!#N\-!$wZ%!#>i%!sT1!#=k,N!#NR?9O!#=h0!#=e%Q!#6`$p!#?l$9FQ9N!#=W':;!#=N&OQ8wQ!#?w%O2Q:<!#iX0!s@&!#==&!s1$!#==,!#>k'q!#5x%q!s6$!t^'Q9J!sI'Q1A!#?,%!#=-'QQ:E!vW%:E!#hs3!#>a%Q9R!#<a+!#=|%!#hL1!s<+!#<O$S!#=>-:MQ:L!#h'-!#=n%!sP$G!#=8&Q!#<:1\!u\/:!#kj%!#<i%O2fG!#</1WO2S:r!sZ/1?f\!s=%s!sc&s!'CZ$!sG-]fXO2S:!$4A%:tQ:Z!t+$AQ!#<\%_fJO2f=fP!#;e0!#hE%!#;[$9a!#;S'!#;P&U!#;P&Q!#gf$!#:}&!#g\$!tO-df_O2S:!#R/%:u!uD&!t,$!#;&/9eO2!$fo':jQ1?fhfcO2fJf9!$<8+0!~7'P!#czN!~c%!~I%!~iB^!~iT!#c<MO3O6i2u1l!t3$u!$=5$=Q9CQ:0O2Q:5Q!#Ix&Q::Q:=Q:>Q:?Q:@Q:AQ:CQ:FQ:GQ:JQ:KQ:NQ:OQ:QQ:RQ:TQ!#CL$!#C8-!#C-$!'_9%!#Bt-!#B`$:]Q!#BB$!&3K&!#B0&:`Q!#Ag'!#AN':cQ:dQ!#@c$:gQ!#@O%!'fQ%!#@=,!#@%7!%KL5O!#@+,M!%^eG!#@S-!&A}G!%?/&Z!#@DD!%<9F!&;CJ!%_fn_!tH16u!%Kr=TQ!&@wI!%K,E!%\UJ1v!#ABf!vx4!&=}+!%@4aB!#AL912Q1Af0f4!%hm'6M!#gO$!&=B+2!&=B+=!#jQ$Q3h!#A[%8O2Q5!%0D$LQ5^!#]>9!#A`NQ!#Af1:!%p2$2fJfUO3Q9ffUQ:mfJf@f1fKfLf=fZf8O=!v'$!#AY~!#AY~!#AY'!s+$!#AS%!#5q+i2v1s!$9f%v00!#p{$u!s'$!sQ$v!s+$b!$u9,L!#rO'!sm%!#rO:1!#c%/BfAf>O!$M%,Q!$jn'!%~{1HfCO2S:vO2S:wQ1AQ:v!#c-R8D!$BUR!&vK+Q6@!%sy&!%s=D!$fq&9v!$fG1@!$;#,8E!$:j,8N!t?$!#BW,9uQ9BO2S:!%#3%:x!#a#-Q:8Q:vQ8NO2Q:w!s\'!$6T+9GQ9xQ8S!v?3Q8dQ8fQ8gQ8iQ9E!#a7'!#[O'8V!#[O09~!#Dv%8hQ8wQ!#aC%!#[F$!s3+!#D~-!#ae'!#Fs$!s1$<Q!#aF'!#aA$!sU'J!#aC&Q1A!$5f%!#Dk'DQ:n!uF%:n!#Dk43!#`|-9D!#ZY4OfJO2S:y!#I2%!#E#0!s<'!sV%[!#E#/oQ:9!#E#/!#Id$Q!#E#%!#H<%1!#E#0!#G]%!'vC&!#GI$fA!#Dv'9SO2f9fFO!$,`/!$21$Q6[f>!%<Y-!#X,+9\!#W{&!#5G%1Af6!#F=+UQ1Af7!#F4&1!#Dp%9Q:r!#CV-Zf;f7!$Xa-!#COQ!#CI$!#B{~]!#~w,!#3N?!%$~94!#~<2212M!s+$!#}R3!v?%!y~$!#~O1!#s}&!#~<z9k!#}D$O2S:!$Pe%:z!#~<F!#~6%!s+$f!z7$1Q!#}%BJ?S:{!#}%1!$Yb:!'EZ$!$%P1g01g_f7Q1?f;!&RB%:!#n9%:|f!'ER>:Q:{!u`,!%'t%:}!u`V!%:{JKUS:~!'HI1!#8/D6?!#7^9!&'u'?O2!v;'!~z%6?!$&-$!s3'4!#7f'6?Q!#7f-1K!#m`$i5S;0Q1!&sq$2!s/%8!~R$!$Nu'>!$#a0S;!%r&%;1!#8>/!sm%=!#n{$?f=f!&|P%K!s%$!tF0!'G,+!t+6!#\e$Q;!uU%!#qI$!$wdB!'Zs\zO!%`1F1zQ1xQ!$xE'O7!$xD;!u_,!$O\+!${#'!uH+!sS$>!uN~1q!uN'8I!t|H>O2Q6[!tj,!$UT'2010!#3;$0f5!%8=6!|i0;Q:~!%5_';!%2/%;3!%5_Z2=!#3QFLkS;4!#3Q/f1f6f3!~J$f5!~f$!&WN0:Q;4!~`+;!%\n%;5!~`Ni2w1!$4c$w!tt-1!~e>!$4W8!&8B$;!%3f%;!%3fB;!~7$13!+@H$S;8Q15f:!s2%9!tB2:f9g00NAS;:f7f6f4O!tP+!'T|3g01iRf=f9!}q%!'U&%=!&m~$S;!$WG%;;!#6V?<Q;:f8!xm$3O2S;!$WF%;<!xmZ!v}%g00OWS;!w&-!u{%;8Q!ui:PCS;>!ui3!#GwFOQ4=!&<B&!s1~!s1~!s1~!s1~!s1~!s1~!s1~!s1\1PO2!s$~!s$G1!$3M9!#@C'\Q6?Q!&F;$!s%,^!&Fs$S;?O1S;@O1O2S;A!#@m'S;!&EV&;Af3O3S;C!s6,4O3S;!%S\&;A!#@v-g01jeS;Ef;Q9nQ1?!&Cx%;FO3S;!'RJ%;!'RJ/g01l9S;Hg01mIf:g01n1S;I!#AP$9O2S;JO1S;KQ!s:'7O2S;LO1S;M!#QL$!#5h&;Ef:Q;JQ;LO3S;!$/e%;NQ;AO2O2e!#<<E<Q;>!#6O-!#ol%;O!#6OYi2x2op!s2$xQ!#6PNQYS;P!#6P2;BQ;CQ!w?=oCS;Q!w?%!w6%!%jT%;R!#Df0Hg020XS;Sg021CS;TQ!xs%UQ;TQ;@O1S;Vg021af:g022IS;WQ;KO1S;XQ;WQ;MO1S;YO3!wD2Q!wD/Z!tI&Z!wDQP!wD/!$bV%;[!#:m^xg00RoS;\!wCMS[S;]!wCR231S;^!wC/!$/C%;_!wC54DS;`Q;Vf:Q;KQ;MO4!vg0^!vg/a!sm&a!vgQ]!vg/!$[B$Q;b!vg`Q!vbOU1S;c!vbS4nS;d!vb/e!u/&e!vb2Q;SQ;UQ;VQ;`Q;Uf:Q;XQ;YO4!zQ2d!vh/!&l%%;f!vhQc!vh/!$U#%;g!vh`f0O!s6%1i2y2f!#F`$yi2z2v!s2%zi2{1!sI%{o").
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
  intros a b. unfold mkXor.
  destruct a; destruct b; try reflexivity;
    try (destruct z; try reflexivity; cbn [ed]; rewrite ?Z.lxor_0_r, ?Z.lxor_0_l; reflexivity);
    try (destruct z0; try reflexivity; cbn [ed]; rewrite ?Z.lxor_0_r, ?Z.lxor_0_l; reflexivity).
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
Proof. intros a b. unfold mkLtb. destruct a; destruct b; reflexivity. Qed.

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
  intros op a b. destruct op; cbn [sem_aluw]; try (symmetry; apply zw_opqw).
  - smart. symmetry. apply zw_addw.
  - smart. symmetry. apply zw_subw.
  - destruct b; try (symmetry; apply zw_opqw).
    pose proof (Z.mod_pos_bound z 32 ltac:(lia)).
    smart. rewrite (mkShl_ed E) by lia. cbn [ed]. symmetry. apply zw_sllw.
  - destruct b; try (symmetry; apply zw_opqw).
    pose proof (Z.mod_pos_bound z 32 ltac:(lia)).
    smart. rewrite (mkShr_ed vb fb E Hv Hf) by lia. smart. cbn [ed]. symmetry. apply zw_srlw.
  - destruct b; try (symmetry; apply zw_opqw).
    pose proof (Z.mod_pos_bound z 32 ltac:(lia)).
    smart. rewrite (mkShr_ed vb fb E Hv Hf) by lia. smart. cbn [ed]. symmetry. apply zw_sraw.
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
