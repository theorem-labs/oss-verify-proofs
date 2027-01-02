(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_fw.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 2 of its 29 lines of code are new or changed and 804 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/P/Z_fw_read.v of this fuzz target, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import InitMem Z_kit Z_dview Z_drep Z_dkit Z_defl_iface Z_slow_model Z_slow_kit Z_adler32 Z_fw_model Z_fw_kit Z_fw_high Z_fw_tail.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState DeflateLz FillWinModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Z_fw_read () := KReplay.lz_vm "##P_I47Corelib4Init9Datatypes4list00!sF,7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z2leK!s`?1C!tF15Logic8eq_ind_r!td=bool00C!sF<andb!td<3le!sC?t!sC>addC99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z6ZIface7zlength!t'yarr_inb!t'x8arr_make!wS,5Lists7ListDef3nth!vo<6to_nat!w7=sub!v2}getI!z?72eq!{;>8ltb_spec!z]<8BoolSpec!|%@!ul=8le!t0%K!{gA1K!u4;1K!~/A1I4!tJ&9micromega:ZM!s1';!t_%!w3$00K!sR56VarMap1t03!sD@2!sD@!tT7!sD,!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eKind!#3s<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr02!#6Y<8positive!sKI3!tfD3Op203!srG!z8>!vf$!sF=6option!yJ8!t\65!v@E3!sIE!w}G3!yP<8B!sJ&!sH6!|]-CZ!sT$Checker_sound!sXA=!sX0C!|5<4find!#3+A2!#<S76eq_sym!t%+!#7[$4List<nth_overflow!tJ6;ZifyClasses;rew_iff_rev!#6J2Peano2le!#=?=6!#;=%!#8n;of!#8n@max!tpB5mkrel!~<<3nat!#7M44Znat5Nat2Z6inj_le!t4Eapp!sK68ZifyInst@!uA%_!#;8$_eq!tB>9is_nonneg!#8r<max!#9|6!#8R%or!#C;-!s@-3and00!#8mA!}97!#8m:!}eE5Psatz06!sOK2K!ws@!sEB1!t5K4!~|>3P!#<M0!#F:53!vBN!#3lF6!sJF5!#5qH1!zF+4Bool!s'$<andb_false_r!yl<7sub_0_r!#BRw<!#BR%!#D]$!#C\{len!u5}len!u5~arr_up!#K%x;!wD'!t/~r_of_list".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition rb1_adler (s : deflate_state) (b : Z) : Z :=
  if ds_wrap s =? 1 then adler32_len1 (cs_adler (ds_strm s)) b else cs_adler (ds_strm s).

Lemma arr_get_of_list_nth : forall l i, 0 <= i -> arr_get (arr_of_list l) i = nth (Z.to_nat i) l 0.
Proof.
  ltac2:(KReplay.run1z (kr_t_Z_fw_read ()) [] "##Zep%1p%2p'2g0000S10g000PS11O1Q11g000nS12g001JS13f0O!s2$hS14!sE%2FS15!s1&fS16Q16g003DS17Q13f1!sV$3aS18f1g004>S19Q13g004[S1:Q11f2O2S1;O2S1<O2S1=!sY$68!s{%7US1>Q11Q1;Q13O3S1?f1O3!sJ$93S1@!sM%9OS1Ag009oS1Bf1Q13O2S1CO1f2Q13O4g00:LS1D!sp$!sh$S1En010!s#$2!ur%F!sr%;iS1GQ11f0Q!t,$Q1Af2O1f3!sp$S1HO3i201zpB0120Q!v$$!tm$1Q!s^$Q!v/$Q!v&$Q!u}%!uY$IQ18f2Q!uv$Q!uq%!tt$JO!sE$KO2S1L!sZ$!sP%f0O2O2O2!tT+Q1B!uE%!t\/MQ!uL&!vD%J!vD$f2O3!uT1Q1HO3!u$13!u$7!tO/Q!ti%O2S1NQ1Mf0!syBf1!sx4N!va,0!u'+Q1!tk=g00<CS1Of1Q1<!xT$<eS1Pg00=IS1Q!s=&Q12Q1<f1O2Q1=O3Q1K!t?$PQ1Qf3!w$04!u6%R!sZ&Rf3O2!wm<5O2S1S!s}%6Q1SQ18f5!so&6!v%'T!wX-f5O1f6!wP&U!uN6UO3f1Q1Qf4!td05!sq%V!uW$=e!tJ&!u7$2!s3+Qf5!x[$Q1SO3!tp&6O2S1W!uc'!sR$7!sR%7!sR&!uQ3!},$>GS1X!uL$f1Q18f9!tV&:O2S1YO2S1Z!z$0f9O1f:!uN&[!uN6[!uN%!tO$8O2Q1Of9Q1Y!u:&Q!s3+2Q1Yf9O2Q1ZO3Q18f:!tH&;!ux%\!w~,;!s@&!~c$]!sc&]f;!wv9XQ1XO2S1^!s4%f1!u61=O1f>!u6&_!u66_!w^'<!tD&=O2S1`!wV$>gS1a!sn$_O2i212H1!zZ$1f0O!uj%`f<O2p-0!sK$1g00?AS1bg00?aS1cO1Q10Q1cO1g00@MS1d!sN$d!sQ%@kS1e!#5M'ff2g00AIS1gQ11O1O4f2Q!sF%1O2S1hO4g00AgS1i!sF$g00BES1jg00BiS1k!s;'CTS1lg00D3S1mQ1mg00DSS1ng00E3S1oQ!sQ&Q1lQ!sG$Q!sB%WS1p!tf%FBS1q!s1&eS1rQ1rg00GJS1sO1O!t[$tg00GoS1uQ!sP'HVQ!sE$2S1v!tx$I;S1wO7g00I[S1xQ1mO1Q1j!tM7Q!td9Q!t_$Q1vg00J=S1yg00JdS1z!t@%K!xy%3O2S1{Q1tO3O4Q1wO7Q!t<&g00KjS1|!t&7f4O6O8O8g00LN!sG,nO2S1}g00M0f0f2Q1a!z&$X!z8&5g00Mbf0f!yx$XO3dg00NN!tV%f1O!y{$~i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x!yp%5i264__x2!s4$6i274__p!sB%7!y~+Q12f1f0!~M%1!#3V$f2O2O2f4pB1000!s++125!s+$6!s+$7f0!|Q4!|F&g00NmS20!|L1>O1f?!|L%21!|L521O!#4w&?O2f>f1f9O5i287__arith!uY$8!|C,i291bn2002129!sp&!sx$11000i2:2b0!sZ$:!s+$9i2;2H0!sf$;!}'%Qf8!xc$!v''bQ!|v/!|k%Q!|R&f1Q1hO4Q!|A&!z=ZQ1yQ1{!ys2!srY{Q1uQ1v!sr4!zb93!zb%Q1}Q1~!yd%!yX%!yO%!yG%!y11Qf0!#8L%2!#BS%f3!y$:!xz76Q20!{U&!s1%\!x}1:O1f;!x}&2!x}62O3f:!xs$4!xh-!x$$!xc31!xc'!x]1<1H!sZ$<!#6a'Vf4O2Q14Q15!ta$5!u+2f0!u1$WQ18f6!zK&7!#=9$!u1/6O1!#;`$4S23!u163!#?^%9g00OM!s[$U!v8,20Q!#>,$!#=q4S24g00OiQ11f6!#>H%Q!s:$PJg00Q5S25g00QOS26!#>}%S27!sO&O2S28Q12g00QoS29Q27O1S2:g00ROS2;!#?r&2!#A8$Rlg00SQS2=Q11Q25Q29!sc%T0Q27Q2:Q!#:N$2:O2!tY+<g00TR!s=$!s]$!v-$Q11f0i2=1x!ul$=!sp$1Q!t@%0O!#4-$=g00U7f5f5!s~%f5O2O<O<g00Ud!ty$!y~%!t>$g00VI!#@$%g00VkS2>g00WES2?Q1Q!s@&!x'&!t6%!v%$@f6O3O2Q2?Q12!#Ay$!sL+@Q13O3!x7$!sX%7O2Q11!#5_,1g00W`S2AQ1cg00X@S2Bg00XlS2C!sD%YUS2D!s1%Z>S2EQ!s%$g00Z]S2FO1O1S2GO1O2Q!sX'[<!s-&e!s-%\F!#:z%Q!so$Q2GO2O3!sU%!s9'EQ!sr$!sI+FO2O3O3S2HO3g00\dS2IO2Q!tv$Q2BQ2HQ!s7$!#4n%O3O3!#4r2ff1!#>?%3O2!#4tCg00]P!s?:^4S2J!#4F8!#4$85O6!#4xAq!s+$r!#>3&2Kg00^XS2L!#55+O7Q!tD;!#6oBu!#6o-!sS?2KQ2L!sS,!tC$!#7H_z!s+${!uW'sO2S2MO3!#7^9!ti@MQ1uQ2K!ti'!#7pH6i2>4__x!#4;$>!#>731Q2>Q2?f3!|1%f1f2!|L-2!|L-!#RZ$!|K%1!#P{%!#8_$!s7$f!s/$!#>l?>!#8v+!}u$9O2f9f1Q29Q!#4y$:O2O1f2f4O6!#8=$i2?2z!#7x$?!s+$;i2@4cstr!s4$@O4Q28eO5O4!#Mm%20O2S2Ng00_?Q1SO1O6!#:322N!#6y;Q1UO3e!#8~+!#9ZGQ1Cg00__f1!t<%Eg00`!#8t$;!vA%4O6g00ab!s:$?O2g00c?!sG+O3!tr,F!#9V+1!#V`'S2OO3e!#T;$g00d!#J`$?!#C&$4f1!~o$f>Q1!sW$!s>$!wq$6!s~,!sa&g_f2O1f1O3Q!sz$i2A2Hi!uf$Ai2B1!s1%Bi2C1l!s1$Co").
Qed.

Ltac join_x9 v pcj :=
  lazymatch goal with
  | |- evt _ _ (MS (TNode (TNode ?A ?x1 (TNode (TNode ?B (Some _) ?C) ?x5 ?D)) None ?E) ?F _ ?fc None ?m ?rom) =>
      eapply (evt_cut psegs (fun ms' => ms' = MS (TNode (TNode A x1 (TNode (TNode B (Some v) C) x5 D)) None E) F (wz pcj) fc None m rom))
  end.

Section READ.
Variables (L : dlay) (inp : list Z) (nout lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : fw_ctx L inp nout lo r me.

End READ.
