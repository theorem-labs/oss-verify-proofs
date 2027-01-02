(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefBuildTree3.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import DSLayout.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import FillWinMem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import TreeMem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import TreeModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import BitsModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import SendModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import BitsModel2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import TreesTab.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import TreesRod.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import BuildTreeRod.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import BuildTreeModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import GenBitlenModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require  GenCodesModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import Trees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefBitsLib.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefTreesApi.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefBuildTreeLib.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefPqdown_run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefGenCodes_run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefBuildTree1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefBuildTree2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RefBuildTree3 () := KReplay.lz_vm "##M5I47Corelib4Init9Datatypes3nat00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z6ZIface3arr!tF,7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z2leC!u$15Logic8eq_ind_r!uF<4prod00I!uGp<DeflateState=d!s3%_state00!tY=bool!u[>3lebC!tv};ds_heap_len!t5q>BuildTreeModel6bt_updC!u~<andb!u|>t!u|r5Trees7smaller!t&w8!vv$get!uL=addK!{b?2!sD=8positive03K!{MA1!uSw?pqdown!yQ%oop!v_}s!v_>6shiftlI!~d72eq00C;!teo=Ref!{<+34Walk6PhaseD4smal!#5vw7arr!y[$!u@~!u@1el3!u@}!x<?3mul!{WG2!#8D76eq_symK!#6g@1!yB83and!#7&=6leb_le!t%=list01I4!sf&9micromega:ZM!s1';!s{%!vl$!#8^>!sr$0K!sr56VarMap1t03!sD@2!sD@!tt7!sD,!tF75Tauto8GFormula08!sh6=Ring!ua+7!sQ'0C!su;5eKind!u|=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!vz8!st13Op2!#79>!uO$1!sF<6option02!vX<8B!t~&C!z,@CZ!sT$Checker_soundK!#5~:1!srA=!sr0C!yW<4fin!#:o@1!}q<ind!~w=pow!sC<?!#8R$_mul_pow2!x3E1!#6J~!#6J-9!#?D%_W!#B9~l;bt_!#?R'!t7~!t7,s!t7~!t70len!|9<3nat02!tVq9!tQ+A!#@o1_S".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Section Walk.
Variable F : franges.
Variable S : Z.
Variable p : ds_ptrs.
Variable PBL : Z.
Variable ds : deflate_state.
Variable sp : Z.
Variable (t : tree_id).
Local Notation PB := (p_pending_buf p).
Local Notation T := (S + toff t).
Local Notation E := (sd_elems t).
Local Notation SP := (sp - 192).
Local Notation U := (bt_upd ds t).
Let Htt : 212 <= toff t /\ toff t + 4 * tsize t <= 2904 /\ 1 <= tsize t <= 573 := toff_tsize t.
Local Notation stree_dl := (RefBuildTree1.stree_dl t).
Local Notation stF := (RefBuildTree1.stF t).
Local Notation X0 := (RefBuildTree1.X0 ds t).
Local Notation L1 := (RefBuildTree1.L1 t).
Local Notation tsize_elems := (RefBuildTree1.tsize_elems t).
Local Notation elems_range := (RefBuildTree1.elems_range t).
Local Notation dsc_off_val := (RefBuildTree1.dsc_off_val t).
Local Notation SDA_range := (RefBuildTree1.SDA_range t).
Local Notation STP_range := (RefBuildTree1.STP_range t).
Local Notation L2 := (RefBuildTree2.L2 t).
Local Notation slen := (RefBuildTree2.slen t).

Local Ltac nf := cbn [RefBuildTree1.stF].

Definition pqF3 (FC HP DP : arr) (f : nat) (x : Z) : Z :=
  match f with 0%nat => pb FC x | 1%nat => hv HP x | _ => wb DP x end.

Definition VB3 : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 600); (35%nat, 573); (36%nat, 600); (37%nat, 600); (38%nat, 600);
   (39%nat, 600); (40%nat, 2 ^ 63); (41%nat, 600); (42%nat, 3000); (43%nat, 300)].

Section PhaseD.
Variable FC : arr.
Variable DL : arr.
Variable HL : Z.
Variable HM : Z.
Variable DP : arr.
Variable BC : arr.
Variable OL : Z.
Variable SL : Z.
Variable MC : Z.
Local Notation W h := (U FC DL h HL HM DP BC OL SL MC).

Hypothesis RFC : forall i, 0 <= i < tsize t -> 0 <= arr_get FC i < 65536.
Hypothesis RDP : forall i, 0 <= i < 573 -> 0 <= arr_get DP i < 256.
Hypothesis Hhl : 2 <= HL <= 572.
Hypothesis LFC : arr_len FC = tsize t.
Hypothesis LDP : arr_len DP = 573.

Definition smal (n m : Z) : bool :=
  (arr_get FC n <? arr_get FC m) || ((arr_get FC n =? arr_get FC m) && (arr_get DP n <=? arr_get DP m)).

Lemma smaller_W : forall h n m, smaller (W h) t n m = smal n m.
Proof. intros. unfold smaller, smal. autorewrite with btupd. reflexivity. Qed.

Definition sel3 (h : arr) (j : Z) : Z :=
  if (j <? HL) && smal (arr_get h (j + 1)) (arr_get h j) then j + 1 else j.

Lemma sel3_range : forall h j, 1 <= j <= HL -> j <= sel3 h j <= HL /\ sel3 h j <= j + 1.
Proof.
  intros h j Hj. unfold sel3. destruct (Z.ltb_spec j HL); cbn [andb]; [destruct (smal _ _)|]; lia.
Qed.

Definition PQ (h : arr) : Prop := forall i, 1 <= i <= HL -> 0 <= arr_get h i < tsize t.

Local Ltac node h i V R PF PD :=
  assert (R : 0 <= arr_get h i < tsize t) by (match goal with Hr : PQ h |- _ => apply Hr; lia end);
  assert (V : hv h i = arr_get h i) by (apply hv_get; lia);
  assert (PF : pb FC (arr_get h i) = arr_get FC (arr_get h i)) by (apply (pb_get FC); [intros q Hq; apply RFC; rewrite <- LFC; exact Hq | rewrite LFC; lia]);
  assert (PD : wb DP (arr_get h i) = arr_get DP (arr_get h i)) by (apply (wb_get DP); [intros q Hq; apply RDP; rewrite <- LDP; exact Hq | rewrite LDP; lia]).

Local Ltac nf3 :=
  cbn [pqF3];
  repeat match goal with H : hv ?hh ?e = arr_get ?hh ?e |- context [hv ?hh ?e] => rewrite !H end;
  repeat match goal with H : pb ?a ?e = _ |- context [pb ?a ?e] => rewrite !H end;
  repeat match goal with H : wb ?a ?e = _ |- context [wb ?a ?e] => rewrite !H end.

Local Ltac open_h3 H :=
  let H' := fresh "HR'" in pose proof H as H';
  destruct H' as ((P21 & P22 & P2 & P12 & P11 & P16 & P17 & P28 & P10 & P8) & P31 & P6 & P15 & P29 & P30).
Local Ltac open_m3 H :=
  let H' := fresh "MR'" in pose proof H as H';
  destruct H' as (((P21 & P22 & P2 & P12 & P11 & P16 & P17 & P28 & P10 & P8) & P31 & P6 & P15 & P29 & P30) & P13 & P5 & P14).

Lemma loop3_S_sel : forall f h v k j, j <= HL ->
  pqdownheap_loop (Datatypes.S f) (W h) t v k j =
    if smal v (arr_get h (sel3 h j)) then (W h, k)
    else pqdownheap_loop f (W (arr_set h k (arr_get h (sel3 h j)))) t v (sel3 h j) (sel3 h j * 2).
Proof.
  ltac2:(KReplay.run1z (kr_t_RefBuildTree3 ()) [] "##h/p%1p%2p'2g0000g000Og001hS10Q!s%$g002FS11f0p,2HLO2g002bS12g003@g003`S13Q10O2S14g005KS15Q!s1%kS16f1g006HS17g007oS18p,2dsp,1tp,2FCp,2DLf4!t+$p,2HMp,2DPp,2BCp,2OLp,2SLp,2MCO<S19O1S1:O2Q15!tk%9SS1;g00:1S1<f1Q1:!tq$:NS1=Q19p,1tg00;jS1>Q19g00=GS1?!tc$=dS1@g00>BS1AO1O2S1BO2S1CQ!sR$f!s8$DO4O2Q1Bf1n010!s#$2000!v<%5Q14Q1=Q!uJ95!uJJEp,1tf4!tD$Ef!vg$FO4g00>gS1GQ!v|$Q1Ef3O4S1Hg00?GS1If6g00@kS1J!sB$Q1FO3!so%f0g00BHS1Kf0Q1@Q!uS'LO6!u:1i202j'pB2120Q!t8,9f2O4!sP-100!x>%BhS1MQ14f!uq&g00CBS1Nf4g00DoS1OQ10f5g00FLS1Pf5f2O2S1QO3S1RO2Q1HQ1If6!vM9g00H9S1S!si$f3Q1RO!y'I!v\'Qg00IVS1TQ1QQ!xG$J3S1U!uu%1S1VO2!uw3S1WO3i211ppB0121Q12!ux$!u>$4Q1BO!v0%M!xV$!x\%6f2Q17Q1EO1S1XO2S1Y!zK%Q1;Q1<f2Q!s<%Z!y/$!xJ%0!xJ&2O2!ye%?f2!w`/[f2!ytT6!ytJ\!tP$5!tP$\!yt%]O4!x]-\f4O4S1^Q1If7Q1J!s8$Q1]!ye&5f0Q!yQ5S1_!yN'H!yA3!vr$21z!vr$2!vr1f1!vq6!v_/!vU-!sZ&5Q1[O3S1`f0!v[%!vL9!t^@!tY/!vV$!xE7f0!#3^&!x9'!s8%!t^,`!ta'f2O3S1aO4S1b!ta`g00JX!tC$6f1!#6`%S1cg00K4S1d!#7&'KT!t}$!sN%!te%dO3Q11f2!#4V$epB1!tF$1!sF'!sU'!sG$!sU$!sI%S1fQ1e!sF,3f2!sF0g00Ko!sk%f0n20!u1'1!uO$000i231m!u5$3i241n!s1$4!ty%Q1fpB1123!s+$4f0f2!w6,0g00LOS1gg00LoS1hO1g00M[S1iQ!s3&N;!sM%NYQ10f2O2f1g00O7S1jQ10O1O4g00OUS1k!s5$g00P3g00PWS1l!s8'QBS1mg00QaS1nQ1ng00RAS1og00RaS1pQ!sQ&Q1mQ!sG$Q!sB$SES1q!tL%T0S1r!u%$AO2g00TSS1sQ!s9&!#3X%2!tY$U:S1tO7S1ug00UZQ1nO1Q1uO8g00V<!t8,oO2S1vg00V^f0f2g00WPS1w!wI$d!wt'g00Wjf0!wV+dg00XV!ta%Y5S1xf1O3O4S1yi254__ff!yw$5i268__varmap!s8$6i275__wit!s5$7i284__x1!wp$8i294__x2!s4$9!w~'1f0!y?%1f1f2O2!x{%!x5$8!s+$9!#>A%!yG$3i2:7__arith!t2$:O3i2;1H!s3$;O4!yv'dQ1cO3g00YS!s6'5!}0/!#9B%!}%'3!{j+z!}/$\!~g-6Q1?f3!#66-{O3S1|!sE'f3O3S1}!#3'${f3!#4`2~!t5$!#6T@7!#6TH20p,1tf6Q1>Q20f0O2S21!#6T-20f5O4S22Q1If8Q1J!s8$Q21!#6T%6!#6T7!#36&^!#362!u'%Nf5!v%,P!ug$2S23O3S2!uj$!#7i&!uP7Q!#<H$6f4Q24!#<HN5Q23Q1T!s+$!#<1625O3i2<1b!ye$<Q12!uy$!tR>5f3!#;V$!#6k0!xh'26Q!#6S9S27O2S28!u5J!tV$!#82-!yf'!#;T&Q1~O2O4!vW'f0!sC'~Q1K!s+$!z%+29!uo21Q!uo%=1d!uo$=!#;-/5Q27O3S2:!#9^3!tR,f0!tI,!wzCf0!wyQ1~Q!u$:!#;P,5Q1Nf4Q2!#Gu&!}K1!ycJ!zN+~O3!trp<!tr+Q1`Q1aO2S2;!tv2!{y2!yd+z!#;H$!~b52<O3S2=!|;O=!|;R<Q1K!s+$!yR'!uY@;Q26Q2;O2S2>!u7$!uV46!uV&7!uV%f0Q1?f4!zY/?f4!u]3@O3S2AO2S2BQ!#42'!u`>7f5Q2A!u`JS2C!#5T%2@!uc$@!uc>!u>%!tU-!sc0T!s+$!#3]41O3f0!xL&|!z]&!z`4!#F@'!#7p78!uBHf6O4S2DQ1If9!v@@8!wO+8Q1?f5!wG/E!{aLS2F!ut$7Q2E!vY$E!vY<0!u_+!tm'!sb0T!s+$!vX$S2G!s`1!v[%w!w?$2O2S2H!#4K&TQ2?g00YoQ1V!u8/IO2!#4X,!t;2f0O6Q2G!#3B+w!sL&!yjE!zy'2?!~|Q6Q2?!t|%!uZ&O2!vM$?!u',g00ZLS2J!s;-Q1gQ1hO1Q!#D~%Q!#Dc%Q!#D\%Q!#D&8Q!#C}&[5S2K!u~$xO2Q1sQ!s4&!wh+4Q1tO7Q1vQ1y!#BY$!#BM$!#BD$Q11Q1x!sU,f!#=f$:S2LO3!xL$12<01!{G%!sA$<!{I&}!{I:!zWRf5!zGNM!xN%f5Q1K!{5/!zEE!s`-Tf5!zC+N!zC6!z8-f4Q!y}7!ss+!y|%N!y|^f4!y{Rf4!tf%!yy-!#6X-Q2J!s5,Q!x3=!s:-1!xG,!#7l04!#R'+5Q10Q2>!#@n7OO3S2PO!#XyA!#A~,2P!#XtP2O!|V$O!#7X>WO3eQ1bg00[XS2Qf5!#<o%3O6!#Wz,4Q2:O4Q2Qf5!s2%3O6Q28g00]JS2R!#^OZQ27O=O6Q!#]m&28O3g00_3!sw[!sj%>O6!wY&27!zA$!#TJ'!ud%6!#EV'f0O!~-%;Q1:g00`\!tH7!w;IO6Q1DQ!v'9!shGf1!v&%C!sj^Q1B!sk%Ig00bEf5O1!#dF%f3f2f1O6g00bdf5!s<2O6i2>2Hj!}E$>i2?1!s1%?i2@1k!s1$@i2A1v!s1$Ai2B1h!s1$Bi2C1f!s1$Co").
Qed.

Definition L3 (h : arr) (n : Z) : deflate_state := build_tree_loop3 (Z.to_nat n) (W h) t n.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
End PhaseD.

End Walk.
