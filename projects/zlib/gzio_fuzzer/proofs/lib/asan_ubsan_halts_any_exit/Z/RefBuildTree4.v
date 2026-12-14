(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefBuildTree4.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DSLayout.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import FillWinMem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import TreeMem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import TreeModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import BitsModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import SendModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import BitsModel2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import TreesTab.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import TreesRod.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import BuildTreeRod.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import BuildTreeModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import GenBitlenModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require  GenCodesModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import Trees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefBitsLib.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefTreesApi.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefBuildTreeLib.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefPqdown_run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefGenCodes_run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefBuildTree1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefBuildTree2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefBuildTree3.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_RefBuildTree4 () := KReplay.lz_vm "##[=I47Corelib4Init9Datatypes3nat00C!sE15Logic8eq_ind_rI99OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=d!s3%_state00C!t/f>BuildTreeModel6bt_upd!t$g6ZIface7arr_set!vi,7Numbers7BinNums1Z00K!sD?2!sD=8positive03!u&g5Trees8heap_getC!x0s;ds_!t'$lenI!yS72eq00!z4<4bool00C56Stdlib6ZArith6BinInt1Z3leb!vJG2!vJm:pqdownheap!wGss!wGv7set_Dad!tzm9depth!t{x8set_Freq!t$t<set!zG%max!t+~len!zk=sub!|o}max!tH=add!tHt4!wok!ym0!#43i!sz%@build_tree_loop4C<!t%e=Ref!#9:'44Walk6PhaseE4Trip4trip!#9Er!#7Av7!yP&!tzn6wrap16!sxn5wrap8C;!w}~E4dmaxK!#9y;list01I4!|j&9micromega:ZM!s1';!}#%!ti$!#:m>!sr$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr04!sIE2!sIE!tbE3Op201K!uqA1!vX<8B!uJ&C!yI@CZ!sT$Checker_soundK!#AX:!t\>bool!t\8!t:-=!t:0C!yw<4fi!tS/!#Ep51!#Ix76!#Ix$!~Vg!#Hm1;b!#<G,!t,uC!#CS+!t5~!u<,!#Ch{L!u-x:bt_!t+}<bt_!#Dzo!t-27b!#D{l!u1<g!u1x;!w?&!u5z!zN+!#G3i!t,2?!u4&!t1~!u8+get!#>\~eE7pq_flat!vF~!vF$!#4$i!#Mf0SMALLESTK!#Zu?2".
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

Definition VB4 : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 300); (36%nat, 600); (37%nat, 600);
   (38%nat, 600); (39%nat, 573); (40%nat, 573)].

Section PhaseE.
Variable BC : arr.
Variable OL : Z.
Variable SL : Z.
Variable MC : Z.
Local Notation W6 FC DL HP HL HM DP := (U FC DL HP HL HM DP BC OL SL MC).

Definition RNG (FC DP : arr) : Prop :=
  (forall i, 0 <= i < tsize t -> 0 <= arr_get FC i < 65536) /\ (forall i, 0 <= i < 573 -> 0 <= arr_get DP i < 256)
  /\ arr_len FC = tsize t /\ arr_len DP = 573.

Definition PQ4 (HP : arr) (HL : Z) : Prop := (forall i, 1 <= i <= HL -> 0 <= arr_get HP i < tsize t) /\ arr_len HP = 573.

Local Ltac nf3 :=
  cbn [pqF3];
  repeat match goal with H : hv ?hh ?e = arr_get ?hh ?e |- context [hv ?hh ?e] => rewrite !H end;
  repeat match goal with H : pb ?a ?e = _ |- context [pb ?a ?e] => rewrite !H end;
  repeat match goal with H : wb ?a ?e = _ |- context [wb ?a ?e] => rewrite !H end.

Local Ltac nodef FC DP x R PF PD :=
  assert (PF : pb FC x = arr_get FC x)
    by (apply (pb_get FC); [intros q Hq; match goal with Hr : RNG FC DP |- _ => apply (proj1 Hr); rewrite <- (proj1 (proj2 (proj2 Hr))); exact Hq end
                         | match goal with Hr : RNG FC DP |- _ => rewrite (proj1 (proj2 (proj2 Hr))); lia end]);
  assert (PD : wb DP x = arr_get DP x)
    by (apply (wb_get DP); [intros q Hq; match goal with Hr : RNG FC DP |- _ => apply (proj1 (proj2 Hr)); rewrite <- (proj2 (proj2 (proj2 Hr))); exact Hq end
                         | match goal with Hr : RNG FC DP |- _ => rewrite (proj2 (proj2 (proj2 Hr))); lia end]).

Lemma pq_flat : forall FC DL HP HL HM DP,
  pqdownheap (W6 FC DL HP HL HM DP) t 1 = W6 FC DL (ds_heap (pqdownheap (W6 FC DL HP HL HM DP) t 1)) HL HM DP.
Proof.
  intros. rewrite (pqdownheap_shape (W6 FC DL HP HL HM DP) t 1) at 1. rewrite bt_set_heap. reflexivity.
Qed.

Definition dmax (DP : arr) (n m : Z) : Z := if arr_get DP m <=? arr_get DP n then arr_get DP n else arr_get DP m.

Section Trip.
Variable FC : arr.
Variable DL : arr.
Variable HP : arr.
Variable HL : Z.
Variable HM : Z.
Variable DP : arr.
Variable node : Z.
Let n := arr_get HP 1.
Let HP1 := arr_set HP 1 (arr_get HP HL).
Let HP2 := ds_heap (pqdownheap (W6 FC DL HP1 (HL - 1) HM DP) t 1).
Let m_ := arr_get HP2 1.
Let FC' := arr_set FC node (wrap16 (arr_get FC n + arr_get FC m_)).
Let DL' := arr_set (arr_set DL m_ (wrap16 node)) n (wrap16 node).
Let HP3 := arr_set (arr_set (arr_set HP2 (HM - 1) n) (HM - 2) m_) 1 node.
Let DP' := arr_set DP node (wrap8 (dmax DP n m_ + 1)).
Definition trip : deflate_state := pqdownheap (W6 FC' DL' HP3 (HL - 1) (HM - 2) DP') t 1.

Lemma trip_flat : trip = W6 FC' DL' (ds_heap trip) (HL - 1) (HM - 2) DP'.
Proof. unfold trip. apply pq_flat. Qed.

Lemma L4_step : forall f,
  build_tree_loop4 (Datatypes.S f) (W6 FC DL HP HL HM DP) t node =
    if 2 <=? HL - 1 then build_tree_loop4 f trip t (node + 1) else trip.
Proof.
  ltac2:(KReplay.run1z (kr_t_RefBuildTree4 ()) [] "#$}3p%1p%2p%3p%4p'2g0000g000OS1!s-$mS11g002NS12p,2dsp,1tp,2FCp,2DLg003hS13g005;S14p,2HPg005YS15g0067S16O1g006\S17Q!sk8!s[$p,2H!s0$Mp,2DPp,2BCp,2OLp,2SLp,2MCO<S18g007oS19Q18O1S1:O2S1;O4S1<!shJ=Q!uH$9LS1>!s1&fS1?!s1%:FS1@Q!u1$:cQ16O1O1S1AQ19g00;HS1Bg00<]S1Cg00>0S1DQ1Dg00?IS1Eg00@]S1FQ!sD$B7S1GQ1CQ1GQ!s]$CUS1Hf0g00E3S1IQ19f0O1Q15!t6%2O2p,1t!s6+3S1JQ1Ig00EPS1KQ1J!sS1S1LQ1KQ1LO1Q17Q18!sC,S1MO3S1NQ1I!sI$N!s`3O!s=$O!s`&J!s`/PO3S1Q!wg%4nodeg00FmS1Rg00GJS1SQ!sD%Q1MO3Q!s5-PO3O2O4S1T!s_&Q1RQ1?Q14Q1@g00H`S1UQ1TQ1PO2S1VQ!s4&MO2S1WO2Q1WQ1Vn010!s#$2010!u+/3!t4&!t'&O4!tS&!s6+!sR'!s7'3!vl3XO1O2g00J4S1Yf1Q1X!sH%R!t~+!u|,ZO4Q1X!t[3?Q11Q1@Q1AQ1I!z,$!sZ/[O2S1\Q1Yf1g00KOS1]!t/%!ss$]!ss-000S1^O3i201dpB0120Q10!t'$!|-7Q1<!x8$9Q1=!x8/S1_!{UC!sz$>!s+$!u3/9Q1B!zY$D!s%$EQ!zs$Q!zn-f0!v]3`!yd'`!yd3a!s=$aO1!y&$S1b!sP'b!sP3c!s=$c!z6&`!uA/dO3S1e!z6-!yU$SQ!s:%!z+,!s5&d!z+'f!z+6!yq$fQ1dO2S1g!s4'!z#$hO2Q1hQ1g!z#Cd!z#]iO1O2!xv$Q1i!xq-i!tB3^O3!xl-4g00M7S1jQ!#6F%Q1:O3S1k!uK$!x3W!ye;3!t0,!u+%f0O4S1l!y|'!s\9l!#6_G!xa/!sRC!vW3m!yO'm!yO3n!s=$n!yy+o!sP'o!sP3p!s=$p!yy&m!yy/qO3S1r!yy6r!yy1!s5&q!yy's!yy;sQ1qO2S1t!s4'!yy$uO2Q1uQ1t!yyCq!yy]v!yy-v!yy-v!yy6i211z!y~$1!y~%Q!yy/!sz,w!y~~!y~&Q1kO4S1x!z#Ax!z#~!z#%y!yU'y!yU3z!s=$z!{y$3S1{!sO'{!sO3|!s=$|!y~&y!y~/}O3S1~!y~6!s:$f0!y}&!s4$Q1}!y}&20!y}:20Q1}O2S21!s4%f0O2S22O2Q22Q21!y|C}!y|0f0!y{L23!y{,23!y{,23!#4v:!yv&!#;`%!yc~!yc&!{,+f0O3O4S24!yo@24!yo~!yo$25!yF&25!yF226!s=$!u,$wO3S27!sP'7!sP38!s=$8!yp%25!yp-29O3S2:!yp5!s:%!t$$!s5-29!yq';!yq;;Q29O2S2<!s4&1wO2S2=O2Q2=Q2<!yrB29!#4p1w!ysM>!ys->!ys->!ys~!ysY!t@$!yv%?Q1If0!wX/@!y8SA!xf'A!xf3B!s=$B!y8+C!sP'C!sP3D!s=$D!y8&A!t^/EO3S2F!y86F!y81!s5%2E!y8'G!y8;GQ2EO2S2H!s4&!y8%IO2Q2IQ2H!y8CE!y8]J!y8-J!y8-J!y8A!#Gk9g00NJS2K!xs=2?Q1[!x=SLO1!s\FS2M!#HXXf0!xs%!#P82S2N!xr$NO1S2O!yG&P!yG'P!sS3Q!s=$Q!yG$!z~1RO3S2S!yF6S!yF1!s5%2R!yF'T!yF;TQ2RO2S2U!s4&!yF%VO2Q2VQ2U!yFCR!yF]W!yF-W!yF-W!#HE@!yF:p,3HP2Q1[!#>@&!sK@!xoEXO1S2Y!wA/Z!sV@[!yGVf0!yA+!y#$\!y#'\!y#3]!s=$]!#3H%X!te/^O3S2_!y$6_!y$1!s5%2^!y$'`!y$;`Q2^O2S2a!s4&!y$%bO2Q2bQ2a!y$C^!y$]c!y$-c!y$-c!#NGA!#8K&!xK%!sv,d!#9nV2[!w2$[!w\+e!w\'e!w\3f!s=$f!#ES%2g!wK6g!wK1!s5$f0!wJ'h!wJ;h!#Dc$i!s3%!wI&jO2Q2jQ2i!wIA!#Da,!wHTk!wH-k!wH-k!#=|EM!#=|W!~&A2@!}'@l!wG$l!wq+!#QG&2!#QG22n!s=$nO1Q2dO3S2o!wr6o!wr1!s5%2!#W`&2p!ws;pQ2dO2S2q!s4&!wt%rO2Q2rQ2q!|?Cd!wu]s!wu-s!wu-s!wuB!#^M%M!#3N-t!x,wt!x,@uf0!x#&v!x#'v!x#3w!s=$w!x#+x!x#6x!x#1x!x#2y!x#;y!x#&z!s4&!x#%{O2Q2{Q2z!x#~|!x#-|!x#-|!#AbW!#G6&!w=$2!v$$4S2}!wHF~!#:TP2NQ2O!wO%30!wO5!s:%!wO+!s5&!wO+31!wO:3!xK$2S32!s4&!wO$33O2Q33Q32!wO}34!wO,34!wO,34!#?kWQ!w;%!{2&~O1S3!#Ov-36p!#fyi!#>x+!wS%7!wS67!wS17!wS28!wS;8!wS&9!s4&!wS%:O2Q3:Q39!wS~;!wS-;!wS-;!#>>B!#4kS!x'>!#9i@3<Q1KQ3<!w@+=!w@6=!w@1=!w@2>!w@;>!w@&?!s4&!w@%@O2Q3@Q3?!w@~A!w@-A!w@-A!#9?D!wC$!{I,B!wPm3B!wP@Cf0!wJ&D!wJ6D!wJ1D!wJ2E!wJ;E!wJ&F!s4&!wJ%GO2Q3GQ3F!wJ~H!wJ-H!wJ-H!#8b]Q2}Q3BQ2dO4S3I!vsFJ!#45Lf!#8P4f!#8O/f!#8N2K!w;;K!w;&L!s4&!w;%MO2Q3MQ3L!uw-000!w;pN!w;-N!w;-N!#8NM!#\}'FC!t6&g00OcS3O!zK'J!v5+S3P!s8-!z}%QO2S3RO1O4S3S!x'%!wrHT!wrJf!#hx9!|N%2S3U!s3%!w<%VO2Q3VQ3U!w<~!#UQ,3!#UQ,3!#UQA!#op+DP!vZ&X!#3uJ3!#XP6f0!z/$!#XD%3YO2Q3Yf0!tT0!upqZ!up-Z!up-Z!#6gC!up,!y^%[!up`Q3Xf0O2f0Q3X!xW~\!ue-\!ue-\!ueKFC!ue&]!#9NK!}O?Q!}J$f0Q3QO2O1O4!|}L!vb9Q3[O2Q3[!vd>S3^!vgf_!vg-_!vg-_!vgN!|@%`!vgnQ3]f0!vgZ!v5ha!v5-a!v5-a!#;zM!uS>Q3`!uT%S3b!uW1!s[+D!$4P&g00Q5S3cQ3^!sX%d!#7^:e!#7^F!#<''!v;]f!v;-f!v;-f!zi3!#:z>3b!ua,LQ2dQ3O!t?'!u\$g!v1,!uh=h!uhD!#>x'!uUM!$1,,3!$1,,3i!uUWQ3gQ1w!uS3j!uSGk!uSA!#l-+!u@<l!u@-l!u@-l!u@R3j!uC'I!tB34S3m!u@Dn!u@=`!tq,1`!tq,1`!tqA4Q19Q3nO1S3o!#3~7f0!s}+BQ3n!v83p!v+-p!~23!sl%\!se+!v+;!#G0'!#^4'AO2S3qQ2d!y}54S3r!vG$q!~A5Q3cQ1Rg00RF!#<x&Q2dO3!#8;+!#5`%!#5M7!uP1!#`=,3!#`=1!#4Y&S3t!vc'[Q3t!$9$$Sig00TIS3uO1g00U5Q!s0'UQ14f!$A%$V3Q14!s<$VQg00W5S3v!s8'W`g00X?S3wQ3wg00X_S3xg00Y?!t/%YjS3y!s1%Z!#fQ$6O2S3zg00[0S3{!s9$AO2O3g00[SQ!sS$!s+'zQ!sG&!#;D+|O3Q3|O3O4g00\:O7g00\ZQ!t_&Q3x!u$$]<f0f!s/$nS3}Q1?g00^HS3~O2!yK$!s6$hf0f2O2Q3~O3dg00_T!tv%`3f1O3O4i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!w4$5!z]'4!#~r%AO2Q1IQ2@!xL-3pB1125f0!y^$O1i267__arith!sy$6!sh&3qQ3B!v?$`Q!s6&!{c3!zu$2!zuG!#Hu$!zg5Q1[f0!~+<!z-240!z-,40!|X>!ta:!{{+!t>K1!t>-1!{F9Q3}!v/31Q!s_@2Q3Bf0O6i271H!w8$7!vt60Q!#3>,S42!#3A@0Q!}B?S43O3eQ3og00`mS44!v74!#6UBO6Q19Q3pO1S45g00bL!#5>3O6!#6t545O2Q!u36S46Q43O3S47eQ47e!sa&46!uL2!$KT?48O3eQ1CQ3k!#:<3g00d3S49!u`4!#;Q@!sn3>O6g00eRS4:Q3h!tZ%!#=t+g00fkS4;!t31!#?3C!si->O6Q4:Q3!$J?$!#A^,Q!s|1!#C>1!s~:!sf,>O6!#F|2!sk3!#F\Ig00hI!slV!sj->O6Q3Qg00iiS4<!sr+!#[,,!stDQ2dO=O6Q3PQ!sh[1w!sh%Yg00kDS4=!uK-S!skR!#Sv$2dO2Q!snY!uE&1F!#Y;%!vL+R!yl$ld!uZX!sl-!xo$CQ3C!#^x%3Q!{r-!#c'N!sf&!sv$KQ3CO1g00nCS4>!suXO<O6Q35Q!se?!#rM?O6Q1GQ2~Q36O2g00obS4?!srXQ36!wK%CQ2u!#sx%!vE:!#x[G!si&!vH&2uO1!u\9!#yPIO6Q2Y!shB!$DDC6Q2^g011ES4@!so]!#83'=!wD&XQ2ZO2Q!w?8!szK2Z!su%!#k+L!$AH'!#k58!$;l<!ta$1!$;oS!$;lH4!$AS&4!$AS24B!s=$!$AS'4!$AS&4!$AS24D!s=$!$AS%4!$AS-4EO3S4!$AS54!$AS0!s5&4!$AS&4!$AS:4GQ4EO2S4H!s4&1wO2S4IO2Q4IQ4!$ASB4!$AS\4!$AS'0Q4!$AS,4!$AS2!#=o%!y0U2M!#zU&M!w$3K!w$$K!wR+L!wR'L!sP3M!s=$M!$9]%!$,5-4NO3S4O!wR6O!wR1!s5%4N!wR'P!wR;PQ4NO2S4Q!s4&!wR%RO2Q4RQ4Q!wRCN!wR]S!wR-S!wR-S!wR82Lg012d!|}/!$EO0O6!#DQ$!}R:?p!$Q{I!#Er,!sfV6Q1:!si9p!$qeKO6Q1MQ!#6,9!skI!#6-0;!ssc:!sn%HQ1=Q1_O2g014J!vE7!$sUGQ1_!#;=&!$q5+Q1;!#;B<!ukQQ1;!#;J$!#8#UB!u\$CQ18g015mS4T!tg$S4U!}d$9Q4U!}d1!{m%TO3S4V!~/'V!~/3W!s=$WO!$sy&4TO2S4XO3S4Y!s['Y!s[3Z!s=$Z!#78%V!s[&[O3S4\!~_6!#m-$4X!~_&!s5&[!~_']!~_;]Q4[O2S4^!s4'XO2S4_O2Q4_Q4^!~_C[!~_14X!~_,4T!~Z1!vD%`!~U-!#^A,4`!#7%>Yg017G!$Hr$8!us-O4!sN%i281fpB0128o").
Qed.
End Trip.
End PhaseE.

End Walk.
