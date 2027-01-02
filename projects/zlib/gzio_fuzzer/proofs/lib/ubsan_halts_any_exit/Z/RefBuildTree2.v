(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefBuildTree2.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and numbers changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import DSLayout.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import FillWinMem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import TreeMem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import TreeModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import BitsModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import SendModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import BitsModel2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import TreesTab.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import TreesRod.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import BuildTreeRod.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import BuildTreeModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import Trees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefBitsLib.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefTreesApi.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefBuildTreeLib.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefBuildTree1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_RefBuildTree2 () := KReplay.lz_vm "##I,I47Corelib4Init9Datatypes3nat00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libDubsan_halts_any_exit1Z6ZIface3arr!t7,7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z2leK!s`?2!sD=8positive!sKI3!v%25Logic2eq00!vC<4prod00I!vDa<DeflateState=d!s3%_state!wHd5Trees@build_tree_loop2!s|b>BuildTreeModel6bt_updK!vEA1K!w#;1C!s@78eq_ind_r!y3<3addC!wBn;ds_heap_len!xb=bool!zp>3ltb!zq@1!u%o9s!xC$has!s|o>set!z?$ic_len!w&pset_opt!s~f!{B%9depth_set!tuo8set_Freq!trh8!yl$!tqe!#6N%6wrap64!zA=sub!v'o:ds!wyj!#5A1s!y{z!{|&Len!#3`76eq_symK!~AA2!#8_73and!~\>6ltb_ge!t%=list01I4!sf&9micromega:ZM!s1';!s{%!u{$!#9t>!sr$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE2K!urA1!sF<6option02!v{<8B!uI&C!yl@CZ!sT$Checker_sound!{iB1!sxA=!sx0C!z$<4find!}@<ind!#?up;bt!#=]'!#3\n<se!t#l!u%2?bt_!t+/!w^<3nat02".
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

Local Ltac nf := cbn [RefBuildTree1.stF].

Lemma stree_has_STP : stree_has t = true <-> STP t <> 0.
Proof. destruct t; cbn; unfold A_static_ltree, A_static_dtree; split; intros; try congruence; lia. Qed.

Definition slen : Z := match t with TL => 288 | TD => 30 | TB => 1 end.

Lemma stree_Len_dl : forall n, stree_Len t n = arr_get stree_dl n.
Proof. intros n. unfold RefBuildTree1.stree_dl. destruct t; cbn [stree_Len]; rewrite ?arr_get_make; reflexivity. Qed.

Lemma stree_dl_bound : forall n, 0 <= n < slen -> 0 <= arr_get stree_dl n < 16.
Proof.
  intros n _. unfold RefBuildTree1.stree_dl. destruct t.
  - pose proof (static_ltree_dl_bound n). lia.
  - pose proof (static_dtree_dl_bound n). lia.
  - rewrite arr_get_make. lia.
Qed.

Lemma slen_ge : STP t <> 0 -> 3 <= slen.
Proof. unfold slen. destruct t; cbn; intros; lia. Qed.

Section PhaseC.
Variable DL : arr.
Variable HM : Z.
Variable BC : arr.
Variable MC : Z.
Local Notation W FC HP HL DP OL SL := (U FC DL HP HL HM DP BC OL SL MC).

Definition l2node (mc : Z) : Z * Z := if mc <? 2 then (mc + 1, mc + 1) else (0, mc).

Definition L2 (X : deflate_state) (mc : Z) : deflate_state * Z := build_tree_loop2 2 X t mc.

Lemma L2_out : forall f FC HP HL DP OL SL mc, 2 <= HL ->
  build_tree_loop2 f (W FC HP HL DP OL SL) t mc = (W FC HP HL DP OL SL, mc).
Proof.
  ltac2:(KReplay.run1z (kr_t_RefBuildTree2 ()) [] "##JLp%1p'2g0000S10Q10g000OS11Q11g001YS12Q11Q12!s%%g0027S13g002SS14g0031g003VS15O1O1S16f4O2S17g004;S18g004US19g0055S1:Q12O2S1;g006QS1<f8g007gS1=p,2dsp,1tf7p,2DLf6f5p,2HMf4p,2BCf3f2p,2MCO<S1>!sO$1O4g009<S1?Q!t%$Q1>f1O4S1@O3pB1000i202mcpB1120i212SL!s2$1i222O!s2%2i232DP!s2$3i242H!s>%4i252H!s>%5i262FC!s2$6f0!v3$!v6%!v<,Q!ul$9\S1AQ1;Q1@O2i273HhlpB0127!s+$0!s+$1!s+$2!s+$3!s+$4!s+$5!s+$6Q1!t0?:6S1B!uf$!vR6g00:TS1Cg00;1S1DQ1>O1S1EQ14Q!wj$2S1F!vu:!sz$8Q!wc$<IS1G!s1&iS1HQ1D!t>08!t>%7f6!ss%5!ss%4f3!wj+IO1Q16O2Q19!u5';Q1G!s5+O2S1JQ1Hf2!sM&?!sM'Cf2!t~/KQ1KO4!sF+g00=FS1Lf2O4n010!s#$2!{'%MQ1<f!t4%:g00=dS1Np,1tO1g00?:S1Og00@US1Pg00AmS1Qg00C<S1Rg00DQS1Sf2Q1Df2O1f1O3!y|%!tZ+4f1Q1LO3S1Tg00E_S1Ug00FlS1Vg00GIS1WQ1TO!sW,2!u7%XQ1UQ!sJ$H`S1YQ1X!t^$J:!{+&2S1Z!sR%Q1X!uI-100!sH$0O4i281xi294nodei2:8max_coden200112800012112912:Q!{v,If2O4S1[!s|1Q1[O3i2;1d!z/$;Q1BQ12f5!sY$8!wn';Q1Hf0!x26!w+/Q!w#'Q1OQ1PQ1QQ1RQ1S!yD0:!yD%9Q1K!yE%7!yE%!~A%!yE%\!yy$\!w?B]!vi%Q1WQ1]!w05^!sE'YQ1^O1Q!vv,^!ux01!vv'!v]9!vM9<1z!vM$<!vM%Q1Cf5!zf/_!v]66!v]$S1`!v`lCf8!tC,!vl:f2!vc@a!vc-a!vc5b!vc-b!vc0b!vcc!v^%g00KP!us$Hf5!v?&cg00KlS1d!~C+LL!vk$!sL$1f0O2Q1dO3Q13f1f2O2S1e!#81$Q13f0f!tn$!sU'2!s5%d!#8T&S1fQ1e!sF,3f2!sF0g00Lg!t3%f0!uD$!u/%12!s-%0i2=1y!u3$=!s+$8!x:'fpB1!s;$1128f0!x^$!u5%MGg00MgS1g!~K$NSQ!s0&O3Q1!to$g00OQQ12!s<%og00PSS1h!s8'Q>S1ig00Q]S1jQ1jg00R=S1kg00R]Q!sN&Q1iQ!sD$Q!s?$SA!tK%Sl!tl$6!t3$TOg00U6!s8$5O2O4g00UYO7S1lg00V9Q1jO1Q1lO8g00V[!t%,k!se$W=f0f2Q1AQ1Gg00WoS1m!w3'g00XOf0!vm%mO3dg00Y;!t8$Lf1O3O4i2>4__ffpB212>i2?8__varmap!s8$?i2@5__wit!s5$@i2A4__x!#;g$A!so$3Q16!xm%!s0$1O2!w{%!w:$Af0f7f2O2i2B7__arith!sp$BO3i2C1H!s3$CO4!xk'dQ1cO3g00YZ!s6'G!}k/f0!#:N3J!yI$!#:C43!~[/nQ1n!#:C,Q1Lf3!#:>2Q1<f<!~SN;!~S%:Q1Cf9!t;/o!~V%8!~V%!#<s$!#=X$o!~W@p!~W-p!~W5q!~W-q!~W0q!~WO!#9s'!uA-9!uA%8f7!u1%6!u1%5f4!#4a&3O4S1r!#3:2rO3i2D1b!x~$DQ!#B9%[O2Q1`f0O6!xM%!#@+2!#AD&Q1_!#@z9!|p$Z6S1s!s\P6Q1EQ!sZ7!#F&;O6g00[PQ1>Q1F!|^$\i!seLQ1FO=O6!z^'<g00^Gf8O1Q!#G$+Q1@O3e!#E9Ri2E1f!s1$Ef0O1i2F1nn0112F010!xD$12Fi2G2f!su%Go").
Qed.

Lemma L2_step : forall f FC HP HL DP OL SL mc, HL < 2 ->
  build_tree_loop2 (Datatypes.S f) (W FC HP HL DP OL SL) t mc =
    (let '(node, mc') := l2node mc in
     build_tree_loop2 f
       (W (arr_set FC node (wrap16 1)) (arr_set HP (HL + 1) node) (HL + 1) (arr_set DP node (wrap8 0)) (wrap64 (OL - 1))
          (if stree_has t then wrap64 (SL - stree_Len t node) else SL)) t mc').
Proof.
  intros f FC HP HL DP OL SL mc Hhl. cbn [build_tree_loop2]. autorewrite with btupd.
  replace (HL <? 2) with true by (symmetry; apply Z.ltb_lt; lia). unfold l2node.
  destruct (mc <? 2); autorewrite with btupd; destruct (stree_has t); autorewrite with btupd; reflexivity.
Qed.

Lemma stree_pb : forall n, 0 <= n < slen -> pb stree_dl n = arr_get stree_dl n.
Proof. intros n Hn. unfold pb. apply Z.mod_small. pose proof (stree_dl_bound n Hn). lia. Qed.

Lemma STP_rod : STP t <> 0 -> 193648 <= STP t /\ STP t + 2 + 4 * slen <= 196364.
Proof. unfold slen. destruct t; cbn; unfold A_static_ltree, A_static_dtree; intros; lia. Qed.

Local Ltac ceq :=
  first [ reflexivity
        | rewrite ?arr_set_set_same; reflexivity
        | nf; rewrite ?stree_pb by lia; rewrite ?wrap64_sub_l; first [reflexivity | f_equal; lia] ].
End PhaseC.

End Walk.
