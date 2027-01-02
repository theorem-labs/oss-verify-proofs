(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefUpdWin1.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)



From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ItableMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require InffastMem.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.InffastMem.ItableMem2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require InffastCtx.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.InffastCtx.ISLayout.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import InffastModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import InffastCtx.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import InffastMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require ZSeqExecP.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.ZSeqExecP.BvAux.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import InflateFast.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import Inflate.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_RefUpdWin1 () := "C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface3arrI47Corelib7Numbers7BinNums1Z00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState=inflate_state00C56Stdlib6ZArith6BinInt1Z3eqbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState8is_wsizeK47Corelib7Numbers7BinNums1Z01I47Corelib4Init9Datatypes4bool00I47Corelib4Init5Logic2eq00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface2SMI47Corelib4Init9Datatypes6option00C56Stdlib6ZArith6BinInt1Z3lebC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState:iset_whaveC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState:iset_wnextC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState:iset_wsizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface5shl32K47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState8is_wbitsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface4sretK47Corelib4Init9Datatypes6option01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState;iset_windowC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface8arr_blitC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState9is_windowC56Stdlib6ZArith6BinInt1Z3subC47Corelib4Init9Datatypes4negbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface6wrap32C56Stdlib6ZArith6BinInt1Z3ltbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState8is_wnextC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState8is_whaveC56Stdlib6ZArith6BinInt1Z3addK47Corelib4Init5Logic2eq01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z:RefUpdWin19updw_bodyC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z:RefUpdWin19updw_core".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).






Definition sA (s1 : inflate_state) : inflate_state :=
  if is_wsize s1 =? 0 then iset_whave (iset_wnext (iset_wsize s1 (shl32 1 (is_wbits s1))) 0) 0 else s1.


Definition updw_core (s : inflate_state) (src : arr) (end_ copy : Z) : inflate_state :=
  let s := sA s in
  if is_wsize s <=? copy then
    let s := iset_window s (arr_blit (is_window s) 0 src (end_ - is_wsize s) (is_wsize s)) in
    iset_whave (iset_wnext s 0) (is_wsize s)
  else
    let dist := wrap32 (is_wsize s - is_wnext s) in
    let dist := if copy <? dist then copy else dist in
    let s := iset_window s (arr_blit (is_window s) (is_wnext s) src (end_ - copy) dist) in
    let copy := wrap32 (copy - dist) in
    if negb (copy =? 0) then
      let s := iset_window s (arr_blit (is_window s) 0 src (end_ - copy) copy) in
      iset_whave (iset_wnext s copy) (is_wsize s)
    else
      let s := iset_wnext s (wrap32 (is_wnext s + dist)) in
      let s := if is_wnext s =? is_wsize s then iset_wnext s 0 else s in
      if is_whave s <? is_wsize s then iset_whave s (wrap32 (is_whave s + dist)) else s.


Definition updw_body {St} (src : arr) (end_ copy : Z) (s : inflate_state) : SM St (option inflate_state) :=
  let s := if is_wsize s =? 0
           then iset_whave (iset_wnext (iset_wsize s (shl32 1 (is_wbits s))) 0) 0
           else s in
  if is_wsize s <=? copy then
    let s := iset_window s (arr_blit (is_window s) 0 src (end_ - is_wsize s) (is_wsize s)) in
    sret (Some (iset_whave (iset_wnext s 0) (is_wsize s)))
  else
    let dist := wrap32 (is_wsize s - is_wnext s) in
    let dist := if copy <? dist then copy else dist in
    let s := iset_window s (arr_blit (is_window s) (is_wnext s) src (end_ - copy) dist) in
    let copy := wrap32 (copy - dist) in
    if negb (copy =? 0) then
      let s := iset_window s (arr_blit (is_window s) 0 src (end_ - copy) copy) in
      sret (Some (iset_whave (iset_wnext s copy) (is_wsize s)))
    else
      let s := iset_wnext s (wrap32 (is_wnext s + dist)) in
      let s := if is_wnext s =? is_wsize s then iset_wnext s 0 else s in
      let s := if is_whave s <? is_wsize s then iset_whave s (wrap32 (is_whave s + dist)) else s in
      sret (Some s).

Lemma updw_body_eq : forall {St} src end_ copy s,
  @updw_body St src end_ copy s = sret (Some (updw_core s src end_ copy)).
Proof.
  ltac2:(KReplay.run1 (kr_t_RefUpdWin1 ()) [] "p%1p%2p'2p200g0000g001BS10Q10g001`S11g003DS12g003aS13f0O1g005>S14O2S15g005\S16Q16g006<S17g006VS18f6g007gS19Q11O1O2S1:Q16Q18f7Q19Q11O1O2S1;g008IS1<Q13Q16Q11f0g008fS1=g00:ES1>g00;dS1?f2g00=CS1@g00>WS1Ag00?5S1BO1g00?ZS1Cf2O1O2O2Q14O2Q14O2S1Df2n0100000020000S1EO1S1Ff3O2S1Gg00A7S1Hf6Q19Q11O1g00BJS1IQ11Q1=Q1>g00BlS1JQ1Eg00DLS1KQ10g00EcS1LQ1EO1S1MQ14f5g00GAS1Nf4Q1FO2Q1FO6O2S1OQ14O2Q13Q1OO1O2S1PO2O3Q16Q1;g00G^S1QQ12g00H<S1RQ1Nf3Q16Q10g00IQS1Sf3Q1RQ1NQ1Fg00InS1TQ1EO1S1UO2O1S1VO2f3Q1Vn0100000020000S1WO2O1S1XQ14O2O1S1YQ1Hf6Q19Q11O1Q1IQ11Q1=Q1>Q1JQ1JQ1EQ1KQ10Q1MQ1Uf5Q1Nf4f3O2Q1WO6O2S1ZQ1KQ10Q1LQ1ZO1Q14f5Q1Nf4Q1XO2Q1XO6O2S1[Q1XO2Q13Q1[O1O2S1\O2O3Q1Hf6Q19Q11O1Q1IQ11Q16Q11Q1Sg00KKS1]Q16Q11Q12Q1TQ1>Q1ZQ1Rg00LhS1^Q1TQ1ZO1Q1WO2O1O2S1_O1Q13Q1_O1O2Q1>Q1_Q14O2Q1_n0100000020101S1`O1S1aQ13Q1`O1O2Q1=Q1`Q1RQ1^Q1aQ1WO2O1O2Q1`n0100000020101S1bO2O3n0100000020101n0100000020101Q1Hf6Q19Q11O1Q1IQ11Q16Q11Q1GQ1PQ16Q11Q1YQ1\Q1bn0100000020101n0100000020101O2O3O3f0Q1<Q13Q1=Q1>Q1?f1Q1@Q1AQ1BO1Q1Cf1O1O2O2Q14O2Q14O2O1f2O2Q16Q16Q17Q1;Q16Q18f8Q19Q11O1O2S1cf0Q1Hf7Q19Q11O1Q1IQ11Q1=Q1>Q1JQ1=Q1>Q1?f3Q1@Q1AQ1BO1Q1Cf3O1O2O2Q14O2Q14O2S1dQ1KQ10Q1LQ1dO1S1eQ14f6Q1Nf5Q13Q1dO1S1fO2Q1fO6O2S1gQ14O2Q13Q1gO1O2S1hO2O3Q16Q1cQ1QQ12Q1RQ1Nf4Q16Q10Q1Sf4Q1RQ1NQ1fQ1TQ1dO1S1iO2O1S1jO2f4Q1jn0100000020000S1kO2O1S1lQ14O2O1S1mQ1Hf7Q19Q11O1Q1IQ11Q1=Q1>Q1JQ1JQ1dQ1KQ10Q1eQ1if6Q1Nf5f4O2S1nQ1kO6O2S1oQ1KQ10Q1LQ1oO1Q14f6Q1Nf5Q1lO2Q1lO6O2S1pQ1lO2Q13Q1pO1O2S1qO2O3S1rQ1Hf7Q19Q11O1Q1IQ11Q16Q11Q1SQ1]Q16Q11Q12Q1TQ1>Q1oQ1RQ1^Q1TQ1oO1Q1kO2O1O2S1sO1Q13Q1sO1O2Q1>Q1sQ14O2Q1sn0100000020101S1tO1S1uQ13Q1tO1O2Q1=Q1tQ1RQ1^Q1uQ1kO2O1O2Q1tn0100000020101S1vO2O3S1wn0100000020101n0100000020101Q1Hf7Q19Q11O1Q1IQ11Q16Q11f0Q1hQ16Q11Q1mQ1qQ1vn0100000020101n0100000020101O2O3O3f0g00MES1xQ1:Q1Hf6Q19Q11O1Q1IQ11Q1=Q1>Q1JQ1DQ1KQ10Q1LQ1DO1Q14f5Q1Nf4Q13Q1DO1S1yO2Q1yO6O2S1zQ14O2Q13Q1zO1O2O2O3O2Q1QQ12Q1RQ1Nf3Q16Q10Q1Sf3Q1RQ1NQ1yQ1TQ1DO1O2O1S1{O2f3Q1{n0100000020000O2O1Q14O2O1Q16Q16Q17Q1cQ16Q18f9Q19Q11O1O2S1|f0Q1Hf8Q19Q11O1Q1IQ11Q1=Q1>Q1JQ1JQ1=Q1>Q1?f4Q1@Q1AQ1BO1Q1Cf4O1O2O2Q14O2Q14O2S1}Q1KQ10Q1LQ1}O1Q1TQ1}O1S1~f7Q1Nf6f5O2S20Q16Q10Q1Sf5Q1RQ1NQ13Q1}O1Q1~O2O1S21O2f5Q21n0100000020000S22O6O2S23Q1KQ10Q1LQ23O1Q14f7Q1Nf6Q1RQ1Nf5Q22O2O1S24O2Q24O6O2S25Q24O2Q13Q25O1O2S26O2O3Q1Hf8Q19Q11O1Q1IQ11Q16Q11Q1SQ1]Q16Q11Q12Q1TQ1>Q23Q1RQ1^Q1TQ23O1Q22O2O1O2S27O1Q13Q27O1O2Q1>Q27Q14O2Q27n0100000020101S28O1S29Q13Q28O1O2Q1=Q28Q1RQ1^Q29Q22O2O1O2Q28n0100000020101S2:O2O3n0100000020101Q1Hf8Q19Q11O1Q1IQ11Q16Q11f0Q26Q2:n0100000020101O2O3O3f0Q1xQ1;Q1rO2Q1xQ1;Q1wO2i201bn0112001020101pB2120n0112001020101pB2120Q1<Q13f1O1f2O2Q16Q16Q17Q1;Q16Q1cf0Q1Hf7Q19Q11O1Q1IQ11Q1=Q1>Q1Jf3Q1KQ10Q1Lf3O1Q14f6Q1Nf5Q13f3O1O2Q13f3O1O6O2S2;Q14O2Q13Q2;O1O2S2<O2O3Q16Q1cQ1QQ12Q1RQ1Nf4Q16Q10Q1Sf4Q1RQ1NQ13f3O1Q1Tf3O1O2O1S2=O2f4Q2=n0100000020000S2>O2O1S2?Q14O2O1S2@Q1Hf7Q19Q11O1Q1IQ11Q1=Q1>Q1JQ1Jf3Q1KQ10Q1Lf3O1Q1Tf3O1f6Q1nQ2>O6O2S2AQ1KQ10Q1LQ2AO1Q14f6Q1Nf5Q2?O2Q2?O6O2S2BQ2?O2Q13Q2BO1O2S2CO2O3S2DQ1Hf7Q19Q11O1Q1IQ11Q16Q11Q1SQ1]Q16Q11Q12Q1TQ1>Q2AQ1RQ1^Q1TQ2AO1Q2>O2O1O2S2EO1Q13Q2EO1O2Q1>Q2EQ14O2Q2En0100000020101S2FO1S2GQ13Q2FO1O2Q1=Q2FQ1RQ1^Q2GQ2>O2O1O2Q2Fn0100000020101S2HO2O3S2In0100000020101n0100000020001Q1Hf7Q19Q11O1Q1IQ11Q16Q11f0Q2<Q16Q11Q2@Q2CQ2Hn0100000020101n0100000020001O2O3O3f0Q1xQ1:Q1Hf6Q19Q11O1Q1IQ11Q1=Q1>Q1Jf2Q1KQ10Q1Lf2O1Q14f5Q1Nf4Q13f2O1O2Q13f2O1O6O2S2JQ14O2Q13Q2JO1O2O2O3O2Q1QQ12Q1RQ1Nf3Q16Q10Q1Sf3Q1RQ1NQ13f2O1Q1Tf2O1O2O1S2KO2f3Q2Kn0100000020000O2O1Q14O2O1Q16Q16Q17Q1cQ16Q1|f0Q1Hf8Q19Q11O1Q1IQ11Q1=Q1>Q1JQ1Jf4Q1KQ10Q1Lf4O1Q1Tf4O1f7Q20Q16Q10Q1Sf5Q1RQ1NQ13f4O1Q1Tf4O1O2O1S2LO2f5Q2Ln0100000020000S2MO6O2S2NQ1KQ10Q1LQ2NO1Q14f7Q1Nf6Q1RQ1Nf5Q2MO2O1S2OO2Q2OO6O2S2PQ2OO2Q13Q2PO1O2S2QO2O3Q1Hf8Q19Q11O1Q1IQ11Q16Q11Q1SQ1]Q16Q11Q12Q1TQ1>Q2NQ1RQ1^Q1TQ2NO1Q2MO2O1O2S2RO1Q13Q2RO1O2Q1>Q2RQ14O2Q2Rn0100000020101S2SO1S2TQ13Q2SO1O2Q1=Q2SQ1RQ1^Q2TQ2MO2O1O2Q2Sn0100000020101S2UO2O3n0100000020101Q1Hf8Q19Q11O1Q1IQ11Q16Q11f0Q2QQ2Un0100000020101O2O3O3f0Q1xQ1;Q2DO2Q1xQ1;Q2IO2n0112001020101pB2120n0112001020101pB2120n0112001020101pB2120Q17Q18f4Q19Q11O1O2S2VQ16Q18f5Q19Q11O1O2S2WQ1<Q13Q16Q11Q15Q1=Q1>Q1?f0Q1@Q1AQ1BO1Q1Cf0O1O2O2Q14O2Q14O2f0n0100000020000S2XO1S2Yf1O2S2ZQ1Hf4Q19Q11O1Q1IQ11Q1=Q1>Q1JQ2XQ1KQ10Q1LQ2XO1S2[Q14f3Q1Nf2Q2YO2Q2YO6O2S2\Q14O2Q13Q2\O1O2S2]O2O3Q16Q2WQ1QQ12Q1RQ1Nf1Q16Q10Q1Sf1Q1RQ1NQ2YQ1TQ2XO1S2^O2O1S2_O2f1Q2_n0100000020000S2`O2O1S2aQ14O2O1S2bQ1Hf4Q19Q11O1Q1IQ11Q1=Q1>Q1JQ1JQ2XQ1KQ10Q2[Q2^f3Q1Nf2f1O2Q2`O6O2S2cQ1KQ10Q1LQ2cO1Q14f3Q1Nf2Q2aO2Q2aO6O2S2dQ2aO2Q13Q2dO1O2S2eO2O3Q1Hf4Q19Q11O1Q1IQ11Q16Q11Q1SQ1]Q16Q11Q12Q1TQ1>Q2cQ1RQ1^Q1TQ2cO1Q2`O2O1O2S2fO1Q13Q2fO1O2Q1>Q2fQ14O2Q2fn0100000020101S2gO1S2hQ13Q2gO1O2Q1=Q2gQ1RQ1^Q2hQ2`O2O1O2Q2gn0100000020101S2iO2O3n0100000020101n0100000020101Q1Hf4Q19Q11O1Q1IQ11Q16Q11Q2ZQ2]Q16Q11Q2bQ2eQ2in0100000020101n0100000020101O2O3O3eQ17Q2Vg00M_f4f3f2f1f0O5Q1Hf4Q19Q11O1Q1IQ11g00O;f0f3f2f1O4O2O3O3ei211spB0121i224copypB0122i234end_pB0123i243srcpB0124i252StpB0125o").
Qed.


Lemma updatewindow_unfold : forall {St} (hooks : zhooks St) s src end_ copy,
  updatewindow hooks s src end_ copy =
  sbind (match is_window_blk s with
         | Some _ => sret (Some s)
         | None =>
             sbind (zalloc hooks (shl32 1 (is_wbits s)) 1)
                   (fun r => sret (match r with
                                   | None => None
                                   | Some (b, g) => Some (iset_window (iset_window_blk s (Some b)) (iarr_u8_of g 0 (shl32 1 (is_wbits s))))
                                   end))
         end)
        (fun so => match so with None => sret None | Some s1 => updw_body src end_ copy s1 end).
Proof. intros. reflexivity. Qed.

Lemma updatewindow_some : forall {St} (hooks : zhooks St) s src end_ copy b,
  is_window_blk s = Some b -> updatewindow hooks s src end_ copy = sret (Some (updw_core s src end_ copy)).
Proof.
  intros St hooks s src end_ copy b Hb. rewrite updatewindow_unfold, Hb.
  unfold sbind at 1. unfold sret at 2. cbn [mbind fst snd].
  etransitivity; [| apply updw_body_eq]. reflexivity.
Qed.


Lemma blit_cells_eq : forall win src dofs sofs n j pend copy (sf : Z -> Z),
  (forall i, sf i = arr_get src (pend - copy + i)) ->
  0 <= dofs -> 0 <= n -> dofs + n <= arr_len win -> 0 <= j < arr_len win ->
  arr_get (arr_blit win dofs src sofs n) j
  = (if (dofs <=? j) && (j <? dofs + Z.of_nat (Z.to_nat n)) then sf (sofs - (pend - copy) + (j - dofs)) else arr_get win j).
Proof.
  intros win src dofs sofs n j pend copy sf Hsf Hd Hn Hdn Hj.
  rewrite arr_get_blit. rewrite Hsf. replace (Z.max 0 n) with (Z.of_nat (Z.to_nat n)) by lia.
  replace (arr_inb win j) with true by (symmetry; apply arr_inb_spec; lia).
  rewrite Bool.andb_true_r. destruct (_ && _); [f_equal; lia | reflexivity].
Qed.

Lemma iset_w3_perm : forall s n,
  iset_whave (iset_wnext (iset_wsize s n) 0) 0 = iset_wsize (iset_wnext (iset_whave s 0) 0) n.
Proof. intros [] n; reflexivity. Qed.


Set Implicit Arguments.
Unset Implicit Arguments.

Section Walk.
Local Notation LFX := 0x2e130. Local Notation DFX := 0x2e088.

Local Ltac sepc := cbn; sep_solve.
Local Ltac srcs H := let Hc := fresh in let Hs := fresh in intros Hc; pose proof (H Hc) as Hs; unfold sep in Hs |- *; cbn; lia.





Lemma iset_wnext_wnext : forall s1 a b, iset_wnext (iset_wnext s1 a) b = iset_wnext s1 b.
Proof. intros [] a b; reflexivity. Qed.
Lemma iset_whave_wnext : forall s1 a b, iset_whave (iset_wnext s1 a) b = iset_wnext (iset_whave s1 b) a.
Proof. intros [] a b; reflexivity. Qed.

End Walk.

Section Entry.
End Entry.

Section AllocCall.
End AllocCall.

Section AllocRet.


Context {s : inflate_state} {src : arr} {pend ZP WB : Z} {sf : Z -> Z}.
End AllocRet.
