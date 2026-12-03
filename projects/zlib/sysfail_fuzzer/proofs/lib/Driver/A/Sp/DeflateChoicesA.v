(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA VmCells DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require VmU8S ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hsiteSA A_hsiteS AcquireWalkA A_wdsegA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
Local Open Scope Z_scope.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation choice := A_hsiteSA.choiceDA.
#[local] Abbreviation step := AcquireWalkA.vnx.

Section Choices.
Variable hp : option DslZlibS.zobj -> Z -> Prop.
Variables pay cfg : Z.
Lemma draw n d c : vm_rel hp pay cfg d c -> vm_wf d -> (n =? 0)%N = false ->
  let d' := sd_pc d (VmU8S.u8_pc c) in
  choice n d = ((Z.to_N (VmU8S.u8_val c (to_bytes (d_prog d))) mod n)%N,d') /\
  vm_rel hp pay cfg d' (step c) /\ vm_wf d'.
Proof.
  intros rel wf pos. cbv zeta. pose proof (A_hsiteSA.u8_simA hp pay cfg d c rel wf) as (value & next & wf' & _).
  assert (updated : snd (A_hsiteS.u8DA d) = sd_pc d (VmU8S.u8_pc c)).
  { pose proof next as (_ & _ & cursor & _). change (VmU8S.u8_pc c = d_pc (snd (A_hsiteS.u8DA d))) in cursor.
    rewrite cursor. unfold A_hsiteS.u8DA. destruct (d_fe d <=? d_pc d);cbn;[destruct d|];reflexivity. }
  unfold choice. destruct (A_hsiteS.u8DA d) as (b & state). cbn [fst snd] in *. rewrite pos, value, updated. now rewrite updated in next,wf'.
Qed.
Definition arguments (lv base wrap ml st : N) :=
  let wb := 8 + Z.of_N base in let wb := if (wb =? 8) && negb (wrap =? 0)%N then 9 else wb in
  (-1+Z.of_N lv, ZArmsGen.wb_of wb wrap, 1+Z.of_N ml, Z.of_N st).
Definition read5 (d : DS) :=
  let '(lv, d1) := choice 11 d in let '(bs, d2) := choice 8 d1 in let '(wr, d3) := choice 3 d2 in
  let '(ml, d4) := choice 9 d3 in let '(st, d5) := choice 5 d4 in (arguments lv bs wr ml st,d5).
Lemma cursor_twice (d : DS) a b : sd_pc (sd_pc d a) b = sd_pc d b.
Proof. reflexivity. Qed.
Lemma step_cursor c : mv_pc (step c) = VmU8S.u8_pc c.
Proof. reflexivity. Qed.
Lemma cursor_five c : mv_pc (AcquireWalkA.wdA_v5 c) = VmU8S.u8_pc (step (step (step (step c)))).
Proof. apply step_cursor. Qed.
Lemma numeric b1 b2 b3 b4 b5 : 0 <= b1 -> 0 <= b2 -> 0 <= b3 -> 0 <= b4 -> 0 <= b5 ->
  arguments (Z.to_N b1 mod 11) (Z.to_N b2 mod 8) (Z.to_N b3 mod 3) (Z.to_N b4 mod 9) (Z.to_N b5 mod 5) =
  (b1 mod 11 - 1,A_wdsegA.wbA (b2 mod 8) (b3 mod 3),b4 mod 9 + 1,b5 mod 5).
Proof.
  intros. unfold arguments,A_wdsegA.wbA,ZArmsGen.wb_of. rewrite !N2Z.inj_mod, !Z2N.id by lia.
  change (Z.of_N 11) with 11. change (Z.of_N 8) with 8. change (Z.of_N 9) with 9. change (Z.of_N 5) with 5.
  replace (-1+b1 mod 11) with (b1 mod 11-1) by lia. replace (1+b4 mod 9) with (b4 mod 9+1) by lia.
  replace (Z.to_N b3 mod 3)%N with (Z.to_N (b3 mod 3)) by (rewrite Z2N.inj_mod by lia;reflexivity).
  pose proof (Z.mod_pos_bound b3 3 eq_refl). assert (cases : b3 mod 3 = 0 \/ b3 mod 3 = 1 \/ b3 mod 3 = 2) by lia.
  destruct cases as [E|[E|E]];rewrite E;reflexivity.
Qed.
Lemma five d c : vm_rel hp pay cfg d c -> vm_wf d ->
  let p := to_bytes (d_prog d) in let c5 := AcquireWalkA.wdA_v5 c in
  read5 d = ((AcquireWalkA.wdA_lv c p,AcquireWalkA.wdA_wb c p,AcquireWalkA.wdA_ml c p,AcquireWalkA.wdA_st c p), sd_pc d (mv_pc c5)) /\
  vm_rel hp pay cfg (sd_pc d (mv_pc c5)) c5 /\ vm_wf (sd_pc d (mv_pc c5)).
Proof.
  intros rel wf. cbv zeta. destruct (draw 11 d c rel wf eq_refl) as (e1 & r1 & w1).
  destruct (draw 8 _ _ r1 w1 eq_refl) as (e2 & r2 & w2).
  destruct (draw 3 _ _ r2 w2 eq_refl) as (e3 & r3 & w3).
  destruct (draw 9 _ _ r3 w3 eq_refl) as (e4 & r4 & w4).
  destruct (draw 5 _ _ r4 w4 eq_refl) as (e5 & r5 & w5).
  rewrite cursor_five. repeat rewrite cursor_twice in r5,w5. split;[|split;[exact r5|exact w5]].
  unfold read5. rewrite e1,e2,e3,e4,e5. rewrite !cursor_twice.
  f_equal. apply numeric;apply (proj1 (U_u8.u8_val_range _ _)).
Qed.
End Choices.
