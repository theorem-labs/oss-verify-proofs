(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes.
Import -(notations) DslBytes.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require VmU8S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DeflateChoicesA A_hsiteSA AcquireWalkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DeflateNewModel.
Local Open Scope Z_scope.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Definition step := AcquireWalkA.vnx.
Fixpoint after (n:nat) c := match n with O=>c | S k=>step (after k c) end.
Definition value n c bs := VmU8S.u8_val (after n c) bs.
Definition args c bs := (value 0 c bs mod 12 - 2,value 1 c bs mod 11,value 2 c bs mod 6,DeflateNewModel.width (value 3 c bs mod 8) (value 4 c bs mod 3)).
Lemma state_after n c : after n c=set_pc c (mv_pc (after n c)).
Proof. induction n as [|n IH];[destruct c;reflexivity|]. cbn [after]. rewrite IH. reflexivity. Qed.
Lemma cursor_bounds n c : mv_pc c<=mv_frame_end c -> mv_pc c<=mv_pc (after n c)<=mv_frame_end c.
Proof.
 intros pc. induction n as [|n IH];[cbn [after];lia|].
 change (mv_pc c<=VmU8S.u8_pc (after n c)<=mv_frame_end c).
 assert (fe:mv_frame_end (after n c)=mv_frame_end c) by (rewrite state_after;reflexivity).
 unfold VmU8S.u8_pc. destruct (mv_pc (after n c) <? mv_frame_end (after n c)) eqn:more;
   [apply Z.ltb_lt in more|];lia.
Qed.
Lemma cursor5 c : mv_pc (after 5 c) = VmU8S.u8_pc (after 4 c). Proof. exact (DeflateChoicesA.step_cursor (after 4 c)). Qed.
Lemma bounds n c bs : 0<=value n c bs<256.
Proof. apply U_u8.u8_val_range. Qed.
Lemma read5 hp pay cfg (d:DS) c : vm_rel hp pay cfg d c -> vm_wf d ->
 let c5 := after 5 c in let p:=to_bytes (d_prog d) in
 DeflateNewModel.read5 d=(args c p,sd_pc d (mv_pc c5)) /\ vm_rel hp pay cfg (sd_pc d (mv_pc c5)) c5 /\ vm_wf (sd_pc d (mv_pc c5)).
Proof.
 intros rel wf. cbv zeta. destruct (DeflateChoicesA.draw hp pay cfg 12 d c rel wf eq_refl) as (e1 & r1 & w1).
 destruct (DeflateChoicesA.draw hp pay cfg 11 _ _ r1 w1 eq_refl) as (e2 & r2 & w2).
 destruct (DeflateChoicesA.draw hp pay cfg 6 _ _ r2 w2 eq_refl) as (e3 & r3 & w3).
 destruct (DeflateChoicesA.draw hp pay cfg 8 _ _ r3 w3 eq_refl) as (e4 & r4 & w4).
 destruct (DeflateChoicesA.draw hp pay cfg 3 _ _ r4 w4 eq_refl) as (e5 & r5 & w5).
 rewrite cursor5. repeat rewrite DeflateChoicesA.cursor_twice in r5,w5. cbn [after step] in *;fold AcquireWalkA.vnx in *. split;[|exact (conj r5 w5)].
 unfold DeflateNewModel.read5. change DeflateNewModel.choice with A_hsiteSA.choiceDA. rewrite e1,e2,e3,e4,e5.
 repeat rewrite DeflateChoicesA.cursor_twice. apply f_equal2;[apply DeflateNewModel.numeric;apply U_u8.u8_val_range|reflexivity].
Qed.
