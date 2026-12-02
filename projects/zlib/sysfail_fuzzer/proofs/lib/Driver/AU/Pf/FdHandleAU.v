(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import LibRepA LibRepAP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation DS := (dstate OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj).
Local Notation lr := LibRepFullA.librepFullA.
Definition separate (fd:Z) (h:list (handle zobj)) (ps:list Z) :=
 forall j, (j<16)%nat -> h_p (nth j h h_empty)<>None ->
   ~(exists f,h_p (nth j h h_empty)=Some (ZO_fd f)) -> nth j ps 0<>fd+1.
Definition pending fd m (d:DS) ps LA LBL := lr m d ps LA LBL /\ separate fd (d_h d) ps.
Definition fd_entry fd := A_hsiteS.hput_eA K_FD (ZO_fd fd) fd.

Lemma words fd h ps i : length h=16%nat -> length ps=16%nat -> (i<16)%nat ->
 separate fd h ps -> slot_words_apartA h ps ->
 slot_words_apartA (set_nth i h (fd_entry fd)) (set_nth i ps (fd+1)).
Proof.
 intros HL PL IL SEP OLD j k J K NE JJ KK BOTH.
 destruct (Nat.eq_dec j i) as [->|JI];destruct (Nat.eq_dec k i) as [->|KI];[contradiction| | |].
 - rewrite nth_set_nth_same in BOTH by lia. rewrite nth_set_nth_other in BOTH,KK by exact KI.
   rewrite nth_set_nth_same by lia. rewrite nth_set_nth_other by exact KI.
   intro E. apply (SEP k K KK);[intro H;apply BOTH;split;[exists fd;reflexivity|exact H]|symmetry;exact E].
 - rewrite nth_set_nth_other in BOTH,JJ by exact JI. rewrite nth_set_nth_same in BOTH by lia.
   rewrite nth_set_nth_other by exact JI. rewrite nth_set_nth_same by lia.
   apply (SEP j J JJ). intro H. apply BOTH;split;[exact H|exists fd;reflexivity].
 - rewrite (nth_set_nth_other h i j) in JJ,BOTH by exact JI. rewrite (nth_set_nth_other h i k) in KK,BOTH by exact KI.
   rewrite (nth_set_nth_other ps i j) by exact JI. rewrite (nth_set_nth_other ps i k) by exact KI.
   exact (OLD j k J K NE JJ KK BOTH).
Qed.
Lemma file fd m (d:DS) ps LA LBL i : FD_BASE<=fd<FD_BASE+NFD -> 0<fd+1<2^64 -> pending fd m d ps LA LBL ->
 (i<16)%N -> nthN i (d_h d) h_empty=h_empty ->
 lr m (sd_h d (set_nthN i (d_h d) (fd_entry fd))) (set_nthN i ps (fd+1)) LA LBL.
Proof.
 intros FR FD ((HA & ST & (TR & SL) & BL & PM & AP & L4 & HL & PL & DW & ZI & BT) & SEP) IL EMPTY.
 rewrite nthN_nth in EMPTY. rewrite !set_nthN_set_nth. set (j:=N.to_nat i) in *.
 assert (JL:(j<16)%nat) by (unfold j;lia).
 exists HA. cbn [librepAx d_t d_h d_blocks d_arena sd_h].
 split;[exact ST|]. split.
 - split;[exact TR|]. intros k KL. destruct (Nat.eq_dec k j) as [->|NE].
   + rewrite !nth_set_nth_same by lia. unfold slot_repA,fd_entry,A_hsiteS.hput_eA,kind_ofA,hpA;cbn. unfold FD_BASE,NFD in *;repeat split;try reflexivity;lia.
   + rewrite !nth_set_nth_other by exact NE. exact (SL k KL).
 - split;[exact BL|]. split.
   + pose proof (slots_blksA_set_nth (d_h d) j (fd_entry fd) ltac:(lia)) as EQ.
     rewrite EMPTY in EQ. change (Permutation (slots_blksA (set_nth j (d_h d) (fd_entry fd)) ++ []) (slots_blksA (d_h d) ++ [])) in EQ.
     rewrite !app_nil_r in EQ. etransitivity;[exact PM|symmetry;exact EQ].
   + split.
     * intros k a KL P S. destruct (Nat.eq_dec k j) as [->|NE].
       -- rewrite nth_set_nth_same in P by lia. destruct P as [(z & st & E)|(z & st & E)];discriminate.
       -- rewrite nth_set_nth_other in P by exact NE. rewrite !nth_set_nth_other in S by exact NE. exact (AP k a KL P S).
     * split;[exact L4|]. rewrite !length_set_nth. split;[exact HL|]. split;[exact PL|].
       split;[apply words;assumption|]. split;[apply ztinvA_set;[exact ZI|exact I]|].
       intros k a bs KL P S. destruct (Nat.eq_dec k j) as [->|NE].
       -- rewrite nth_set_nth_same in P by lia. destruct P as [E|E];discriminate.
       -- rewrite nth_set_nth_other in P by exact NE. rewrite !nth_set_nth_other in S by exact NE. exact (BT k a bs KL P S).
Qed.
