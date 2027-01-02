(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts ByteFacts VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_hsiteS A_hsiteSA ASegKitA.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Abbreviation aptrA := AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
Implicit Types d : DS.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hinsPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import VmU8S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require DropModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8.

Definition byte c d := u8_val c (to_bytes (d_prog d)).
Definition head d c := sd_pc d (u8_pc c).
Definition pick d c kind := hscan DslZlib.Lz 16 0 (Z.to_N (byte c d) mod 16)%N kind (d_h d).
Lemma choice hp P C d c : vm_rel hp P C d c -> vm_wf d ->
 A_hinsPfA.choiceDA 16 d = ((Z.to_N (byte c d) mod 16)%N, head d c).
Proof.
 intros rel wf. pose proof (u8_simA hp P C d c rel wf) as (val & _).
 pose proof rel as (_&_&pc&_&fe&_). unfold A_hinsPfA.choiceDA.
 change ((let '(b, d1):=u8DA d in ((Z.to_N b mod 16)%N,d1)) = ((Z.to_N (byte c d) mod 16)%N, head d c)).
 assert (state:snd (u8DA d)=head d c).
 { unfold u8DA,head,u8_pc. rewrite pc,fe. destruct (Z.leb_spec (d_fe d) (d_pc d)).
   - replace (d_pc d <? d_fe d) with false by (symmetry;apply Z.ltb_ge;lia).
     cbn [snd]. destruct d;reflexivity.
   - replace (d_pc d <? d_fe d) with true by (symmetry;apply Z.ltb_lt;lia). reflexivity. }
 destruct (u8DA d) as [b d1]. cbn [fst snd] in val,state. now rewrite state,val.
Qed.

Lemma progress hp P C d c : vm_rel hp P C d c -> vm_wf d -> dinv d ->
 dinv (head d c) /\ mfSA 0 d (head d c).
Proof.
 intros rel wf di. pose proof rel as (_&_&pc&_&fe&_). pose proof (vw_cur _ wf).
 unfold head,u8_pc. rewrite pc,fe. destruct (Z.ltb_spec (d_pc d) (d_fe d)).
 - split;[|constructor;try reflexivity;try (exists [];reflexivity);cbn;lia].
   pose proof (A_hinsPfA.dinv_u8DA d di) as after_. change (dinv (snd (u8DA d))) in after_. unfold u8DA in after_. rewrite (proj2 (Z.leb_gt (d_fe d) (d_pc d)) ltac:(lia)) in after_;exact after_.
 - assert (same:sd_pc d (d_pc d)=d) by (destruct d;reflexivity).
   rewrite same. split;[exact di|apply mf_reflA;lia].
Qed.

Lemma cleared i d d' : kill_frame (hclr i d) d' -> d_pc d<=d_fe d -> mfSA 0 d d'.
Proof.
 intros [shape _] cur. remember (d_blocks d') as bl. rewrite shape.
 constructor;try reflexivity;try (exists [];reflexivity);cbn;lia.
Qed.

Lemma scan hp P C d c kind : vm_rel hp P C d c -> vm_wf d ->
 match pick d c kind with
 | None => ASegKitA.hdrop_scanA (mv_h c) (byte c d) 16 kind=None
 | Some i => ASegKitA.hdrop_scanA (mv_h c) (byte c d) 16 kind=Some (Z.of_N i) /\ (i<16)%N /\ h_kind (nthN i (d_h d) h_empty)=kind
 end.
Proof.
 intros rel wf. pose proof rel as (_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&hs&_).
 pose proof (U_u8.u8_val_range c (to_bytes (d_prog d))) as br. pose proof (DropModel.hdrop_sim hp 16 0 (byte c d) kind (d_h d) (mv_h c) hs (vw_h_len _ wf) (proj1 br)) as hit.
 change (Z.of_N 0) with 0 in hit. rewrite Z.add_0_r in hit. exact hit.
Qed.
