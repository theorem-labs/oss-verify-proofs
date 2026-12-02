(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require InflatePushModel DeflateNewModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A50_lib BoundedRunA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_vop_libA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hsiteS A_hsiteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require H_u16 U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require USpTac.
Local Open Scope Z_scope.

Lemma numbers hp pay cfg d c :
  vm_rel hp pay cfg d c -> vm_wf d ->
  let bytes := to_bytes (d_prog d) in let v := set_pc c (H_u16.u16_pc c bytes) in
  let '(cap,fl,dc) := InflatePushModel.operands d in
  Z.of_N cap = H_u16.u16_val c bytes mod 16385 /\ Z.of_N fl = U_u8.u8_val v bytes mod 5 /\
  dc = sd_pc d (U_u8.u8_pc v).
Proof.
  intros rel wf bytes v. pose proof (InflatePushModel.operands_cursor d) as cursor.
  destruct (SA_A50_lib.u16_simA hp pay cfg d c rel wf) as (value & middle & well & [data keep] & _).
  set (pair := SA_A50_lib.u16DA d) in *. set (di := snd pair) in *.
  fold bytes v in middle,value. fold bytes in value.
  destruct (A_hsiteSA.u8_simA hp pay cfg di v middle well) as (byte & final & _).
  rewrite data in byte. change (fst (DeflateNewModel.draw di) = U_u8.u8_val v bytes) in byte.
  pose proof final as (_ & _ & pc & _).
  change (U_u8.u8_pc v = d_pc (snd (DeflateNewModel.draw di))) in pc.
  pose proof (VmRepA.vw_cur _ wf) as bounds. pose proof rel as (_ & _ & here & _ & end_frame & _).
  destruct (H_u16.u16_bounds (mv_frame_end c) bytes (mv_pc c) ltac:(lia)) as (word_range & _).
  change (0 <= H_u16.u16_val c bytes < 65536) in word_range.
  assert (byte_range : 0 <= U_u8.u8_val v bytes < 256).
  { unfold U_u8.u8_val. destruct (_ <? _); [apply USpTac.zbyte_at_range|lia]. }
  unfold InflatePushModel.operands,DeflateNewModel.choice in cursor |- *.
  unfold di,pair,SA_A50_lib.u16DA in value,byte,pc.
  change A_hsiteS.u8DA with DeflateNewModel.draw in value,byte,pc.
  destruct (DeflateNewModel.draw d) as (lo & d1).
  destruct (DeflateNewModel.draw d1) as (hi & d2). cbn [fst snd] in value,byte,pc.
  destruct (DeflateNewModel.draw d2) as (b & dc). cbn [fst snd N.eqb] in byte,pc |- *.
  rewrite !N2Z.inj_mod, !Z2N.id by lia. rewrite value,byte. split; [reflexivity|].
  split; [reflexivity|]. now rewrite pc.
Qed.

Lemma sequence d :
  InflatePushModel.operands d =
    let '(cap,di) := BoundedRunA.boundedDA 16384 d in
    let '(fl,dc) := DeflateNewModel.choice 5 di in ((cap,fl),dc).
Proof.
  unfold InflatePushModel.operands, BoundedRunA.boundedDA, A_vop_libA.u16DSA.
  change A_vop_libA.u8DSA with DeflateNewModel.draw.
  destruct (DeflateNewModel.draw d) as (lo & d1).
  destruct (DeflateNewModel.draw d1) as (hi & di).
  destruct (DeflateNewModel.choice 5 di);reflexivity.
Qed.
