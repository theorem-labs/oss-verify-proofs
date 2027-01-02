(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_nsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A34_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Prelim.
Import ListNotations. Open Scope Z_scope.
Lemma sa34_note_frame d pc' t' hs' fd r e : DState.d_pc d <= pc' <= DState.d_fe d ->
  let line := S_A34_proof.close_lineS fd r e in
  ArmSpecSA.arm_frame d (A_nsiteS.vnote_dA true line (DState.sd_h (DState.sd_t (DState.sd_pc d pc') t') hs')).
Proof.
  intros PC line. pose proof (S_A34_proof.close_lineS_len fd r e) as LEN. fold line in LEN.
  set (n := Prelim.zlength line) in *. unfold A_nsiteS.vnote_dA. fold n.
  change (DState.d_terse (DState.sd_h (DState.sd_t (DState.sd_pc d pc') t') hs')) with (DState.d_terse d).
  change (DState.d_out_written (DState.sd_h (DState.sd_t (DState.sd_pc d pc') t') hs')) with (DState.d_out_written d).
  destruct (DState.d_terse d); [|lazymatch goal with |- context [if ?limit <? ?sum then _ else _] => destruct (Z.ltb_spec limit sum) end];
    constructor; try reflexivity; try solve [exists []; reflexivity | exists [line]; reflexivity];
    cbv beta iota zeta delta [DState.sd_pc DState.sd_t DState.sd_h DState.sd_digest DState.sd_out_written DState.sd_out_bytes DState.sd_out
      DState.d_pc DState.d_fe DState.d_out_written DState.d_out_bytes DState.d_alloc_n
      ArmSpecSA.ARM_OUT_MAX ArmSpecSA.ARM_NOTES_MAX ArmSpecSA.ARM_TICKS_MAX] in *; try lia; zify; lia.
Qed.
