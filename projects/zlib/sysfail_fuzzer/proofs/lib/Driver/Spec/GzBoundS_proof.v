(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzBoundS.
Open Scope Z_scope.

Module GB := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.

Lemma gz_runU_bnd : GB.gz_runU_bnd_stmt.
Proof.
  unfold GB.gz_runU_bnd_stmt, GB.gz_runU, GB.gz_bndU, GB.GZ_STEP, GB.GZ_BND, GB.GZ_STEPS_MAX.
  intros s g Hs [L S]. split; [exact L|]. lia.
Qed.

Lemma gz_runU_step : GB.gz_runU_step_stmt.
Proof.
  unfold GB.gz_runU_step_stmt, GB.gz_runU, GB.GZ_STEP.
  intros s g g' Hs [_ S] L' G. split; [exact L'|]. lia.
Qed.

Lemma gz_runU_mono : GB.gz_runU_mono_stmt.
Proof.
  unfold GB.gz_runU_mono_stmt, GB.gz_runU, GB.GZ_STEP.
  intros s s' g Hs [L S]. split; [exact L|]. lia.
Qed.

Lemma gz_room : GB.gz_room_stmt.
Proof.
  unfold GB.gz_room_stmt, GB.gz_bndU, GB.gz_lowU, GB.gz_sum, GB.GZ_BND, GB.GZ_OFF_MAX.
  intros g e [[Ls Lp] S] Hh He.
  split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
  intros p Hp. lia.
Qed.

Lemma gz_pos_low : GB.gz_pos_low_stmt.
Proof.
  unfold GB.gz_pos_low_stmt, GB.gz_lowU.
  intros g [_ L] H. lia.
Qed.

Lemma gz_lowU_shift : GB.gz_lowU_shift_stmt.
Proof.
  unfold GB.gz_lowU_shift_stmt, GB.gz_lowU.
  intros g g' [Ls Lp] Es Ep. split; lia.
Qed.

Lemma gz_lowU_skipcvt : GB.gz_lowU_skipcvt_stmt.
Proof.
  unfold GB.gz_lowU_skipcvt_stmt, GB.gz_lowU.
  intros g g' n [Ls Lp] Hn Ep Es Hh [Eh|Eh]; split; lia.
Qed.

Lemma gz_lowU_refill : GB.gz_lowU_refill_stmt.
Proof.
  unfold GB.gz_lowU_refill_stmt, GB.gz_lowU.
  intros g g' [Ls Lp] H0 Ep Es Hh. split; lia.
Qed.

Lemma gz_lowU_set : GB.gz_lowU_set_stmt.
Proof.
  unfold GB.gz_lowU_set_stmt, GB.gz_lowU.
  intros g' p Hp Ep Eh Es. split; lia.
Qed.

Lemma gz_lowU_seek : GB.gz_lowU_seek_stmt.
Proof.
  unfold GB.gz_lowU_seek_stmt, GB.gz_lowU.
  intros g g' n off [Ls Lp] Hn Ep Eh Ho Es. split; lia.
Qed.
