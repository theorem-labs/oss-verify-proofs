(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/InfBIface.v, SHA-256
   5a4be226f97357d72db9860c8d91f5b83bc5c639bd2ff33d58e03e4840f4cde1 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/InfBGlue_p04.v, SHA-256
   51ba26729e33a4ea3eb81e3cac1f271774f254feb69c2f301be91cc127f2921f and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/InfB_w7tab.v, SHA-256
   2cd25ef618721cc1a26814042c27b50c32c06e6d41bc2ba1921904bebae49a58 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/InfBGlueE.v, SHA-256
   09c09b9546a38a691568ed4b06e97777faf8df572b2c5fd3863b85e69c4f8935 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/InfB_cldone_base.v, SHA-256
   14da241da48b612986abde914c528950e7812f4c177457338b8201d1e0cc0ba4 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/InfB_w7tab16.v, SHA-256
   a7c69d55343ef450f4bb51e6e150c5ce856db47932a86596c3a388a7274b9b66 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/InfB_w7dsrc.v, SHA-256
   ca68fab72f19eb005801295c909d70c7cca0408e98d26ce0c11af6439317ca33 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/InfB_w7ltab.v, SHA-256
   8b8f829c118f6590f53be091bc320d40149d315618f32fd198c55253298655d1; 8 files joined in one, each a module with its old
   name; loads name the new library's files; tactic settings that came from other files are Local lines; names the
   joined files without a walk for the modules that stand there now; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/InfBGlueEAnd7More.v, SHA-256
   8d371629506ef7721f44dc4e099aa5804494d38e98b2f7b6b1b34c46d8bb4efb; 4 modules of that file joined in this one; one
   lemma that nothing uses left out; loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/InfB_w7tabAnd3More.v,
   SHA-256 6c30003bd2df5ccbe55bb61937e30506b8168f24224d6424e1b8fe4078e2c1a6; with the module paths of this target. *)
(* 4 modules, each named after the file that it was; other files name them InfB_w7tabAnd3More.<module>: InfB_w7tab,
   InfB_w7tab16, InfB_w7dsrc, InfB_w7ltab. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From stdpp Require gmap.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Arr MemAnd3More
  MachineStepsAndNumberGoals Tac InitMem LiaTuning ZifyLit MachineSteps_FastStepsAndStepDiet.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require BImg
  ABase.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require C8_Iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel Require ZIface
  InflateState InflateInvTabAndInflateInv.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK Require IDefs.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF
  Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require U2AShadow
  U2AArrAnd3More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2B Require InfBBase
  InfBTables U2IfaceAnd2More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.

Module InfB_w7tab.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import Arr MemAnd3More.Bytes.
Import MachineStepsAndNumberGoals.ZBridge.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac InitMem.
Import BImg OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.ABase.
Import C8_Iface.ABase.
Import ZIface InflateState InflateInvTabAndInflateInv.InflateInv.
Import IDefs.
Import StepFAndExecF.ExecF Shadow.
Import U2AShadow U2AArrAnd3More.U2AArr.
Import InfBBase InfBTables.
Import STRW_memsetAndRunDraw.RunDraw.
(* the settings that this module had from the files that it loads *)
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs ::= Tac.transport_chunks_of_tac segs m a bs.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.
Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= StepFAndExecF.StepF.step_core_of_stepf segs RNG
  R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= StepFAndExecF.StepF.zstep_of_stepf.
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section CANSEC1. Context {rc : runConstT}.
Definition dtab (m : amem) (TA nd : Z) (rd : Z -> Z) : Prop :=
  forall i, 0 <= i < nd ->
    0 <= rd i < 4294967296
    /\ ov_read_bytes bsegs m (Z_to_bv 64 (TA + 4 * i)) 1 = Some [Z_to_bv 8 (code_op (rd i))]
    /\ ov_read_bytes bsegs m (Z_to_bv 64 (TA + 4 * i + 1)) 1 = Some [Z_to_bv 8 (code_bits (rd i))]
    /\ ov_read_bytes bsegs m (Z_to_bv 64 (TA + 4 * i + 2)) 2 = Some (le2 (Z_to_bv 64 (code_val (rd i)))).

Lemma dtab_dyn : forall m S cf o nd,
  f32arr bsegs m (S + 1384) 1444 cf -> (forall i, 0 <= i < N_CODES -> 0 <= cf i < 4294967296) ->
  0 <= o -> 0 <= nd -> o + nd <= 1444 ->
  dtab m (S + 1384 + 4 * o) nd (rdc cf (CDyn o)).
Proof.
  intros m S cf o nd FA RN Ho Hn Hon i Hi. unfold rdc. unfold N_CODES in RN.
  assert (R : 0 <= cf (o + i) < 4294967296) by (apply RN; lia).
  split; [exact R|].
  pose proof (codes_read_op m (S + 1384) 1444 cf (o + i) FA ltac:(lia) R) as R0.
  pose proof (codes_read_bits m (S + 1384) 1444 cf (o + i) FA ltac:(lia) R) as R1.
  pose proof (codes_read_val m (S + 1384) 1444 cf (o + i) FA ltac:(lia) R) as R2.
  replace (S + 1384 + 4 * (o + i)) with (S + 1384 + 4 * o + 4 * i) in R0, R1, R2 by lia.
  split; [exact R0| split; [exact R1| exact R2]].
Qed.
Lemma dtab_lenfix : forall m, mem_inv bsegs m -> dtab m 149600 512 (rdc (fun _ => 0) CLenfix).
Proof.
  intros m MI i Hi. unfold rdc. destruct (lenfix_nth i Hi) as [_ R].
  split; [exact R|]. split; [exact (lenfix_read_op m i MI Hi)| split; [exact (lenfix_read_bits m i MI Hi)| exact (lenfix_read_val m i MI Hi)]].
Qed.
Lemma dtab_distfix : forall m, mem_inv bsegs m -> dtab m 152160 32 (rdc (fun _ => 0) CDistfix).
Proof.
  intros m MI i Hi. unfold rdc. destruct (distfix_nth i Hi) as [_ R].
  split; [exact R|]. split; [exact (distfix_read_op m i MI Hi)| split; [exact (distfix_read_bits m i MI Hi)| exact (distfix_read_val m i MI Hi)]].
Qed.


Lemma tab_sh0 : forall m XT NS a,
  shadow_bytes m (Z.shiftr XT 3 + 2147450880) (Z.shiftr XT 3 + 2147450880 + NS) (fun _ => 0) -> XT mod 8 = 0 -> XT <= a < XT + 8 * NS -> 0 <= XT ->
  ov_read_bytes bsegs m (Z_to_bv 64 (Z.shiftr a 3 + 2147450880)) 1 = Some [Z_to_bv 8 0].
Proof.
  intros m XT NS a SB X8 Ha X0. apply (ov_read1_sh0 bsegs m _ _ a SB).
  rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

Lemma tab_sh_acc : forall RNG XT NS a,
  rng RNG (Z.shiftr XT 3 + 2147450880) NS -> XT mod 8 = 0 -> XT <= a < XT + 8 * NS -> 0 <= XT ->
  acc_in RNG (Z_to_bv 64 (Z.shiftr a 3 + 2147450880), 1%nat).
Proof.
  intros RNG XT NS a R X8 Ha X0. apply (rng_acc_litZ RNG _ NS _ 1%nat 1 R eq_refl); [lia|].
  rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

Lemma pay_sh_acc : forall RNG D n a,
  rng RNG (Z.shiftr D 3 + 2147450880) (n / 8 + 1) -> D mod 8 = 0 -> 0 <= D -> D <= a < D + n ->
  acc_in RNG (Z_to_bv 64 (Z.shiftr a 3 + 2147450880), 1%nat).
Proof.
  intros RNG D n a R D8 D0 Ha. apply (rng_acc_litZ RNG _ (n / 8 + 1) _ 1%nat 1 R eq_refl); [lia|].
  rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

Lemma code_op_range : forall c, 0 <= code_op c < 256.
Proof. intros c. unfold code_op. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. Qed.
Lemma code_bits_range : forall c, 0 <= code_bits c < 256.
Proof. intros c. unfold code_bits. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. Qed.
Lemma code_val_range : forall c, 0 <= code_val c < 65536.
Proof. intros c. unfold code_val. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. Qed.
End CANSEC1.
End InfB_w7tab.

Module InfB_w7tab16.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import Arr MemAnd3More.Bytes.
Import MachineStepsAndNumberGoals.ZBridge.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac InitMem.
Import BImg OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.ABase.
Import C8_Iface.ABase.
Import ZIface InflateState InflateInvTabAndInflateInv.InflateInv.
Import IDefs.
Import StepFAndExecF.ExecF Shadow.
Import U2AShadow U2AArrAnd3More.U2AArr.
Import InfBBase InfBTables InfB_w7tab.
Import STRW_memsetAndRunDraw.RunDraw.
(* the settings that this module had from the files that it loads *)
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs ::= Tac.transport_chunks_of_tac segs m a bs.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.
Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= StepFAndExecF.StepF.step_core_of_stepf segs RNG
  R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= StepFAndExecF.StepF.zstep_of_stepf.
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma code_read_lo16 : forall segs m A ws (i c : Z),
  bytes_at segs m A (u32s ws) -> nth_error ws (Z.to_nat i) = Some (Z_to_bv 64 c) -> 0 <= i -> 0 <= c < 4294967296 ->
  ov_read_bytes segs m (Z_to_bv 64 (A + 4 * i)) 2 = Some (le2 (Z_to_bv 64 (Z.land c 65535))).
Proof.
  intros segs m A ws i c Hb Hn Hi Hc. pose proof (u32s_read_sub segs m A ws i _ 0 2 Hb Hn Hi ltac:(lia)) as R.
  change (Z.of_nat 0) with 0 in R. rewrite Z.add_0_r in R. rewrite R, le4_bytes. cbn [firstn skipn]. rewrite unsigned_lit by lia.
  unfold le2. assert (V : 0 <= Z.land c 65535 < 65536).
  { change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. }
  rewrite unsigned_lit by lia. cbn [Z_to_le_bytes].
  f_equal. f_equal; [| f_equal]; apply bv_eq; rewrite !Z_to_bv_unsigned; unfold bv_wrap, bv_modulus; change (2 ^ Z.of_N 8) with 256;
    change 65535 with (Z.ones 16); rewrite Z.land_ones by lia; rewrite ?Z.shiftr_div_pow2 by lia; change (2^8) with 256; change (2^16) with 65536;
    Z.div_mod_to_equations; lia.
Qed.

Lemma code_word_join : forall c, 0 <= c < 4294967296 -> Z.lor (Z.shiftl (code_val c) 16) (Z.land c 65535) = c.
Proof.
  intros c Hc. unfold code_val. change 65535 with (Z.ones 16). apply Z.bits_inj'. intros k Hk.
  rewrite Z.lor_spec. rewrite Z.shiftl_spec by exact Hk. rewrite !Z.land_spec.
  destruct (Z.ltb_spec k 16) as [LT|GE].
  - rewrite !(Z.testbit_neg_r _ (k - 16)) by lia. rewrite (Z.ones_spec_low 16 k) by lia. cbn [andb orb]. apply andb_true_r.
  - rewrite Z.shiftr_spec by lia. replace (k - 16 + 16) with k by lia. rewrite (Z.ones_spec_high 16 k) by lia.
    rewrite andb_false_r, orb_false_r.
    destruct (Z.ltb_spec (k - 16) 16) as [LT2|GE2].
    + rewrite (Z.ones_spec_low 16 (k - 16)) by lia. apply andb_true_r.
    + rewrite (Z.ones_spec_high 16 (k - 16)) by lia. rewrite andb_false_r. symmetry.
      destruct (Z.eq_dec c 0) as [->|NZ]; [apply Z.bits_0|].
      apply Z.bits_above_log2; [lia|]. apply Z.lt_le_trans with 32; [| lia]. apply Z.log2_lt_pow2; [lia|]. change (2 ^ 32) with 4294967296. lia.
Qed.
Lemma code_word_bits : forall c, Z.land (Z.shiftr c 8) 255 = code_bits c.
Proof. reflexivity. Qed.
Lemma code_word_val : forall c, 0 <= c < 4294967296 -> Z.shiftr c 16 = code_val c.
Proof.
  intros c Hc. unfold code_val. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia.
  rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 16) with 65536. rewrite Z.mod_small by (Z.div_mod_to_equations; lia). reflexivity.
Qed.

Section CANSEC1. Context {rc : runConstT}.
Definition dtab16 (m : amem) (TA nd : Z) (rd : Z -> Z) : Prop :=
  forall i, 0 <= i < nd -> ov_read_bytes bsegs m (Z_to_bv 64 (TA + 4 * i)) 2 = Some (le2 (Z_to_bv 64 (Z.land (rd i) 65535))).

Lemma dtab16_dyn : forall m S cf o nd,
  f32arr bsegs m (S + 1384) 1444 cf -> (forall i, 0 <= i < N_CODES -> 0 <= cf i < 4294967296) ->
  0 <= o -> 0 <= nd -> o + nd <= 1444 ->
  dtab16 m (S + 1384 + 4 * o) nd (rdc cf (CDyn o)).
Proof.
  intros m S cf o nd [HB _] RN Ho Hn Hon i Hi. unfold rdc. unfold N_CODES in RN.
  assert (R : 0 <= cf (o + i) < 4294967296) by (apply RN; lia).
  replace (S + 1384 + 4 * o + 4 * i) with (S + 1384 + 4 * (o + i)) by lia.
  apply (code_read_lo16 bsegs m (S + 1384) (fws cf 1444) (o + i)); [exact HB| apply f32arr_nth; cbn; lia| lia| exact R].
Qed.
Lemma dtab16_lenfix : forall m, mem_inv bsegs m -> dtab16 m 149600 512 (rdc (fun _ => 0) CLenfix).
Proof.
  intros m MI i Hi. unfold rdc. destruct (lenfix_nth i Hi) as [E R]. rewrite <- E in *.
  apply (code_read_lo16 bsegs m 149600 (zw lenfix_l) i); [exact (lenfix_bytes m MI)| apply zw_nth; cbn; lia| lia| exact R].
Qed.
Lemma dtab16_distfix : forall m, mem_inv bsegs m -> dtab16 m 152160 32 (rdc (fun _ => 0) CDistfix).
Proof.
  intros m MI i Hi. unfold rdc. destruct (distfix_nth i Hi) as [E R]. rewrite <- E in *.
  apply (code_read_lo16 bsegs m 152160 (zw distfix_l) i); [exact (distfix_bytes m MI)| apply zw_nth; cbn; lia| lia| exact R].
Qed.
End CANSEC1.
End InfB_w7tab16.

Module InfB_w7dsrc.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import Arr MemAnd3More.Bytes.
Import MachineStepsAndNumberGoals.ZBridge.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac InitMem.
Import BImg OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.ABase.
Import C8_Iface.ABase.
Import ZIface InflateState InflateInvTabAndInflateInv.InflateInv.
Import IDefs.
Import StepFAndExecF.ExecF Shadow.
Import U2AShadow U2AArrAnd3More.U2AArr.
Import InfBBase InfBTables InfB_w7tab InfB_w7tab16.
Import STRW_memsetAndRunDraw.RunDraw.
(* the settings that this module had from the files that it loads *)
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs ::= Tac.transport_chunks_of_tac segs m a bs.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.
Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= StepFAndExecF.StepF.step_core_of_stepf segs RNG
  R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= StepFAndExecF.StepF.zstep_of_stepf.
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section CANSEC1. Context {rc : runConstT}.
Definition dist_src (S : Z) (cf : Z -> Z) (TA nd XT NS : Z) (rd : Z -> Z) : Prop :=
  forall m : amem, f32arr bsegs m (S + 1384) 1444 cf -> mem_inv bsegs m ->
    shadow_bytes m (Z.shiftr S 3 + 2147450880) (Z.shiftr S 3 + 2147450880 + 897) (fun _ => 0) ->
    shadow_bytes m 2147469900 2147469916 (fun _ => 0) ->
    dtab m TA nd rd /\ dtab16 m TA nd rd
    /\ shadow_bytes m (Z.shiftr XT 3 + 2147450880) (Z.shiftr XT 3 + 2147450880 + NS) (fun _ => 0).

Lemma dist_src_dyn : forall S cf o nd, (forall i, 0 <= i < N_CODES -> 0 <= cf i < 4294967296) -> 0 <= o -> 0 <= nd -> o + nd <= 1444 ->
  dist_src S cf (S + 1384 + 4 * o) nd S 897 (rdc cf (CDyn o)).
Proof.
  intros S cf o nd CFR Ho Hn Hon m CODES MI SHS SHDF.
  split; [apply dtab_dyn; [exact CODES| exact CFR| lia| lia| lia]|].
  split; [apply dtab16_dyn; [exact CODES| exact CFR| lia| lia| lia]| exact SHS].
Qed.
Lemma dist_src_fix : forall S cf, dist_src S cf 152160 32 152160 16 (rdc (fun _ => 0) CDistfix).
Proof.
  intros S cf m CODES MI SHS SHDF.
  split; [exact (dtab_distfix m MI)|]. split; [exact (dtab16_distfix m MI)| exact SHDF].
Qed.
End CANSEC1.
End InfB_w7dsrc.

Module InfB_w7ltab.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import Arr MemAnd3More.Bytes.
Import MachineStepsAndNumberGoals.ZBridge.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac InitMem.
Import BImg OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.ABase.
Import C8_Iface.ABase.
Import ZIface InflateState InflateInvTabAndInflateInv.InflateInv.
Import IDefs.
Import StepFAndExecF.ExecF Shadow.
Import U2AShadow U2AArrAnd3More.U2AArr.
Import U2IfaceAnd2More.U2BIface InfBBase InfBTables InfB_w7tab InfB_w7tab16.
Import STRW_memsetAndRunDraw.RunDraw.
(* the settings that this module had from the files that it loads *)
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs ::= Tac.transport_chunks_of_tac segs m a bs.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.
Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= StepFAndExecF.StepF.step_core_of_stepf segs RNG
  R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= StepFAndExecF.StepF.zstep_of_stepf.
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Inductive ltk : Set := LTDyn (o : Z) | LTFix.
Definition lt_TA (S : Z) (k : ltk) : Z := match k with LTDyn o => S + 1384 + 4 * o | LTFix => 149600 end.
Definition lt_rd (cf : Z -> Z) (k : ltk) : Z -> Z := match k with LTDyn o => rdc cf (CDyn o) | LTFix => rdc (fun _ => 0) CLenfix end.
Definition lt_XT (S : Z) (k : ltk) : Z := match k with LTDyn _ => S | LTFix => 149600 end.
Definition lt_NS (k : ltk) : Z := match k with LTDyn _ => 897 | LTFix => 256 end.
Definition lt_ok (k : ltk) (nd : Z) : Prop := match k with LTDyn o => 0 <= o /\ 0 <= nd /\ o + nd <= 1444 | LTFix => nd = 512 end.

Section CANSEC1. Context {rc : runConstT}.
Lemma lt_facts : forall (RNG : footprint) (m : amem) (S : Z) (cf : Z -> Z) (k : ltk) (nd : Z),
  lt_ok k nd -> f32arr bsegs m (S + 1384) 1444 cf -> (forall i, 0 <= i < N_CODES -> 0 <= cf i < 4294967296) -> mem_inv bsegs m ->
  shadow_bytes m (Z.shiftr S 3 + 2147450880) (Z.shiftr S 3 + 2147450880 + 897) (fun _ => 0) ->
  shadow_bytes m 2147469580 2147469836 (fun _ => 0) ->
  S mod 8 = 0 -> rng RNG S 7176 -> rng RNG (Z.shiftr S 3 + 2147450880) 897 -> rng_aimg RNG -> rng_aimg_sh RNG -> ablk S (S + 7176) ->
  dtab m (lt_TA S k) nd (lt_rd cf k) /\ dtab16 m (lt_TA S k) nd (lt_rd cf k)
  /\ shadow_bytes m (Z.shiftr (lt_XT S k) 3 + 2147450880) (Z.shiftr (lt_XT S k) 3 + 2147450880 + lt_NS k) (fun _ => 0)
  /\ lt_XT S k mod 8 = 0 /\ 0 <= lt_XT S k /\ lt_XT S k <= lt_TA S k /\ lt_TA S k + 4 * nd <= lt_XT S k + 8 * lt_NS k
  /\ rng RNG (Z.shiftr (lt_XT S k) 3 + 2147450880) (lt_NS k) /\ rng RNG (lt_TA S k) (4 * nd) /\ 0 < lt_TA S k /\ lt_TA S k + 4 * nd < 140737488355328.
Proof.
  intros RNG m S cf k nd LOK CODES CFR MI SHS SHLF S8 RS RSS RI RISH SB.
  pose proof (ablk_lin _ _ SB) as (SB1 & SB2 & SB3 & SB4). unfold AIMG_HI in SB1. change (2 ^ 47) with 140737488355328 in SB4.
  destruct k as [o|]; cbn [lt_TA lt_rd lt_XT lt_NS lt_ok] in *.
  - destruct LOK as (O0 & ND0 & OND).
    split; [apply dtab_dyn; [exact CODES| exact CFR| exact O0| exact ND0| exact OND]|].
    split; [apply dtab16_dyn; [exact CODES| exact CFR| exact O0| exact ND0| exact OND]|].
    split; [exact SHS|]. split; [exact S8|]. split; [lia|]. split; [lia|]. split; [lia|].
    split; [exact RSS|]. split; [eapply rng_sub'; [exact RS| lia]|]. split; lia.
  - subst nd.
    split; [apply dtab_lenfix; exact MI|]. split; [apply dtab16_lenfix; exact MI|].
    split; [exact SHLF|]. split; [reflexivity|]. split; [lia|]. split; [lia|]. split; [lia|].
    split; [eapply rng_sub'; [exact RISH| cbv; split; discriminate]|].
    split; [eapply rng_sub'; [exact RI| cbv; split; discriminate]|]. split; lia.
Qed.
End CANSEC1.
End InfB_w7ltab.
