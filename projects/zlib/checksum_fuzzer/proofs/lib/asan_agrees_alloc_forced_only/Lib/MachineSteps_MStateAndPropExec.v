(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires). *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: 2 files joined in one, each now a module with its old name; the Require lines
   stand once at the top; the Import lines name the merged file in front of a module that is in one; comments that gave
   a merged file's path give its new place; lines that got too long are broken; 1 comment is reworded in the module
   PropExec; a new comment says what the modules hold; the proofs are the sources' own; the sources, in the order of the
   modules:
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Lib/PropExec.v,
   sha256 bb6172649d5a0a221e1f8d95d7552675e7ddbab2e2f7952773790d1780fa5691;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Lib/MState.v,
   sha256 fb5b22c4a4c4348f6a33a4d91980e8c4048be3bb2a05a89fd2dc4fc1f645a275. *)
(* 2 modules, each named after the file that it was; other files name them MachineSteps_MStateAndPropExec.<module>.
   What they hold:
   - the machine state, one step from it, and its registers after a write: MState;
   - a re-export of the lemmas and tactics that take steps of the machine, and a lemma about page rounding: PropExec. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.StackLayout LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode
  Riscv.DecodeC Riscv.Sem Riscv.Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require PropExec.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require LiaTuning.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require ZArithSel.

Module PropExec.
(* PropExec: a re-export of Common/PropExec.v and of Lib/LiaTuning.v, and the lemma page_round_up_Z_le. *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run.
Export OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.PropExec.
Export LiaTuning.

Import ZArithSel.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Lemma page_round_up_Z_le : forall z b,
  (z <= b)%Z -> (b mod page_size = 0)%Z -> (page_round_up_Z z <= b)%Z.
Proof.
  intros z b Hzb Hb. unfold page_round_up_Z, page_size in *.
  pose proof (Z.div_mod b 4096 ltac:(lia)) as Hbm.
  assert (Hq : ((z + 4096 - 1) / 4096 < b / 4096 + 1)%Z)
    by (apply Z.div_lt_upper_bound; lia).
  apply Z.le_trans with (m := (b / 4096 * 4096)%Z); [|lia].
  apply Z.mul_le_mono_nonneg_r; lia.
Qed.
End PropExec.

Module MState.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import MachineSteps_MStateAndPropExec.PropExec.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Definition MS (R F : bvmap 5 word) (pc : word) (fc : bv 32) (rv : option word)
           (m ro : word -> option byte) : machine_state :=
  {| ms_regs := R; ms_fregs := F; ms_pc_val := pc; ms_svc_pending := None;
     ms_resv := rv; ms_fcsr := fc; ms_mem := m; ms_rom := ro |}.

Definition MSsvc (R F : bvmap 5 word) (pc : word) (x8 : word) (fc : bv 32) (rv : option word)
           (m ro : word -> option byte) : machine_state :=
  {| ms_regs := R; ms_fregs := F; ms_pc_val := pc; ms_svc_pending := Some x8;
     ms_resv := rv; ms_fcsr := fc; ms_mem := m; ms_rom := ro |}.

Definition MS_of_core (c : core) (m ro : word -> option byte) : machine_state :=
  MS (c_regs c) (c_fregs c) (c_pc c) (c_fcsr c) (c_resv c) m ro.

Lemma MS_eta : forall ms, ms_svc_pending ms = None ->
  ms = MS (ms_regs ms) (ms_fregs ms) (ms_pc_val ms) (ms_fcsr ms) (ms_resv ms) (ms_mem ms) (ms_rom ms).
Proof. intros [] H; cbn in *; subst; reflexivity. Qed.


Definition lift_result (ro : word -> option byte) (r : machine_result (core * (word -> option byte)))
  : machine_result machine_state :=
  match r with
  | MachineOk (c, m') => MachineOk (MS_of_core c m' ro)
  | MachineFault => MachineFault
  | MachineUnmodeled => MachineUnmodeled
  end.

Lemma step_gen : forall segs R F pc fc rv m ro w i sz,
  fetch_word segs pc = Some w ->
  is_ecall w = false ->
  decode_any w = Some (i, sz) ->
  RiscvSemantics.step segs (MS R F pc fc rv m ro) =
  lift_result ro (interp_eff segs (exec (Z_to_bv 64 sz) i (Core R F pc fc rv)) m).
Proof.
  intros segs R F pc fc rv m ro w i sz Hf He Hd.
  unfold RiscvSemantics.step, RiscvSemantics.step_accesses. cbn [ms_pc ms_pc_val MS]. rewrite Hf.
  unfold decode_exec_accesses. rewrite He, Hd. cbn [ms_regs ms_fregs ms_pc_val ms_fcsr ms_resv ms_mem ms_rom MS].
  unfold interp_eff.
  destruct (interp_eff_accesses segs (exec (Z_to_bv 64 sz) i _) m) as [[[c m'] acc]| |]; reflexivity.
Qed.

Lemma step_ecall_gen : forall segs R F pc fc rv m ro w,
  fetch_word segs pc = Some w ->
  is_ecall w = true ->
  RiscvSemantics.step segs (MS R F pc fc rv m ro) =
  MachineOk (MSsvc R F pc (if is_x0 17 then w0 else reg_get R 17) fc rv m ro).
Proof.
  intros segs R F pc fc rv m ro w Hf He.
  unfold RiscvSemantics.step, RiscvSemantics.step_accesses. cbn [ms_pc ms_pc_val MS]. rewrite Hf.
  unfold decode_exec_accesses. rewrite He. reflexivity.
Qed.


Lemma reg_get_set_same : forall (R : bvmap 5 word) (r : reg) v,
  reg_get (bvmap_set r v R) r = v.
Proof. intros. unfold reg_get. rewrite bvmap_get_set_same. reflexivity. Qed.

Lemma reg_get_set_other : forall (R : bvmap 5 word) (r r' : reg) v,
  r <> r' -> reg_get (bvmap_set r v R) r' = reg_get R r'.
Proof. intros. unfold reg_get. rewrite bvmap_get_set_other by assumption. reflexivity. Qed.


Lemma w0_lit : w0 = Z_to_bv 64 0. Proof. reflexivity. Qed.
Lemma w1_lit : w1 = Z_to_bv 64 1. Proof. reflexivity. Qed.

Lemma lit_add_lit : forall a b, (Z_to_bv 64 a + Z_to_bv 64 b : word) = Z_to_bv 64 (a + b).
Proof.
  intros. apply bv_eq. rewrite bv_add_unsigned, !Z_to_bv_unsigned.
  unfold bv_wrap. rewrite <- Zplus_mod. reflexivity.
Qed.

Lemma v_addi_lit : forall p i, v_addi (Z_to_bv 64 p) i = Z_to_bv 64 (p + i).
Proof.
  intros p i. unfold v_addi. rewrite Z_to_bv_unsigned. apply bv_eq.
  rewrite !Z_to_bv_unsigned. unfold bv_wrap. rewrite Zplus_mod_idemp_l. reflexivity.
Qed.

Lemma v_addi_assoc : forall (x : word) a b,
  v_addi (Z_to_bv 64 (bv_unsigned x + a)) b = Z_to_bv 64 (bv_unsigned x + (a + b)).
Proof.
  intros. unfold v_addi. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap.
  rewrite Zplus_mod_idemp_l. f_equal. lia.
Qed.

Lemma v_addi_var : forall (x : word) b, v_addi x b = Z_to_bv 64 (bv_unsigned x + b).
Proof. reflexivity. Qed.

Lemma Z_to_bv_bv_unsigned : forall (x : word), Z_to_bv 64 (bv_unsigned x) = x.
Proof. intros. apply bv_eq. rewrite Z_to_bv_unsigned. apply bv_wrap_small. apply bv_unsigned_in_range. Qed.

Lemma Z_to_bv_plus0 : forall (x : word), Z_to_bv 64 (bv_unsigned x + 0) = x.
Proof. intros. rewrite Z.add_0_r. apply Z_to_bv_bv_unsigned. Qed.

Lemma unsigned_lit : forall z, (0 <= z < 2^64)%Z -> bv_unsigned (Z_to_bv 64 z) = z.
Proof. intros. rewrite Z_to_bv_unsigned. apply bv_wrap_small. unfold bv_modulus. exact H. Qed.

Lemma unsigned_lit_wrap : forall z, bv_unsigned (Z_to_bv 64 z) = (z mod 2^64)%Z.
Proof. intros. rewrite Z_to_bv_unsigned. reflexivity. Qed.

Definition ret_pc (ra : word) : word := bv_and ra (bv_not (Z_to_bv 64 1)).

Lemma ret_pc_fold : forall ra, bv_and ra (bv_not (Z_to_bv 64 1)) = ret_pc ra.
Proof. reflexivity. Qed.

Lemma ret_pc_even : forall z, (0 <= z < 2^64)%Z -> (z mod 2 = 0)%Z -> ret_pc (Z_to_bv 64 z) = Z_to_bv 64 z.
Proof.
  intros z Hz He. unfold ret_pc. apply bv_eq. rewrite bv_and_unsigned, bv_not_unsigned, !Z_to_bv_unsigned.
  rewrite !(bv_wrap_small 64 z) by (unfold bv_modulus; lia).
  change (bv_wrap 64 (Z.lnot (bv_wrap 64 1))) with (Z.ones 64 - 1)%Z.
  apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec.
  destruct (Z.eq_dec i 0).
  - subst i. rewrite (Z.bit0_eqb z). replace (z mod 2)%Z with 0%Z by lia. cbn. reflexivity.
  - destruct (Z.ltb_spec0 i 64).
    + replace (Z.testbit (Z.ones 64 - 1) i) with true. { apply andb_true_r. }
      symmetry. change (Z.ones 64 - 1)%Z with (Z.shiftl (Z.ones 63) 1). rewrite Z.shiftl_spec by lia. apply Z.ones_spec_low. lia.
    + rewrite (Z.bits_above_log2 z i); [reflexivity| lia |].
      destruct (Z.eq_dec z 0). { subst. cbn. lia. }
      apply Z.lt_le_trans with 64%Z; [|lia]. apply Z.log2_lt_pow2; lia.
Qed.
End MState.
