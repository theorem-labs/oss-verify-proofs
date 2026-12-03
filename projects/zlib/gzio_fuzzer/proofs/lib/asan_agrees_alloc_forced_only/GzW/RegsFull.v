(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/CkP/RegsFull.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67; 81 of its 162 lines of code are new or changed and 58 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzW/RegsFull.v of this fuzz target, with its module paths changed. *)
(** * GzW.RegsFull: the machine keeps an [mkR]-shaped register file

    [rfull R]: [R] is [Lib.Frame.mkR x1 .. x31] for some values.  Every step of the machine keeps it: a register
    write is [bvmap_set] at a key [mkR] already holds (x0's writes are dropped).  So a run that starts from an
    [mkR] register file ends at one ([msteps_rfull]), whatever the run is.  The proof follows the shape of
    the source's [Lib.RegsEquiv] (its exec_eqv_core / decode_exec_eqv / step_accesses_eqv), for a one-place
    predicate.

    Why: a contract proved in another framework says only that its final register file keeps the callee-saved
    registers ([keeps_cs]); the source's machine proofs continue from an [mkR] file. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad
  Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Frame Exec.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Definition rfull (R : bvmap 5 word) : Prop :=
  exists x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28
         x29 x30 x31 : word,
    R = mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28
            x29 x30 x31.

Lemma rfull_mkR : forall x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
    x27 x28 x29 x30 x31,
  rfull (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28
             x29 x30 x31).
Proof. intros. do 31 eexists. reflexivity. Qed.

Lemma rfull_set : forall R (k : reg) v, rfull R -> is_x0 k = false -> rfull (bvmap_set k v R).
Proof.
  intros R k v (x1 & x2 & x3 & x4 & x5 & x6 & x7 & x8 & x9 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x18
                & x19 & x20 & x21 & x22 & x23 & x24 & x25 & x26 & x27 & x28 & x29 & x30 & x31 & ->) H0.
  pose proof (bv_unsigned_in_range 5 k) as Rz. unfold bv_modulus in Rz. cbn in Rz.
  destruct (Z.eq_dec (bv_unsigned k) 0%Z) as [E0|N0].
  { exfalso. assert (k = 0) as -> by (apply bv_eq; rewrite E0; reflexivity). vm_compute in H0. discriminate H0. }
  unfold bvmap_set, bv_key, mkR.
  assert (Cz : (bv_unsigned k = 1 \/ bv_unsigned k = 2 \/ bv_unsigned k = 3 \/ bv_unsigned k = 4 \/ bv_unsigned k = 5
               \/ bv_unsigned k = 6 \/ bv_unsigned k = 7 \/ bv_unsigned k = 8 \/ bv_unsigned k = 9 \/ bv_unsigned k = 10
               \/ bv_unsigned k = 11 \/ bv_unsigned k = 12 \/ bv_unsigned k = 13 \/ bv_unsigned k = 14
               \/ bv_unsigned k = 15 \/ bv_unsigned k = 16 \/ bv_unsigned k = 17 \/ bv_unsigned k = 18
               \/ bv_unsigned k = 19 \/ bv_unsigned k = 20 \/ bv_unsigned k = 21 \/ bv_unsigned k = 22
               \/ bv_unsigned k = 23 \/ bv_unsigned k = 24 \/ bv_unsigned k = 25 \/ bv_unsigned k = 26
               \/ bv_unsigned k = 27 \/ bv_unsigned k = 28 \/ bv_unsigned k = 29 \/ bv_unsigned k = 30
               \/ bv_unsigned k = 31)%Z) by lia.
  repeat destruct Cz as [E | Cz]; try (rewrite E; simpl; do 31 eexists; reflexivity).
  rewrite Cz; simpl; do 31 eexists; reflexivity.
Qed.

Definition core_full (c : core) : Prop := rfull (c_regs c).

Local Ltac core_tac :=
  unfold core_full, rset, fset, with_regs, with_fregs, with_pc, with_fcsr, with_resv,
         accrue, fwrite, inval_resv in *; simpl in *.

Lemma core_full_rset : forall r v c, core_full c -> core_full (rset r v c).
Proof.
  intros r v [R F p f s] H. core_tac. destruct (is_x0 r) eqn:E; simpl; [exact H|]. apply rfull_set; assumption.
Qed.
Lemma core_full_fset : forall r v c, core_full c -> core_full (fset r v c).
Proof. intros r v [R F p f s] H. core_tac. exact H. Qed.
Lemma core_full_with_pc : forall v c, core_full c -> core_full (with_pc v c).
Proof. intros v [R F p f s] H. core_tac. exact H. Qed.
Lemma core_full_with_fcsr : forall v c, core_full c -> core_full (with_fcsr v c).
Proof. intros v [R F p f s] H. core_tac. exact H. Qed.
Lemma core_full_with_resv : forall v c, core_full c -> core_full (with_resv v c).
Proof. intros v [R F p f s] H. core_tac. exact H. Qed.
Lemma core_full_accrue : forall fl c, core_full c -> core_full (accrue fl c).
Proof. intros fl [R F p f s] H. core_tac. exact H. Qed.
Lemma core_full_fwrite : forall fmt r v c, core_full c -> core_full (fwrite fmt r v c).
Proof. intros fmt r v c H. destruct fmt; apply core_full_fset; exact H. Qed.
Lemma core_full_inval_resv : forall a c, core_full c -> core_full (inval_resv a c).
Proof.
  intros a [R F p f s] H. core_tac. destruct s as [r|]; [destruct (Z.eqb _ _)|]; simpl; exact H.
Qed.
Lemma core_full_if : forall (b : bool) c1 c2, core_full c1 -> core_full c2 -> core_full (if b then c1 else c2).
Proof. intros [] c1 c2 H1 H2; assumption. Qed.

Inductive eff_full : eff -> Prop :=
| FullDone : forall c, core_full c -> eff_full (EDone c)
| FullIllegal : forall c, eff_full (EIllegal c)
| FullDefinedIllegal : forall c, eff_full (EDefinedIllegal c)
| FullEcall : forall c, eff_full (EEcall c)
| FullEbreak : forall c, eff_full (EEbreak c)
| FullFault : forall c, eff_full (EFault c)
| FullLoad : forall n a k, (forall v, eff_full (k v)) -> eff_full (ELoad n a k)
| FullStore : forall n a v k, eff_full k -> eff_full (EStore n a v k).

Local Ltac solve_core HR :=
  repeat first [ apply core_full_rset | apply core_full_fset | apply core_full_with_pc
               | apply core_full_with_fcsr | apply core_full_with_resv | apply core_full_accrue
               | apply core_full_fwrite | apply core_full_inval_resv | apply core_full_if
               | match goal with |- core_full (match ?X with _ => _ end) => destruct X end ];
  exact HR.

Local Ltac full_struct HR :=
  repeat first
    [ apply FullDone; solve_core HR
    | apply FullIllegal | apply FullDefinedIllegal | apply FullEcall | apply FullEbreak | apply FullFault
    | apply FullLoad; intros ?
    | apply FullStore
    | match goal with |- eff_full (match ?X with _ => _ end) => destruct X end
    | match goal with |- eff_full (match ?X with _ => _ end _) => destruct X end ].

Local Ltac unfold_exec :=
  cbv beta iota zeta delta [exec rget fget fread c_regs c_fregs c_pc c_fcsr c_resv
                            with_pc load_val store_val exec_csr resolve_rm frm_of].

Lemma exec_full_core : forall R F pc fc rv sz i,
  rfull R -> eff_full (exec sz i (Core R F pc fc rv)).
Proof.
  intros R F pc fc rv sz i HR.
  destruct i; unfold_exec; full_struct HR.
Qed.

Section WithSegs.
Variable segs : list Segment.

Lemma interp_eff_full : forall t, eff_full t -> forall m,
  match interp_eff_accesses segs t m with
  | MachineOk r => core_full (fst (access_value _ r))
  | _ => True
  end.
Proof.
  intros t H. induction H; intros m; cbn [interp_eff_accesses access_value accessed_ranges fst snd]; auto.
  (* at an unread range is Unmodeled when it meets the vDSO vvar page, else a Fault. *)
  - destruct (ov_read_bytes segs m a (width_bytes n)) as [bs|];
      [| destruct (range_meets_vvar segs a (width_bytes n)); exact I].
    specialize (H0 (bv_extract 0 n (le_bytes_to_word bs)) m).
    destruct (interp_eff_accesses segs (k _) m) as [r| |]; cbn in *; exact H0.
  - destruct (store_ok segs m a (width_bytes n)); [| try (destruct (range_meets_vvar segs a (width_bytes n))); exact I].
    specialize (IHeff_full (write_to_mem m a (Z_to_le_bytes (width_bytes n) (bv_unsigned v)))).
    destruct (interp_eff_accesses segs k _) as [r| |]; cbn in *; exact IHeff_full.
Qed.

Lemma decode_exec_full : forall ms w, rfull (ms_regs ms) ->
  match decode_exec_accesses segs ms w with
  | MachineOk a => rfull (ms_regs (access_value _ a))
  | _ => True
  end.
Proof.
  intros ms w HR. destruct ms as [R F pc svc rv fc m ro]. simpl in HR.
  unfold decode_exec_accesses. destruct (is_ecall w); [simpl; exact HR|].
  destruct (decode_any w) as [[i isz]|]; [| destruct (is_defined_illegal w); exact I]. simpl.
  pose proof (interp_eff_full _ (exec_full_core R F pc fc rv (Z_to_bv 64 isz) i HR) m) as K.
  destruct (interp_eff_accesses segs (exec _ i (Core R F pc fc rv)) m) as [[[c m1] rs]| |]; simpl in *; try exact I.
  exact K.
Qed.

Lemma step_accesses_full : forall ms, rfull (ms_regs ms) ->
  match RiscvSemantics.step_accesses segs ms with
  | MachineOk a => rfull (ms_regs (access_value _ a))
  | _ => True
  end.
Proof.
  intros ms HR. unfold RiscvSemantics.step_accesses.
  destruct (fetch_word segs (ms_pc ms)); [apply decode_exec_full; exact HR|].
  destruct (fetch_word_ov segs (ms_mem ms) (ms_pc ms)); [apply decode_exec_full; exact HR|].
  destruct (fetch_tail_any segs (ms_mem ms) (ms_pc ms)); [apply decode_exec_full; exact HR|].
  (* fetch_failure answers MachineUnmodeled (a pc in the vDSO text) or MachineFault: never MachineOk. *)
  unfold fetch_failure.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; cbn; exact I.
Qed.

Lemma step_full : forall ms ms', rfull (ms_regs ms) -> RiscvSemantics.step segs ms = MachineOk ms' -> rfull (ms_regs ms').
Proof.
  intros ms ms' HR E. pose proof (step_accesses_full ms HR) as K.
  rewrite <- drop_step_accesses in E. unfold drop_access_report in E.
  destruct (RiscvSemantics.step_accesses segs ms) as [a| |]; try discriminate E.
  injection E as <-. exact K.
Qed.

Lemma msteps_rfull : forall ms ms', msteps segs ms ms' -> rfull (ms_regs ms) -> rfull (ms_regs ms').
Proof.
  intros ms ms' H. induction H as [ms|ms ms1 ms2 [_ S1] _ IH]; intros HR; [exact HR|].
  apply IH. exact (step_full ms ms1 HR S1).
Qed.

(** the register file of a run's end, as [mkR] of its registers *)
Lemma rfull_eta : forall R, rfull R ->
  R = mkR (reg_get R 1) (reg_get R 2) (reg_get R 3) (reg_get R 4) (reg_get R 5) (reg_get R 6) (reg_get R 7)
          (reg_get R 8) (reg_get R 9) (reg_get R 10) (reg_get R 11) (reg_get R 12) (reg_get R 13) (reg_get R 14)
          (reg_get R 15) (reg_get R 16) (reg_get R 17) (reg_get R 18) (reg_get R 19) (reg_get R 20) (reg_get R 21)
          (reg_get R 22) (reg_get R 23) (reg_get R 24) (reg_get R 25) (reg_get R 26) (reg_get R 27) (reg_get R 28)
          (reg_get R 29) (reg_get R 30) (reg_get R 31).
Proof.
  intros R (x1 & x2 & x3 & x4 & x5 & x6 & x7 & x8 & x9 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x18
            & x19 & x20 & x21 & x22 & x23 & x24 & x25 & x26 & x27 & x28 & x29 & x30 & x31 & ->).
  reflexivity.
Qed.
End WithSegs.
