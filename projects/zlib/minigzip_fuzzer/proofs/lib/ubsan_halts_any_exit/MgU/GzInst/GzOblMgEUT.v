(** * MgU.GzInst.GzOblMgEUT — GzOblMgEU's write tops at        's MU stack table (              , 2026-11-04)

    [mu_wr_budgets] holds at MgU/GzH/GzStackTableMU's [gzio_stack_of_mu] (r2: gz_init +16), by computation; so
    [gu_gz_write_mu] and [gu_gzclose_wr_mu] are U6's [up_gz_write] / [up_gzclose_wr] at that table, from the named
    callee premises only (write(2), memset, memcpy, strlen, snprintf at MU).  No Axiom, no Admitted.  NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzContracts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzH Require Import GzStackTableMU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzOblMgEU.
Open Scope Z_scope.

Lemma mu_wr_budgets_mu : mu_wr_budgets gzio_stack_of_mu.
Proof. unfold mu_wr_budgets. repeat split; apply Z.leb_le; vm_compute; reflexivity. Qed.

Lemma mu_stk_nn : forall f, 0 <= gzio_stack_of_mu f.
Proof. intros f; destruct f; apply Z.leb_le; vm_compute; reflexivity. Qed.

Definition gu_gz_write_mu {CE__ : Ceiling} {RN__ : RunRnd} vs gf :=
  @gu_gz_write CE__ RN__ vs gf gzio_stack_of_mu mu_stk_nn mu_wr_budgets_mu.
Definition gu_gzclose_wr_mu {CE__ : Ceiling} {RN__ : RunRnd} vs gf :=
  @gu_gzclose_wr CE__ RN__ vs gf gzio_stack_of_mu mu_stk_nn mu_wr_budgets_mu.
Definition gu_gzerror_w_mu {CE__ : Ceiling} {RN__ : RunRnd} vs := @gu_gzerror_w CE__ RN__ vs gzio_stack_of_mu.
Definition gu_gzerror_r_mu {CE__ : Ceiling} {RN__ : RunRnd} vs := @gu_gzerror_r CE__ RN__ vs gzio_stack_of_mu.
Definition gu_gzerror_wfin_mu {CE__ : Ceiling} {RN__ : RunRnd} vs := @gu_gzerror_wfin CE__ RN__ vs gzio_stack_of_mu.
