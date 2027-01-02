(** * MgU.GzInst.GzOblMgRdT — the MU read instance's tops at the proposed MU stack table (       , H-ubsan U5 (a)
      (ii), 2026-11-04)

    [mu_rd_budgets_mu]: every budget fact of MgU/GzInst/GzOblMgRd holds at MgU/GzH/GzStackTableMU's
    [gzio_stack_of_mu], by computation.  [mu_rd_budgets_plain_fails]: the plain table [gzio_stack_of gr_csMg gr_xs]
    does not meet them (gz_avail's row is short: 48 bytes at zlib 1.4, 32 at 1.3.1), so the raise is needed, not slack.  [gu_gzread_mu] /
    [gu_gzclose_rd_mu]: GzOblMgRd's tops at the MU table; what they still take is GzOblMgRd's deflate relation with its
    two laws and its named callee premises (r2: gz_error and inflate only).
    No Axiom, no Admitted.  NEW. *)

From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzContracts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzStackTable.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzModelsRS GzOblMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzH Require Import GzStackTableMU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzOblMgRd.
Import ListNotations.
Open Scope Z_scope.

Lemma mu_rd_budgets_mu : mu_rd_budgets gzio_stack_of_mu.
Proof. unfold mu_rd_budgets. repeat split; apply Z.leb_le; vm_compute; reflexivity. Qed.

Lemma mu_rd_budgets_plain_fails : ~ mu_rd_budgets (gzio_stack_of gr_csMg gr_xs).
Proof.
  unfold mu_rd_budgets. intros (_ & _ & H3 & _). revert H3. apply Z.lt_nge. vm_compute. reflexivity.
Qed.

(** zlib 1.4: the table's gz_look row is raised too, because the plain row is below 32 + MU's gz_avail row. *)
Lemma mu_look_row_needed : gzio_stack_of gr_csMU gr_xs FGz_look < 32 + gzio_stack_of_mu FGz_avail.
Proof. vm_compute. reflexivity. Qed.

Section AtMU.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

Definition gu_gzread_mu vs gf := @gu_gzread CE__ RN__ vs gf gzio_stack_of_mu mu_rd_budgets_mu.
Definition gu_gzclose_rd_mu vs gf := @gu_gzclose_rd CE__ RN__ vs gf gzio_stack_of_mu mu_rd_budgets_mu.

End AtMU.
