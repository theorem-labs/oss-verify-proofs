(* SPDX-License-Identifier: MIT *)
(** * GzU.UReadKit — U4: small read-side helpers that the plain walk files state at [psegs], at [usegs]

    - [pf_frame_stk] (GzR/PFetch): a function's frame back to stack. *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Exec Step Arr FP Frame Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require Import UImage.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).

Lemma pf_frame_stk : forall m lo sp n cs,
  stk usegs m lo (sp + - n) -> rw_cells usegs m (sp + - n) cs -> Z.of_nat (cells_size cs) = n -> lo <= sp + - n ->
  stk usegs m (sp - n) sp.
Proof.
  intros m lo sp n cs H1 H2 Hn H3. pose proof (stk_release usegs m lo _ _ H1 H2 H3) as S.
  rewrite Hn in S. replace (sp + - n + n) with sp in S by lia.
  destruct (stk_split usegs m lo (sp - n) sp S ltac:(destruct S as (S0 & S1 & _); lia)) as [_ S2]. exact S2.
Qed.
