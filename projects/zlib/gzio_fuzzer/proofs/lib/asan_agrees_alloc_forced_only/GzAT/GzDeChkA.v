(* SPDX-License-Identifier: MIT *)
(** * GzAT.GzDeChkA — deflateEnd's state check at the instance's invariant

    [gA_de_chk]: a deflate state the gz layer keeps between calls (GzDA/Br_qzd's [dinvq], GzAT/GzCompPremAL's
    invariant) passes deflate.c's deflateStateCheck: its status is GZIP, BUSY or FINISH (GzDA/Br_pat's [PATG4]), one
    of the eight the check accepts.  This is GzHaltsCloseAL's [DE_CHK] premise. *)

From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import DeflateState Deflate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzDA Require Import Br_pat Br_qzd.
Open Scope Z_scope.

Lemma gA_de_chk : forall x, dinvq x -> deflateStateCheck x = false.
Proof.
  intros x ((_ & [_ P] & _) & _). unfold deflateStateCheck.
  destruct P as [E|[E|E]]; rewrite E; reflexivity.
Qed.
