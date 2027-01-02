(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2C.S1.FrameMem2: [GzW.S1.FuzzMem.bytes_at_frame1] with the bytes on either side of the frame

                            (              , row N6).  In FuzzMem's own context (its imports and its Zify flag), so
    the standard lia proves it as it proves bytes_at_frame1.  NEW file. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.GzW.S1.PropExec
  ubsan_halts.GzW.S1.CatExec ubsan_halts.GzW.S1.StoreOk ubsan_halts.GzW.S1.Frame ubsan_halts.GzW.S1.RefMemcpyLib
  ubsan_halts.GzW.S1.Hoare ubsan_halts.GzW.S1.AgentLib ubsan_halts.GzW.S1.FuzzMem.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Lemma bytes_at_frame2 : forall segs m m' n a lo k,
  frame_mod m m' [(Z_to_bv 64 lo, k)] ->
  0 <= a -> (a + Z.of_nat n <= lo \/ lo + k <= a) -> 0 <= lo -> 0 <= k -> lo + k < 2 ^ 64 -> a + Z.of_nat n < 2 ^ 64 ->
  bytes_at segs m' a n = bytes_at segs m a n.
Proof.
  intros segs m m' n a lo k Hf Ha Hn Hlo Hk Hlk Han. eapply bytes_at_frame; [exact Hf|].
  intros i Hi. cbn [outside]. split; [|exact I].
  unfold in_rng. rewrite !u64_lit by lia. lia.
Qed.
