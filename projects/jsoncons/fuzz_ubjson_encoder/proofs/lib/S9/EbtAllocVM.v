(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* [comment removed for export] *)
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require BvWfKernel.

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.jsoncons.fuzz_ubjson_encoder.images Require Import AsanUbsan.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require Import S8.PropExec S8.CatSim S8.StoreOk S8.ArtMem S8.ArtRegs S8.ArtAtomics S8.ArtTac S9.EbtAllocV.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Require OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib.L5FastLia. Require OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib.L5FastLiaT. Local Ltac lia := L5FastLiaT.plia1.
Open Scope Z_scope.

#[local] Abbreviation cellA := (cell AsanUbsan.M.loaded_segments).

Lemma art_e_magic : forall M sp ab rz n b1, 32 <= sp -> sp < 2 ^ 64 -> 0 <= ab -> ab + rz < 2 ^ 64 -> 16 <= rz -> rz <> 16 -> rz mod 16 = 0 -> apart (sp - 32) 32 ab 16 ->
  cellA (art_e_mem M sp ab rz n b1) ab 8 0xcc6e96b9cc6e96b9 /\ cellA (art_e_mem M sp ab rz n b1) (ab + 8) 8 (ab + rz - 16).
Proof.
  intros M sp ab rz n b1 Hsp Hsp' Hab Hab' Hrz Nrz Mrz A. unfold art_e_mem.
  destruct (Z.eqb_spec rz 16) as [E|_]; [contradiction|].
  assert (H32 : 32 <= rz). { pose proof (Z.div_mod rz 16 ltac:(lia)) as D. rewrite Mrz in D. lia. }
  split; zcell.
Qed.
