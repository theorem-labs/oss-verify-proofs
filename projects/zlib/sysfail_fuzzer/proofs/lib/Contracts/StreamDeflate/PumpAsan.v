(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.StreamDeflate Require Spec Asan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdDeflW4A ZdDeflW4TopGA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require SmFk6a DeflInstWSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzFkwrInstSA.
Local Open Scope Z_scope.

Section Callee.
Context {rc : runConstT}.
Local Notation AI := (@AInstanceFSA.AI_SA rc).

Definition image hk := StreamDeflate.Asan.image AI hk.

Theorem verified hk :
  0 < ZRepA.hka_za hk < 2^64 -> 0 < ZRepA.hka_zf hk < 2^64 -> 0 <= ZRepA.hka_hdr hk ->
  StreamDeflate.Spec.contract (image hk).
Proof.
  intros ZA ZF Header. apply (StreamDeflate.Asan.lift AI hk).
  apply (ZdDeflW4TopGA.deflate_hkGA_of AI); try assumption.
  - exact DeflInstWSA.deflate_run6agF_AIw_SA.
  - intro fx. rewrite AInstanceFSA.AI_SA_E. exact SmFk6a.stack_malloc_run6aPFk_1.
  - exact GzFkwrInstSA.gzv_frel_SA.
Qed.

Theorem driver : StreamDeflate.Spec.contract (image ZRepA.HKA_FA).
Proof.
  apply verified.
  - split; apply Z.ltb_lt; reflexivity.
  - split; apply Z.ltb_lt; reflexivity.
  - apply Z.leb_le; reflexivity.
Qed.

Definition lower := StreamDeflate.Asan.lower AI ZRepA.HKA_FA driver.
End Callee.
