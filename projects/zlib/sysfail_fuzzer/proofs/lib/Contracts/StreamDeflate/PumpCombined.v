(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.StreamDeflate Require Spec Combined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ParamsDeflateHookA ZdDeflW4TopGA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require SmFk6a DeflInstWA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require FakeHeapAU.
Local Open Scope Z_scope.

Section Callee.
Context {rc : runConstT}.
Local Notation AI := (@AInstanceFSAU.AI_SA rc).

Definition image hk := StreamDeflate.Combined.image AI hk.

Theorem verified hk :
  0 < ZRepA.hka_za hk < 2^64 -> 0 < ZRepA.hka_zf hk < 2^64 -> 0 <= ZRepA.hka_hdr hk ->
  StreamDeflate.Spec.contract (image hk).
Proof.
  intros ZA ZF Header. apply (StreamDeflate.Combined.lift AI hk).
  apply (ZdDeflW4TopGA.deflate_hkGA_of AI); try assumption.
  - intro fx. apply (DeflInstWA.deflate_run6agF_AIw AI).
    + intros L R st bs m heap. rewrite AInstanceFSAU.AI_SA_E in heap. exact (AInstanceFSAU.AHI_fake_geo L R st bs m heap).
    + apply Z.leb_le; reflexivity.
  - intro fx. rewrite AInstanceFSAU.AI_SA_E. exact SmFk6a.stack_malloc_run6aPFk_1.
  - exact FakeHeapAU.gzv_frel_SA.
Qed.

Theorem driver : StreamDeflate.Spec.contract (image ZRepA.HKA_FA).
Proof.
  apply verified.
  - split; apply Z.ltb_lt; reflexivity.
  - split; apply Z.ltb_lt; reflexivity.
  - apply Z.leb_le; reflexivity.
Qed.

Definition lower := StreamDeflate.Combined.lower AI ZRepA.HKA_FA driver.
End Callee.
