From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.omx_clap_core.fuzz_manifest.lib.Reusable Require Import YK11 YM05 YO0d.
From OSSVerify.Proofs.omx_clap_core.fuzz_manifest.lib.U.Reusable Require Import YH02 YN33.
From OSSVerify.Proofs.omx_clap_core.fuzz_manifest.lib.U Require Import ZAllocator.
From OSSVerify.Proofs.omx_clap_core.fuzz_manifest.lib Require Import Contract.
From OSSVerify.Proofs.omx_clap_core.fuzz_manifest.lib.U Require Import AllocCut AllocForm.
Open Scope Z_scope.
(* The image's realloc contracts, in the sbound form (zlib_realloc, used by the sbound FrameProof) and the pack
   form (zlib_realloc_pack, used by the pack FrameProof). This image has no realloc (ms_realloc = None): vacuous.
   An image with realloc proves the one its FrameProof uses from realloc_contract_form /
   realloc_null_contract_form (sbound) or pack_realloc_contract / pack_realloc_null_contract (pack). *)
Section R. Context {fx : FPState} {rc : RunCeil}.
Lemma zlib_realloc : forall pc, ms_realloc src0_msyms = Some pc ->
  realloc_contract src0_msyms (@zlib_API rc) pc /\ realloc_null_contract src0_msyms (@zlib_API rc) pc.
Proof using. intros pc H. vm_compute in H. discriminate H. Qed.
Lemma zlib_realloc_pack : forall pc, ms_realloc src0_msyms = Some pc ->
  realloc_contract_r src0_msyms (@zlib_API rc) pack_form pc /\
  realloc_null_contract_r src0_msyms (@zlib_API rc) pack_form pc.
Proof using. intros pc H. vm_compute in H. discriminate H. Qed.
End R.
