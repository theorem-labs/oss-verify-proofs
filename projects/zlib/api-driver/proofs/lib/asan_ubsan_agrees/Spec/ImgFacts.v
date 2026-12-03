(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Decode Image.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim STree Malloc Gap.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import OldShims.                   
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma lim_p : 2^31 <= source_alloc_limit. Proof. vm_compute. discriminate. Qed.
Lemma lim_u : 2^31 <= target_alloc_limit. Proof. vm_compute. discriminate. Qed.
(* [comment removed for export] *)
(* [comment removed for export] *)
