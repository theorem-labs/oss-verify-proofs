(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require MsgsTopA GlobShzTopA.
Import ListNotations.
Open Scope Z_scope.

Section MsgsTopTopA.
Context {rc : runConstT}.

 
Lemma msgs_topA : MsgsTopA.msgs_lawA GlobShzTopA.glob_shzTopA.
Proof.
  intros m _ G msg p R I. destruct (MsgsTopA.msgs_rowsA msg p R I) as [IN NR].
  exact (GlobShzA.glob_okA m p _ (GlobShzTopA.gs_tabTopA m G) IN NR).
Qed.
End MsgsTopTopA.
