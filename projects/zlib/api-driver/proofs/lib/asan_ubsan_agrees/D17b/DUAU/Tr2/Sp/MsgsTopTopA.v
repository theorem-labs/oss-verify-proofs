(*                     (                       ; the     's item       ,            's YES          ; api r2, lps
           ):                                = the AU twin (            same base name, same names) of          's
   D17b/DUA/Tr2/Sp/MsgsTopTopA.v (        ; the second half of the split of         D17b/DUA/Sp/MsgsTopA.v, replay-free).
   Re-pathed DUA -> DUAU (DAImg -> DAUImg; Tr2 ShadowA, D6A.GlobShzA, Sp.MsgsTopA, Sp.GlobShzTopA -> their DUAU twins);
   statement and proof unchanged. msgs_topA is AU_A16's Section hypothesis MSGS (D17b/DUAU/Tr2/Pf/AU_A16_proof.v l.484) at
   the instance's glob_shzA.          's AU MsgsTopA (08c4c7f0) deferred it until AU GlobShzTopA was placed. *)
(*          's header, kept:           (ASan layer, r0           ): [msgs_topA]: the law at the composition's glob_shzA
   (GlobShzTopA.glob_shzTopA). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require MsgsTopA GlobShzTopA.
Import ListNotations.
Open Scope Z_scope.

Section MsgsTopTopA.
Context {rc : runConstT}.

(** the law at the composition's glob_shzA *)
Lemma msgs_topA : MsgsTopA.msgs_lawA GlobShzTopA.glob_shzTopA.
Proof.
  intros m _ G msg p R I. destruct (MsgsTopA.msgs_rowsA msg p R I) as [IN NR].
  exact (GlobShzA.glob_okA m p _ (GlobShzTopA.gs_tabTopA m G) IN NR).
Qed.
End MsgsTopTopA.
