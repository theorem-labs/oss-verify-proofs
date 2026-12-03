(*                      (api r2         , ASan pin         , lps         ;                      ,           's yes to the
   split       ; the     's word       ): D17b/DUA/Tr2/Sp/MsgsTopTopA.v = THE SECOND HALF OF THE SPLIT of        
   D17b/DUA/Sp/MsgsTopA.v (replay-free by grep -c): msgs_topA, the one item of 11-15 MsgsTopA that needs GlobShzTopA,
   WORD FOR WORD (statement and proof as in my r2 port port/final/MsgsTopA.v, the names qualified by MsgsTopA. now that
   msgs_lawA / msgs_rowsA live in the placed                          52818d95). Over       alone: GlobShzTopA 2cea880a
   (            ) and its imports EkitPresA, UnregA are placed. *)
(*           (ASan layer, r0           ): [msgs_topA]: the law at the composition's glob_shzA (GlobShzTopA.glob_shzTopA). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import RunConst Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require MsgsTopA GlobShzTopA.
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
