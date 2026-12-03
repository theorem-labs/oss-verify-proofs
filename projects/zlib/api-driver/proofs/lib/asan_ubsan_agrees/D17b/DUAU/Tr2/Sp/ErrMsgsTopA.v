(*                         (                   ;                     one form,            / RELABEL RULE):
                                 , EDITION 2, SUPERSEDES my          (published       , queued for     , never placed;
   nothing imports it): the AU relabel of           's D17b/DUA/Tr2/Sp/ErrMsgsTopA.v          by              
   (                  4 path rewrites, 0 REVIEW lines). Nothing else changed. The ASan header: *)
(*                       (api r2         , ASan pin         , lps         ; NEW; the     's              , one form with
   the AU build:            's sheet                                             md5         , item 3): the ERRMSGS law
   at the composition's glob_shzA (GlobShzTopA.glob_shzTopA), the deflate twin of MsgsTopTopA.msgs_topA: the rows of
   ErrMsgsA.errmsgs_rowsA and GlobShzA.glob_okA. Statements and proofs only. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ErrMsgsA GlobShzTopA.
Import ListNotations.
Open Scope Z_scope.

Section ErrMsgsTopA.
Context {rc : runConstT}.

(** the law at the composition's glob_shzA *)
Theorem errmsgs_topA : ErrMsgsA.errmsgs_lawA GlobShzTopA.glob_shzTopA.
Proof.
  intros m _ G err p R C P64. destruct (ErrMsgsA.errmsgs_rowsA err p R C P64) as [IN NR].
  exact (GlobShzA.glob_okA m p _ (GlobShzTopA.gs_tabTopA m G) IN NR).
Qed.
End ErrMsgsTopA.
