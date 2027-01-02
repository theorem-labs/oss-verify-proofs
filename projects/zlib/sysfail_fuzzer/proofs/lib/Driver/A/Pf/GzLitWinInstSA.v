(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require GlobShzA Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require RoLitSA ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzErrMsgRo2A.
Import ListNotations.
Open Scope Z_scope.

Section LitWinInstSA.
  Context {rc : runConstT}.

   
  Lemma glob_shzSA_tabA : forall (m : word -> option byte),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.glob_shzSA m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.GlobShzA.glob_shz_tabA m.
  Proof. intros m G. exact (proj1 G). Qed.

   
  Lemma k_litwinSA : forall (m : word -> option byte) (a : Z) (s : list Z),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.glob_shzSA m ->
    In (a, s) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.RoLitSA.gz_ro_lits ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win m a (Z.of_nat (length s) + 1).
  Proof.
    intros m a s G I.
    exact (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.GzErrMsgRo2A.gem_ro_lits_msgA m a s (glob_shzSA_tabA m G) I)).
  Qed.

   
  Lemma k_litshSA : forall (m : word -> option byte) (a : Z) (s : list Z),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.glob_shzSA m ->
    In (a, s) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.RoLitSA.gz_ro_lits ->
    shz psegsAS m a (Z.of_nat (length s) + 1).
  Proof.
    intros m a s G I. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.RoLitSA.gz_ro_lits_shA m a s (glob_shzSA_tabA m G) I).
  Qed.
End LitWinInstSA.
