(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzipReadPendingSkipModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadPendingSkipContractsA GzipReadSkipFailureA.
Import ListNotations. Local Open Scope Z_scope.

Theorem run {rc:runConstT} resv D n f ff : 4368<=D -> 0<n<=32768 -> GzipReadPendingSkipContractsA.guarded resv D n f ff.
Proof.
  intros deep width sf L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d g junk fc ms
    (mode & how & size & pending) empty eof margin turns gate _ call.
  apply (ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0 _ ([],g) d st).
  - rewrite GzipReadPendingSkipModel.stopped_fetch by (first [exact empty|exact eof|now right]);reflexivity.
  - apply Bool.andb_true_iff in gate as (serious & again). apply Z.eqb_eq in again.
    unfold GzReadM.gz_serious in serious. apply Bool.negb_true_iff,Bool.orb_false_iff in serious as (normal & buffered).
    apply Z.eqb_neq in normal,buffered. eapply GzipReadSkipFailureA.guarded;first [eassumption].
Qed.
