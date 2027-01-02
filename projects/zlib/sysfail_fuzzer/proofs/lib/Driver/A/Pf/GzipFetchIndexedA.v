(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetsNativeFetchA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipLayoutBinder.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFetchLayoutA.

Section Layout.
Context {rc:runConstT} (resv:list (Z*Z)).
Definition specification depth : Prop :=
  ltac:(GzipLayoutBinder.after_layout (GzipGetsNativeFetchA.specification resv depth)
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout
    (list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock)
    GzipFetchLayoutA.required).

Lemma from_universal depth : GzipGetsNativeFetchA.specification resv depth -> specification depth.
Proof.
  intros native p g a1 a2 f fuel L R d st lb lib fk m _.
  exact (native p g a1 a2 f fuel L R d st lb lib fk m).
Qed.

End Layout.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmFrameKitSA.
Local Open Scope Z_scope.
Lemma driver {rc:runConstT} F FB :
  actx_okA F -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB+1024) ->
  GzipFetchLayoutA.required (ac_L F) (ac_fk (arm_ctxA F FB)).
Proof.
  intros context block;split.
  - exact (proj1 (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmFrameKitSA.arm_site_ofSA F FB context block))).
  - destruct context as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & singleton & _).
    exact singleton.
Qed.
