(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg RTlsA ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
Unset Lia Cache.
Open Scope Z_scope.

Local Notation PLAN_TAB := (TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent).
Local Notation SYS_END := (TrampSysStmt.SYS_END AddrAUS.d_fabsent).

 
Lemma sysw_apart_statics28A : forall a,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.statics_rngA a
  \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.ihdr_rangeA a ->
  ~ (PLAN_TAB <= a < SYS_END) /\ ~ (RERRNO_A <= a < RERRNO_A + 4).
Proof.
  intros a H.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.statics_rngA,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.ihdr_rangeA in H.
  unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO_A.
  lia.
Qed.

 
Lemma sysw_nonempty28A : PLAN_TAB < SYS_END.
Proof. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END. lia. Qed.
Fail Example sysw_negctl28A : ~ (PLAN_TAB <= PLAN_TAB < SYS_END) :=
  ltac:(unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia).

 
Section ProbeB.
Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
Lemma dslc_apart_heap28A : forall lo hi a,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk lo hi -> lo <= a < hi ->
  ~ (A_DSLC_LO <= a < A_DSLC_HI) /\ ~ (A_DSLC_LO <= shadow_of a < A_DSLC_HI).
Proof.
  intros lo hi a K R.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in K.
  unfold A_DSLC_LO, A_DSLC_HI. rewrite shadow_of_div. unfold SHB.
  pose proof (div8_bounds a). lia.
Qed.
Fail Example dslc_negctl28A : ~ (A_DSLC_LO <= A_DSLC_LO < A_DSLC_HI) :=
  ltac:(unfold A_DSLC_LO, A_DSLC_HI; lia).
End ProbeB.

Print Assumptions sysw_apart_statics28A.
Print Assumptions dslc_apart_heap28A.
