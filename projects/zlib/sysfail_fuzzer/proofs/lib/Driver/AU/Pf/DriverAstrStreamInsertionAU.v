(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrKillAU DriverAstrPendingKillAU DriverAstrPendingLawsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith NArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpecSA ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA ArmStmtSAU kill_stmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA PendingStreamA PendingLawsA PendingKillA
    RuntimeInsertionA DriverRuntimeKitA DriverKillA DriverGzipSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU.
Local Open Scope Z_scope.

Section Insertion.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  Variable depth : Z.
  #[local] Abbreviation AI := AInstanceFSAU.AI_SA.
  #[local] Abbreviation kit := DriverRuntimeKitA.kit.
  #[local] Abbreviation fixed := DriverAstrStreamLawsAU.fixed.
  #[local] Abbreviation killD := (ZArmsModelSA.ZKDA resv).
  #[local] Abbreviation killI := (ZArmsModelSA.ZKIA resv).
  #[local] Abbreviation killG := (ZArmsModelSA.ZKGA resv).
  Variable gzip : forall table F d i g victim,
    DslState.h_p (DslBytes.nthN i (DState.d_h d) DslState.h_empty) = Some (DslZlibS.ZO_gz g) ->
    AMalloc_iface.aresv_ok (ArmStmtSAU.ac_L F) resv ->
    DriverGzipSiteA.kill kit (fixed table) LibRepA.hpA AI kill_stmtSAU.SAU_GZCLOSE depth
       ArmSpecSA.kill_frame_gz (killG g) victim F i d.

  Lemma laws o pv n nb : 0 < pv < 2^64 ->
    RuntimeInsertionA.pend_lawsA kit killD killI killG DriverAstrRepAU.rep LibRepA.hpA AI depth resv
      (DriverAstrStreamLawsAU.pending o pv n nb) (LibRepA.kind_ofA (Some o)) o pv n.
  Proof.
    intro pos. apply DriverAstrPendingLawsAU.laws; [exact pos|]. apply DriverAstrPendingKillAU.kill.
    intros HA F d i victim. unfold RuntimeInsertionA.kill_at.
    destruct (DslState.h_p (DslBytes.nthN i (DState.d_h d) DslState.h_empty)) as [[b|b|z ds|z iz|g|fd]|] eqn:E; try exact I.
    - exact (DriverAstrKillAU.deflate_fixed resv HA F d i z ds victim E).
    - exact (DriverAstrKillAU.inflate_fixed resv HA F d i z iz victim E).
    - exact (gzip HA F d i g victim E).
  Qed.
End Insertion.
