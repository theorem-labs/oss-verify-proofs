(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadPendingEntryA GzipReadPendingSkipContractsA
  GzipReadAtFileLoopA GzipReadStaticCallA GzipReadPendingSkipRunA GzipReadSmallCopyCasesA.
Local Open Scope Z_scope.
Module Contract := GzipReadPendingSkipContractsA.
Definition framed {rc:runConstT} := @GzipReadPendingEntryA.framed rc.
Definition from_frame {rc:runConstT} := @GzipReadPendingEntryA.from_frame rc.

Definition services {rc:runConstT} resv D n := forall f,(GzReadM.GZ_RD_FUEL<=f)%nat -> Contract.services resv D n f f.

Theorem at_handle_pinned {rc:runConstT} resv D g n : 33248<=D -> 0<n<=32768 -> Contract.pending g ->
  GzipReadSmallCopyCasesA.services resv D n -> services resv D n -> GzipReadStaticCallA.at_handle_pinned resv D g n.
Proof.
  intros depth width pending cases leaves. pose proof pending as (_ & _ & _ & positive).
  apply from_frame;[lia|exact width|exact positive|].
  intros f sf fuel sfuel L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    m d junk fc cut rh copy margin turns frame.
  pose proof (GzipReadAtFileLoopA.fuel_room f n ltac:(lia) fuel) as [fit size].
  rewrite Nat2Z.inj_sub,Z2Nat.id in size by lia.
  eapply (GzipReadPendingSkipRunA.run resv D n f f depth width ltac:(lia) ltac:(lia) cases (leaves f fuel) sf
    L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d g junk fc cut);
    [exact pending|exact margin|exact turns|exact frame].
Qed.
