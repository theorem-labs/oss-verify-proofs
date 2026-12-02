(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith NArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require GzRunsKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokInvSA MokRoomSA MokPrimSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require DriverWalk DeflateOps InflateOps EndOp CertifiedOps
  FileLeaves FileCalls FileBytes GzipFileCalls GzipReaders GzipWriters GzipSeeks GzipSeekBudget GzipDirect GzipPositions.
Local Open Scope Z_scope.
Section Operations.
  Context {rc : runConstT}.
  Variables (resv : list (Z * Z)) (sc B6 L6 B8 NL0 NA0 N0 Y0 : Z).
  Hypothesis room : MokInvSA.ROOM_MAX MokRoomSA.NMAX_A NL0 NA0 N0 Y0 MokRoomSA.CARVE_MAX_A MokRoomSA.PTR_MAX_A
    MokRoomSA.SEC_MAX_A MokPrimSA.K_SEC_SA MokRoomSA.RMAP_MAX_A MokRoomSA.LIM_A.
  #[local] Abbreviation pos := (DriverWalk.positioned resv sc B6 L6 B8 NL0 NA0 N0 Y0 GzRunsKeepD.RUN).
  Local Ltac grade proof := apply GzipPositions.attach; [lia|apply proof; try exact room].
  Local Ltac saved law maintain := apply GzipPositions.attach; [lia|apply FileLeaves.attach; [apply law; try exact room|maintain]].
  Lemma all k : (k<59)%N -> pos k.
  Proof.
    rewrite <- (N2Nat.id k). generalize (N.to_nat k) as n. intros n K.
    destruct n as [|n]; [saved CertifiedOps.ready_0 ltac:(apply FileLeaves.low_file; lia)|].
    destruct n as [|n]; [saved CertifiedOps.ready_1 ltac:(apply FileLeaves.low_file; lia)|].
    destruct n as [|n]; [saved CertifiedOps.ready_2 ltac:(apply FileLeaves.low_file; lia)|].
    destruct n as [|n]; [saved DeflateOps.ready_3 ltac:(apply FileLeaves.low_file; lia)|].
    destruct n as [|n]; [saved DeflateOps.ready_4 ltac:(apply FileLeaves.low_file; lia)|].
    destruct n as [|n]; [saved DeflateOps.ready_5 ltac:(apply FileLeaves.low_file; lia)|].
    destruct n as [|n]; [saved DeflateOps.ready_6 ltac:(apply FileLeaves.low_file; lia)|].
    destruct n as [|n]; [saved DeflateOps.ready_7 ltac:(apply FileLeaves.low_file; lia)|].
    destruct n as [|n]; [saved DeflateOps.ready_8 ltac:(apply FileLeaves.low_file; lia)|].
    destruct n as [|n]; [saved DeflateOps.ready_9 ltac:(apply FileLeaves.low_file; lia)|].
    destruct n as [|n]; [saved DeflateOps.ready_10 ltac:(apply FileLeaves.low_file; lia)|].
    destruct n as [|n]; [saved DeflateOps.ready_11 ltac:(apply FileLeaves.low_file; lia)|].
    destruct n as [|n]; [saved DeflateOps.ready_12 ltac:(apply FileLeaves.low_file; lia)|].
    destruct n as [|n]; [saved DeflateOps.ready_13 ltac:(apply FileLeaves.low_file; lia)|].
    destruct n as [|n]; [saved InflateOps.ready_14 ltac:(apply FileLeaves.low_file; lia)|].
    destruct n as [|n]; [saved InflateOps.ready_15 ltac:(apply FileLeaves.low_file; lia)|].
    destruct n as [|n]; [saved InflateOps.ready_16 ltac:(apply FileLeaves.low_file; lia)|].
    destruct n as [|n]; [saved InflateOps.ready_17 ltac:(apply FileLeaves.low_file; lia)|].
    destruct n as [|n]; [saved InflateOps.ready_18 ltac:(apply FileLeaves.low_file; lia)|].
    destruct n as [|n]; [saved InflateOps.ready_19 ltac:(apply FileLeaves.low_file; lia)|].
    destruct n as [|n]; [saved InflateOps.ready_20 ltac:(apply FileLeaves.low_file; lia)|].
    destruct n as [|n]; [saved InflateOps.ready_21 ltac:(apply FileLeaves.low_file; lia)|].
    destruct n as [|n]; [saved InflateOps.ready_22 ltac:(apply FileLeaves.low_file; lia)|].
    destruct n as [|n]; [saved InflateOps.ready_23 ltac:(apply FileLeaves.low_file; lia)|].
    destruct n as [|n]; [saved InflateOps.ready_24 ltac:(apply FileLeaves.low_file; lia)|].
    destruct n as [|n]; [saved EndOp.ready_25 ltac:(apply FileLeaves.low_file; lia)|].
    destruct n as [|n]; [saved CertifiedOps.ready_26 ltac:(apply FileLeaves.low_file; lia)|].
    destruct n as [|n]; [saved CertifiedOps.ready_27 ltac:(apply FileLeaves.low_file; lia)|].
    destruct n as [|n]; [saved CertifiedOps.ready_28 ltac:(apply FileBytes.plan)|].
    destruct n as [|n]; [saved CertifiedOps.ready_29 ltac:(apply FileBytes.file_set)|].
    destruct n as [|n]; [saved CertifiedOps.ready_30 ltac:(apply FileLeaves.from_KW, FileCalls.file_get)|].
    destruct n as [|n]; [saved CertifiedOps.ready_31 ltac:(apply FileLeaves.from_KW, FileCalls.unlink)|].
    destruct n as [|n]; [saved CertifiedOps.ready_32 ltac:(apply FileLeaves.from_KW, FileCalls.stat)|].
    destruct n as [|n]; [saved CertifiedOps.ready_33 ltac:(apply FileLeaves.from_KW, FileCalls.fd_open)|].
    destruct n as [|n]; [saved CertifiedOps.ready_34 ltac:(apply FileLeaves.from_KW, FileCalls.fd_close)|].
    destruct n as [|n]; [saved CertifiedOps.ready_35 ltac:(apply GzipFileCalls.open_file)|].
    destruct n as [|n]; [saved CertifiedOps.ready_36 ltac:(apply GzipFileCalls.open_fd)|].
    destruct n as [|n]; [saved CertifiedOps.ready_37 ltac:(apply GzipFileCalls.buffers)|].
    destruct n as [|n]; [grade GzipReaders.ready_38|].
    destruct n as [|n]; [grade GzipReaders.ready_39|].
    destruct n as [|n]; [grade GzipReaders.ready_40|].
    destruct n as [|n]; [grade GzipReaders.ready_41|].
    destruct n as [|n]; [grade GzipReaders.ready_42|].
    destruct n as [|n]; [grade GzipReaders.ready_43|].
    destruct n as [|n]; [grade GzipWriters.ready_44|].
    destruct n as [|n]; [grade GzipWriters.ready_45|].
    destruct n as [|n]; [grade GzipWriters.ready_46|].
    destruct n as [|n]; [grade GzipWriters.ready_47|].
    destruct n as [|n]; [grade GzipWriters.ready_48|].
    destruct n as [|n]; [grade GzipWriters.ready_49|].
    destruct n as [|n]; [apply GzipSeekBudget.ready_50; exact room|].
    destruct n as [|n]; [grade GzipSeeks.ready_51|].
    destruct n as [|n]; [saved CertifiedOps.ready_52 ltac:(apply FileCalls.tell)|].
    destruct n as [|n]; [saved CertifiedOps.ready_53 ltac:(apply GzipFileCalls.offset)|].
    destruct n as [|n]; [saved CertifiedOps.ready_54 ltac:(apply FileCalls.eof)|].
    destruct n as [|n]; [grade GzipDirect.ready_55|].
    destruct n as [|n]; [saved CertifiedOps.ready_56 ltac:(apply GzipFileCalls.clearerr)|].
    destruct n as [|n]; [saved CertifiedOps.ready_57 ltac:(apply FileCalls.error)|].
    destruct n as [|n]; [saved CertifiedOps.ready_58 ltac:(apply GzipFileCalls.close)|].
    lia.
  Qed.
End Operations.
