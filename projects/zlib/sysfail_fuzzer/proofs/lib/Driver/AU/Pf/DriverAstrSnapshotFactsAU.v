(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU SnapshotModelAU SnapshotFrameAU.

Section Driver.
Context {rc:runConstT}.
Local Ltac strengthened lemma :=
  let T := type of lemma in let P := eval pattern LibRepFullA.librepFullA in T in
  lazymatch P with ?body _ => exact (body DriverAstrRepAU.rep) end.

Definition frame_law : Prop := ltac:(strengthened (@SnapshotFrameAU.frame rc)).
Lemma frame : frame_law.
Proof.
  intros F K SPE R d st m c slots sv SP FP MC SPR SI.
  eapply SnapshotFrameAU.frame; [exact SP|exact FP| |exact SPR|exact SI].
  exact (proj1 (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) MC)).
Qed.

Definition lookup_law : Prop := ltac:(strengthened (@SnapshotModelAU.lookup rc)).
Lemma lookup : lookup_law.
Proof.
  intros F R d st m c i MC IR.
  exact (SnapshotModelAU.lookup F R d st m c i (proj1 (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) MC)) IR).
Qed.

Definition note_law : Prop := ltac:(strengthened (@SnapshotModelAU.note_invariants rc)).
Lemma note_invariants : note_law.
Proof.
  intros F R K d st m line DC DI MC. eapply SnapshotModelAU.note_invariants; [exact DC|exact DI|].
  exact (proj1 (proj1 (DriverAstrRepAU.memory _ _ _ _ _) MC)).
Qed.
End Driver.
