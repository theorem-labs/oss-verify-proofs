(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipOutputMemory.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require StartupImageA.
Import ListNotations.
Local Open Scope Z_scope.
Module Output := GzipOutputMemory.
Local Notation segs := psegsAUS.
Local Notation io := AddrAUS.d_sc_io.
Definition inside p n := io<=p /\ p+n<=io+32769.

Definition backed m p n := MemRel.mapped m p n \/ inside p n.

Lemma slice m p n a k : backed m p n -> p<=a -> a+k<=p+n -> backed m a k.
Proof.
  intros [mapped|range] start stop.
  - left; intros x hx; apply mapped;lia.
  - right;unfold inside in *;lia.
Qed.

Lemma grow m m' p n : (forall x,m x<>None -> m' x<>None) -> backed m p n -> backed m' p n.
Proof. intros grows [mapped|fixed]; [left;intros x hx;apply grows,mapped,hx | now right]. Qed.

Lemma image_zero a : io <= a < io+32769 ->
  seg_rom segs (wa a) = Some (Z_to_bv 8 0) /\ wview segs (fun _=>None) (wa a) <> None.
Proof.
  intros range. apply StartupImageA.s3z_byte; [|lia].
  replace a with (io+(a-io)) by lia.
  apply (StartupImageA.zero_scan_ok io 32769 ltac:(lia) ltac:(lia)); [vm_compute; reflexivity|lia].
Qed.

Lemma view (m:word->option byte) a : io<=a<io+32769 ->
  mrd segs m (wa a) = Some (match m (wa a) with Some b=>b | None=>Z_to_bv 8 0 end) /\
  wview segs m (wa a) <> None.
Proof.
  intros range. destruct (image_zero a range) as [zero write].
  unfold mrd,wview in *; destruct (m (wa a)); [split;[reflexivity|discriminate]|exact (conj zero write)].
Qed.

Lemma writable m p n : inside p n -> Output.writable segs m p n.
Proof.
  intros range x hx. unfold inside in range. pose proof (view m (bv_unsigned x) ltac:(lia)) as [_ ok].
  unfold wa in ok; rewrite Z_to_bv_bv_unsigned in ok. exact ok.
Qed.

Lemma permission m p n : backed m p n -> Output.writable segs m p n.
Proof. intros [mapped|fixed]; [apply Output.mapped_writable | apply writable];assumption. Qed.

Lemma bytes m p n : inside p (Z.of_nat n) -> exists bs, rw_cells segs m p [CB n bs].
Proof.
  intros range. apply Output.buffer; [unfold inside in range;lia|unfold inside in range;lia|now apply writable|].
  intros a hi. unfold inside in range. eexists;exact (proj1 (view m a ltac:(lia))).
Qed.

Lemma cells m p n : inside p n ->
  MemRel.cells segs m p 1 1 n (fun i => Output.byte_value segs m (p+i)).
Proof.
  intros range. apply Output.cells_from_view. intros i hi. unfold inside in range.
  eexists; exact (proj1 (view m (p+i) ltac:(lia))).
Qed.
