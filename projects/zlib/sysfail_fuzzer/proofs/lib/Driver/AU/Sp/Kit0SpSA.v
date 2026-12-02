(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Step Mem PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require DAUSImg RTlsA ExitKitSAU GzCallAU LocPin0SAU LocPin0InstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require UnregAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

 
Lemma ratp_unsignedSA : bv_unsigned (Z_to_bv 64 RTlsA.RATP_A) = RTlsA.RATP_A.
Proof. unfold RTlsA.RATP_A. vm_compute. reflexivity. Qed.

 
Lemma slot_boundsSA : 0 <= AciLocaleSAU.LOCP_SAU /\ AciLocaleSAU.LOCP_SAU + 48 <= 2 ^ 64.
Proof. unfold AciLocaleSAU.LOCP_SAU. vm_compute. split; discriminate. Qed.

 
Lemma rom0_slotSA : forall i, 0 <= i < 8 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom DAUSImg.psegsAUS
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (AciLocaleSAU.LOCP_SAU + 40 + i)) = Some (Z_to_bv 8 0).
Proof.
  intros i Hi.
  assert (E : i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7) by lia.
  destruct E as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]; vm_compute; reflexivity.
Qed.

 
Lemma slot0_cellsSA : forall m : mem,
  (forall i, 0 <= i < 8 -> m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (AciLocaleSAU.LOCP_SAU + 40 + i)) = None) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.ro_cells DAUSImg.psegsAUS m (AciLocaleSAU.LOCP_SAU + 40) [C8 (Z_to_bv 64 0)].
Proof.
  intros m U. pose proof slot_boundsSA as [B0 B1].
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.ro_cells, cells_at.
  split; [cbn; tauto|].
  assert (Z0 : cells_bytes [C8 (Z_to_bv 64 0)] = repeat (Z_to_bv 8 0) 8) by (vm_compute; reflexivity).
  rewrite Z0. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at. rewrite repeat_length.
  split; [lia|]. split; [lia|].
  intros i Hi. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mrd.
  rewrite (U (Z.of_nat i)) by lia. rewrite (rom0_slotSA (Z.of_nat i)) by lia.
  destruct i as [|[|[|[|[|[|[|[|i]]]]]]]]; [reflexivity..| lia].
Qed.

 
Lemma pin_mainSA : forall m : mem,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.ro_cells DAUSImg.psegsAUS m (RTlsA.RATP_A - 48)
    [C8 (Z_to_bv 64 AciLocaleSAU.LOCP_SAU)] ->
  (forall i, 0 <= i < 8 -> m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (AciLocaleSAU.LOCP_SAU + 40 + i)) = None) ->
  GzCallAU.gz_locale_pinA DAUSImg.psegsAUS AciLocaleSAU.LOCP_SAU m (Z_to_bv 64 RTlsA.RATP_A).
Proof.
  intros m P U. pose proof slot_boundsSA as [B0 B1].
  unfold GzCallAU.gz_locale_pinA. rewrite ratp_unsignedSA.
  split; [unfold RTlsA.RATP_A; vm_compute; discriminate|].
  split; [lia|].
  split; [exact P|].
  split; [exists (Z_to_bv 64 0); exact (slot0_cellsSA m U)|].
  intros i Hi. rewrite (rom0_slotSA i Hi). discriminate.
Qed.

 
Lemma kit0_mainSA : forall m : mem,
  ExitKitSAU.exit_kitSAU UnregAS.UPRE_SAU m ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.ro_cells DAUSImg.psegsAUS m (RTlsA.RATP_A - 48)
    [C8 (Z_to_bv 64 AciLocaleSAU.LOCP_SAU)] ->
  (forall i, 0 <= i < 8 -> m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (AciLocaleSAU.LOCP_SAU + 40 + i)) = None) ->
  LocPin0InstSAU.exit_kitSAU0 m.
Proof.
  intros m K P U. split; [exact K|].
  apply LocPin0SAU.gz_locale_pin0A_of_unwritten; [exact (pin_mainSA m P U)| exact U| exact rom0_slotSA].
Qed.



Lemma kit0_main2SA : forall m : mem,
  ExitKitSAU.exit_cellsSAU m -> UnregAS.UPRE_SAU m ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.ro_cells DAUSImg.psegsAUS m (RTlsA.RATP_A - 48)
    [C8 (Z_to_bv 64 AciLocaleSAU.LOCP_SAU)] ->
  (forall i, 0 <= i < 8 -> m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (AciLocaleSAU.LOCP_SAU + 40 + i)) = None) ->
  LocPin0InstSAU.exit_kitSAU0 m.
Proof.
  intros m C U P N. apply kit0_mainSA; [| exact P| exact N].
  split; [exact C|]. split; [exact U|].
  eapply GzCallAU.gz_locale_pin_okA. exact (pin_mainSA m P N).
Qed.
