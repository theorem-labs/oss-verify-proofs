(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RDriver_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLocaleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ExitKitUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
Open Scope Z_scope.

Lemma LOCALE_OK_presSU : forall F W m m', presSU F W m m' ->
  GzLocaleP.LOCALE_OK psegsUS m (Z_to_bv 64 RATP) -> GzLocaleP.LOCALE_OK psegsUS m' (Z_to_bv 64 RATP).
Proof.
  intros F W m m' PR LO. apply (ExitKitUS.LOCALE_OK_magreeSU (pclientSU F W) m m' PR); [| exact LO].
  intros a Ha. right. right.
  destruct (ExitKitUS.exit_kit_cells_imgSU a (or_intror (or_intror Ha))) as (R & N1 & N2 & N3 & N4).
  split; [unfold PRELRO_LO, GLOBALS_TOP; exact R | unfold plib_wSU; intros [X|[X|[X|X]]]; contradiction].
Qed.

Lemma LOCALE_OK_munchSU : forall W lo hi m m', munch W m m' -> wmono psegsUS m m' ->
  Forall (fun iv : Z * Z => lo <= fst iv /\ snd iv <= hi) W -> AddrUS.img_hi <= lo ->
  GzLocaleP.LOCALE_OK psegsUS m (Z_to_bv 64 RATP) -> GzLocaleP.LOCALE_OK psegsUS m' (Z_to_bv 64 RATP).
Proof.
  intros W lo hi m m' MU WM WB HL LO.
  apply (ExitKitUS.LOCALE_OK_magreeSU (fun a => outside W a) m m' (DrvAgree.magree_of_munch psegsUS W m m' MU WM)); [| exact LO].
  intros a Ha. destruct (ExitKitUS.exit_kit_cells_imgSU a (or_intror (or_intror Ha))) as (R & _).
  clear - WB HL R. revert WB. induction W as [|[x y] W IH]; intros WB; cbn; [trivial|].
  inversion WB as [|? ? [Hx _] WB']; subst. cbn in Hx. split; [lia | exact (IH WB')].
Qed.
