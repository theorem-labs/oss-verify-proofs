(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RDriver_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLocaleP ExitKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.
Open Scope Z_scope.

Lemma LOCALE_OK_presS : forall F W m m', presS F W m m' ->
  GzLocaleP.LOCALE_OK psegsS m (Z_to_bv 64 RATP) -> GzLocaleP.LOCALE_OK psegsS m' (Z_to_bv 64 RATP).
Proof.
  intros F W m m' PR LO. apply (ExitKitP.LOCALE_OK_magreeP (pclientS F W) m m' PR); [| exact LO].
  intros a Ha. right. right.
  destruct (ExitKitP.exit_kit_cells_imgP a (or_intror (or_intror Ha))) as (R & N1 & N2 & N3 & N4).
  split; [unfold GLOBALS_TOP; exact R | unfold plib_wS; intros [X|[X|[X|X]]]; contradiction].
Qed.

Lemma LOCALE_OK_munchS : forall W lo hi m m', munch W m m' -> wmono psegsS m m' ->
  Forall (fun iv : Z * Z => lo <= fst iv /\ snd iv <= hi) W -> AddrPS.img_hi <= lo ->
  GzLocaleP.LOCALE_OK psegsS m (Z_to_bv 64 RATP) -> GzLocaleP.LOCALE_OK psegsS m' (Z_to_bv 64 RATP).
Proof.
  intros W lo hi m m' MU WM WB HL LO.
  apply (ExitKitP.LOCALE_OK_magreeP (fun a => outside W a) m m' (DrvAgree.magree_of_munch psegsS W m m' MU WM)); [| exact LO].
  intros a Ha. destruct (ExitKitP.exit_kit_cells_imgP a (or_intror (or_intror Ha))) as (R & _).
  clear - WB HL R. revert WB. induction W as [|[x y] W IH]; intros WB; cbn; [trivial|].
  inversion WB as [|? ? [Hx _] WB']; subst. cbn in Hx. split; [lia | exact (IH WB')].
Qed.
