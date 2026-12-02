(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List NArith ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipPrintfFormats GzipPrintfRegisters.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPrintfArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzVprintfSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A48_proof.
Import ListNotations.
Local Open Scope Z_scope.
Module G := GzipPrintfRegisters.
Module V := GzVprintfSA.
Module P := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.

Lemma dispatch k n str w a1 a2 a3 a4 :
  (k < 9)%N -> SA_A48_proof.pf_regs48 k n str w a1 a2 a3 a4 ->
  a1 = Z_to_bv 64 (GzipPrintfFormats.A.address k) /\ G.registers k n str AddrAS.d_sc_astr w a2 a3 a4.
Proof.
  intros range regs.
  assert (cases : k = 0%N \/ k = 1%N \/ k = 2%N \/ k = 3%N \/ k = 4%N \/ k = 5%N \/
                  k = 6%N \/ k = 7%N \/ k = 8%N) by lia.
  destruct cases as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]]; exact regs.
Qed.

Section Arguments.
  Context {rc : runConstT}.
  Variables (sched : Z -> Prop) (errno : word -> Z) (sys : Z -> Prop)
            (client : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock -> Z -> Z -> Prop).
  Local Notation check := (V.arg_vpA sched errno sys client).
  Local Notation checks := (V.args_vpA sched errno sys client).

  Local Lemma native m L p g blocks sp tp slots args :
    G.arguments (fun slot str => check m L p g blocks sp tp slot (P.PA_s str)) slots args ->
    checks m L p g blocks sp tp slots args.
  Proof.
    revert slots. induction args as [|a rest ih]; intros slots H; [destruct slots; exact I|].
    destruct slots as [|slot more]; [exact H|]. destruct H as (first & tail).
    split; [destruct a; exact first|exact (ih more tail)].
  Qed.

  Theorem call m L p g blocks sp tp k n str w data a1 a2 a3 a4 a5 a6 a7 :
    (k < 9)%N -> 0 <= n < 2^32 -> 0 <= w <= GzPrintfArmS.ASTR_MAX ->
    SA_A48_proof.pf_regs48 k n str w a1 a2 a3 a4 ->
    (k = 3%N \/ k = 7%N -> check m L p g blocks sp tp (Z_to_bv 64 str) (P.PA_s data)) ->
    (k = 6%N -> check m L p g blocks sp tp (Z_to_bv 64 AddrAS.d_sc_astr)
                   (P.PA_s (repeat 65 (Z.to_nat GzPrintfArmS.ASTR_MAX)))) ->
    checks m L p g blocks sp tp [a2;a3;a4;a5;a6;a7] (GzPrintfArmS.pf_args k n data w).
  Proof.
    intros range nb wb regs heap global. apply native.
    eapply G.call_arguments; [exact range|exact nb|exact wb|exact (proj2 (dispatch _ _ _ _ _ _ _ _ range regs))|exact heap|exact global].
  Qed.
End Arguments.
