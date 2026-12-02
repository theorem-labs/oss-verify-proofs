(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Walk ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallA GzCallInstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface ABase AInstanceFSA AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadAtEofModel GzipReadAtEofA GzipGetcInvokeA GzipReadBufferCallA.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation loc := AciLocaleSA.LOCP_SA.
Section Read.
Context {rc:runConstT} (resv:list (Z*Z)).
Definition read_at := @GzipReadBufferCallA.read_at rc resv.
Theorem from_stack D (eligible:gzst->Prop)
    (native:forall g p fb, gz_mode g=GZ_READ -> eligible g -> 0<fb -> fb mod 64=0 -> read_at D g 1 p (fb+32)) :
  GzipGetcInvokeA.service resv D (fun g=>GzipGetcInvokeA.conditions g /\ eligible g).
Proof.
  apply GzipReadBufferCallA.from_stack. intros g p fb mode _;exact (native g p fb mode).
Qed.
Lemma ordinary_at D g n p b :
  272<=D -> 0<n<=32768 -> GzipReadAtEofModel.ordinary_eof g -> read_at D g n p b.
Proof.
  intros depth width terminal address count extent f sf fuel skip L R d st lb lib fk m
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc lo B _.
  exact (GzipReadAtEofA.at_ordinary_eof resv loc D g n depth width terminal p (wz b) (wz n) b address count extent
    f sf fuel skip L R d st lb lib fk m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 fr fc lo B).
Qed.

Lemma eof_at D g n p b : 272<=D -> 0<n<=32768 -> GzipReadAtEofModel.at_end g -> read_at D g n p b.
Proof. intros depth width [_ ended]. now apply ordinary_at. Qed.

Theorem read D (depth:272<=D) : GzipGetcInvokeA.service resv D
    (fun g=>GzipGetcInvokeA.conditions g /\ GzipReadAtEofModel.at_end g).
Proof.
  apply from_stack. intros g p fb mode terminal _ _.
  apply eof_at;[exact depth|lia|exact terminal].
Qed.
End Read.
