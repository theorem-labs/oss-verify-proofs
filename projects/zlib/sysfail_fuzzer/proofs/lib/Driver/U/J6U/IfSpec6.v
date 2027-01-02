(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate IfSpec6 to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/J6S/IfSpec6.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
 
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState InflateFast.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import ISLayout InffastModel InffastSafe.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require Import IS6. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require Import InflRod6. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require Import InflCtx6. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U Require Import InffastCtx. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U Require Import IfSpec.
Import ListNotations.
Local Open Scope Z_scope.
 
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Definition A6_INFLATE_FAST : Z := AddrUS.f_inflate_fast.

Definition inflate_fast_spec6 : Prop :=
  inflate_fast_spec_at s6u_segs is6_LENFIX is6_DISTFIX ROD6_LO ROD6_HI ROD6_HI A6_INFLATE_FAST msg6_addr.

 
Lemma if6_RO : 0 <= ROD6_LO /\ ROD6_LO <= is6_DISTFIX /\ is6_DISTFIX + 128 <= ROD6_HI /\ ROD6_LO <= is6_LENFIX /\ is6_LENFIX + 2048 <= ROD6_HI /\ ROD6_HI <= IMG6_TOP.
Proof. unfold ROD6_LO, ROD6_HI, is6_DISTFIX, is6_LENFIX, IMG6_TOP. lia. Qed.

 
Lemma inflate_fast_spec6_old : inflate_fast_spec6 ->
  inflate_fast_spec_at s6u_segs is6_LENFIX is6_DISTFIX ROD6_LO ROD6_HI IMG6_TOP A6_INFLATE_FAST msg6_addr.
Proof.
  unfold inflate_fast_spec6, inflate_fast_spec_at. intros H mem sp ra s c r ZP S I0 P0 WB regs C.
  apply H. pose proof if6_RO as RO. destruct C; constructor; try assumption; unfold IMG6_TOP in *; lia.
Qed.
End FXG.
