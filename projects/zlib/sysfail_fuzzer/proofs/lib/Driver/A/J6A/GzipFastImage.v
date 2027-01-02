(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipDecompStaticOutputA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipFastWrites GzipOutputMemory.
 
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState InflateFast.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import ISLayout InffastModel InffastSafe.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipFastCtx. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipFastPost.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Definition A6a_INFLATE_FAST : Z := AddrAS.f_inflate_fast.
Definition LFIX6a : Z := AddrAS.d_inflate__fixedtables__lenfix.
Definition DFIX6a : Z := AddrAS.d_inflate__fixedtables__distfix.
Definition ROD6a_LO : Z := AddrAS.img_lo.
Definition ROD6a_HI : Z := AddrAS.sec_rodata_hi.
Definition IMG6a_TOP : Z := AddrAS.d_sc_io.

Definition inflate_fast_spec6a : Prop :=
  inflate_fast_spec_at s6a_segs LFIX6a DFIX6a ROD6a_LO ROD6a_HI IMG6a_TOP A6a_INFLATE_FAST.

Lemma if6a_RO : 0 <= ROD6a_LO /\ ROD6a_LO <= DFIX6a /\ DFIX6a + 128 <= ROD6a_HI /\ ROD6a_LO <= LFIX6a
  /\ LFIX6a + 2048 <= ROD6a_HI /\ ROD6a_HI <= IMG6a_TOP.
Proof. unfold ROD6a_LO, ROD6a_HI, DFIX6a, LFIX6a, IMG6a_TOP. repeat split; lia. Qed.
End FXG.
