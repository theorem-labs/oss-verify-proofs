(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DMU Require AddrU.
(* tablify: table AddrU.v md5 2c3571dad6e5a6a6ffb77c3388fb46c0 *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.D6MU Require Import Segs6u.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6S Require Import ISLayout InffastModel InffastSafe.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM Require Import IS6 InflRod6 InflCtx6 InffastCtx IfSpec.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

Definition A6_INFLATE_FAST : Z := AddrU.f_inflate_fast.

Definition inflate_fast_spec6 : Prop :=
  inflate_fast_spec_at s6u_segs is6_LENFIX is6_DISTFIX ROD6_LO ROD6_HI IMG6_TOP A6_INFLATE_FAST msg6_addr.

(* [comment removed for export] *)
Lemma if6_RO : 0 <= ROD6_LO /\ ROD6_LO <= is6_DISTFIX /\ is6_DISTFIX + 128 <= ROD6_HI /\ ROD6_LO <= is6_LENFIX /\ is6_LENFIX + 2048 <= ROD6_HI /\ ROD6_HI <= IMG6_TOP.
Proof. unfold ROD6_LO, ROD6_HI, is6_DISTFIX, is6_LENFIX, IMG6_TOP. lia. Qed.
End FXG.
