(*         TRIAL 2026-10-30 (ZI_INFLATE_P converter route): J6S/IfSpec6 carried to the dsl plain image by        's pipeline
   (tablify value mode against                      +                         ). Scratch only. *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP Require AddrP.
(* tablify: table AddrEP.v md5 11db04b691a4262eab0cf7f64c3616fe *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP Require DPImg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import InflRod6p InflCtx6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6S Require Import InffastModel InffastCtx InffastSafe IfSpec.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

Definition A6P_INFLATE_FAST : Z := AddrP.f_inflate_fast.

Definition inflate_fast_spec6p : Prop :=
  inflate_fast_spec_at DPImg.psegs is6_LENFIX is6_DISTFIX ROD6P_LO ROD6P_HI IMG6P_TOP A6P_INFLATE_FAST msg6p_addr.

(* [comment removed for export] *)
Lemma if6p_RO : 0 <= ROD6P_LO /\ ROD6P_LO <= is6_DISTFIX /\ is6_DISTFIX + 128 <= ROD6P_HI /\ ROD6P_LO <= is6_LENFIX /\ is6_LENFIX + 2048 <= ROD6P_HI /\ ROD6P_HI <= IMG6P_TOP.
Proof. unfold ROD6P_LO, ROD6P_HI, is6_DISTFIX, is6_LENFIX, IMG6P_TOP. lia. Qed.
End FXG.
