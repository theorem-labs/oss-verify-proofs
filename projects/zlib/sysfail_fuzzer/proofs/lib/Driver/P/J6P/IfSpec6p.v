(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate IfSpec6p to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/J6S/IfSpec.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
 
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState InflateFast.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflRod6p InflCtx6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import InffastModel InffastCtx InffastSafe IfSpec.
Import ListNotations.
Local Open Scope Z_scope.
 
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Definition A6P_INFLATE_FAST : Z := AddrPS.f_inflate_fast.

Definition inflate_fast_spec6p : Prop :=
  forall (mem : word -> option byte) (sp : Z) (ra : word) (s : inflate_state) (c : icall) (r : iregs)
         (ZP S I0 P0 WB : Z) (regs : bvmap 5 word),
    AddrPS.img_hi <= sp ->
    iff_pre DPSImg.psegsS is6_LENFIX is6_DISTFIX ROD6P_LO ROD6P_HI ROD6P_HI mem sp ra s c r ZP S I0 P0 WB ->
    cell DPSImg.psegsS mem (ZP + 48) 8 (msg6p_addr (ic_msg c)) ->
    0 <= ir_out r < 2 ^ 32 ->
    getr regs 1 = ra -> getr regs 2 = zw (sp + 112) -> getr regs 10 = zw ZP -> getr regs 11 = zw (ir_out r) ->
    ff_ok s c r = true ->
    exists R m',
      msteps DPSImg.psegsS (mkst regs (zw A6P_INFLATE_FAST) mem (seg_rom DPSImg.psegsS)) (mkst R ra m' (seg_rom DPSImg.psegsS))
      /\ getr R 2 = zw (sp + 112)
      /\ (forall k : reg, In k if_kept -> getr R k = getr regs k)
      /\ FPOST DPSImg.psegsS is6_LENFIX is6_DISTFIX msg6p_addr mem sp c r ZP S I0 P0 WB m' (inflate_fast (mkW s c r)).

 
Lemma if6p_RO : 0 <= ROD6P_LO /\ ROD6P_LO <= is6_DISTFIX /\ is6_DISTFIX + 128 <= ROD6P_HI /\ ROD6P_LO <= is6_LENFIX /\ is6_LENFIX + 2048 <= ROD6P_HI /\ ROD6P_HI <= IMG6P_TOP.
Proof. unfold ROD6P_LO, ROD6P_HI, is6_DISTFIX, is6_LENFIX, IMG6P_TOP. lia. Qed.
End FXG.
