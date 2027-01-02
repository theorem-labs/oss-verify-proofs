(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate IfwSpecp to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/J6U/IfSpec.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
(* Modified by Theorem Labs, 2026-12. Share the inflate_fast return layout and frame rules. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require FastResult.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState InflateFast.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import ISLayout InffastModel InffastSafe.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import InffastCtx.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6B Require Import IfwLayout.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Definition FPOST_w (segs : list Segment) (LFX DFX : Z) (MSGA : Z -> Z)
           (mem : word -> option byte) (sp : Z) (c : icall) (r : iregs) (ZP S I0 P0 WB : Z)
           (m' : word -> option byte) (w' : iw) : Prop :=
  FastResult.post None agree_out segs
    (fun state => isl_scalars_w segs LFX DFX m' S WB state)
    (fun out => cell segs m' (ZP + 48) 8 (MSGA (ic_msg out)))
    (FFall sp P0 (arr_len (ic_outbuf c)) ZP S) mem c r ZP I0 P0 m' w'.
End FXG.
