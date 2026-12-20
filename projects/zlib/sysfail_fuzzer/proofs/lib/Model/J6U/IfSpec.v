(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate IfSpec to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/J6U/IfSpec.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
(* Modified by Theorem Labs, 2026-12. Share the inflate_fast return layout and frame rules. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require FastResult.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState InflateFast.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import ISLayout InffastModel InffastSafe.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U Require Import InffastCtx.
Import ListNotations.
Local Open Scope Z_scope.
 
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

 
Definition if_kept : list reg := [3; 4; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv.

 
Definition FPOST (segs : list Segment) (LFX DFX : Z) (MSGA : Z -> Z)
           (mem : word -> option byte) (sp : Z) (c : icall) (r : iregs) (ZP S I0 P0 WB : Z)
           (m' : word -> option byte) (w' : iw) : Prop :=
  FastResult.post None agree_out segs
    (fun state => isl_scalars segs LFX DFX m' S (ISP ZP WB) state)
    (fun out => cell segs m' (ZP + 48) 8 (MSGA (ic_msg out)))
    (FFall sp P0 (arr_len (ic_outbuf c)) ZP S) mem c r ZP I0 P0 m' w'.

 
Definition inflate_fast_spec_at (segs : list Segment) (LFX DFX RLO RHI WLO ENTRY : Z) (MSGA : Z -> Z) : Prop :=
  forall (mem : word -> option byte) (sp : Z) (ra : word) (s : inflate_state) (c : icall) (r : iregs)
         (ZP S I0 P0 WB : Z) (regs : bvmap 5 word),
    iff_pre segs LFX DFX RLO RHI WLO mem sp ra s c r ZP S I0 P0 WB ->
    cell segs mem (ZP + 48) 8 (MSGA (ic_msg c)) ->
    0 <= ir_out r < 2 ^ 32 ->
    getr regs 1 = ra -> getr regs 2 = zw (sp + 160) -> getr regs 10 = zw ZP -> getr regs 11 = zw (ir_out r) ->
    ff_ok s c r = true ->
    exists R m',
      msteps segs (mkst regs (zw ENTRY) mem (seg_rom segs)) (mkst R ra m' (seg_rom segs))
      /\ getr R 2 = zw (sp + 160)
      /\ (forall k : reg, In k if_kept -> getr R k = getr regs k)
      /\ FPOST segs LFX DFX MSGA mem sp c r ZP S I0 P0 WB m' (inflate_fast (mkW s c r)).
End FXG.
