(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate GzipFastPost to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/J6S/IfSpec.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
(* Modified by Theorem Labs, 2026-12. Share the inflate_fast return layout and frame rules. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require FastResult.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipDecompStaticOutputA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipFastWrites GzipOutputMemory.
 
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState InflateFast.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import ISLayout InffastModel InffastSafe.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipFastCtx.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import MsgA.
Import ListNotations.
Local Open Scope Z_scope.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Definition if_kept : list reg := [3; 4; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv.

Definition FPOST (segs : list Segment) (LFX DFX : Z)
           (mem : word -> option byte) (sp : Z) (c : icall) (r : iregs) (ZP S I0 P0 WB : Z)
           (m' : word -> option byte) (w' : iw) : Prop :=
  FastResult.post (Some (GzipFastWrites.untouched mem m' P0 (arr_len (ic_outbuf c)) (ic_outbuf (w_c w')))) agree_out segs
    (fun state => isl_scalars segs LFX DFX m' S (ISP ZP WB) state)
    (FastResult.diagnostic msgA_ok segs mem m' ZP c)
    (FFall sp P0 (arr_len (ic_outbuf c)) ZP S) mem c r ZP I0 P0 m' w'.

Definition inflate_fast_spec_at (segs : list Segment) (LFX DFX RLO RHI WLO ENTRY : Z) : Prop :=
  forall (mem : word -> option byte) (sp : Z) (ra : word) (s : inflate_state) (c : icall) (r : iregs)
         (ZP S I0 P0 WB : Z) (regs : bvmap 5 word),
    iff_pre segs LFX DFX RLO RHI WLO mem sp ra s c r ZP S I0 P0 WB ->
    shbase_ok segs mem -> shz0 segs mem S 7176 -> shz0 segs mem ZP 112 ->
    shz segs mem I0 (arr_len (ic_input c)) -> shz segs mem P0 (arr_len (ic_outbuf c)) ->
    shz segs mem WB (arr_len (is_window s)) -> shz0 segs mem LFX 2048 -> shz0 segs mem DFX 128 ->
    amem_rng sp 240 -> amem_rng ZP 112 -> amem_rng S 7176 -> amem_rng I0 (arr_len (ic_input c)) ->
    amem_rng P0 (arr_len (ic_outbuf c)) -> amem_rng WB (arr_len (is_window s)) -> amem_rng LFX 2048 ->
    amem_rng DFX 128 ->
    0 <= ir_out r < 2 ^ 32 ->
    getr regs 1 = ra -> getr regs 2 = zw (sp + 240) -> getr regs 10 = zw ZP -> getr regs 11 = zw (ir_out r) ->
    ff_ok s c r = true ->
    exists R m',
      msteps segs (mkst regs (zw ENTRY) mem (seg_rom segs)) (mkst R ra m' (seg_rom segs))
      /\ getr R 2 = zw (sp + 240)
      /\ (forall k : reg, In k if_kept -> getr R k = getr regs k)
      /\ FPOST segs LFX DFX mem sp c r ZP S I0 P0 WB m' (inflate_fast (mkW s c r)).
End FXG.
