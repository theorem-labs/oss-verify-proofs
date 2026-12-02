(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDecompStaticOutputAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipFastWrites GzipOutputMemory.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState InflateFast.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import ISLayout InffastModel InffastSafe.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipFastCtx. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import MsgA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipFastPost. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipFastImage.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Definition inflate_fast_spec_atF (segs : list Segment) (LFX DFX RLO RHI WLO ENTRY : Z) (RNG : footprint) : Prop :=
  forall (mem : word -> option byte) (sp : Z) (ra : word) (s : inflate_state) (c : icall) (r : iregs)
         (ZP S I0 P0 WB : Z) (regs : bvmap 5 word),
    iff_pre segs LFX DFX RLO RHI WLO mem sp ra s c r ZP S I0 P0 WB ->
    shbase_ok segs mem -> shz0 segs mem S 7176 -> shz0 segs mem ZP 112 ->
    shz segs mem I0 (arr_len (ic_input c)) -> shz segs mem P0 (arr_len (ic_outbuf c)) ->
    (0 < arr_len (is_window s) -> shz segs mem WB (arr_len (is_window s))) ->
    shz0 segs mem LFX 2048 -> shz0 segs mem DFX 128 ->
    amem_rng sp 272 -> amem_rng ZP 112 -> amem_rng S 7176 -> amem_rng I0 (arr_len (ic_input c)) ->
    amem_rng P0 (arr_len (ic_outbuf c)) -> (0 < arr_len (is_window s) -> amem_rng WB (arr_len (is_window s))) ->
    amem_rng LFX 2048 -> amem_rng DFX 128 ->
    rng RNG sp 272 -> rng RNG ZP 112 -> rng RNG S 7176 -> rng RNG I0 (arr_len (ic_input c)) ->
    rng RNG P0 (arr_len (ic_outbuf c)) -> (0 < arr_len (is_window s) -> rng RNG WB (arr_len (is_window s))) ->
    rng RNG LFX 2048 -> rng RNG DFX 128 -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    rng RNG (shadow_of ZP) (Z.of_nat (nshz ZP 112)) -> rng RNG (shadow_of S) (Z.of_nat (nshz S 7176)) ->
    rng RNG (shadow_of I0) (Z.of_nat (nshz I0 (arr_len (ic_input c)))) ->
    rng RNG (shadow_of P0) (Z.of_nat (nshz P0 (arr_len (ic_outbuf c)))) ->
    (0 < arr_len (is_window s) -> rng RNG (shadow_of WB) (Z.of_nat (nshz WB (arr_len (is_window s))))) ->
    rng RNG (shadow_of LFX) (Z.of_nat (nshz LFX 2048)) -> rng RNG (shadow_of DFX) (Z.of_nat (nshz DFX 128)) ->
    0 <= ir_out r < 2 ^ 32 ->
    getr regs 1 = ra -> getr regs 2 = zw (sp + 272) -> getr regs 10 = zw ZP -> getr regs 11 = zw (ir_out r) ->
    ff_ok s c r = true ->
    exists R m',
      mstepsF segs RNG (mkst regs (zw ENTRY) mem (seg_rom segs)) (mkst R ra m' (seg_rom segs))
      /\ getr R 2 = zw (sp + 272)
      /\ (forall k : reg, In k if_kept -> getr R k = getr regs k)
      /\ FPOST segs LFX DFX mem sp c r ZP S I0 P0 WB m' (inflate_fast (mkW s c r)).

Definition inflate_fast_spec6aF (RNG : footprint) : Prop :=
  inflate_fast_spec_atF s6a_segs LFIX6a DFIX6a ROD6a_LO ROD6a_HI IMG6a_TOP A6a_INFLATE_FAST RNG.
End FXG.
