(*            (shared C5               , rules               ):                            ,                 11-15 text                     (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 6ab4e43353d019b16290b3299a24c6dd *)
(*         (          ,          ): the STATEMENT of ASan inflate_fast's contract in NORMAL mode in the footprint form,
   for inflate()'s fast path: J6A/IfSpeca.inflate_fast_spec_at word for word (the precondition iff_pre, the ASan
   premises, FPOST), with the run as `mstepsF segs RNG` and the footprint premises of J6BA/IfBkSpec6a (g-residue's
   back-mode contract) plus the window's: rng over each range the call touches (the frame, the z_stream, the state,
   the input, the output, the window, the fixed tables, the image) and over each range's shadow in the layer's form
   (DUA/ShadowA's shadow_of / nshz, as IfBkSpec6a.rng_sh states it). The window's four facts (shz, amem_rng, rng and
   its shadow's rng) are asked only for a non-empty window (                , g-residue         inflate() calls
   inflate_fast before it allocates a window, with WB = 0 and an empty window). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout InffastModel InffastSafe.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.   (*     (         ): the image range below *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InffastCtxa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import MsgA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import IfSpeca. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import IfSpec6a.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(** IfSpeca.inflate_fast_spec_at in the footprint form *)
Definition inflate_fast_spec_atF (segs : list Segment) (LFX DFX RLO RHI WLO ENTRY : Z) (RNG : footprint) : Prop :=
  forall (mem : word -> option byte) (sp : Z) (ra : word) (s : inflate_state) (c : icall) (r : iregs)
         (ZP S I0 P0 WB : Z) (regs : bvmap 5 word),
    iff_pre segs LFX DFX RLO RHI WLO mem sp ra s c r ZP S I0 P0 WB ->
    shbase_ok segs mem -> shz0 segs mem S 7176 -> shz0 segs mem ZP 112 ->
    shz segs mem I0 (arr_len (ic_input c)) -> shz segs mem P0 (arr_len (ic_outbuf c)) ->
    (0 < arr_len (is_window s) -> shz segs mem WB (arr_len (is_window s))) ->
    shz0 segs mem LFX 2048 -> shz0 segs mem DFX 128 ->
    amem_rng sp 240 -> amem_rng ZP 112 -> amem_rng S 7176 -> amem_rng I0 (arr_len (ic_input c)) ->
    amem_rng P0 (arr_len (ic_outbuf c)) -> (0 < arr_len (is_window s) -> amem_rng WB (arr_len (is_window s))) ->
    amem_rng LFX 2048 -> amem_rng DFX 128 ->
    rng RNG sp 240 -> rng RNG ZP 112 -> rng RNG S 7176 -> rng RNG I0 (arr_len (ic_input c)) ->
    rng RNG P0 (arr_len (ic_outbuf c)) -> (0 < arr_len (is_window s) -> rng RNG WB (arr_len (is_window s))) ->
    rng RNG LFX 2048 -> rng RNG DFX 128 -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    rng RNG (shadow_of ZP) (Z.of_nat (nshz ZP 112)) -> rng RNG (shadow_of S) (Z.of_nat (nshz S 7176)) ->
    rng RNG (shadow_of I0) (Z.of_nat (nshz I0 (arr_len (ic_input c)))) ->
    rng RNG (shadow_of P0) (Z.of_nat (nshz P0 (arr_len (ic_outbuf c)))) ->
    (0 < arr_len (is_window s) -> rng RNG (shadow_of WB) (Z.of_nat (nshz WB (arr_len (is_window s))))) ->
    rng RNG (shadow_of LFX) (Z.of_nat (nshz LFX 2048)) -> rng RNG (shadow_of DFX) (Z.of_nat (nshz DFX 128)) ->
    0 <= ir_out r < 2 ^ 32 ->
    getr regs 1 = ra -> getr regs 2 = zw (sp + 240) -> getr regs 10 = zw ZP -> getr regs 11 = zw (ir_out r) ->
    ff_ok s c r = true ->
    exists R m',
      mstepsF segs RNG (mkst regs (zw ENTRY) mem (seg_rom segs)) (mkst R ra m' (seg_rom segs))
      /\ getr R 2 = zw (sp + 240)
      /\ (forall k : reg, In k if_kept -> getr R k = getr regs k)
      /\ FPOST segs LFX DFX mem sp c r ZP S I0 P0 WB m' (inflate_fast (mkW s c r)).

(** on the dsl ASan image, at inflate.c's fixed tables and IfSpec6a's read-only range *)
Definition inflate_fast_spec6aF (RNG : footprint) : Prop :=
  inflate_fast_spec_atF s6a_segs LFIX6a DFIX6a ROD6a_LO ROD6a_HI IMG6a_TOP A6a_INFLATE_FAST RNG.
End FXG.
