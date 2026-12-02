(*            (shared C5               , rules               ):                           ,                 11-15 text                    (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        IfSpeca.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(*         (ASan (B) re-walk,           ;                    ): the ASan twin of               frame 240, and
   inflate_fast_spec_at takes the ASan premises (                ): shbase_ok; shz0 over the inflate_state block
   (S, 7160) and the z_stream (ZP, 112); shz over the input, output and window arrays; shz0 over the fixed code
   tables (lenfix 2048, distfix 128 bytes: globals; lencode / distcode may point there); DUA/LayoutA.amem_rng for
   every range read or written (                  the frame, the z_stream, the state, the buffers, the tables),
   so that shadow_apart separates each shadow read from each client write.
   strm->msg (                 item 2, g-residue's refinement): no MSGA map. The pre says nothing about the
   incoming msg; the post gives the bytes unchanged when the model message is unchanged, otherwise a stored p with
   J6A/MsgA.msgA_ok (ic_msg c') p. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout InffastModel InffastSafe.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InffastCtxa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import MsgA.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
Definition if_kept : list reg := [3; 4; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv.

(* [comment removed for export] *)
Definition FPOST (segs : list Segment) (LFX DFX : Z)
           (mem : word -> option byte) (sp : Z) (c : icall) (r : iregs) (ZP S I0 P0 WB : Z)
           (m' : word -> option byte) (w' : iw) : Prop :=
  let ON := arr_len (ic_outbuf c) in
  let c' := w_c w' in let s' := w_s w' in
  w_r w' = r /\ ic_input c' = ic_input c
  /\ (ic_total_in c' = ic_total_in c /\ ic_total_out c' = ic_total_out c /\ ic_adler c' = ic_adler c /\ ic_data_type c' = ic_data_type c)
  /\ arr_len (ic_outbuf c') = ON /\ (forall i, 0 <= i < ON -> 0 <= arr_get (ic_outbuf c') i < 256)
  /\ cells segs m' P0 1 1 ON (arr_get (ic_outbuf c'))
  /\ cell segs m' (ZP + 0) 8 (I0 + ic_next_in c') /\ cell segs m' (ZP + 8) 4 (ic_avail_in c')
  /\ cell segs m' (ZP + 24) 8 (P0 + ic_next_out c') /\ cell segs m' (ZP + 32) 4 (ic_avail_out c')
  /\ isl_scalars segs LFX DFX m' S (ISP ZP WB) s'
  /\ ((ic_msg c' = ic_msg c /\ (forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> m' x = mem x))
      \/ (exists p, cell segs m' (ZP + 48) 8 p /\ msgA_ok (ic_msg c') p))
  /\ agree_out (FFall sp P0 ON ZP S) mem m' /\ (forall x, mem x <> None -> m' x <> None)
  /\ 0 <= ic_next_in c' <= arr_len (ic_input c) /\ 0 <= ic_next_out c' <= ON
  /\ 0 <= is_hold s' < 2 ^ is_bits s' /\ 0 <= is_bits s' < 8.

(* [comment removed for export] *)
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
