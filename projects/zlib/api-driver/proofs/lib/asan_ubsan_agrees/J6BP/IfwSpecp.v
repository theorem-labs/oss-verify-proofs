(*         (ZIB_P P-IFW): J6B/IfwSpec on P: FPOST_w with InffastCtx's FFall from J6S (P's frame), not J6U (            ). *)
(*            (E24b, IfBk6 r2): J6U/IfSpec's post FPOST with the state's scalar fields as IfwLayout.isl_scalars_w
   (state->strm and state->next free). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout InffastModel InffastSafe.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InffastCtx.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B Require Import IfwLayout.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Definition FPOST_w (segs : list Segment) (LFX DFX : Z) (MSGA : Z -> Z)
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
  /\ isl_scalars_w segs LFX DFX m' S WB s'
  /\ cell segs m' (ZP + 48) 8 (MSGA (ic_msg c'))
  /\ agree_out (FFall sp P0 ON ZP S) mem m' /\ (forall x, mem x <> None -> m' x <> None)
  /\ 0 <= ic_next_in c' <= arr_len (ic_input c) /\ 0 <= ic_next_out c' <= ON
  /\ 0 <= is_hold s' < 2 ^ is_bits s' /\ 0 <= is_bits s' < 8.
End FXG.
