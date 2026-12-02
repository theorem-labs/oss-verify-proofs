(* U twin of           (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2W.ZTW — the three traversal facts that change at every window (pc-inflate,           ; I4a). NEW.

    The interface between the assembly (ZS2n's TRAV, pc-inflate) and its producers (ZBridge, ZExit, ZTrav;
    g-residue,           s2). ZS2n's T_QH / T_exit / T_KEEP are these texts; Z5Close plugs the producers in by
    [exact], so a producer that states its theorem as [: T_QHw] (etc.) fits by construction.
    - [T_QHw]: R2's T_QH at a distance bound [D]: [JR D] for the window clause, [MOK D u] for MATCH's offset
      (GOk's [offset <= wsize] is [offset <= D <= wsize]);
    - [T_exitw]: R2's T_exit at [D], for every wbits in 0..15 with [D <= 2 ^ wbits] (ZExit.exit_T's text);
    - [T_KEEPw]: R2's T_KEEP for every wbits but 0 (wbits 0 is the one value a trip may change, at HEAD).
    Every other T_* of ZS2n is unchanged. *)

From Stdlib Require Import ZArith List Bool Lia Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateGarbBase.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateGarb.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvKit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvLoop.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvApi.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import HarnessFacts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.HarnessFactsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistDisp.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZWinD.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2W Require Import ZS2Defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHist.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistHC.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRestart6.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRun.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZS2e.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs5.
Import ListNotations.
Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition T_QHw : Prop := forall D NIy NOy WNy TOTy NIu NOu WNu TOTu a b y u,
  pinv NIy NOy WNy TOTy y -> pinv NIu NOu WNu TOTu u -> RelH a b y u -> JR D a b y u -> PHC y -> GZ y -> GZ u ->
  MOK D u -> is_mode (w_s y) <> LENGTH -> QH D a b y u.

Definition T_exitw : Prop := forall D NIs NOs WNs TOTs NIb NOb WNb TOTb dI dO Vm W V' ans s1 zr asked Lw zc1,
  0 <= NOb < 2 ^ 64 -> 0 <= NIb < rt_bud ->
  More dI dO Vm W -> pinv NIs NOs WNs TOTs Vm -> pinv NIb NOb WNb TOTb W ->
  dispatch ivar_slow Z_NO_FLUSH Vm = ALeave V' -> ir_ret (w_r V') = Z_OK ->
  is_mode (w_s V') <> DICTID -> is_mode (w_s V') <> DICT -> 0 <= is_wbits (w_s V') <= 15 ->
  D <= 2 ^ is_wbits (w_s V') ->
  inf_leave_p ans Z_NO_FLUSH V' = ((s1, zr), asked) -> is_mode s1 <> MEM ->
  ic_input (w_c W) = arr_of_list Lw ->
  zc_input zc1 = skipn (Z.to_nat (ir_next (w_r V'))) Lw ->
  zc_avail_out zc1 = arr_len (ic_outbuf (w_c W)) - ir_put (w_r V') ->
  zc_strm zc1 = zr_strm zr ->
  Z0 W ->
  let a := ir_next (w_r V') in let b := ir_put (w_r V') in
  let y1 := call_start s1 zc1 in
  let P := partner dI dO W V' in
  let P1 := if is_mode (w_s P) =? TYPE then wset_s P (iset_mode (w_s P) TYPEDO) else P in
  (ir_out (w_r V') - ir_left (w_r V') = b -> RelH a b y1 P1)
  /\ (ir_out (w_r V') = ir_left (w_r V') -> RelHC a b y1 P1)
  /\ (ir_out (w_r V') - ir_left (w_r V') = b -> JR D a b y1 P1).

Definition T_KEEPw : Prop := forall w, GZ w -> is_wbits (w_s w) <> 0 ->
  (forall w1, dispatch ivar_slow Z_NO_FLUSH w = ARun tt w1 -> KEEP w w1)
  /\ (forall w1, dispatch ivar_slow Z_NO_FLUSH w = ALeave w1 -> KEEP w w1).

End RtBudS.
