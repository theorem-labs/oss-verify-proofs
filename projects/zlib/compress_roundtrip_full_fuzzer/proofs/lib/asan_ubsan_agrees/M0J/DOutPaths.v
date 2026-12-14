(** * M0J.DOutPaths — (c): the two RT deflate PATH LEMMAS under OB_CALL, STATEMENTS ONLY (              ,           ,
      r0;                                  files these statements by md5 first,              proves them,               
      assembles OB_CALL from them and the bridge's pending capacity).

    Both are about ONE call of the RT model's [deflate] at a marker flush [fl] in 1..3 (Z_PARTIAL_FLUSH,
    Z_SYNC_FLUSH, Z_FULL_FLUSH: the flushes whose [D4dCall2.mbits] is not 0), from a state [t0] with room, and read
    M0J.DOutStmt's credit test [ob_cond fl t] (the next call may write a marker without consuming: rank of [fl] above
    [last_flush]'s, or unread input, or pending bytes).

    - [OB_PATH_B1]: with no credit, the call is deflate()'s duplicate-flush Z_BUF_ERROR: no bit is written and no
      credit appears.  (deflate.c:983-985: pending empty, no input, RANK flush <= RANK old_flush, flush not
      Z_FINISH.)
    - [OB_PATH_B2]: if the call keeps the work [rkC] and the phase [rkP] (so it wrote at most one marker,
      D4dCall2.CallOK) and leaves a credit, then it filled the room, or wrote at least 6 bytes, or it wrote no bit and
      the credit was already there.  (A credit is left by last_flush = -1, which deflate() sets only with no room
      left; by unread input, which D4dDrain3.call_fill ties to the room; or by pending bytes, which every
      flush_pending leaves only with no room left; with work and phase unchanged and at most 7 bits held, the
      compression function wrote nothing, D4dRank.RK.)

    - [OB_PATH_FCL] (r0,       ): a call keeps lookahead 0 at FINISH_STATE (OBud's r1 conjunct; the FINISH premise
      of D4dCall2.call_rank).

    Premises: what the assembly has at a harness call from M0's relation dm0 (DTinRT.rkI_GW_of, the bridge's
    em_core: at most 7 bits held, D4dCall2.rkSt from the status).
    r1 (      ,                     ask,                 ): OB_PATH_B2 and OB_PATH_FCL take g-residue's state fact
    [D4dDrain3.DR t0] as their first premise after the flush range (call_fill / call_keep run on it; without LW,
    B2 can be false).  The assembly has it from M0J.DDrRT.dr_of_rbi.  OB_PATH_B1 is unchanged.  Helper already built for the proofs:
    M0J.DLfFrame.dispatch_lf (dispatch never writes last_flush).
    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.BwStream plain_halts.Spec.PngModel.Deflate plain_halts.Spec.PngModel.Trees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.D4dRank.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_agrees.ZL2.D4dCall ubsan_agrees.ZL2.D4dCall2 ubsan_agrees.ZL2.D4dDrain3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DOutStmt.
Import ListNotations.
Local Open Scope Z_scope.

Definition OB_PATH_B1 : Prop :=
  forall (fl : Z) (t0 : DSt) (c : Z) (t1 : DSt),
    1 <= fl <= 3 -> 1 <= zs_availout (d_strm t0) -> d_status t0 <> FINISH_STATE ->
    ob_cond fl t0 = false ->
    deflate fl t0 = DfRet c t1 ->
    rkT t1 = rkT t0 /\ zlen (zs_out (d_strm t1)) = zlen (zs_out (d_strm t0)) /\ rkC t1 = rkC t0
    /\ D4dCall2.rkP t1 = D4dCall2.rkP t0 /\ ob_cond fl t1 = false.

Definition OB_PATH_B2 : Prop :=
  forall (fl : Z) (t0 : DSt) (c : Z) (t1 : DSt),
    1 <= fl <= 3 -> D4dDrain3.DR t0 -> 1 <= zs_availout (d_strm t0) ->
    rkI t0 -> D4dCall.GW t0 -> D4dCall2.rkSt t0 -> d_status t0 <> FINISH_STATE ->
    bw_valid (ts_bw (d_ts t0)) <= 7 ->
    deflate fl t0 = DfRet c t1 ->
    rkC t1 = rkC t0 -> D4dCall2.rkP t1 = D4dCall2.rkP t0 ->
    ob_cond fl t1 = true ->
    zs_availout (d_strm t1) = 0
    \/ zs_availout (d_strm t1) + 6 <= zs_availout (d_strm t0)
    \/ (rkT t1 = rkT t0 /\ ob_cond fl t0 = true).

(** [OB_PATH_FCL]: a call keeps "at FINISH_STATE the lookahead is 0" (OBud's r1 conjunct, D4dCall2.call_rank's
    premise): the status becomes FINISH_STATE only through a compression function's finish_started / finish_done
    (D4dDrain FnF: lookahead 0 there), and a call at FINISH_STATE runs no compression function. *)
Definition OB_PATH_FCL : Prop :=
  forall (fl : Z) (t0 : DSt) (c : Z) (t1 : DSt),
    0 <= fl <= 5 -> D4dDrain3.DR t0 -> 1 <= zs_availout (d_strm t0) ->
    rkI t0 -> D4dCall.GW t0 -> D4dCall2.rkSt t0 -> bw_valid (ts_bw (d_ts t0)) <= 7 ->
    (d_status t0 = FINISH_STATE -> fl = Z_FINISH /\ ls_lookahead (d_ls t0) = 0) ->
    deflate fl t0 = DfRet c t1 ->
    d_status t1 = FINISH_STATE -> ls_lookahead (d_ls t1) = 0.
