(* U twin of            (pc-inflate           , P5 of every size, added by                      ): as                's twins. *)
(** * R2.ZHist — layer 2 of S2: a big call against the next big call (pc-inflate,           ; Z1's S2)

    DEFINITIONS (r0).  After call k leaves (starved), two big calls cover the rest of the stream:
    - [u]: the big call from call k's start, run in place: call k's [b] output bytes sit at the front of its output
      buffer, and its input buffer still holds the [a] bytes call k consumed;
    - [y]: the big call from call k+1's start: the exit moved call k's output into the window (and the check / total),
      and its buffers start after call k's.
    [RelH a b y u] relates them at a trip boundary; layer 2 shows dispatch keeps it, trip for trip.

    The fields the exit changes, and the saved hold / bits (dead inside a call), are the [patch] fields:
    window, window_blk, wsize, whave, wnext, check, total, hold, bits.  [w_s y = patch (w_s u) (w_s y)] says every
    other field is [u]'s; a [gs] continuation that reads no patch field then sees the same state on both sides by
    [reflexivity]. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMore.
Import ListNotations.
Local Open Scope Z_scope.

(** [s] with the nine exit fields taken from [t]. *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition patch (s t : inflate_state) : inflate_state :=
  iset_bits (iset_hold (iset_total (iset_check (iset_wnext (iset_whave (iset_wsize (iset_window_blk
    (iset_window s (is_window t)) (is_window_blk t)) (is_wsize t)) (is_whave t)) (is_wnext t)) (is_check t))
    (is_total t)) (is_hold t)) (is_bits t).

Lemma patch_self : forall s, patch s s = s.
Proof. intros s. destruct s. reflexivity. Qed.

(** The byte [d] back from the window's write position ([1 <= d <= whave]). *)
Definition winbyte (s : inflate_state) (d : Z) : Z :=
  arr_get (is_window s) (if is_wnext s <? d then is_wsize s - (d - is_wnext s) else is_wnext s - d).

(** The history byte [d] back from [u]'s call start, as [y] must hold it: call k's output first, then [u]'s
    window. *)
Definition hbyte (b : Z) (u : iw) (d : Z) : Z :=
  if d <=? b then arr_get (ic_outbuf (w_c u)) (b - d) else winbyte (w_s u) (d - b).

(** Layer 2's relation, before CHECK has run (the check and total of [y] already include call k's output). *)
Record RelH (a b : Z) (y u : iw) : Prop := mkRelH {
  rh_s : w_s y = patch (w_s u) (w_s y);
  rh_next : ir_next (w_r y) = ir_next (w_r u) - a;
  rh_have : ir_have (w_r y) = ir_have (w_r u);
  rh_put : ir_put (w_r y) = ir_put (w_r u) - b;
  rh_left : ir_left (w_r y) = ir_left (w_r u);
  rh_hold : ir_hold (w_r y) = ir_hold (w_r u);
  rh_bits : ir_bits (w_r y) = ir_bits (w_r u);
  rh_in : ir_in (w_r y) = ir_in (w_r u) - a;
  rh_out : ir_out (w_r y) = ir_out (w_r u) - b;
  rh_ret : ir_ret (w_r y) = ir_ret (w_r u);
  rh_input : forall i, 0 <= i < ir_next (w_r y) + ir_have (w_r y) ->
               arr_get (ic_input (w_c y)) i = arr_get (ic_input (w_c u)) (i + a);
  rh_outbuf : forall j, 0 <= j -> arr_get (ic_outbuf (w_c y)) j = arr_get (ic_outbuf (w_c u)) (j + b);
  rh_olen : arr_len (ic_outbuf (w_c y)) = arr_len (ic_outbuf (w_c u)) - b;
  rh_msg : ic_msg (w_c y) = ic_msg (w_c u);
  rh_whave : is_whave (w_s y) = Z.min (is_wsize (w_s y)) (is_whave (w_s u) + b);
  rh_win : forall d, 1 <= d <= is_whave (w_s y) -> winbyte (w_s y) d = hbyte b u d;
  rh_check : is_check (w_s y) = (if negb (Z.land (is_wrap (w_s u)) 4 =? 0) && negb (b =? 0)
                                 then UPDATE_CHECK_bytes (w_s u) (is_check (w_s u))
                                        (arr_slice (ic_outbuf (w_c u)) 0 b)
                                 else is_check (w_s u));
  rh_total : is_total (w_s y) = wrap64 (is_total (w_s u) + b);
  rh_tout : ic_total_out (w_c y) = wrap64 (ic_total_out (w_c u) + b);
  rh_a : 0 <= a;
  rh_b : 0 <= b <= ir_put (w_r u);
  rh_nh : 0 <= ir_next (w_r y) /\ 0 <= ir_have (w_r y) < rt_bud /\ 0 <= ir_left (w_r y)
}.

End RtBudS.
