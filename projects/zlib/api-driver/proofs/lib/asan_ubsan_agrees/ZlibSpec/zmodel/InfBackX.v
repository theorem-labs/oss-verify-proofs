(** * spec/zmodel/InfBackX — what inflateBack's loop keeps besides [bk_finv] (       , E24b,           ).

    The machine walk's arms read these at every trip: the window (its size, its 32 KiB, its bytes at every index,
    which out() hands over;              ruled the every-index form       ), the current input array (exactly next + have long), in()'s staged bytes (their count), out()'s counters
    (kept below their caps while out() answers 0), whether in() has anything left (nothing, except on the first trip,
    when the z_stream held no input), [last] as one bit, the message (none until BAD), and [sane]. *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateInv
  InfBackMu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
Import ListNotations.
Local Open Scope Z_scope.

Definition bk_xinv (b : @bst ZArmsGen.ib_inst ZArmsGen.ib_outst) : Prop :=
  let w := b_w b in let s := w_s w in let r := w_r w in
  0 < is_wsize s <= 32768 /\ arr_len (is_window s) = 32768
  /\ (forall j, 0 <= arr_get (is_window s) j < 256)
  /\ arr_len (ic_input (w_c w)) = ir_next r + ir_have r
  /\ zlength (snd (b_i b)) < 2 ^ 31
  /\ 0 <= ZArmsGen.ibo_total (b_o b) <= DslZlib.IB_OUT_MAX
  /\ 0 <= ZArmsGen.ibo_calls (b_o b) <= ZArmsGen.ibo_total (b_o b)
  /\ 0 <= ZArmsGen.ibo_h (b_o b) < 2 ^ 64
  /\ (snd (ZArmsGen.ib_in (b_i b)) = []
      \/ (is_mode s = TYPE /\ ir_have r = 0 /\ ir_bits r = 0 /\ is_last s = 0))
  /\ (is_last s = 0 \/ is_last s = 1)
  /\ (is_mode s <> BAD -> ic_msg (w_c w) = MSG_NULL)
  /\ 0 <= is_sane s < 2 ^ 31
  (* r3 (          's E4,       ): out()'s stopped flag is a bit *)
  /\ (ZArmsGen.ibo_stopped (b_o b) = 0 \/ ZArmsGen.ibo_stopped (b_o b) = 1).

(** the statement asked (BK_EXTRA); cited as a Section hypothesis by the loop until proved *)
Definition back_step_xinv_stmt : Prop :=
  forall (b b' : @bst ZArmsGen.ib_inst ZArmsGen.ib_outst) (x : bool),
    bk_finv b -> bk_xinv b -> back_step ZArmsGen.ib_in ZArmsGen.ib_out b = BOk bool x b' -> bk_xinv b'.
