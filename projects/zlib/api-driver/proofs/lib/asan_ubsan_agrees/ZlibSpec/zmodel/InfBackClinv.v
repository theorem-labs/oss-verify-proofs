(** * spec/zmodel/InfBackClinv — the model invariant of inflateBack's CODELENS loop (       , E24b,           ).

    inflate's [sinv] clause at CODELENS ([InflateInv]), with the three array lengths and [ARRB]: the counts, the
    code-length code's table ([ctab_ok], [ctab_rep], [lenbits <= 7]) and the lengths read so far, each at most 15.
    back_table_am establishes it, codelens_body keeps it, and back_tables_am turns it into [tables_ok] at LEN. *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateInv.
Local Open Scope Z_scope.

Definition bk_clinv (s : inflate_state) : Prop :=
  257 <= is_nlen s <= 286 /\ 1 <= is_ndist s <= 30 /\ 0 <= is_have s <= is_nlen s + is_ndist s
  /\ ctab_ok s = true /\ ctab_rep s /\ 1 <= is_lenbits s <= 7
  /\ (forall i, 0 <= i < is_have s -> 0 <= arr_get (is_lens s) i <= 15)
  /\ arr_len (is_lens s) = 320 /\ arr_len (is_work s) = 288 /\ arr_len (is_codes s) = 1444
  /\ ARRB (is_lens s) (is_work s) (is_codes s).
