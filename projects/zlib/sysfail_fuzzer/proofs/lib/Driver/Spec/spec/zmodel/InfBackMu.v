(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope bool_scope.

 
Definition back_pend (b : @bst ZArmsGen.ib_inst ZArmsGen.ib_outst) : Z :=
  if fst (b_i b) then 0 else zlength (snd (b_i b)).

Definition back_mu (b : @bst ZArmsGen.ib_inst ZArmsGen.ib_outst) : Z :=
  2 * (8 * (ir_have (w_r (b_w b)) + back_pend b) + ir_bits (w_r (b_w b)))
  + (if (is_mode (w_s (b_w b)) =? DONE) || (is_mode (w_s (b_w b)) =? BAD) then 0 else 1).

Definition bk_finv (b : @bst ZArmsGen.ib_inst ZArmsGen.ib_outst) : Prop :=
  let w := b_w b in let s := w_s w in let r := w_r w in
  0 <= ir_have r /\ ir_have r + back_pend b < 2 ^ 31
  /\ 0 <= ir_bits r < 64 /\ 0 <= ir_hold r < 2 ^ ir_bits r
  /\ 0 <= ir_next r /\ (forall j, 0 <= j < ir_next r + ir_have r -> 0 <= arr_get (ic_input (w_c w)) j < 256)
  /\ (forall j, 0 <= arr_get (arr_of_list (snd (b_i b))) j < 256)
  /\ (is_mode s = TYPE \/ is_mode s = STORED \/ is_mode s = TABLE \/ is_mode s = LEN \/ is_mode s = DONE
      \/ is_mode s = BAD)
  /\ (is_mode s = LEN -> tables_ok s = true)
  /\ arr_len (is_lens s) = 320 /\ arr_len (is_work s) = 288 /\ arr_len (is_codes s) = 1444
  /\ ARRB (is_lens s) (is_work s) (is_codes s)
   
  /\ is_sane s <> 0
  /\ 0 < is_wsize s < 2 ^ 32
  /\ 0 <= is_whave s <= is_wsize s /\ 0 <= is_wnext s <= is_wsize s
  /\ 0 <= ir_put r /\ 0 <= ir_left r /\ ir_put r + ir_left r = is_wsize s
   
  /\ (is_mode s <> BAD -> ir_bits r < 8)
  /\ (is_mode s = LEN -> tables_rep s).
