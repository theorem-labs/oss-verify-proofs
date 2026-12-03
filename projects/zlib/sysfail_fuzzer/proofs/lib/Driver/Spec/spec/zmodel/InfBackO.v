(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateInv. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.spec.zmodel Require Import InfBackMu. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.spec.zmodel Require Import InfBackX.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
Import ListNotations.
Local Open Scope Z_scope.

Definition bk_oinv (b : @bst ZArmsGen.ib_inst ZArmsGen.ib_outst) : Prop :=
  let w := b_w b in let s := w_s w in let r := w_r w in
  0 < is_wsize s <= 32768 /\ 0 <= ir_left r <= is_wsize s
  /\ (ir_left r < is_wsize s ->
      0 <= ZArmsGen.ibo_total (b_o b) <= DslZlib.IB_OUT_MAX
      /\ 0 <= ZArmsGen.ibo_calls (b_o b) <= ZArmsGen.ibo_total (b_o b))
  /\ 0 <= ZArmsGen.ibo_h (b_o b) < 2 ^ 64
  /\ (forall j, 0 <= arr_get (is_window s) j < 256)
  

  /\ arr_len (is_window s) = 32768
  /\ (ZArmsGen.ibo_stopped (b_o b) = 0 \/ ZArmsGen.ibo_stopped (b_o b) = 1)
  /\ (ir_left r = is_wsize s ->
      0 <= ZArmsGen.ibo_total (b_o b) <= DslZlib.IB_OUT_MAX + 32768 /\ 0 <= ZArmsGen.ibo_calls (b_o b) < 2 ^ 63)
  /\ - 2 ^ 31 <= ir_ret r < 2 ^ 31.

 
Definition back_step_oinv_stmt : Prop :=
  forall (b b' : @bst ZArmsGen.ib_inst ZArmsGen.ib_outst),
    bk_finv b -> bk_xinv b -> back_step ZArmsGen.ib_in ZArmsGen.ib_out b = BOut bool b' -> bk_oinv b'.
