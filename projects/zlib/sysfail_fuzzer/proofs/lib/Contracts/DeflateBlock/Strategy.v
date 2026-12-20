(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState DeflateLz DeflateBlk Deflate.
Local Open Scope Z_scope.

Section Choice.
Variables stored fast slow huff rle : deflate_state -> Z -> Prop.
Variable s : deflate_state.
Variable flush : Z.

Definition ready :=
  if ds_level s =? 0 then stored s flush
  else if ds_strategy s =? 2 then huff s flush
  else if ds_strategy s =? 3 then rle s flush
  else if ds_level s <=? 3 then fast s flush else slow s flush.

(* A caller discharges the safety premise of precisely the selected code.
   Only the last two cases read the level-indexed function pointer. *)
Theorem choose : ready ->
  let result := run_compress_func s flush in
  ((ds_level s =? 0) = true /\ stored s flush /\ result = deflate_stored s flush) \/
  ((ds_level s =? 0) = false /\
    (((ds_strategy s =? 2) = true /\ huff s flush /\ result = deflate_huff s flush) \/
     ((ds_strategy s =? 2) = false /\
       (((ds_strategy s =? 3) = true /\ rle s flush /\ result = deflate_rle s flush) \/
        ((ds_strategy s =? 3) = false /\
          (((ds_level s <=? 3) = true /\ fast s flush /\ result = deflate_fast s flush) \/
           ((ds_level s <=? 3) = false /\ slow s flush /\ result = deflate_slow s flush))))))).
Proof.
  unfold ready, run_compress_func, Z_HUFFMAN_ONLY, Z_RLE.
  destruct (ds_level s =? 0); intro Safe; [left; exact (conj eq_refl (conj Safe eq_refl))|].
  right. split; [reflexivity|].
  revert Safe. destruct (ds_strategy s =? 2); intro Safe; [left; exact (conj eq_refl (conj Safe eq_refl))|].
  right. split; [reflexivity|].
  revert Safe. destruct (ds_strategy s =? 3); intro Safe; [left; exact (conj eq_refl (conj Safe eq_refl))|].
  right. split; [reflexivity|].
  revert Safe. destruct (ds_level s <=? 3); intro Safe; [left|right]; exact (conj eq_refl (conj Safe eq_refl)).
Qed.
End Choice.
