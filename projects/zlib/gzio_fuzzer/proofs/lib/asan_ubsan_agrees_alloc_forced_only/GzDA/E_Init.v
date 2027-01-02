(* SPDX-License-Identifier: MIT *)
(** * GzDA.E_Init: piece E3 at deflateInit2: the budget [E_Pot.ebud] of the instance's fresh state is 23

    [GzW.DInstance.gd_init2_of] returns [GzW.DInit2c.dinitG2_of] (deflateReset's state at wrap 2 over the fresh
    bytes); its fields are those of [E_Reset.ebud_fresh]. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Deflate RefDeflSafeI5b.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW Require Import DInit2c.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDA Require Import E_Pot E_Reset.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(** E3, init: DINIT's [dbud d <= HB0] with [HB0 = 23] *)
Theorem dinit_E : forall G cs lv sg, ebud (dinitG2_of G cs lv sg) = 23.
Proof.
  intros G cs lv sg. apply ebud_fresh; reflexivity.
Qed.
