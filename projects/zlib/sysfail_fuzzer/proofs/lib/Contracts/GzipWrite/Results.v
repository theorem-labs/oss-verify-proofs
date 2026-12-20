(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipWrite Require Import Spec.
Local Open Scope Z_scope.

Lemma empty g src addr hooks env :
  model (write g 0 src) addr hooks env = Prog.MRet ((0, g), env).
Proof. reflexivity. Qed.

(* A direct write can retain a source pointer in next_in. The buffered
   path consumes the bytes without using their address. *)
Lemma buffered g n src addr other hooks :
  0 < n < GzStateS.gz_size g ->
  GzStateS.gz_skip g = 0 ->
  model (write g n src) addr hooks = model (write g n src) other hooks.
Proof.
  intros Small Skip.
  unfold model, GzWrite_m.gz_write_m. cbn [length source handle].
  rewrite (proj2 (Z.eqb_neq n 0) ltac:(lia)),
    (proj2 (Z.eqb_neq (GzStateS.gz_size g) 0) ltac:(lia)).
  cbv beta iota zeta delta [ZIface.sbind ZIface.sret Prog.mbind Z.eqb fst snd].
  rewrite Skip. cbv beta iota zeta delta [Z.eqb fst snd Prog.mbind ZIface.sret].
  rewrite (proj2 (Z.ltb_lt n _) (proj2 Small)). reflexivity.
Qed.
