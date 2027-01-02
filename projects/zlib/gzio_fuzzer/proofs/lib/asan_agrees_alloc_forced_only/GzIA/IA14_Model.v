(* SPDX-License-Identifier: MIT *)
(** IRealS's inflateInit2 handle, field by field (for GzIA/IA_Bridge's 1.4
    [iinit2_specA_ok14]).  [ia14_init31_tin]: the handle's
    total_in / total_out are 0.  Kept off the bridge's import list (spec.zmodel's ZIface would shadow Z.ZIface). *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.zspec.zmodel Require Import Prog ZIface InflateState Inflate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzI Require IRealS.
Local Open Scope Z_scope.

Lemma ia14_init31_tin : forall {ptr} (p : ptr) j,
  IRealS.i_tin (let '(s, z) := IRealS.init31 j in IRealS.mkIState s z p None) = 0
  /\ IRealS.i_tout (let '(s, z) := IRealS.init31 j in IRealS.mkIState s z p None) = 0.
Proof.
  intros ptr p j. unfold IRealS.init31, IRealS.i_tin, IRealS.i_tout.
  unfold inflateReset. rewrite (IRealS.init31_pre_check j). unfold inflateResetKeep.
  match goal with |- context [if inflateStateCheck ?y then _ else _] =>
    replace (inflateStateCheck y) with false by (symmetry; exact (IRealS.init31_pre_check j)) end.
  cbn. split; reflexivity.
Qed.

(** The handle's block and window: the block [p], no window. *)
Lemma ia14_init31_sw : forall {ptr} (p : ptr) j,
  IRealS.ii_s (let '(s, z) := IRealS.init31 j in IRealS.mkIState s z p None) = p
  /\ IRealS.ii_w (let '(s, z) := IRealS.init31 j in IRealS.mkIState s z p None) = None.
Proof. intros ptr p j. destruct (IRealS.init31 j). split; reflexivity. Qed.

(** IRealS's state block is 1.4's 7176 bytes (the binary's zcalloc(opaque, 1, 7176)). *)
Lemma ia14_sizeof : SIZEOF_inflate_state = 7176.
Proof. reflexivity. Qed.
