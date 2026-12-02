(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate InflInvC to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/zspec/zmodel/InflateInvLoop.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState InflateArms Inflate InflateInv InflateGarb.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Export InflateInvC.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

 
Notation IPAD := 4%Z (only parsing).

Lemma arr_len_pad4 : forall a, arr_len (arr_pad4 a) = arr_len a + IPAD.
Proof. reflexivity. Qed.
Lemma arr_get_pad4 : forall a i, arr_get (arr_pad4 a) i = arr_get a (i - IPAD).
Proof. intros a i. unfold arr_pad4. rewrite arr_get_init. reflexivity. Qed.

 
Lemma pinvc_pinv0 : forall NI NO WN TOT0 w, pinvc NI NO WN TOT0 w <-> pinv0 NI NO WN TOT0 w /\ bcnt w.
Proof. intros NI NO WN TOT0 w. unfold pinvc, pinv0. tauto. Qed.

Lemma mrank_rangec : forall m, 0 <= mrank m <= 7.
Proof. intros m. unfold mrank. repeat match goal with |- context [if ?c then _ else _] => destruct c end; lia. Qed.

Lemma PHI_nonnegc : forall NI NO WN TOT0 w, pinvc NI NO WN TOT0 w -> 0 <= PHI w.
Proof.
  intros NI NO WN TOT0 [s c r] (_ & LR & _). apply LRNGq_R in LR. unfold RINV in LR. unfold PHI. cbn [w_r w_s].
  pose proof (mrank_rangec (is_mode s)). lia.
Qed.

Lemma PHI_fuelc : forall NI NO WN TOT0 w, pinvc NI NO WN TOT0 w -> PHI w < 64 * (ic_avail_in (w_c w) + ic_avail_out (w_c w) + 64).
Proof.
  intros NI NO WN TOT0 [s c r] (_ & LR & _ & _ & _ & KI & _). apply LRNGq_R in LR. unfold RINV in LR. unfold cinv in KI. cbn [w_s w_c w_r] in KI.
  destruct KI as (_ & _ & _ & _ & Hv & Hl). unfold PHI. cbn [w_r w_s w_c]. pose proof (mrank_rangec (is_mode s)). lia.
Qed.

 
Definition dispatch_okc_stmt : Prop :=
  forall (iv : ivariant) (flush NI NO WN TOT0 : Z), 0 <= NI < 2 ^ 32 -> 0 <= NO < 2 ^ 32 ->
    forall w, pinvc NI NO WN TOT0 w -> gok iv flush w = true /\ apostc NI NO WN TOT0 w (dispatch iv flush w).
