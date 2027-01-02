(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * R2.S1Main — S1: one fast trip equals the slow trips for its symbol (            ,           )

    The statement is R2/S1Fast.S1_stmt (r2, 731212c9).  The proof: the length decode on both machines ([PLD']),
    then by the leaf's class: a literal ([S1_lit]), the end of block ([S1_eob]), an invalid length code
    ([S1_badlen]), or a length base, whose extra bits and distance ([LB1], [LB2]) end in MATCH ([S1_match]). *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.InflateFast
  ubsan_halts.ZlibSpec.zmodel.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.R2.ZSem Core.R2.ZMore Core.R2.S1Fast
  Core.R2.S1Bits Core.R2.S1Copy Core.R2.S1Fwd Core.R2.S1Slow Core.R2.S1Arms Core.R2.S1Pre Core.R2.S1Len Core.R2.S1Lit
  Core.R2.S1Mat Core.R2.S1Mrun Core.R2.S1Ext Core.R2.S1Dist.
Local Open Scope Z_scope.

Theorem S1 : S1_stmt.
Proof.
  intros fl x s f v Tl Td Hx Hsane Hfr Hin Hout Hby Hpb.
  destruct (PLD' fl x s f v Tl Hx Hfr Hin Hby Hpb) as (f1 & e & g0 & w1 & Ft & P).
  rewrite Ft, dolen_S_eq.
  pose proof P as [_ _ _ _ _ _ _ [Lf _] _ _ _ _ _ _ _ _ _ _ _ _].
  pose proof (code_op_range e) as Ro.
  cbv beta iota in Lf. destruct Lf as [[L0|Lb]|[L16 L64]].
  - (* a literal *)
    replace (code_op e =? 0) with true by (symmetry; apply Z.eqb_eq; exact L0). cbv beta iota.
    exact (S1_lit fl x s f v f1 e g0 w1 Hx Hfr Hin Hout P L0).
  - (* a length base *)
    destruct (base_bits (code_op e) ltac:(lia)) as (B16 & B32 & B64 & B240 & B15 & B0).
    replace (code_op e =? 0) with false by (symmetry; apply Z.eqb_neq; exact B0).
    rewrite B16. cbv beta iota delta [negb Z.eqb].
    destruct (LB1 fl x s f v f1 e g0 w1 Hx Hfr Hin Hout Hby Hsane P Lb) as (wZ & D).
    exact (LB2 fl x s f v _ wZ Td D).
  - (* the bit-64 class: end of block or an invalid code *)
    destruct (inv_bits (code_op e) Ro L16 L64) as [N0 _].
    replace (code_op e =? 0) with false by (symmetry; apply Z.eqb_neq; exact N0).
    replace (negb (Z.land (code_op e) 16 =? 0)) with false by (rewrite L16; reflexivity).
    replace (Z.land (code_op e) 64 =? 0) with false by (symmetry; apply Z.eqb_neq; exact L64).
    cbv beta iota.
    destruct (Z.eqb_spec (Z.land (code_op e) 32) 0) as [E32|E32]; cbv beta iota delta [negb].
    + exact (S1_badlen fl x s f v f1 e g0 w1 Hx Hfr Hin Hout P N0 E32 L64).
    + exact (S1_eob fl x s f v f1 e g0 w1 Hx Hfr Hin Hout P N0 E32).
Qed.
