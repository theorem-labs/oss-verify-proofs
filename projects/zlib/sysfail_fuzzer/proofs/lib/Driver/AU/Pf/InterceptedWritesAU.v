(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Frame Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS TrampSysStmt2SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShzArithA.
Import ListNotations. Open Scope Z_scope.
Unset Lia Cache.



Lemma shadow_restored m m' sp k W :
  0<=bv_unsigned sp-k -> 0<k -> bv_unsigned sp<=2^47 ->
  stk_shz0 psegsAUS m (bv_unsigned sp) k -> stk_shz0 psegsAUS m' (bv_unsigned sp) k ->
  munch (TrampSysStmt2SAU.stk_shadow_ivlA sp k::W) m m' -> munch W m m'.
Proof.
  intros LO K HI Z0 Z1 MU x X. set (a:=bv_unsigned sp-k) in *.
  set (b:=shadow_of a) in *. set (n:=nshz a k) in *.
  destruct (Z_lt_ge_dec (bv_unsigned x) b) as [L|L].
  { apply MU. split;[change (~(b<=bv_unsigned x<b+Z.of_nat n));lia|exact X]. }
  destruct (Z_lt_ge_dec (bv_unsigned x) (b+Z.of_nat n)) as [H|H].
  2:{ apply MU. split;[change (~(b<=bv_unsigned x<b+Z.of_nat n));lia|exact X]. }
  assert (IM:AddrAUS.img_hi <= bv_unsigned x).
  { unfold b in L. rewrite ShzArithA.shadow_of_div in L. unfold SHB in L. assert (0<=a/8) by (apply Z.div_pos;lia);lia. }
  pose proof (DAUSImg.ref_mrd_overlay m x (or_intror IM)) as RO.
  pose proof (DAUSImg.ref_mrd_overlay m' x (or_intror IM)) as RO'.
  unfold stk_shz0,shz0,u8ro in Z0,Z1. fold a b n in Z0,Z1.
  destruct Z0 as (_ & _ & B0);destruct Z1 as (_ & _ & B1).
  set (j:=Z.to_nat (bv_unsigned x-b)).
  assert (J:(j<length (repeat (Z_to_bv 8 0) n))%nat) by (rewrite repeat_length;unfold j;lia).
  specialize (B0 j J);specialize (B1 j J).
  assert (ADDR:wa (b+Z.of_nat j)=x) by (unfold j;rewrite Z2Nat.id by lia;replace (b+(bv_unsigned x-b)) with (bv_unsigned x) by ring;apply Z_to_bv_bv_unsigned).
  rewrite ADDR,RO in B0. rewrite ADDR,RO' in B1. congruence.
Qed.
