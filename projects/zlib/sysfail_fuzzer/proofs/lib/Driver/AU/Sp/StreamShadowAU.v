(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Arr Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a.
Local Open Scope Z_scope.
Lemma shz0_sub : forall (m : word -> option byte) P len P' len',
  shz0 s6a_segs m P len -> 0 <= P -> P <= P' -> P' + len' <= P + len -> 0 < len' ->
  shz0 s6a_segs m P' len'.
Proof.
  intros m P len P' len' H HP H1 H2 Hl. unfold shz0, Arr.u8ro in *. destruct H as (H0 & Hb & H).
  rewrite repeat_length in Hb, H.
  assert (NE : forall a l, 0 <= a -> 0 < l -> Z.of_nat (nshz a l) = (a + l - 1) / 8 - a / 8 + 1).
  { intros a l Ha Hl'. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). reflexivity. }
  pose proof (NE P' len' ltac:(lia) Hl) as N'. pose proof (NE P len ltac:(lia) ltac:(lia)) as N.
  unfold shadow_of in *. rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
  split; [Z.div_mod_to_equations; lia|]. split; [rewrite repeat_length; Z.div_mod_to_equations; lia|].
  intros i Hi. rewrite repeat_length in Hi. rewrite nth_error_repeat by exact Hi.
  set (j := P' / 8 + Z.of_nat i - P / 8).
  assert (Hj0 : 0 <= j) by (subst j; Z.div_mod_to_equations; lia).
  assert (HjN : (Z.to_nat j < nshz P len)%nat) by (subst j; Z.div_mod_to_equations; lia).
  specialize (H (Z.to_nat j) HjN). rewrite nth_error_repeat in H by exact HjN.
  replace (P / 8 + SHB + Z.of_nat (Z.to_nat j)) with (P' / 8 + SHB + Z.of_nat i) in H by (subst j; lia).
  exact H.
Qed.
