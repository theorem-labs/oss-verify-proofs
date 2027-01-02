(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbMem6a.
Local Open Scope Z_scope.
Lemma tb_land_wrap32_ones : forall x k, 0 <= x -> 0 <= k <= 32 -> Z.land (wrap32 x) (Z.ones k) = x mod 2 ^ k.
Proof.
  intros x k Hx Hk. unfold wrap32.
  replace 4294967295 with (Z.ones 32) by reflexivity.
  rewrite <- Z.land_assoc, (Z.land_comm (Z.ones 32)), (Z.land_ones (Z.ones k) 32) by lia.
  rewrite Z.mod_small.
  - apply Z.land_ones. lia.
  - rewrite Z.ones_equiv. pose proof (Z.pow_le_mono_r 2 k 32 ltac:(lia) ltac:(lia)).
    pose proof (Z.pow_pos_nonneg 2 k ltac:(lia) ltac:(lia)). lia.
Qed.
Lemma tb_needbits3_noop : forall w : iw, 3 <= ir_bits (w_r w) -> NEEDBITS 3 w = ARun tt w.
Proof.
  intros w Hb. unfold NEEDBITS. cbn [NEEDBITS_k]. cbv beta iota delta [abind gr aret].
  destruct (Z.ltb_spec (ir_bits (w_r w)) 3) as [B|B]; [lia|]. reflexivity.
Qed.
Lemma tb_pullbyte_run : forall w : iw, ir_have (w_r w) <> 0 -> PULLBYTE w = ARun tt (pull1 w).
Proof.
  intros w Hh. unfold PULLBYTE. cbv zeta. destruct (Z.eqb_spec (ir_have (w_r w)) 0) as [E|E]; [contradiction|].
  reflexivity.
Qed.
Lemma tb_needbits3_pull : forall w : iw, 0 <= ir_bits (w_r w) < 3 -> ir_have (w_r w) <> 0 ->
  NEEDBITS 3 w = ARun tt (pull1 w).
Proof.
  intros w Hb Hh. unfold NEEDBITS. cbn [NEEDBITS_k]. cbv beta iota delta [abind gr aret].
  destruct (Z.ltb_spec (ir_bits (w_r w)) 3) as [B|B]; [|lia]. cbv beta iota.
  rewrite (tb_pullbyte_run w Hh). cbv beta iota.
  assert (B8 : ir_bits (w_r (pull1 w)) = ir_bits (w_r w) + 8)
    by (unfold pull1; cbn [w_r wset_r ir_bits]; apply wrap32_id; lia).
  destruct (Z.ltb_spec (ir_bits (w_r (pull1 w))) 3) as [B'|B']; [lia|]. reflexivity.
Qed.
Lemma tb_needbits3_leave : forall w : iw, 0 <= ir_bits (w_r w) < 3 -> ir_have (w_r w) = 0 ->
  NEEDBITS 3 w = ALeave w.
Proof.
  intros w Hb Hh. unfold NEEDBITS. cbn [NEEDBITS_k]. cbv beta iota delta [abind gr aret].
  destruct (Z.ltb_spec (ir_bits (w_r w)) 3) as [B|B]; [|lia]. cbv beta iota.
  unfold PULLBYTE at 1. cbv zeta. rewrite Hh. reflexivity.
Qed.
