(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image Mem Cells.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.U Require Import Zlib_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require InitMem.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Lemma zh_any : forall m : mem, exists v1 v2 : word, rw_cells usegs m ZH_STATICS [C8 v1; C8 v2].
Proof.
  intros m.
  (* any n bytes of a writable image range, as they read in m *)
  assert (ANY : forall (A : Z) (n : nat),
            (forall i, (i < n)%nat -> seg_rom usegs (wa (A + Z.of_nat i)) <> None
                                     /\ wview usegs (fun _ => None) (wa (A + Z.of_nat i)) <> None) ->
            0 <= A -> A + Z.of_nat n <= 2 ^ 64 ->
            exists bs, length bs = n /\ rw_cells usegs m A [CB n bs]).
  { intros A n. revert A. induction n as [|n IH]; intros A OK HA HN.
    - exists []. split; [reflexivity|]. split; [split|].
      + cbn. split; [reflexivity | exact I].
      + unfold bytes_at. split; [exact HA|]. split; [exact HN|]. intros i Hi. cbn in Hi. lia.
      + split; [exact HA|]. split; [exact HN|]. intros i Hi. cbn in Hi. lia.
    - destruct (OK 0%nat ltac:(lia)) as [S0 W0]. rewrite Z.add_0_r in S0, W0.
      destruct (IH (A + 1)) as (bs & LB & RW).
      { intros i Hi. replace (A + 1 + Z.of_nat i) with (A + Z.of_nat (S i)) by lia. apply OK. lia. }
      { lia. }
      { lia. }
      assert (RB : exists b, mrd usegs m (wa A) = Some b).
      { unfold mrd. destruct (m (wa A)) as [b|]; [exists b; reflexivity|].
        destruct (seg_rom usegs (wa A)) as [b|]; [exists b; reflexivity | congruence]. }
      destruct RB as [b RB].
      assert (WB : wview usegs m (wa A) <> None).
      { unfold wview in *. destruct (m (wa A)); [discriminate | exact W0]. }
      exists (b :: bs). split; [cbn; lia|].
      destruct RW as [[_ BA] (_ & _ & WR)]. cbn [cells_bytes cbytes] in BA. rewrite app_nil_r in BA.
      destruct BA as (_ & _ & BA). cbn [cells_size csize] in WR. rewrite Nat.add_0_r in WR.
      split; [split|].
      + cbn [cells_wf cell_wf length]. split; [rewrite LB; reflexivity | exact I].
      + cbn [cells_bytes cbytes]. rewrite app_nil_r. split; [lia|]. split; [cbn [length]; lia|].
        intros [|i] Hi.
        * rewrite Z.add_0_r. exact RB.
        * cbn [nth_error length] in *. replace (A + Z.of_nat (S i)) with (A + 1 + Z.of_nat i) by lia. apply BA. lia.
      + cbn [cells_size csize]. rewrite Nat.add_0_r. split; [lia|]. split; [lia|].
        intros i Hi. destruct (Z.eq_dec i 0) as [->|NZ].
        * rewrite Z.add_0_r. exact WB.
        * replace (A + i) with (A + 1 + (i - 1)) by lia. apply WR. lia. }
  (* eight bytes are the doubleword they spell *)
  assert (RT : forall bs : list byte,
            Z_to_le_bytes (length bs) (bytes_le_to_Z bs) = bs /\ 0 <= bytes_le_to_Z bs < 2 ^ (8 * Z.of_nat (length bs))).
  { induction bs as [|b l [IH R]].
    - cbn. split; [reflexivity | lia].
    - pose proof (bv_unsigned_in_range 8 b) as BR. unfold bv_modulus in BR. change (Z.of_N 8) with 8 in BR.
      cbn [length Z_to_le_bytes bytes_le_to_Z].
      assert (LOR : Z.lor (bv_unsigned b) (Z.shiftl (bytes_le_to_Z l) 8) = bv_unsigned b + bytes_le_to_Z l * 2 ^ 8).
      { rewrite Z.shiftl_mul_pow2 by lia.
        assert (LAND : Z.land (bv_unsigned b) (bytes_le_to_Z l * 2 ^ 8) = 0).
        { apply Z.bits_inj'. intros k Hk. rewrite Z.land_spec, Z.bits_0, Z.mul_pow2_bits by lia.
          destruct (Z.ltb_spec k 8).
          - rewrite (Z.testbit_neg_r (bytes_le_to_Z l) (k - 8)) by lia. apply andb_false_r.
          - rewrite <- (Z.mod_small (bv_unsigned b) (2 ^ 8)) by lia. rewrite Z.mod_pow2_bits_high by lia.
            reflexivity. }
        rewrite <- Z.lxor_lor by exact LAND. rewrite <- Z.add_nocarry_lxor by exact LAND. reflexivity. }
      rewrite LOR. split.
      + f_equal.
        * apply bv_eq. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (Z.of_N 8) with 8.
          rewrite Z.mod_add by lia. apply Z.mod_small. exact BR.
        * rewrite Z.shiftr_div_pow2 by lia. rewrite Z.div_add by lia.
          rewrite Z.div_small by exact BR. rewrite Z.add_0_l. exact IH.
      + replace (8 * Z.of_nat (S (length l))) with (8 * Z.of_nat (length l) + 8) by lia.
        rewrite Z.pow_add_r by lia. change (2 ^ 8) with 256 in *. nia. }
  assert (LE8 : forall bs : list byte, length bs = 8%nat -> le8 (le_bytes_to_word bs) = bs).
  { intros bs L. destruct (RT bs) as [E R]. rewrite L in E, R.
    unfold le8, le_bytes_to_word, word_to_le_bytes. rewrite Z_to_bv_unsigned, bv_wrap_small; [exact E|].
    unfold bv_modulus. change (Z.of_N 64) with 64. change (8 * Z.of_nat 8) with 64 in R. exact R. }
  destruct (ANY ZH_STATICS 16%nat) as (bs & LB & RW).
  { intros i Hi. unfold ZH_STATICS.
    do 16 (destruct i as [|i]; [split; vm_compute; discriminate|]). lia. }
  { unfold ZH_STATICS. lia. }
  { unfold ZH_STATICS. cbn. lia. }
  exists (le_bytes_to_word (firstn 8 bs)), (le_bytes_to_word (skipn 8 bs)).
  apply (InitMem.rw_cells_recast usegs m ZH_STATICS [CB 16 bs]); [exact RW | cbn; tauto | | reflexivity].
  cbn [cells_bytes cbytes]. rewrite app_nil_r, !LE8 by (rewrite ?length_firstn, ?length_skipn; lia).
  rewrite app_nil_r. apply firstn_skipn.
Qed.
