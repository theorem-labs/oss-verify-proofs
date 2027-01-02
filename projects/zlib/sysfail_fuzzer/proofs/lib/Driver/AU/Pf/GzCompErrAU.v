(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzWKitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Lemma sxb_small : forall k, 0 <= k < 128 -> sxb (Z_to_bv 8 k) = Z_to_bv 64 k.
Proof.
  intros k Hk. unfold sxb. f_equal. unfold bv_signed. rewrite Z_to_bv_unsigned.
  unfold bv_wrap. change (bv_modulus 8) with 256. rewrite Z.mod_small by lia.
  apply bv_swrap_small. change (bv_half_modulus 8) with 128. lia.
Qed.

 
Lemma lts_land7_3 : forall x k, 0 <= x < 2 ^ 64 -> 1 <= k <= 7 -> x mod 8 + 3 < k ->
  bv_lts (Z_to_bv 64 (Z.land x 7 + 3)) (Z_to_bv 64 k) = true.
Proof.
  intros x k Hx Hk Hm. unfold bv_lts.
  assert (E : Z.land x 7 = x mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  rewrite E.
  assert (U1 : bv_unsigned (Z_to_bv 64 (x mod 8 + 3)) = x mod 8 + 3)
    by (rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with (2 ^ 64); apply Z.mod_small;
        Z.div_mod_to_equations; lia).
  assert (U2 : bv_unsigned (Z_to_bv 64 k) = k)
    by (rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with (2 ^ 64); apply Z.mod_small; lia).
  rewrite !PropExec.bv_signed_small by (rewrite ?U1, ?U2; Z.div_mod_to_equations; lia).
  rewrite U1, U2. apply Z.ltb_lt. lia.
Qed.

 
Lemma shz4_first : forall segs m q, 0 <= q -> shz segs m q 4 ->
  exists k, mrd segs m (wa (shadow_of q)) = Some (Z_to_bv 8 k) /\ (k = 0 \/ (1 <= k <= 7 /\ q mod 8 + 3 < k)).
Proof.
  intros segs m q Hq (r & Hr & Hu). destruct Hu as (_ & _ & Hu).
  assert (Hil : (0 < length (shz_bytes q 4 r))%nat) by (unfold shz_bytes; rewrite length_app; cbn [length]; lia).
  specialize (Hu 0%nat Hil). change (Z.of_nat 0) with 0 in Hu. rewrite Z.add_0_r in Hu.
  unfold shz_bytes in Hu.
  destruct (Nat.pred (nshz q 4)) as [|n] eqn:E.
  - cbn in Hu. exists r. split; [exact Hu|].
    destruct Hr as [->|(R1 & R2)]; [left; reflexivity|right; split; [exact R1|]].
    unfold nshz in E. rewrite !Z.shiftr_div_pow2 in E by lia. change (2 ^ 3) with 8 in E.
    Z.div_mod_to_equations. lia.
  - cbn in Hu. exists 0. split; [exact Hu| left; reflexivity].
Qed.

 
Lemma shz4_first_u8ro : forall segs m q, 0 <= q -> shz segs m q 4 ->
  exists k, u8ro segs m (shadow_of q) [Z_to_bv 8 k] /\ (k = 0 \/ (1 <= k <= 7 /\ q mod 8 + 3 < k)).
Proof.
  intros segs m q Hq SZ. destruct (shz4_first segs m q Hq SZ) as (k & RD & OK).
  destruct SZ as (r & _ & (B0 & B1 & _)).
  assert (Hil : 1 <= Z.of_nat (length (shz_bytes q 4 r))) by (unfold shz_bytes; rewrite length_app; cbn [length]; lia).
  exists k. split; [| exact OK].
  split; [exact B0|]. split; [cbn [length]; lia|].
  intros i Hi. destruct i as [|i]; [| cbn [length] in Hi; lia].
  change (Z.of_nat 0) with 0. rewrite Z.add_0_r. exact RD.
Qed.

 
Ltac errno_rd H :=
  lazymatch type of H with u8ro ?segs ?mc ?B (?b :: nil) =>
    let RD := fresh "RDQ" in
    pose proof (u8ro_read segs mc B (b :: nil) 0 b (wa (B + 0)) H eq_refl ltac:(lia) eq_refl) as RD;
    rewrite Z.add_0_r in RD
  end.

 
#[local] Abbreviation P31 := (ltac:(let v := eval vm_compute in (2 ^ 31) in exact v)) (only parsing).
#[local] Abbreviation M31 := (ltac:(let v := eval vm_compute in (2 ^ 31 - 1) in exact v)) (only parsing).
Lemma land_bit31 : forall w, 0 <= w < 2 ^ 31 -> Z.land w P31 = 0.
Proof.
  intros w H. let v := eval vm_compute in (2 ^ 31) in change v with (2 ^ 31).
  apply Z.bits_inj'. intros k Hk. rewrite Z.land_spec, Z.bits_0, Z.pow2_bits_eqb by lia.
  destruct (Z.eqb_spec 31 k) as [<- | NE]; [| apply andb_false_r].
  rewrite andb_true_r. destruct (Z.eq_dec w 0) as [-> | W0]; [apply Z.bits_0|].
  apply Z.bits_above_log2; [lia|]. apply Z.log2_lt_pow2; lia.
Qed.
Lemma land_mask31 : forall w, 0 <= w < 2 ^ 31 -> Z.land w M31 = w.
Proof.
  intros w H. let v := eval vm_compute in (2 ^ 31 - 1) in change v with (Z.ones 31).
  rewrite Z.land_ones by lia. apply Z.mod_small. lia.
Qed.

 
Lemma land3_mod4 : forall x, 0 <= x -> x mod 4 = 0 -> Z.land x 3 = 0.
Proof. intros x H0 H4. change 3 with (Z.ones 2). rewrite Z.land_ones by lia. exact H4. Qed.
