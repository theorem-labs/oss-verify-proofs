(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Lemma shr3_off : forall x k r, x mod 8 = 0 -> 0 <= x -> 0 <= k -> 0 <= r < 8 ->
  Z.shiftr (x + (8 * k + r)) 3 = Z.shiftr x 3 + k.
Proof.
  intros x k r Hm Hx Hk Hr. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

Lemma zeros_nth : forall (n : nat) i, (i < n)%nat -> nth_error (repeat (Z_to_bv 8 0) n) i = Some (Z_to_bv 8 0).
Proof. intros n i H. apply nth_error_repeat. exact H. Qed.

Lemma zx32_smallL : forall a, 0 <= a < 2 ^ 32 -> zx32 (wz a) = wz a.
Proof. intros a Ha. unfold zx32. rewrite unsigned_lit by lia. rewrite Z.mod_small by lia. reflexivity. Qed.

Lemma bv_lts_small64 : forall a b, 0 <= a < 2 ^ 63 -> 0 <= b < 2 ^ 63 ->
  bv_lts (wz a) (wz b) = (a <? b).
Proof.
  intros a b Ha Hb. unfold bv_lts. rewrite !zb_signed, !unsigned_lit by lia.
  destruct (Z.ltb_spec0 a (2 ^ 63)); destruct (Z.ltb_spec0 b (2 ^ 63)); lia.
Qed.

 
Lemma shadow_blk_apart : forall p, 0 < p -> amem_rng p 248 ->
  p + 248 <= Z.shiftr p 3 + SHB \/ Z.shiftr p 3 + SHB + 31 <= p.
Proof.
  intros p P0 RV. unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  Z.div_mod_to_equations. lia.
Qed.

 
Lemma shadow_blk_below : forall p x, 0 < p -> amem_rng p 248 -> HIGHMEM_LO <= x -> Z.shiftr p 3 + SHB + 31 <= x.
Proof.
  intros p x P0 RV HX. unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  Z.div_mod_to_equations. lia.
Qed.

Lemma shadow_blk_nonneg : forall p, 0 < p -> 0 <= Z.shiftr p 3 + SHB.
Proof. intros p P0. unfold SHB. rewrite Z.shiftr_div_pow2 by lia. Z.div_mod_to_equations. lia. Qed.

 
Ltac vsh x c SV ESV :=
  let k := eval vm_compute in (c / 8) in
  let r := eval vm_compute in (c mod 8) in
  replace (Z.shiftr (x + c) 3) with (Z.shiftr x 3 + k) by (rewrite <- (shr3_off x k r) by lia; reflexivity);
  replace (Z.shiftr x 3 + k + SHB) with (SV + k) by (unfold id in ESV; lia).

 
Ltac shz_rd H k :=
  lazymatch type of H with u8ro ?segs ?m ?B (repeat (Z_to_bv 8 0) ?n) =>
    let RD := fresh "RD" in
    pose proof (u8ro_read segs m B (repeat (Z_to_bv 8 0) n) k (Z_to_bv 8 0) (wa (B + k)) H
                  (zeros_nth n (Z.to_nat k) ltac:(lia)) ltac:(lia) eq_refl) as RD
  end.



Ltac gz_blk_open p P0 AL SZ RV FPS :=
  let N := fresh "N31" in
  pose proof (nshz_248 p ltac:(lia) AL) as N;
  unfold shz0 in SZ; rewrite N in SZ; unfold shadow_of in SZ;
  rewrite N in FPS; unfold shadow_of in FPS; change (Z.of_nat 31) with 31 in FPS;
  assert (PH : p + 248 <= 2 ^ 47) by (unfold amem_rng, SHB in RV; lia);
  assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity);
  pose proof (shadow_blk_nonneg p P0) as SV0;
  pose proof (shadow_blk_apart p P0 RV) as SVP.

 
Ltac gz_blk_close AL SZ RV ESV :=
  split; [exact AL | split; [ | exact RV]];
  unfold shz0, shadow_of;
  lazymatch goal with N : nshz _ 248 = 31%nat |- _ => rewrite N end;
  unfold id in ESV; rewrite <- ESV; exact SZ.
