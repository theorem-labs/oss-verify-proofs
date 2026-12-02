(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Arr Step Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require DAUSImg.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsAUS := DAUSImg.psegsAUS.

 
Definition gz_blkA (m : mem) (p : Z) : Prop :=
  p mod 8 = 0 /\ shz0 psegsAUS m p 248 /\ amem_rng p 248.

 
Definition gz_fpA (RNG : footprint) (p : Z) : Prop :=
  rng RNG p 248 /\ rng RNG (shadow_of p) (Z.of_nat (nshz p 248)).

 
Lemma nshz_248 : forall p, 0 <= p -> p mod 8 = 0 -> nshz p 248 = 31%nat.
Proof.
  intros p H0 H8. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  replace ((p + 248 - 1) / 8 - p / 8 + 1) with 31 by (Z.div_mod_to_equations; lia). reflexivity.
Qed.

 
Lemma bytes_at_munch_out : forall segs W m m' A bs,
  bytes_at segs m A bs -> munch W m m' ->
  (forall i, (i < length bs)%nat -> outside W (A + Z.of_nat i)) ->
  bytes_at segs m' A bs.
Proof.
  intros segs W m m' A bs (H0 & H1 & H) HM HO. split; [exact H0|]. split; [exact H1|].
  intros i Hi. rewrite <- (H i Hi). unfold mrd.
  assert (E : m' (wa (A + Z.of_nat i)) = m (wa (A + Z.of_nat i))).
  { apply HM. rewrite wa_unsigned by lia. apply HO. exact Hi. }
  rewrite E. reflexivity.
Qed.

 
Lemma gz_blkA_munch : forall W m m' p, 0 <= p ->
  (forall x, SHB <= x < HIGHMEM_LO -> outside W x) ->
  gz_blkA m p -> munch W m m' -> gz_blkA m' p.
Proof.
  intros W m m' p HP HW (AL & SZ & RV) MU. split; [exact AL|]. split; [|exact RV].
  assert (HE : p + 248 <= 2 ^ 47) by (unfold amem_rng, SHB in RV; lia).
  unfold shz0, u8ro in *. eapply bytes_at_munch_out; [exact SZ | exact MU |].
  intros i Hi. rewrite repeat_length in Hi. apply HW. unfold nshz, shadow_of, SHB, HIGHMEM_LO in *.
  rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *. Z.div_mod_to_equations. lia.
Qed.

 
Definition gz_rbufU (g : GzStateS.gzst) : Prop := GzStateS.gz_size g = 0 -> GzStateS.gz_again g = 0.
