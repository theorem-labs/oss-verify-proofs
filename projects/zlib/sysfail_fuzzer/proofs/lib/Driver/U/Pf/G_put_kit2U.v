(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Permutation Znumtheory.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Mem Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require G_gzrep_fieldsU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Lemma bytes_at_magree : forall (m m' : mem) (A : Z) (bs : list byte),
  bytes_at DUSImg.psegsUS m A bs -> magree DUSImg.psegsUS (fun a => A <= a < A + Z.of_nat (length bs)) m m' ->
  bytes_at DUSImg.psegsUS m' A bs.
Proof.
  intros m m' A bs HB MG. pose proof (bytes_at_bound _ _ _ _ HB) as BB.
  unfold bytes_at in HB |- *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  repeat split; try assumption.
  intros i Hi. match goal with H : forall i, _ -> _ = _ |- _ => rewrite <- (H i Hi) end.
  unfold mrd. destruct (MG (A + Z.of_nat i)) as (E & _); [lia | lia |]. rewrite E. reflexivity.
Qed.

Lemma gzfp_in_blks : forall (L : N -> option block) (p : Z) (g : gzst) (LB LBL : list block) (a : Z),
  blk_is L (gz_self g) p 248 -> gz_in_heap L g LBL -> gzfp L p g a -> GzCallP.gz_in_blks (LB ++ LBL) a.
Proof.
  intros L p g LB LBL a HBI HH [Ha | (b & k & Hb & Hns & Lb & Ra)].
  - destruct HBI as (ks & Lks & Aks & Sks).
    destruct HH as (_ & IN & _).
    destruct (IN (gz_self g)) as (kk & Lkk & Ikk); [unfold gz_blks; cbn; left; reflexivity |].
    rewrite Lks in Lkk. injection Lkk as <-.
    exists ks. split; [apply in_or_app; right; exact Ikk | lia].
  - destruct HH as (_ & IN & _).
    destruct (IN b Hb) as (kk & Lkk & Ikk). rewrite Lb in Lkk. injection Lkk as <-.
    exists k. split; [apply in_or_app; right; exact Ikk | exact Ra].
Qed.

Lemma wz_eqm : forall x y, x mod 2^64 = y mod 2^64 -> wz x = wz y.
Proof. intros x y E. rewrite <- (Z_to_bv_mod64 x), <- (Z_to_bv_mod64 y), E. reflexivity. Qed.

Lemma s64_mod : forall x, SysState.s64 x mod 2^64 = x mod 2^64.
Proof.
  intros x. unfold SysState.s64, SysState.m64. pose proof (Z.mod_pos_bound x (2^64) ltac:(lia)) as B.
  destruct (x mod 2^64 <? 2^63) eqn:E.
  - apply Z.mod_mod. lia.
  - replace (x mod 2^64 - 2^64) with (x mod 2^64 + (-1) * 2^64) by lia. rewrite Z.mod_add by lia. apply Z.mod_mod. lia.
Qed.

Lemma z8_eqm : forall x y, x mod 256 = y mod 256 -> Z_to_bv 8 x = Z_to_bv 8 y.
Proof.
  intros x y E. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 8) with 256. exact E.
Qed.

Lemma mod64_256 : forall c, (c mod 2^64) mod 256 = c mod 256.
Proof.
  intros c. symmetry. apply Zmod_div_mod; [lia | lia |]. exists (2^56). reflexivity.
Qed.

Lemma in_blk_rep : forall gz_defrep gz_infrep (m : mem) L p g b s,
  gzrep DUSImg.psegsUS gz_defrep gz_infrep m L p g -> gz_size g <> 0 -> gz_in g = Some (b, s) ->
  exists k, L b = Some k /\ Z.of_nat (length s) <= blk_size k /\ rw_cells DUSImg.psegsUS m (p + 48) [c8 (blk_addr k)].
Proof.
  intros gz_defrep gz_infrep m L p g b s H SZ IN.
  destruct H as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                 BI & RW & L1 & L2 & L3 & L4 & RG & REST & _).
  destruct REST as (_ & _ & _ & BUF & _).
  assert (BT : gz_bufs g = true) by (unfold gz_bufs; apply negb_true_iff, Z.eqb_neq; exact SZ).
  destruct (BUF BT) as (BIN & _). rewrite IN in BIN. destruct BIN as ((k & Lk & Ak & Sk) & _).
  exists k. split; [exact Lk |]. split; [exact Sk |].
  rewrite Ak. exact (G_gzrep_fieldsU.rw_cells_nth1 _ _ _ _ 9 _ RW eq_refl).
Qed.
