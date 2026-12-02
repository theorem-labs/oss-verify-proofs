(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadRun GzRdOpsM GzPathS SysState.
Import ListNotations.
Open Scope Z_scope.

 
Lemma take1_rhinv : forall g, GzReadM.gz_rhinv g -> 0 < gz_have g -> GzReadM.gz_rhinv (GzRdOpsM.gz_take1 g).
Proof.
  intros g H Hh. unfold GzReadM.gz_rhinv in H |- *.
  destruct H as (Hm & Hhow & Hbuf & Hh0 & Hnx & Hrest).
  specialize (Hnx Hh).
  refine (conj Hm (conj Hhow (conj Hbuf (conj _ (conj _ Hrest))))).
  - change (0 <= gz_have g - 1). lia.
  - change (0 < gz_have g - 1 -> 0 <= gz_next g + 1 /\ gz_next g + 1 + (gz_have g - 1) <= 2 * gz_size g).
    intros _. lia.
Qed.

 
Lemma take1_rdW : forall g, GzReadRun.gz_rdW g -> GzReadRun.gz_rdW (GzRdOpsM.gz_take1 g).
Proof. intros g H. exact H. Qed.

Lemma take1_copy : forall g, (gz_how g = COPY -> gz_avail_in g = 0) ->
  gz_how (GzRdOpsM.gz_take1 g) = COPY -> gz_avail_in (GzRdOpsM.gz_take1 g) = 0.
Proof. intros g H. exact H. Qed.

 
Lemma take1_byte : forall g, GzReadM.gz_rhinv g -> gz_bytes_ok g -> 0 < gz_have g ->
  0 <= GzRdOpsM.gz_out_at g (gz_next g) < 256.
Proof.
  intros g H HB Hh. unfold GzRdOpsM.gz_out_at.
  destruct HB as (_ & _ & _ & HO).
  destruct (gz_out g) as [[bo oo]|]; [| lia].
  destruct (Nat.lt_ge_cases (Z.to_nat (gz_next g)) (length oo)) as [Hl|Hl].
  - rewrite Forall_forall in HO. apply HO. apply nth_In. exact Hl.
  - rewrite nth_overflow by exact Hl. lia.
Qed.

 
Lemma s64_id : forall x, -2^63 <= x < 2^63 -> SysState.s64 x = x.
Proof.
  intros x H. unfold SysState.s64, SysState.m64. destruct (Z.ltb_spec x 0) as [Hn|Hn].
  - replace (x mod 2 ^ 64) with (x + 2 ^ 64) by (apply Z.mod_unique with (q := -1); lia).
    destruct (Z.ltb_spec (x + 2 ^ 64) (2 ^ 63)); lia.
  - rewrite Z.mod_small by lia. destruct (Z.ltb_spec x (2 ^ 63)); lia.
Qed.

 
Lemma take1_pos : forall g, gz_ranges g -> 0 < gz_have g -> gz_pos (GzRdOpsM.gz_take1 g) = gz_pos g + 1.
Proof.
  intros g H Hh. change (SysState.s64 (gz_pos g + 1) = gz_pos g + 1).
  destruct H as (_ & Hps & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (Hsk & Hlo) & Hpb).
  unfold gz_s64, GZ_OFF_MAX in *. apply s64_id. lia.
Qed.

 
Lemma take1_ranges : forall g, gz_ranges g -> 0 < gz_have g -> gz_ranges (GzRdOpsM.gz_take1 g).
Proof.
  intros g H Hh. pose proof (take1_pos g H Hh) as EP.
  destruct H as (Hhv & Hps & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19
                 & H20 & H21 & Hb & (Hsk & Hlo) & Hpb).
  refine (conj _ (conj _ (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11 (conj H12
          (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 (conj H19 (conj H20 (conj H21 (conj Hb _)))))))))))))))))))))).
  - change (gz_u32 (gz_have g - 1)). unfold gz_u32 in *. lia.
  - rewrite EP. unfold gz_s64, GZ_OFF_MAX in *. lia.
  - unfold gz_posbound. rewrite EP.
    change (gz_have (GzRdOpsM.gz_take1 g)) with (gz_have g - 1).
    change (gz_skip (GzRdOpsM.gz_take1 g)) with (gz_skip g). lia.
Qed.
