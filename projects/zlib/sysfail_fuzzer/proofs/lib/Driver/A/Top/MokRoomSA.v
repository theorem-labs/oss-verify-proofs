(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl AsanCtrlProps AsanQTot.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Gap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import OwnA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokInvSA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.MokA Require HwFaA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokReqSA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokPrimSA.
Import ListNotations.
Open Scope Z_scope.

Definition ALLOC_CAP_A : Z := UWIN - 2 * K_USER_MAP - 64.
Definition H_A (c : Z) : Z := ALLOC_CAP_A / size_of_class c.
Definition CARVE_MAX_A : Z := fold_right Z.add 0 (map (HwFaA.cls_carve_max H_A) (map Z.of_nat (seq 1 31))) + 0x1000.
Definition PTR_MAX_A : Z := K_PTRARR_RESERVE.
Definition SEC_MAX_A : Z := MokReqSA.SEC_LIVE + 536870912.
Definition RMAP_MAX_A : Z := MokReqSA.RQ_MAX + 12296.
Definition NMAX_A : nat := MokPrimSA.NMAX_SA.
Definition LIM_A : Z := 0x8000000000.

Lemma CARVE_MAX_A_val : CARVE_MAX_A = 33826206752.
Proof. vm_compute. reflexivity. Qed.

Lemma sum_le : forall (f g : Z -> Z) l, (forall c, In c l -> f c <= g c) ->
  fold_right Z.add 0 (map f l) <= fold_right Z.add 0 (map g l).
Proof.
  intros f g l; induction l as [|c l IH]; intros H; cbn [map fold_right]; [lia|].
  pose proof (H c (or_introl eq_refl)). pose proof (IH (fun c' Hc' => H c' (or_intror Hc'))). lia.
Qed.

 
Theorem caph_A : MokInvSA.CAPH H_A CARVE_MAX_A.
Proof.
  intros st HK HA HW HF. unfold MokInvSA.carved_total, CARVE_MAX_A.
  apply Z.add_le_mono_r. apply sum_le. intros c Hc.
  apply in_map_iff in Hc as (k & <- & Hk). apply in_seq in Hk.
  apply HwFaA.cls_carved_le; [exact HK| exact HW| exact HF| lia].
Qed.



Theorem capc_A : forall st, (forall c, 1 <= c <= 31 ->
    c_mapped_user (get_cls st c) + c_mapped_free_array (get_cls st c) <= HwFaA.cls_carve_max H_A c) ->
  MokInvSA.carved_total st <= CARVE_MAX_A.
Proof.
  intros st HB. unfold MokInvSA.carved_total, CARVE_MAX_A.
  apply Z.add_le_mono_r. apply sum_le. intros c Hc.
  apply in_map_iff in Hc as (k & <- & Hk). apply in_seq in Hk. apply HB. lia.
Qed.

 
Theorem room_max_A : forall NL0 NA0 N0 Y0 K_SEC,
  0 <= NL0 <= 2 ^ 30 -> 0 <= NA0 <= 5 * 2 ^ 20 -> 0 <= N0 <= 2 ^ 12 -> 0 <= Y0 <= 2 ^ 45 -> 0 <= K_SEC <= 2 ^ 24 ->
  MokInvSA.ROOM_MAX NMAX_A NL0 NA0 N0 Y0 CARVE_MAX_A PTR_MAX_A SEC_MAX_A K_SEC RMAP_MAX_A LIM_A.
Proof.
  intros NL0 NA0 N0 Y0 K_SEC H1 H2 H3 H4 H5. unfold MokInvSA.ROOM_MAX.
  rewrite CARVE_MAX_A_val. unfold NMAX_A. rewrite MokPrimSA.NMAX_SA_Z.
  unfold PTR_MAX_A, SEC_MAX_A, RMAP_MAX_A, LIM_A, MokReqSA.SEC_LIVE, MokReqSA.RQ_MAX, K_PTRARR_RESERVE,
    K_CHUNKS_BLOCK, page_size, Gap.CEIL, Gap.FLOOR.
  split.
  { lia. }
  split.
  { change ((33826206752 + 8388608 + (4294967296 + 536870912)) / 8 / 4096) with 1180005.    
    change ((4294967296 + 536870912) / (2 * 4096)) with 589824. change (8388608 / (8 * 16384)) with 64. lia. }
  change ((4294967296 + 536870912) / (2 * 4096)) with 589824. lia.
Qed.
