(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState GzSeekM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzSkW4U.
Open Scope Z_scope.

Lemma bv_of_signed : forall w : bv 64, Z_to_bv 64 (bv_signed w) = w.
Proof.
  intros w. apply bv_eq. rewrite unsigned_lit_wrap, zb_signed.
  pose proof (bv_unsigned_in_range 64 w) as R. unfold bv_modulus in R. change (2 ^ Z.of_N 64) with (2^64) in R.
  destruct (Z.ltb_spec (bv_unsigned w) (2^63)).
  - apply Z.mod_small. lia.
  - replace (bv_unsigned w - 2^64) with (bv_unsigned w + (-1) * 2^64) by ring.
    rewrite Z.mod_add by lia. apply Z.mod_small. lia.
Qed.



Lemma gz_ranges_fields : forall g, gz_ranges g ->
  gz_u32 (gz_have g) /\ gz_s64 (gz_pos g) /\ gz_s32 (gz_mode g) /\ gz_s32 (gz_fd g) /\ gz_s32 (gz_how g)
  /\ gz_s32 (gz_past g) /\ gz_s32 (gz_err g).
Proof.
  intros g H. unfold gz_ranges in H.
  destruct H as (H1 & H2 & H3 & H4 & _ & _ & _ & _ & H9 & _ & _ & _ & H13 & _ & _ & _ & _ & _ & H19 & _).
  exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H9 (conj H13 H19)))))).
Qed.
Lemma ranges_have : forall g, gz_ranges g -> 0 <= gz_have g < 2^32.
Proof. intros g H. exact (proj1 (gz_ranges_fields g H)). Qed.
Lemma ranges_pos : forall g, gz_ranges g -> -2^63 <= gz_pos g < 2^63.
Proof. intros g H. exact (proj1 (proj2 (gz_ranges_fields g H))). Qed.
Lemma ranges_mode : forall g, gz_ranges g -> -2^31 <= gz_mode g < 2^31.
Proof. intros g H. exact (proj1 (proj2 (proj2 (gz_ranges_fields g H)))). Qed.
Lemma ranges_fd : forall g, gz_ranges g -> -2^31 <= gz_fd g < 2^31.
Proof. intros g H. exact (proj1 (proj2 (proj2 (proj2 (gz_ranges_fields g H))))). Qed.
Lemma ranges_how : forall g, gz_ranges g -> -2^31 <= gz_how g < 2^31.
Proof. intros g H. exact (proj1 (proj2 (proj2 (proj2 (proj2 (gz_ranges_fields g H)))))). Qed.
Lemma ranges_past : forall g, gz_ranges g -> -2^31 <= gz_past g < 2^31.
Proof. intros g H. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (gz_ranges_fields g H))))))). Qed.
Lemma ranges_err : forall g, gz_ranges g -> -2^31 <= gz_err g < 2^31.
Proof. intros g H. exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (gz_ranges_fields g H))))))). Qed.

 
Definition seek_ok_checks (g : gzst) (wh : Z) : Prop :=
  (gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE) /\ (gz_err g = 0 \/ gz_err g = -5) /\ (wh = 0 \/ wh = 1).

 
Definition seek_pos0 (g : gzst) (wh : Z) : Z :=
  if wh =? SysState.SEEK_SET then 0 else SysState.s64 (gz_pos g + (if gz_past g =? 0 then gz_skip g else 0)).

Lemma plan_checks : forall g off wh,
  GzSeekM.gzseek64_plan g off wh <> GzSeekM.SkRefuse -> seek_ok_checks g wh.
Proof.
  intros g off wh H. unfold GzSeekM.gzseek64_plan in H. unfold seek_ok_checks.
  destruct (negb ((gz_mode g =? GZ_READ) || (gz_mode g =? GZ_WRITE))) eqn:E1; [contradiction|].
  destruct (negb ((gz_err g =? Z_OK) || (gz_err g =? GzSeekM.Z_BUF_ERROR))) eqn:E2; [contradiction|].
  destruct (negb ((wh =? SysState.SEEK_SET) || (wh =? SysState.SEEK_CUR))) eqn:E3; [contradiction|].
  apply negb_false_iff in E1, E2, E3. apply orb_prop in E1, E2, E3.
  unfold Z_OK, GzSeekM.Z_BUF_ERROR, SysState.SEEK_SET, SysState.SEEK_CUR in *.
  destruct E1 as [E1|E1]; destruct E2 as [E2|E2]; destruct E3 as [E3|E3]; apply Z.eqb_eq in E1, E2, E3; tauto.
Qed.

 
Lemma plan_after_checks : forall g off wh,
  seek_ok_checks g wh ->
  GzSeekM.gzseek64_plan g off wh =
    (if GzSkW4U.ovf_refuse (seek_pos0 g wh) off (gz_pos g) then GzSeekM.SkRefuse
     else
       let pos := SysState.s64 (seek_pos0 g wh + off) in
       if (gz_mode g =? GZ_READ) && (gz_how g =? COPY)
       then GzSeekM.SkCopy (SysState.s64 (pos - SysState.s64 (gz_pos g + gz_have g))) pos
       else if pos <? gz_pos g then (if gz_mode g =? GZ_READ then GzSeekM.SkBack pos else GzSeekM.SkRefuse)
       else GzSeekM.SkTail pos).
Proof.
  intros g off wh (Hm & He & Hw). unfold GzSeekM.gzseek64_plan, GzSkW4U.ovf_refuse, seek_pos0. cbv zeta.
  assert (E1 : negb ((gz_mode g =? GZ_READ) || (gz_mode g =? GZ_WRITE)) = false).
  { destruct Hm as [Hm|Hm]; rewrite Hm; vm_compute; reflexivity. }
  assert (E2 : negb ((gz_err g =? Z_OK) || (gz_err g =? GzSeekM.Z_BUF_ERROR)) = false).
  { destruct He as [He|He]; rewrite He; vm_compute; reflexivity. }
  assert (E3 : negb ((wh =? SysState.SEEK_SET) || (wh =? SysState.SEEK_CUR)) = false).
  { destruct Hw as [Hw|Hw]; rewrite Hw; vm_compute; reflexivity. }
  rewrite E1, E2, E3.
  set (P0 := if wh =? SysState.SEEK_SET then 0 else SysState.s64 (gz_pos g + (if gz_past g =? 0 then gz_skip g else 0))).
  destruct ((0 <? P0) && (GzSeekM.GZ_OFF_MAX - P0 <? off)); [reflexivity|].
  destruct (off <? SysState.s64 (- P0)); [reflexivity|].
  cbn [orb]. reflexivity.
Qed.
