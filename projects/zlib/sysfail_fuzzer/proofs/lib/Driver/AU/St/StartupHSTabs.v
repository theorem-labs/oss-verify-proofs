(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import AsanPlanCore. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import AsanPlan. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import StartupPlanAsan. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import StartupHSAsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import StartupPlan2Asan. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import StartupHS2Asan. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import AsanRelayout. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import AsanHoleStates.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import StartupHSMach.
Import ListNotations. Import AX2. Import APC. Import AP. Import AHS.
Open Scope Z_scope.

Module HST.

 
Definition rs0 : list (Z * nat) := startup_plan_ranges_0 ++ EXTRA ++ MEMSET.
Definition T0_1 : itab := mk_itab_ranges_acc SEGS (firstn 61 rs0) PTLeaf.
 
Definition r0_62 : Z * nat := nth 61 rs0 (0, 0%nat).
Definition T0_2a : itab := mk_itab_fuel SEGS (Nat.div2 (snd r0_62)) (fst r0_62) T0_1.
Definition T0_2 : itab :=
  mk_itab_fuel SEGS (snd r0_62 - Nat.div2 (snd r0_62)) (fst r0_62 + 4 * Z.of_nat (Nat.div2 (snd r0_62))) T0_2a.
Definition IT0v : itab := mk_itab_ranges_acc SEGS (skipn 1 (skipn 61 rs0)) T0_2.
Lemma IT0v_eq : IT0v = IT0n.
Proof.
  unfold IT0v, T0_2, T0_2a, r0_62, T0_1, IT0n, rs0. symmetry. rewrite (HSM.mk_itab_ranges_cut3 SEGS 61 1).
  rewrite (HSM.one_range_halves SEGS _ 61 (0, 0%nat)); [reflexivity|].
  apply Nat.ltb_lt. vm_compute. reflexivity.
Qed.

 
Definition rsB : list (Z * nat) := startup_plan_ranges_A ++ EXTRA ++ MEMSET.
Definition TB_1 : itab := mk_itab_ranges_acc SEGS (firstn 18 rsB) PTLeaf.
 
Definition rB_19 : Z * nat := nth 18 rsB (0, 0%nat).
Definition TB_2a : itab := mk_itab_fuel SEGS (Nat.div2 (snd rB_19)) (fst rB_19) TB_1.
Definition TB_2 : itab :=
  mk_itab_fuel SEGS (snd rB_19 - Nat.div2 (snd rB_19)) (fst rB_19 + 4 * Z.of_nat (Nat.div2 (snd rB_19))) TB_2a.
Definition ITBv : itab := mk_itab_ranges_acc SEGS (skipn 1 (skipn 18 rsB)) TB_2.
Lemma ITBv_eq : ITBv = ITBn.
Proof.
  unfold ITBv, TB_2, TB_2a, rB_19, TB_1, ITBn, rsB. symmetry. rewrite (HSM.mk_itab_ranges_cut3 SEGS 18 1).
  rewrite (HSM.one_range_halves SEGS _ 18 (0, 0%nat)); [reflexivity|].
  apply Nat.ltb_lt. vm_compute. reflexivity.
Qed.

 
 
Definition ITCv : itab := mk_itab_ranges_acc SEGS (startup_plan_ranges_B ++ EXTRA) PTLeaf.
Lemma ITCv_eq : ITCv = ITCn.
Proof. unfold ITCv, ITCn, mk_itab_ranges. exact eq_refl. Qed.
Definition ITDv : itab := mk_itab_ranges_acc SEGS (startup_plan_ranges_C ++ EXTRA) PTLeaf.
Lemma ITDv_eq : ITDv = ITDn.
Proof. unfold ITDv, ITDn, mk_itab_ranges. exact eq_refl. Qed.

End HST.
