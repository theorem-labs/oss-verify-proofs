(* SPDX-License-Identifier: MIT *)
(* The ONE home of the start-up decode tables of stages A-D. Each table
   IT?n of AsanHoleStates is the same build cut into range-list chunks (firstn / skipn by list position, no address in
   this text), as plain Definitions
   with NO Eval: a user file computes the chain one chunk per sentence (the VM keeps a constant's value once computed),
   so no sentence pays a whole table. IT?v_eq : IT?v = IT?n, by the cut lemmas of StartupHSMach (no computation).
   Cut points: table 0 at range indices 61 / 62, table B at 18 / 19 (each is one slow range, built in two fuel halves);
   tables C and D are one chunk each. *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlanCore AsanPlan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import StartupPlanAsan StartupHSAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import StartupPlan2Asan StartupHS2Asan AsanRelayout AsanHoleStates.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import StartupHSMach.
Import ListNotations. Import AX2. Import APC. Import AP. Import AHS.
Open Scope Z_scope.

Module HST.

(* stage A's table (IT0n) *)
Definition rs0 : list (Z * nat) := startup_plan_ranges_0 ++ EXTRA.
Definition T0_1 : itab := mk_itab_ranges_acc SEGS (firstn 61 rs0) PTLeaf.
(* the 62nd range in two fuel halves (HSM.one_range_halves) *)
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

(* stage B's table (ITBn) *)
Definition rsB : list (Z * nat) := startup_plan_ranges_A ++ EXTRA.
Definition TB_1 : itab := mk_itab_ranges_acc SEGS (firstn 18 rsB) PTLeaf.
(* the 19th range in two fuel halves (HSM.one_range_halves) *)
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

(* stage C's table (ITCn; CertNC's) and stage D's (ITDn): one chunk each *)
(* both sides are unfolded to the same term first: a bare reflexivity lets conversion evaluate the table *)
Definition ITCv : itab := mk_itab_ranges_acc SEGS (startup_plan_ranges_B ++ EXTRA) PTLeaf.
Lemma ITCv_eq : ITCv = ITCn.
Proof. unfold ITCv, ITCn, mk_itab_ranges. exact eq_refl. Qed.
Definition ITDv : itab := mk_itab_ranges_acc SEGS (startup_plan_ranges_C ++ EXTRA) PTLeaf.
Lemma ITDv_eq : ITDv = ITDn.
Proof. unfold ITDv, ITDn, mk_itab_ranges. exact eq_refl. Qed.

End HST.
