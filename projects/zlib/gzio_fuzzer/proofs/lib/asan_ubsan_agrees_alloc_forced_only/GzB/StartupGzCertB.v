(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import PropExec ShapeAlg SpinAlg AsanAcct AxSymExec3 AxSymExec3Sound
  AsanPlanCore AsanPlan AsanPlanSound AsanTablesB AsanStartupB StartupHSBoth StartupPlanBoth BothStartupCert.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import StartupHSBothLarge727.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import HandoffKit TopA_start.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout HandoffImage HandoffCLX HandoffA RT_init_mem HandoffLIB.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import AX2. Import AX2S. Import AP.
Open Scope Z_scope.

Definition hs_all_ok (rz : Z) (ch : acs) : bool :=
  (Z.eqb (pc ch) a_main && hs_start_ok rz ch && hs_rt_ok ASAN_B ch && hs_lib_ok ch)%bool.

Lemma hs_ok_0_r0 : hs_all_ok 0 HS_both727_0_r0 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma hs_ok_1000_r0 : hs_all_ok 0 HS_both727_1000_r0 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma hs_ok_2000_r0 : hs_all_ok 0 HS_both727_2000_r0 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma hs_ok_3000_r0 : hs_all_ok 0 HS_both727_3000_r0 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma hs_ok_0_r1 : hs_all_ok 1 HS_both727_0_r1 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma hs_ok_1000_r1 : hs_all_ok 1 HS_both727_1000_r1 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma hs_ok_2000_r1 : hs_all_ok 1 HS_both727_2000_r1 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma hs_ok_3000_r1 : hs_all_ok 1 HS_both727_3000_r1 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Lemma hs_if_some_ok : forall (P : acs -> Prop) (b : bool) (s : acs) (r : option acs) (ch : acs),
  P s -> (r = Some ch -> P ch) -> (if b then Some s else r) = Some ch -> P ch.
Proof. intros P b s r ch Ps Pr H. destruct b; [injection H as <-; exact Ps | exact (Pr H)]. Qed.

Lemma HS_both_ok : forall b h ch, HS_both727 (rseq_z b) h = Some ch -> hs_all_ok (rseq_z b) ch = true.
Proof.
  intros b h ch. destruct b.
  - change (rseq_z true) with 1. unfold HS_both727. change (Z.eqb 1 1) with true. cbv beta iota.
    apply (hs_if_some_ok (fun c => hs_all_ok 1 c = true)); [exact hs_ok_0_r1|].
    apply (hs_if_some_ok (fun c => hs_all_ok 1 c = true)); [exact hs_ok_1000_r1|].
    apply (hs_if_some_ok (fun c => hs_all_ok 1 c = true)); [exact hs_ok_2000_r1|].
    apply (hs_if_some_ok (fun c => hs_all_ok 1 c = true)); [exact hs_ok_3000_r1| discriminate].
  - change (rseq_z false) with 0. unfold HS_both727. change (Z.eqb 0 1) with false. cbv beta iota.
    apply (hs_if_some_ok (fun c => hs_all_ok 0 c = true)); [exact hs_ok_0_r0|].
    apply (hs_if_some_ok (fun c => hs_all_ok 0 c = true)); [exact hs_ok_1000_r0|].
    apply (hs_if_some_ok (fun c => hs_all_ok 0 c = true)); [exact hs_ok_2000_r0|].
    apply (hs_if_some_ok (fun c => hs_all_ok 0 c = true)); [exact hs_ok_3000_r0| discriminate].
Qed.

Lemma startup_shape_holes : holes_only startup_shape = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
