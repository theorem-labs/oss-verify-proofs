(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import PropExec ShapeAlg SpinAlg AsanAcct AxSymExec3 AxSymExec3Sound
  AsanPlanCore AsanPlan AsanPlanSound AsanTablesA AsanInit AsanStartup StartupPlanAsan727 StartupHSAsanLarge727
  AsanStartupCert.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout HandoffKit HandoffImage HandoffCLX HandoffA RT_init_mem HandoffLIB
  TopA_start.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import AX2. Import AX2S. Import AP.
Open Scope Z_scope.

Definition hs_all_ok (rz : Z) (ch : acs) : bool :=
  (Z.eqb (pc ch) a_main && hs_start_ok rz ch && hs_rt_ok ASAN_A ch && hs_lib_ok ch)%bool.

Lemma hs727_ok_0_r0 : hs_all_ok 0 HS_asan727_0_r0 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma hs727_ok_1000_r0 : hs_all_ok 0 HS_asan727_1000_r0 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma hs727_ok_2000_r0 : hs_all_ok 0 HS_asan727_2000_r0 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma hs727_ok_3000_r0 : hs_all_ok 0 HS_asan727_3000_r0 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma hs727_ok_0_r1 : hs_all_ok 1 HS_asan727_0_r1 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma hs727_ok_1000_r1 : hs_all_ok 1 HS_asan727_1000_r1 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma hs727_ok_2000_r1 : hs_all_ok 1 HS_asan727_2000_r1 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma hs727_ok_3000_r1 : hs_all_ok 1 HS_asan727_3000_r1 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Lemma hs727_if_some_ok : forall (P : acs -> Prop) (b : bool) (s : acs) (r : option acs) (ch : acs),
  P s -> (r = Some ch -> P ch) -> (if b then Some s else r) = Some ch -> P ch.
Proof. intros P b s r ch Ps Pr H. destruct b; [injection H as <-; exact Ps | exact (Pr H)]. Qed.

Lemma HS_asan727_ok : forall (b : bool) h ch, HS_asan727 (rseq_z b) h = Some ch -> hs_all_ok (rseq_z b) ch = true.
Proof.
  intros [|] h ch; cbn [HS_asan727 rseq_z Z.eqb Pos.eqb].
  - apply (hs727_if_some_ok (fun c => hs_all_ok 1 c = true)); [exact hs727_ok_0_r1|].
    apply (hs727_if_some_ok (fun c => hs_all_ok 1 c = true)); [exact hs727_ok_1000_r1|].
    apply (hs727_if_some_ok (fun c => hs_all_ok 1 c = true)); [exact hs727_ok_2000_r1|].
    apply (hs727_if_some_ok (fun c => hs_all_ok 1 c = true)); [exact hs727_ok_3000_r1| discriminate].
  - apply (hs727_if_some_ok (fun c => hs_all_ok 0 c = true)); [exact hs727_ok_0_r0|].
    apply (hs727_if_some_ok (fun c => hs_all_ok 0 c = true)); [exact hs727_ok_1000_r0|].
    apply (hs727_if_some_ok (fun c => hs_all_ok 0 c = true)); [exact hs727_ok_2000_r0|].
    apply (hs727_if_some_ok (fun c => hs_all_ok 0 c = true)); [exact hs727_ok_3000_r0| discriminate].
Qed.

Lemma startup_shape_holes : holes_only startup_shape = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
