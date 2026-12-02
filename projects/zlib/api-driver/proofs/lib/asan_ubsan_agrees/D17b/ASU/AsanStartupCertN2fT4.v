(* SPDX-License-Identifier: MIT *)
(* Part 4 of 5 of AsanStartupCertN2fT's run (the target-limit twin: the same check at LIMIT_T) on the ASan+UBSan image for CONFIG_RSEQ = false (stage 2, startup2_plan),
   checked in the kernel piece by piece: every piece state is a plain Definition and every piece lemma is about the
   piece's own constant, so each piece is computed once; the pieces are joined by StartupHSMach.cut_step /
   check_split_*, AsanStartupCertNCm.split_both_c and StartupHSRunCut.rcut_prun_step. A state that the next part
   needs is read back once into a literal, with its equation. The literal table of StartupHSTab2_4.HST2L is forced once. *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require AxSymExec3B.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlanCore. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import StartupPlan2Asan. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanHoleStates. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanHSChains.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require StartupHSMach StartupHSRunCut AsanStartupCertNCm AsanStartupCertN2k.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require StartupHSTab2_4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require StartupHSMmap AsanStartupCertN2mm.
Import APC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require AsanStartupCertN2fT1 AsanStartupCertN2fT2 AsanStartupCertN2fT3.
Import ListNotations. Import AX2. Import AP. Import AHS.
Open Scope Z_scope.

Local Notation HZ := StartupHSMach.HSM.HZ.
Local Notation ITv := StartupHSTab2_4.HST2L.IT2L.
Local Notation HSr := (AHC.HS2 false).
(* chk's step budget (AsanHoleStates.chk's bfuel, a nat count, not an address), StartupHSMach's named constant *)
Local Notation BF := StartupHSMach.HSM.BFUEL.
Local Notation LIMIT_T := LinuxProcessSemantics.LinuxProcessSem.State.target_alloc_limit.
Local Notation CK F cs p := (check SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF F None cs p).

Definition n2wt : bool := Eval vm_compute in StartupHSMach.HSM.warm StartupHSTab2_4.HST2L.IT2L.
Lemma hz2 : HSr HZ = None.
Proof. vm_cast_no_check (@eq_refl (option acs) None). Qed.

Definition n2r_509 : cres := CK 2854 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2xs_4 (StartupHSMach.HSM.cutl HZ 2 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2xq_4).
Local Strategy expand [n2r_509].
Definition n2st_509 : acs := StartupHSMach.HSM.hole_st n2r_509 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2xs_4.
Local Strategy expand [n2st_509].
Definition n2q_509 : plan := StartupHSMach.HSM.rest 2 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2xq_4.
Local Strategy expand [n2q_509].
Lemma n2pc509 : n2r_509 = CErr 4 (PHandoff HZ) n2st_509.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_509)). Qed.
Lemma n2ln509 : StartupHSMach.HSM.lin 2 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2xq_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e509 : CK 2854 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2xs_4 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2xq_4 = CK 2852 n2st_509 n2q_509.
Proof. pose proof n2pc509 as H0. unfold n2r_509 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2852 2854 None OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2xs_4 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2xq_4 n2st_509 hz2 n2ln509 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2xq_4) with n2q_509 in H. exact H. Qed.
Definition n2r_511 : cres := CK 2852 n2st_509 (StartupHSMach.HSM.cutl HZ 2 n2q_509).
Local Strategy expand [n2r_511].
Definition n2st_511 : acs := StartupHSMach.HSM.hole_st n2r_511 n2st_509.
Local Strategy expand [n2st_511].
Definition n2q_511 : plan := StartupHSMach.HSM.rest 2 n2q_509.
Local Strategy expand [n2q_511].
Lemma n2pc511 : n2r_511 = CErr 4 (PHandoff HZ) n2st_511.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_511)). Qed.
Lemma n2ln511 : StartupHSMach.HSM.lin 2 n2q_509 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e511 : CK 2852 n2st_509 n2q_509 = CK 2850 n2st_511 n2q_511.
Proof. pose proof n2pc511 as H0. unfold n2r_511 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2850 2852 None n2st_509 n2q_509 n2st_511 hz2 n2ln511 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_509) with n2q_511 in H. exact H. Qed.
Definition n2r_513 : cres := CK 2850 n2st_511 (StartupHSMach.HSM.cutl HZ 2 n2q_511).
Local Strategy expand [n2r_513].
Definition n2st_513 : acs := StartupHSMach.HSM.hole_st n2r_513 n2st_511.
Local Strategy expand [n2st_513].
Definition n2q_513 : plan := StartupHSMach.HSM.rest 2 n2q_511.
Local Strategy expand [n2q_513].
Lemma n2pc513 : n2r_513 = CErr 4 (PHandoff HZ) n2st_513.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_513)). Qed.
Lemma n2ln513 : StartupHSMach.HSM.lin 2 n2q_511 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e513 : CK 2850 n2st_511 n2q_511 = CK 2848 n2st_513 n2q_513.
Proof. pose proof n2pc513 as H0. unfold n2r_513 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2848 2850 None n2st_511 n2q_511 n2st_513 hz2 n2ln513 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_511) with n2q_513 in H. exact H. Qed.
Definition n2r_515 : cres := CK 2848 n2st_513 (StartupHSMach.HSM.cutl HZ 2 n2q_513).
Local Strategy expand [n2r_515].
Definition n2st_515 : acs := StartupHSMach.HSM.hole_st n2r_515 n2st_513.
Local Strategy expand [n2st_515].
Definition n2q_515 : plan := StartupHSMach.HSM.rest 2 n2q_513.
Local Strategy expand [n2q_515].
Lemma n2pc515 : n2r_515 = CErr 4 (PHandoff HZ) n2st_515.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_515)). Qed.
Lemma n2ln515 : StartupHSMach.HSM.lin 2 n2q_513 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e515 : CK 2848 n2st_513 n2q_513 = CK 2846 n2st_515 n2q_515.
Proof. pose proof n2pc515 as H0. unfold n2r_515 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2846 2848 None n2st_513 n2q_513 n2st_515 hz2 n2ln515 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_513) with n2q_515 in H. exact H. Qed.
Definition n2r_517 : cres := CK 2846 n2st_515 (StartupHSMach.HSM.cutl HZ 2 n2q_515).
Local Strategy expand [n2r_517].
Definition n2st_517 : acs := StartupHSMach.HSM.hole_st n2r_517 n2st_515.
Local Strategy expand [n2st_517].
Definition n2q_517 : plan := StartupHSMach.HSM.rest 2 n2q_515.
Local Strategy expand [n2q_517].
Lemma n2pc517 : n2r_517 = CErr 4 (PHandoff HZ) n2st_517.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_517)). Qed.
Lemma n2ln517 : StartupHSMach.HSM.lin 2 n2q_515 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e517 : CK 2846 n2st_515 n2q_515 = CK 2844 n2st_517 n2q_517.
Proof. pose proof n2pc517 as H0. unfold n2r_517 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2844 2846 None n2st_515 n2q_515 n2st_517 hz2 n2ln517 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_515) with n2q_517 in H. exact H. Qed.
Definition n2r_519 : cres := CK 2844 n2st_517 (StartupHSMach.HSM.cutl HZ 2 n2q_517).
Local Strategy expand [n2r_519].
Definition n2st_519 : acs := StartupHSMach.HSM.hole_st n2r_519 n2st_517.
Local Strategy expand [n2st_519].
Definition n2q_519 : plan := StartupHSMach.HSM.rest 2 n2q_517.
Local Strategy expand [n2q_519].
Lemma n2pc519 : n2r_519 = CErr 4 (PHandoff HZ) n2st_519.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_519)). Qed.
Lemma n2ln519 : StartupHSMach.HSM.lin 2 n2q_517 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e519 : CK 2844 n2st_517 n2q_517 = CK 2842 n2st_519 n2q_519.
Proof. pose proof n2pc519 as H0. unfold n2r_519 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2842 2844 None n2st_517 n2q_517 n2st_519 hz2 n2ln519 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_517) with n2q_519 in H. exact H. Qed.
Definition n2r_521 : cres := CK 2842 n2st_519 (StartupHSMach.HSM.cutl HZ 2 n2q_519).
Local Strategy expand [n2r_521].
Definition n2st_521 : acs := StartupHSMach.HSM.hole_st n2r_521 n2st_519.
Local Strategy expand [n2st_521].
Definition n2q_521 : plan := StartupHSMach.HSM.rest 2 n2q_519.
Local Strategy expand [n2q_521].
Lemma n2pc521 : n2r_521 = CErr 4 (PHandoff HZ) n2st_521.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_521)). Qed.
Lemma n2ln521 : StartupHSMach.HSM.lin 2 n2q_519 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e521 : CK 2842 n2st_519 n2q_519 = CK 2840 n2st_521 n2q_521.
Proof. pose proof n2pc521 as H0. unfold n2r_521 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2840 2842 None n2st_519 n2q_519 n2st_521 hz2 n2ln521 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_519) with n2q_521 in H. exact H. Qed.
Definition n2r_523 : cres := CK 2840 n2st_521 (StartupHSMach.HSM.cutl HZ 2 n2q_521).
Local Strategy expand [n2r_523].
Definition n2st_523 : acs := StartupHSMach.HSM.hole_st n2r_523 n2st_521.
Local Strategy expand [n2st_523].
Definition n2q_523 : plan := StartupHSMach.HSM.rest 2 n2q_521.
Local Strategy expand [n2q_523].
Lemma n2pc523 : n2r_523 = CErr 4 (PHandoff HZ) n2st_523.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_523)). Qed.
Lemma n2ln523 : StartupHSMach.HSM.lin 2 n2q_521 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e523 : CK 2840 n2st_521 n2q_521 = CK 2838 n2st_523 n2q_523.
Proof. pose proof n2pc523 as H0. unfold n2r_523 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2838 2840 None n2st_521 n2q_521 n2st_523 hz2 n2ln523 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_521) with n2q_523 in H. exact H. Qed.
Definition n2r_525 : cres := CK 2838 n2st_523 (StartupHSMach.HSM.cutl HZ 2 n2q_523).
Local Strategy expand [n2r_525].
Definition n2st_525 : acs := StartupHSMach.HSM.hole_st n2r_525 n2st_523.
Local Strategy expand [n2st_525].
Definition n2q_525 : plan := StartupHSMach.HSM.rest 2 n2q_523.
Local Strategy expand [n2q_525].
Lemma n2pc525 : n2r_525 = CErr 4 (PHandoff HZ) n2st_525.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_525)). Qed.
Lemma n2ln525 : StartupHSMach.HSM.lin 2 n2q_523 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e525 : CK 2838 n2st_523 n2q_523 = CK 2836 n2st_525 n2q_525.
Proof. pose proof n2pc525 as H0. unfold n2r_525 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2836 2838 None n2st_523 n2q_523 n2st_525 hz2 n2ln525 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_523) with n2q_525 in H. exact H. Qed.
Definition n2r_527 : cres := CK 2836 n2st_525 (StartupHSMach.HSM.cutl HZ 2 n2q_525).
Local Strategy expand [n2r_527].
Definition n2st_527 : acs := StartupHSMach.HSM.hole_st n2r_527 n2st_525.
Local Strategy expand [n2st_527].
Definition n2q_527 : plan := StartupHSMach.HSM.rest 2 n2q_525.
Local Strategy expand [n2q_527].
Lemma n2pc527 : n2r_527 = CErr 4 (PHandoff HZ) n2st_527.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_527)). Qed.
Lemma n2ln527 : StartupHSMach.HSM.lin 2 n2q_525 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e527 : CK 2836 n2st_525 n2q_525 = CK 2834 n2st_527 n2q_527.
Proof. pose proof n2pc527 as H0. unfold n2r_527 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2834 2836 None n2st_525 n2q_525 n2st_527 hz2 n2ln527 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_525) with n2q_527 in H. exact H. Qed.
Definition n2r_529 : cres := CK 2834 n2st_527 (StartupHSMach.HSM.cutl HZ 2 n2q_527).
Local Strategy expand [n2r_529].
Definition n2st_529 : acs := StartupHSMach.HSM.hole_st n2r_529 n2st_527.
Local Strategy expand [n2st_529].
Definition n2q_529 : plan := StartupHSMach.HSM.rest 2 n2q_527.
Local Strategy expand [n2q_529].
Lemma n2pc529 : n2r_529 = CErr 4 (PHandoff HZ) n2st_529.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_529)). Qed.
Lemma n2ln529 : StartupHSMach.HSM.lin 2 n2q_527 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e529 : CK 2834 n2st_527 n2q_527 = CK 2832 n2st_529 n2q_529.
Proof. pose proof n2pc529 as H0. unfold n2r_529 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2832 2834 None n2st_527 n2q_527 n2st_529 hz2 n2ln529 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_527) with n2q_529 in H. exact H. Qed.
Definition n2r_531 : cres := CK 2832 n2st_529 (StartupHSMach.HSM.cutl HZ 2 n2q_529).
Local Strategy expand [n2r_531].
Definition n2st_531 : acs := StartupHSMach.HSM.hole_st n2r_531 n2st_529.
Local Strategy expand [n2st_531].
Definition n2q_531 : plan := StartupHSMach.HSM.rest 2 n2q_529.
Local Strategy expand [n2q_531].
Lemma n2pc531 : n2r_531 = CErr 4 (PHandoff HZ) n2st_531.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_531)). Qed.
Lemma n2ln531 : StartupHSMach.HSM.lin 2 n2q_529 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e531 : CK 2832 n2st_529 n2q_529 = CK 2830 n2st_531 n2q_531.
Proof. pose proof n2pc531 as H0. unfold n2r_531 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2830 2832 None n2st_529 n2q_529 n2st_531 hz2 n2ln531 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_529) with n2q_531 in H. exact H. Qed.
Definition n2r_533 : cres := CK 2830 n2st_531 (StartupHSMach.HSM.cutl HZ 2 n2q_531).
Local Strategy expand [n2r_533].
Definition n2st_533 : acs := StartupHSMach.HSM.hole_st n2r_533 n2st_531.
Local Strategy expand [n2st_533].
Definition n2q_533 : plan := StartupHSMach.HSM.rest 2 n2q_531.
Local Strategy expand [n2q_533].
Lemma n2pc533 : n2r_533 = CErr 4 (PHandoff HZ) n2st_533.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_533)). Qed.
Lemma n2ln533 : StartupHSMach.HSM.lin 2 n2q_531 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e533 : CK 2830 n2st_531 n2q_531 = CK 2828 n2st_533 n2q_533.
Proof. pose proof n2pc533 as H0. unfold n2r_533 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2828 2830 None n2st_531 n2q_531 n2st_533 hz2 n2ln533 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_531) with n2q_533 in H. exact H. Qed.
Definition n2r_535 : cres := CK 2828 n2st_533 (StartupHSMach.HSM.cutl HZ 2 n2q_533).
Local Strategy expand [n2r_535].
Definition n2st_535 : acs := StartupHSMach.HSM.hole_st n2r_535 n2st_533.
Local Strategy expand [n2st_535].
Definition n2q_535 : plan := StartupHSMach.HSM.rest 2 n2q_533.
Local Strategy expand [n2q_535].
Lemma n2pc535 : n2r_535 = CErr 4 (PHandoff HZ) n2st_535.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_535)). Qed.
Lemma n2ln535 : StartupHSMach.HSM.lin 2 n2q_533 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e535 : CK 2828 n2st_533 n2q_533 = CK 2826 n2st_535 n2q_535.
Proof. pose proof n2pc535 as H0. unfold n2r_535 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2826 2828 None n2st_533 n2q_533 n2st_535 hz2 n2ln535 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_533) with n2q_535 in H. exact H. Qed.
Definition n2r_537 : cres := CK 2826 n2st_535 (StartupHSMach.HSM.cutl HZ 2 n2q_535).
Local Strategy expand [n2r_537].
Definition n2st_537 : acs := StartupHSMach.HSM.hole_st n2r_537 n2st_535.
Local Strategy expand [n2st_537].
Definition n2q_537 : plan := StartupHSMach.HSM.rest 2 n2q_535.
Local Strategy expand [n2q_537].
Lemma n2pc537 : n2r_537 = CErr 4 (PHandoff HZ) n2st_537.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_537)). Qed.
Lemma n2ln537 : StartupHSMach.HSM.lin 2 n2q_535 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e537 : CK 2826 n2st_535 n2q_535 = CK 2824 n2st_537 n2q_537.
Proof. pose proof n2pc537 as H0. unfold n2r_537 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2824 2826 None n2st_535 n2q_535 n2st_537 hz2 n2ln537 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_535) with n2q_537 in H. exact H. Qed.
Definition n2r_539 : cres := CK 2824 n2st_537 (StartupHSMach.HSM.cutl HZ 2 n2q_537).
Local Strategy expand [n2r_539].
Definition n2st_539 : acs := StartupHSMach.HSM.hole_st n2r_539 n2st_537.
Local Strategy expand [n2st_539].
Definition n2q_539 : plan := StartupHSMach.HSM.rest 2 n2q_537.
Local Strategy expand [n2q_539].
Lemma n2pc539 : n2r_539 = CErr 4 (PHandoff HZ) n2st_539.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_539)). Qed.
Lemma n2ln539 : StartupHSMach.HSM.lin 2 n2q_537 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e539 : CK 2824 n2st_537 n2q_537 = CK 2822 n2st_539 n2q_539.
Proof. pose proof n2pc539 as H0. unfold n2r_539 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2822 2824 None n2st_537 n2q_537 n2st_539 hz2 n2ln539 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_537) with n2q_539 in H. exact H. Qed.
Definition n2r_541 : cres := CK 2822 n2st_539 (StartupHSMach.HSM.cutl HZ 2 n2q_539).
Local Strategy expand [n2r_541].
Definition n2st_541 : acs := StartupHSMach.HSM.hole_st n2r_541 n2st_539.
Local Strategy expand [n2st_541].
Definition n2q_541 : plan := StartupHSMach.HSM.rest 2 n2q_539.
Local Strategy expand [n2q_541].
Lemma n2pc541 : n2r_541 = CErr 4 (PHandoff HZ) n2st_541.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_541)). Qed.
Lemma n2ln541 : StartupHSMach.HSM.lin 2 n2q_539 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e541 : CK 2822 n2st_539 n2q_539 = CK 2820 n2st_541 n2q_541.
Proof. pose proof n2pc541 as H0. unfold n2r_541 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2820 2822 None n2st_539 n2q_539 n2st_541 hz2 n2ln541 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_539) with n2q_541 in H. exact H. Qed.
Definition n2r_543 : cres := CK 2820 n2st_541 (StartupHSMach.HSM.cutl HZ 2 n2q_541).
Local Strategy expand [n2r_543].
Definition n2st_543 : acs := StartupHSMach.HSM.hole_st n2r_543 n2st_541.
Local Strategy expand [n2st_543].
Definition n2q_543 : plan := StartupHSMach.HSM.rest 2 n2q_541.
Local Strategy expand [n2q_543].
Lemma n2pc543 : n2r_543 = CErr 4 (PHandoff HZ) n2st_543.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_543)). Qed.
Lemma n2ln543 : StartupHSMach.HSM.lin 2 n2q_541 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e543 : CK 2820 n2st_541 n2q_541 = CK 2818 n2st_543 n2q_543.
Proof. pose proof n2pc543 as H0. unfold n2r_543 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2818 2820 None n2st_541 n2q_541 n2st_543 hz2 n2ln543 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_541) with n2q_543 in H. exact H. Qed.
Definition n2r_545 : cres := CK 2818 n2st_543 (StartupHSMach.HSM.cutl HZ 2 n2q_543).
Local Strategy expand [n2r_545].
Definition n2st_545 : acs := StartupHSMach.HSM.hole_st n2r_545 n2st_543.
Local Strategy expand [n2st_545].
Definition n2q_545 : plan := StartupHSMach.HSM.rest 2 n2q_543.
Local Strategy expand [n2q_545].
Lemma n2pc545 : n2r_545 = CErr 4 (PHandoff HZ) n2st_545.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_545)). Qed.
Lemma n2ln545 : StartupHSMach.HSM.lin 2 n2q_543 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e545 : CK 2818 n2st_543 n2q_543 = CK 2816 n2st_545 n2q_545.
Proof. pose proof n2pc545 as H0. unfold n2r_545 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2816 2818 None n2st_543 n2q_543 n2st_545 hz2 n2ln545 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_543) with n2q_545 in H. exact H. Qed.
Definition n2r_547 : cres := CK 2816 n2st_545 (StartupHSMach.HSM.cutl HZ 2 n2q_545).
Local Strategy expand [n2r_547].
Definition n2st_547 : acs := StartupHSMach.HSM.hole_st n2r_547 n2st_545.
Local Strategy expand [n2st_547].
Definition n2q_547 : plan := StartupHSMach.HSM.rest 2 n2q_545.
Local Strategy expand [n2q_547].
Lemma n2pc547 : n2r_547 = CErr 4 (PHandoff HZ) n2st_547.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_547)). Qed.
Lemma n2ln547 : StartupHSMach.HSM.lin 2 n2q_545 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e547 : CK 2816 n2st_545 n2q_545 = CK 2814 n2st_547 n2q_547.
Proof. pose proof n2pc547 as H0. unfold n2r_547 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2814 2816 None n2st_545 n2q_545 n2st_547 hz2 n2ln547 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_545) with n2q_547 in H. exact H. Qed.
Definition n2r_549 : cres := CK 2814 n2st_547 (StartupHSMach.HSM.cutl HZ 2 n2q_547).
Local Strategy expand [n2r_549].
Definition n2st_549 : acs := StartupHSMach.HSM.hole_st n2r_549 n2st_547.
Local Strategy expand [n2st_549].
Definition n2q_549 : plan := StartupHSMach.HSM.rest 2 n2q_547.
Local Strategy expand [n2q_549].
Lemma n2pc549 : n2r_549 = CErr 4 (PHandoff HZ) n2st_549.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_549)). Qed.
Lemma n2ln549 : StartupHSMach.HSM.lin 2 n2q_547 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e549 : CK 2814 n2st_547 n2q_547 = CK 2812 n2st_549 n2q_549.
Proof. pose proof n2pc549 as H0. unfold n2r_549 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2812 2814 None n2st_547 n2q_547 n2st_549 hz2 n2ln549 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_547) with n2q_549 in H. exact H. Qed.
Definition n2r_551 : cres := CK 2812 n2st_549 (StartupHSMach.HSM.cutl HZ 2 n2q_549).
Local Strategy expand [n2r_551].
Definition n2st_551 : acs := StartupHSMach.HSM.hole_st n2r_551 n2st_549.
Local Strategy expand [n2st_551].
Definition n2q_551 : plan := StartupHSMach.HSM.rest 2 n2q_549.
Local Strategy expand [n2q_551].
Lemma n2pc551 : n2r_551 = CErr 4 (PHandoff HZ) n2st_551.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_551)). Qed.
Lemma n2ln551 : StartupHSMach.HSM.lin 2 n2q_549 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e551 : CK 2812 n2st_549 n2q_549 = CK 2810 n2st_551 n2q_551.
Proof. pose proof n2pc551 as H0. unfold n2r_551 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2810 2812 None n2st_549 n2q_549 n2st_551 hz2 n2ln551 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_549) with n2q_551 in H. exact H. Qed.
Definition n2r_553 : cres := CK 2810 n2st_551 (StartupHSMach.HSM.cutl HZ 2 n2q_551).
Local Strategy expand [n2r_553].
Definition n2st_553 : acs := StartupHSMach.HSM.hole_st n2r_553 n2st_551.
Local Strategy expand [n2st_553].
Definition n2q_553 : plan := StartupHSMach.HSM.rest 2 n2q_551.
Local Strategy expand [n2q_553].
Lemma n2pc553 : n2r_553 = CErr 4 (PHandoff HZ) n2st_553.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_553)). Qed.
Lemma n2ln553 : StartupHSMach.HSM.lin 2 n2q_551 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e553 : CK 2810 n2st_551 n2q_551 = CK 2808 n2st_553 n2q_553.
Proof. pose proof n2pc553 as H0. unfold n2r_553 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2808 2810 None n2st_551 n2q_551 n2st_553 hz2 n2ln553 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_551) with n2q_553 in H. exact H. Qed.
Definition n2r_555 : cres := CK 2808 n2st_553 (StartupHSMach.HSM.cutl HZ 2 n2q_553).
Local Strategy expand [n2r_555].
Definition n2st_555 : acs := StartupHSMach.HSM.hole_st n2r_555 n2st_553.
Local Strategy expand [n2st_555].
Definition n2q_555 : plan := StartupHSMach.HSM.rest 2 n2q_553.
Local Strategy expand [n2q_555].
Lemma n2pc555 : n2r_555 = CErr 4 (PHandoff HZ) n2st_555.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_555)). Qed.
Lemma n2ln555 : StartupHSMach.HSM.lin 2 n2q_553 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e555 : CK 2808 n2st_553 n2q_553 = CK 2806 n2st_555 n2q_555.
Proof. pose proof n2pc555 as H0. unfold n2r_555 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2806 2808 None n2st_553 n2q_553 n2st_555 hz2 n2ln555 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_553) with n2q_555 in H. exact H. Qed.
Definition n2r_557 : cres := CK 2806 n2st_555 (StartupHSMach.HSM.cutl HZ 2 n2q_555).
Local Strategy expand [n2r_557].
Definition n2st_557 : acs := StartupHSMach.HSM.hole_st n2r_557 n2st_555.
Local Strategy expand [n2st_557].
Definition n2q_557 : plan := StartupHSMach.HSM.rest 2 n2q_555.
Local Strategy expand [n2q_557].
Lemma n2pc557 : n2r_557 = CErr 4 (PHandoff HZ) n2st_557.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_557)). Qed.
Lemma n2ln557 : StartupHSMach.HSM.lin 2 n2q_555 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e557 : CK 2806 n2st_555 n2q_555 = CK 2804 n2st_557 n2q_557.
Proof. pose proof n2pc557 as H0. unfold n2r_557 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2804 2806 None n2st_555 n2q_555 n2st_557 hz2 n2ln557 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_555) with n2q_557 in H. exact H. Qed.
Definition n2r_559 : cres := CK 2804 n2st_557 (StartupHSMach.HSM.cutl HZ 2 n2q_557).
Local Strategy expand [n2r_559].
Definition n2st_559 : acs := StartupHSMach.HSM.hole_st n2r_559 n2st_557.
Local Strategy expand [n2st_559].
Definition n2q_559 : plan := StartupHSMach.HSM.rest 2 n2q_557.
Local Strategy expand [n2q_559].
Lemma n2pc559 : n2r_559 = CErr 4 (PHandoff HZ) n2st_559.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_559)). Qed.
Lemma n2ln559 : StartupHSMach.HSM.lin 2 n2q_557 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e559 : CK 2804 n2st_557 n2q_557 = CK 2802 n2st_559 n2q_559.
Proof. pose proof n2pc559 as H0. unfold n2r_559 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2802 2804 None n2st_557 n2q_557 n2st_559 hz2 n2ln559 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_557) with n2q_559 in H. exact H. Qed.
Definition n2r_561 : cres := CK 2802 n2st_559 (StartupHSMach.HSM.cutl HZ 2 n2q_559).
Local Strategy expand [n2r_561].
Definition n2st_561 : acs := StartupHSMach.HSM.hole_st n2r_561 n2st_559.
Local Strategy expand [n2st_561].
Definition n2q_561 : plan := StartupHSMach.HSM.rest 2 n2q_559.
Local Strategy expand [n2q_561].
Lemma n2pc561 : n2r_561 = CErr 4 (PHandoff HZ) n2st_561.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_561)). Qed.
Lemma n2ln561 : StartupHSMach.HSM.lin 2 n2q_559 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e561 : CK 2802 n2st_559 n2q_559 = CK 2800 n2st_561 n2q_561.
Proof. pose proof n2pc561 as H0. unfold n2r_561 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2800 2802 None n2st_559 n2q_559 n2st_561 hz2 n2ln561 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_559) with n2q_561 in H. exact H. Qed.
Definition n2r_563 : cres := CK 2800 n2st_561 (StartupHSMach.HSM.cutl HZ 2 n2q_561).
Local Strategy expand [n2r_563].
Definition n2st_563 : acs := StartupHSMach.HSM.hole_st n2r_563 n2st_561.
Local Strategy expand [n2st_563].
Definition n2q_563 : plan := StartupHSMach.HSM.rest 2 n2q_561.
Local Strategy expand [n2q_563].
Lemma n2pc563 : n2r_563 = CErr 4 (PHandoff HZ) n2st_563.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_563)). Qed.
Lemma n2ln563 : StartupHSMach.HSM.lin 2 n2q_561 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e563 : CK 2800 n2st_561 n2q_561 = CK 2798 n2st_563 n2q_563.
Proof. pose proof n2pc563 as H0. unfold n2r_563 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2798 2800 None n2st_561 n2q_561 n2st_563 hz2 n2ln563 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_561) with n2q_563 in H. exact H. Qed.
Definition n2r_565 : cres := CK 2798 n2st_563 (StartupHSMach.HSM.cutl HZ 2 n2q_563).
Local Strategy expand [n2r_565].
Definition n2st_565 : acs := StartupHSMach.HSM.hole_st n2r_565 n2st_563.
Local Strategy expand [n2st_565].
Definition n2q_565 : plan := StartupHSMach.HSM.rest 2 n2q_563.
Local Strategy expand [n2q_565].
Lemma n2pc565 : n2r_565 = CErr 4 (PHandoff HZ) n2st_565.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_565)). Qed.
Lemma n2ln565 : StartupHSMach.HSM.lin 2 n2q_563 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e565 : CK 2798 n2st_563 n2q_563 = CK 2796 n2st_565 n2q_565.
Proof. pose proof n2pc565 as H0. unfold n2r_565 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2796 2798 None n2st_563 n2q_563 n2st_565 hz2 n2ln565 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_563) with n2q_565 in H. exact H. Qed.
Definition n2r_567 : cres := CK 2796 n2st_565 (StartupHSMach.HSM.cutl HZ 2 n2q_565).
Local Strategy expand [n2r_567].
Definition n2st_567 : acs := StartupHSMach.HSM.hole_st n2r_567 n2st_565.
Local Strategy expand [n2st_567].
Definition n2q_567 : plan := StartupHSMach.HSM.rest 2 n2q_565.
Local Strategy expand [n2q_567].
Lemma n2pc567 : n2r_567 = CErr 4 (PHandoff HZ) n2st_567.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_567)). Qed.
Lemma n2ln567 : StartupHSMach.HSM.lin 2 n2q_565 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e567 : CK 2796 n2st_565 n2q_565 = CK 2794 n2st_567 n2q_567.
Proof. pose proof n2pc567 as H0. unfold n2r_567 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2794 2796 None n2st_565 n2q_565 n2st_567 hz2 n2ln567 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_565) with n2q_567 in H. exact H. Qed.
Definition n2r_569 : cres := CK 2794 n2st_567 (StartupHSMach.HSM.cutl HZ 2 n2q_567).
Local Strategy expand [n2r_569].
Definition n2st_569 : acs := StartupHSMach.HSM.hole_st n2r_569 n2st_567.
Local Strategy expand [n2st_569].
Definition n2q_569 : plan := StartupHSMach.HSM.rest 2 n2q_567.
Local Strategy expand [n2q_569].
Lemma n2pc569 : n2r_569 = CErr 4 (PHandoff HZ) n2st_569.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_569)). Qed.
Lemma n2ln569 : StartupHSMach.HSM.lin 2 n2q_567 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e569 : CK 2794 n2st_567 n2q_567 = CK 2792 n2st_569 n2q_569.
Proof. pose proof n2pc569 as H0. unfold n2r_569 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2792 2794 None n2st_567 n2q_567 n2st_569 hz2 n2ln569 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_567) with n2q_569 in H. exact H. Qed.
Definition n2r_571 : cres := CK 2792 n2st_569 (StartupHSMach.HSM.cutl HZ 2 n2q_569).
Local Strategy expand [n2r_571].
Definition n2st_571 : acs := StartupHSMach.HSM.hole_st n2r_571 n2st_569.
Local Strategy expand [n2st_571].
Definition n2q_571 : plan := StartupHSMach.HSM.rest 2 n2q_569.
Local Strategy expand [n2q_571].
Lemma n2pc571 : n2r_571 = CErr 4 (PHandoff HZ) n2st_571.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_571)). Qed.
Lemma n2ln571 : StartupHSMach.HSM.lin 2 n2q_569 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e571 : CK 2792 n2st_569 n2q_569 = CK 2790 n2st_571 n2q_571.
Proof. pose proof n2pc571 as H0. unfold n2r_571 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2790 2792 None n2st_569 n2q_569 n2st_571 hz2 n2ln571 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_569) with n2q_571 in H. exact H. Qed.
Definition n2r_573 : cres := CK 2790 n2st_571 (StartupHSMach.HSM.cutl HZ 2 n2q_571).
Local Strategy expand [n2r_573].
Definition n2st_573 : acs := StartupHSMach.HSM.hole_st n2r_573 n2st_571.
Local Strategy expand [n2st_573].
Definition n2q_573 : plan := StartupHSMach.HSM.rest 2 n2q_571.
Local Strategy expand [n2q_573].
Lemma n2pc573 : n2r_573 = CErr 4 (PHandoff HZ) n2st_573.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_573)). Qed.
Lemma n2ln573 : StartupHSMach.HSM.lin 2 n2q_571 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e573 : CK 2790 n2st_571 n2q_571 = CK 2788 n2st_573 n2q_573.
Proof. pose proof n2pc573 as H0. unfold n2r_573 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2788 2790 None n2st_571 n2q_571 n2st_573 hz2 n2ln573 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_571) with n2q_573 in H. exact H. Qed.
Definition n2r_575 : cres := CK 2788 n2st_573 (StartupHSMach.HSM.cutl HZ 2 n2q_573).
Local Strategy expand [n2r_575].
Definition n2st_575 : acs := StartupHSMach.HSM.hole_st n2r_575 n2st_573.
Local Strategy expand [n2st_575].
Definition n2q_575 : plan := StartupHSMach.HSM.rest 2 n2q_573.
Local Strategy expand [n2q_575].
Lemma n2pc575 : n2r_575 = CErr 4 (PHandoff HZ) n2st_575.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_575)). Qed.
Lemma n2ln575 : StartupHSMach.HSM.lin 2 n2q_573 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e575 : CK 2788 n2st_573 n2q_573 = CK 2786 n2st_575 n2q_575.
Proof. pose proof n2pc575 as H0. unfold n2r_575 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2786 2788 None n2st_573 n2q_573 n2st_575 hz2 n2ln575 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_573) with n2q_575 in H. exact H. Qed.
Definition n2r_577 : cres := CK 2786 n2st_575 (StartupHSMach.HSM.cutl HZ 2 n2q_575).
Local Strategy expand [n2r_577].
Definition n2st_577 : acs := StartupHSMach.HSM.hole_st n2r_577 n2st_575.
Local Strategy expand [n2st_577].
Definition n2q_577 : plan := StartupHSMach.HSM.rest 2 n2q_575.
Local Strategy expand [n2q_577].
Lemma n2pc577 : n2r_577 = CErr 4 (PHandoff HZ) n2st_577.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_577)). Qed.
Lemma n2ln577 : StartupHSMach.HSM.lin 2 n2q_575 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e577 : CK 2786 n2st_575 n2q_575 = CK 2784 n2st_577 n2q_577.
Proof. pose proof n2pc577 as H0. unfold n2r_577 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2784 2786 None n2st_575 n2q_575 n2st_577 hz2 n2ln577 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_575) with n2q_577 in H. exact H. Qed.
Definition n2r_579 : cres := CK 2784 n2st_577 (StartupHSMach.HSM.cutl HZ 2 n2q_577).
Local Strategy expand [n2r_579].
Definition n2st_579 : acs := StartupHSMach.HSM.hole_st n2r_579 n2st_577.
Local Strategy expand [n2st_579].
Definition n2q_579 : plan := StartupHSMach.HSM.rest 2 n2q_577.
Local Strategy expand [n2q_579].
Lemma n2pc579 : n2r_579 = CErr 4 (PHandoff HZ) n2st_579.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_579)). Qed.
Lemma n2ln579 : StartupHSMach.HSM.lin 2 n2q_577 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e579 : CK 2784 n2st_577 n2q_577 = CK 2782 n2st_579 n2q_579.
Proof. pose proof n2pc579 as H0. unfold n2r_579 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2782 2784 None n2st_577 n2q_577 n2st_579 hz2 n2ln579 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_577) with n2q_579 in H. exact H. Qed.
Definition n2r_581 : cres := CK 2782 n2st_579 (StartupHSMach.HSM.cutl HZ 2 n2q_579).
Local Strategy expand [n2r_581].
Definition n2st_581 : acs := StartupHSMach.HSM.hole_st n2r_581 n2st_579.
Local Strategy expand [n2st_581].
Definition n2q_581 : plan := StartupHSMach.HSM.rest 2 n2q_579.
Local Strategy expand [n2q_581].
Lemma n2pc581 : n2r_581 = CErr 4 (PHandoff HZ) n2st_581.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_581)). Qed.
Lemma n2ln581 : StartupHSMach.HSM.lin 2 n2q_579 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e581 : CK 2782 n2st_579 n2q_579 = CK 2780 n2st_581 n2q_581.
Proof. pose proof n2pc581 as H0. unfold n2r_581 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2780 2782 None n2st_579 n2q_579 n2st_581 hz2 n2ln581 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_579) with n2q_581 in H. exact H. Qed.
Definition n2r_583 : cres := CK 2780 n2st_581 (StartupHSMach.HSM.cutl HZ 2 n2q_581).
Local Strategy expand [n2r_583].
Definition n2st_583 : acs := StartupHSMach.HSM.hole_st n2r_583 n2st_581.
Local Strategy expand [n2st_583].
Definition n2q_583 : plan := StartupHSMach.HSM.rest 2 n2q_581.
Local Strategy expand [n2q_583].
Lemma n2pc583 : n2r_583 = CErr 4 (PHandoff HZ) n2st_583.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_583)). Qed.
Lemma n2ln583 : StartupHSMach.HSM.lin 2 n2q_581 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e583 : CK 2780 n2st_581 n2q_581 = CK 2778 n2st_583 n2q_583.
Proof. pose proof n2pc583 as H0. unfold n2r_583 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2778 2780 None n2st_581 n2q_581 n2st_583 hz2 n2ln583 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_581) with n2q_583 in H. exact H. Qed.
Definition n2r_585 : cres := CK 2778 n2st_583 (StartupHSMach.HSM.cutl HZ 2 n2q_583).
Local Strategy expand [n2r_585].
Definition n2st_585 : acs := StartupHSMach.HSM.hole_st n2r_585 n2st_583.
Local Strategy expand [n2st_585].
Definition n2q_585 : plan := StartupHSMach.HSM.rest 2 n2q_583.
Local Strategy expand [n2q_585].
Lemma n2pc585 : n2r_585 = CErr 4 (PHandoff HZ) n2st_585.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_585)). Qed.
Lemma n2ln585 : StartupHSMach.HSM.lin 2 n2q_583 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e585 : CK 2778 n2st_583 n2q_583 = CK 2776 n2st_585 n2q_585.
Proof. pose proof n2pc585 as H0. unfold n2r_585 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2776 2778 None n2st_583 n2q_583 n2st_585 hz2 n2ln585 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_583) with n2q_585 in H. exact H. Qed.
Definition n2r_587 : cres := CK 2776 n2st_585 (StartupHSMach.HSM.cutl HZ 2 n2q_585).
Local Strategy expand [n2r_587].
Definition n2st_587 : acs := StartupHSMach.HSM.hole_st n2r_587 n2st_585.
Local Strategy expand [n2st_587].
Definition n2q_587 : plan := StartupHSMach.HSM.rest 2 n2q_585.
Local Strategy expand [n2q_587].
Lemma n2pc587 : n2r_587 = CErr 4 (PHandoff HZ) n2st_587.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_587)). Qed.
Lemma n2ln587 : StartupHSMach.HSM.lin 2 n2q_585 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e587 : CK 2776 n2st_585 n2q_585 = CK 2774 n2st_587 n2q_587.
Proof. pose proof n2pc587 as H0. unfold n2r_587 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2774 2776 None n2st_585 n2q_585 n2st_587 hz2 n2ln587 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_585) with n2q_587 in H. exact H. Qed.
Definition n2r_589 : cres := CK 2774 n2st_587 (StartupHSMach.HSM.cutl HZ 2 n2q_587).
Local Strategy expand [n2r_589].
Definition n2st_589 : acs := StartupHSMach.HSM.hole_st n2r_589 n2st_587.
Local Strategy expand [n2st_589].
Definition n2q_589 : plan := StartupHSMach.HSM.rest 2 n2q_587.
Local Strategy expand [n2q_589].
Lemma n2pc589 : n2r_589 = CErr 4 (PHandoff HZ) n2st_589.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_589)). Qed.
Lemma n2ln589 : StartupHSMach.HSM.lin 2 n2q_587 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e589 : CK 2774 n2st_587 n2q_587 = CK 2772 n2st_589 n2q_589.
Proof. pose proof n2pc589 as H0. unfold n2r_589 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2772 2774 None n2st_587 n2q_587 n2st_589 hz2 n2ln589 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_587) with n2q_589 in H. exact H. Qed.
Definition n2r_591 : cres := CK 2772 n2st_589 (StartupHSMach.HSM.cutl HZ 2 n2q_589).
Local Strategy expand [n2r_591].
Definition n2st_591 : acs := StartupHSMach.HSM.hole_st n2r_591 n2st_589.
Local Strategy expand [n2st_591].
Definition n2q_591 : plan := StartupHSMach.HSM.rest 2 n2q_589.
Local Strategy expand [n2q_591].
Lemma n2pc591 : n2r_591 = CErr 4 (PHandoff HZ) n2st_591.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_591)). Qed.
Lemma n2ln591 : StartupHSMach.HSM.lin 2 n2q_589 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e591 : CK 2772 n2st_589 n2q_589 = CK 2770 n2st_591 n2q_591.
Proof. pose proof n2pc591 as H0. unfold n2r_591 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2770 2772 None n2st_589 n2q_589 n2st_591 hz2 n2ln591 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_589) with n2q_591 in H. exact H. Qed.
Definition n2r_593 : cres := CK 2770 n2st_591 (StartupHSMach.HSM.cutl HZ 2 n2q_591).
Local Strategy expand [n2r_593].
Definition n2st_593 : acs := StartupHSMach.HSM.hole_st n2r_593 n2st_591.
Local Strategy expand [n2st_593].
Definition n2q_593 : plan := StartupHSMach.HSM.rest 2 n2q_591.
Local Strategy expand [n2q_593].
Lemma n2pc593 : n2r_593 = CErr 4 (PHandoff HZ) n2st_593.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_593)). Qed.
Lemma n2ln593 : StartupHSMach.HSM.lin 2 n2q_591 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e593 : CK 2770 n2st_591 n2q_591 = CK 2768 n2st_593 n2q_593.
Proof. pose proof n2pc593 as H0. unfold n2r_593 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2768 2770 None n2st_591 n2q_591 n2st_593 hz2 n2ln593 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_591) with n2q_593 in H. exact H. Qed.
Definition n2r_595 : cres := CK 2768 n2st_593 (StartupHSMach.HSM.cutl HZ 2 n2q_593).
Local Strategy expand [n2r_595].
Definition n2st_595 : acs := StartupHSMach.HSM.hole_st n2r_595 n2st_593.
Local Strategy expand [n2st_595].
Definition n2q_595 : plan := StartupHSMach.HSM.rest 2 n2q_593.
Local Strategy expand [n2q_595].
Lemma n2pc595 : n2r_595 = CErr 4 (PHandoff HZ) n2st_595.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_595)). Qed.
Lemma n2ln595 : StartupHSMach.HSM.lin 2 n2q_593 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e595 : CK 2768 n2st_593 n2q_593 = CK 2766 n2st_595 n2q_595.
Proof. pose proof n2pc595 as H0. unfold n2r_595 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2766 2768 None n2st_593 n2q_593 n2st_595 hz2 n2ln595 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_593) with n2q_595 in H. exact H. Qed.
Definition n2r_597 : cres := CK 2766 n2st_595 (StartupHSMach.HSM.cutl HZ 2 n2q_595).
Local Strategy expand [n2r_597].
Definition n2st_597 : acs := StartupHSMach.HSM.hole_st n2r_597 n2st_595.
Local Strategy expand [n2st_597].
Definition n2q_597 : plan := StartupHSMach.HSM.rest 2 n2q_595.
Local Strategy expand [n2q_597].
Lemma n2pc597 : n2r_597 = CErr 4 (PHandoff HZ) n2st_597.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_597)). Qed.
Lemma n2ln597 : StartupHSMach.HSM.lin 2 n2q_595 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e597 : CK 2766 n2st_595 n2q_595 = CK 2764 n2st_597 n2q_597.
Proof. pose proof n2pc597 as H0. unfold n2r_597 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2764 2766 None n2st_595 n2q_595 n2st_597 hz2 n2ln597 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_595) with n2q_597 in H. exact H. Qed.
Definition n2r_599 : cres := CK 2764 n2st_597 (StartupHSMach.HSM.cutl HZ 2 n2q_597).
Local Strategy expand [n2r_599].
Definition n2st_599 : acs := StartupHSMach.HSM.hole_st n2r_599 n2st_597.
Local Strategy expand [n2st_599].
Definition n2q_599 : plan := StartupHSMach.HSM.rest 2 n2q_597.
Local Strategy expand [n2q_599].
Lemma n2pc599 : n2r_599 = CErr 4 (PHandoff HZ) n2st_599.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_599)). Qed.
Lemma n2ln599 : StartupHSMach.HSM.lin 2 n2q_597 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e599 : CK 2764 n2st_597 n2q_597 = CK 2762 n2st_599 n2q_599.
Proof. pose proof n2pc599 as H0. unfold n2r_599 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2762 2764 None n2st_597 n2q_597 n2st_599 hz2 n2ln599 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_597) with n2q_599 in H. exact H. Qed.
Definition n2r_601 : cres := CK 2762 n2st_599 (StartupHSMach.HSM.cutl HZ 2 n2q_599).
Local Strategy expand [n2r_601].
Definition n2st_601 : acs := StartupHSMach.HSM.hole_st n2r_601 n2st_599.
Local Strategy expand [n2st_601].
Definition n2q_601 : plan := StartupHSMach.HSM.rest 2 n2q_599.
Local Strategy expand [n2q_601].
Lemma n2pc601 : n2r_601 = CErr 4 (PHandoff HZ) n2st_601.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_601)). Qed.
Lemma n2ln601 : StartupHSMach.HSM.lin 2 n2q_599 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e601 : CK 2762 n2st_599 n2q_599 = CK 2760 n2st_601 n2q_601.
Proof. pose proof n2pc601 as H0. unfold n2r_601 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2760 2762 None n2st_599 n2q_599 n2st_601 hz2 n2ln601 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_599) with n2q_601 in H. exact H. Qed.
Definition n2r_603 : cres := CK 2760 n2st_601 (StartupHSMach.HSM.cutl HZ 2 n2q_601).
Local Strategy expand [n2r_603].
Definition n2st_603 : acs := StartupHSMach.HSM.hole_st n2r_603 n2st_601.
Local Strategy expand [n2st_603].
Definition n2q_603 : plan := StartupHSMach.HSM.rest 2 n2q_601.
Local Strategy expand [n2q_603].
Lemma n2pc603 : n2r_603 = CErr 4 (PHandoff HZ) n2st_603.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_603)). Qed.
Lemma n2ln603 : StartupHSMach.HSM.lin 2 n2q_601 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e603 : CK 2760 n2st_601 n2q_601 = CK 2758 n2st_603 n2q_603.
Proof. pose proof n2pc603 as H0. unfold n2r_603 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2758 2760 None n2st_601 n2q_601 n2st_603 hz2 n2ln603 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_601) with n2q_603 in H. exact H. Qed.
Definition n2r_604 : cres := CK 2758 n2st_603 (StartupHSMach.HSM.cutl HZ 1 n2q_603).
Local Strategy expand [n2r_604].
Definition n2st_604 : acs := StartupHSMach.HSM.hole_st n2r_604 n2st_603.
Local Strategy expand [n2st_604].
Definition n2q_604 : plan := StartupHSMach.HSM.rest 1 n2q_603.
Local Strategy expand [n2q_604].
Lemma n2pc604 : n2r_604 = CErr 4 (PHandoff HZ) n2st_604.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_604)). Qed.
Lemma n2ln604 : StartupHSMach.HSM.lin 1 n2q_603 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e604 : CK 2758 n2st_603 n2q_603 = CK 2757 n2st_604 n2q_604.
Proof. pose proof n2pc604 as H0. unfold n2r_604 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2757 2758 None n2st_603 n2q_603 n2st_604 hz2 n2ln604 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_603) with n2q_604 in H. exact H. Qed.
Definition n2r_605 : cres := CK 2757 n2st_604 (StartupHSMach.HSM.cutl HZ 1 n2q_604).
Local Strategy expand [n2r_605].
Definition n2st_605 : acs := StartupHSMach.HSM.hole_st n2r_605 n2st_604.
Local Strategy expand [n2st_605].
Definition n2q_605 : plan := StartupHSMach.HSM.rest 1 n2q_604.
Local Strategy expand [n2q_605].
Lemma n2pc605 : n2r_605 = CErr 4 (PHandoff HZ) n2st_605.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_605)). Qed.
Lemma n2ln605 : StartupHSMach.HSM.lin 1 n2q_604 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e605 : CK 2757 n2st_604 n2q_604 = CK 2756 n2st_605 n2q_605.
Proof. pose proof n2pc605 as H0. unfold n2r_605 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2756 2757 None n2st_604 n2q_604 n2st_605 hz2 n2ln605 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_604) with n2q_605 in H. exact H. Qed.
Definition n2r_607 : cres := CK 2756 n2st_605 (StartupHSMach.HSM.cutl HZ 2 n2q_605).
Local Strategy expand [n2r_607].
Definition n2st_607 : acs := StartupHSMach.HSM.hole_st n2r_607 n2st_605.
Local Strategy expand [n2st_607].
Definition n2q_607 : plan := StartupHSMach.HSM.rest 2 n2q_605.
Local Strategy expand [n2q_607].
Lemma n2pc607 : n2r_607 = CErr 4 (PHandoff HZ) n2st_607.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_607)). Qed.
Lemma n2ln607 : StartupHSMach.HSM.lin 2 n2q_605 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e607 : CK 2756 n2st_605 n2q_605 = CK 2754 n2st_607 n2q_607.
Proof. pose proof n2pc607 as H0. unfold n2r_607 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2754 2756 None n2st_605 n2q_605 n2st_607 hz2 n2ln607 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_605) with n2q_607 in H. exact H. Qed.
Definition n2r_609 : cres := CK 2754 n2st_607 (StartupHSMach.HSM.cutl HZ 2 n2q_607).
Local Strategy expand [n2r_609].
Definition n2st_609 : acs := StartupHSMach.HSM.hole_st n2r_609 n2st_607.
Local Strategy expand [n2st_609].
Definition n2q_609 : plan := StartupHSMach.HSM.rest 2 n2q_607.
Local Strategy expand [n2q_609].
Lemma n2pc609 : n2r_609 = CErr 4 (PHandoff HZ) n2st_609.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_609)). Qed.
Lemma n2ln609 : StartupHSMach.HSM.lin 2 n2q_607 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e609 : CK 2754 n2st_607 n2q_607 = CK 2752 n2st_609 n2q_609.
Proof. pose proof n2pc609 as H0. unfold n2r_609 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2752 2754 None n2st_607 n2q_607 n2st_609 hz2 n2ln609 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_607) with n2q_609 in H. exact H. Qed.
Definition n2r_611 : cres := CK 2752 n2st_609 (StartupHSMach.HSM.cutl HZ 2 n2q_609).
Local Strategy expand [n2r_611].
Definition n2st_611 : acs := StartupHSMach.HSM.hole_st n2r_611 n2st_609.
Local Strategy expand [n2st_611].
Definition n2q_611 : plan := StartupHSMach.HSM.rest 2 n2q_609.
Local Strategy expand [n2q_611].
Lemma n2pc611 : n2r_611 = CErr 4 (PHandoff HZ) n2st_611.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_611)). Qed.
Lemma n2ln611 : StartupHSMach.HSM.lin 2 n2q_609 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e611 : CK 2752 n2st_609 n2q_609 = CK 2750 n2st_611 n2q_611.
Proof. pose proof n2pc611 as H0. unfold n2r_611 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2750 2752 None n2st_609 n2q_609 n2st_611 hz2 n2ln611 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_609) with n2q_611 in H. exact H. Qed.
Definition n2r_613 : cres := CK 2750 n2st_611 (StartupHSMach.HSM.cutl HZ 2 n2q_611).
Local Strategy expand [n2r_613].
Definition n2st_613 : acs := StartupHSMach.HSM.hole_st n2r_613 n2st_611.
Local Strategy expand [n2st_613].
Definition n2q_613 : plan := StartupHSMach.HSM.rest 2 n2q_611.
Local Strategy expand [n2q_613].
Lemma n2pc613 : n2r_613 = CErr 4 (PHandoff HZ) n2st_613.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_613)). Qed.
Lemma n2ln613 : StartupHSMach.HSM.lin 2 n2q_611 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e613 : CK 2750 n2st_611 n2q_611 = CK 2748 n2st_613 n2q_613.
Proof. pose proof n2pc613 as H0. unfold n2r_613 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2748 2750 None n2st_611 n2q_611 n2st_613 hz2 n2ln613 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_611) with n2q_613 in H. exact H. Qed.
Definition n2r_615 : cres := CK 2748 n2st_613 (StartupHSMach.HSM.cutl HZ 2 n2q_613).
Local Strategy expand [n2r_615].
Definition n2st_615 : acs := StartupHSMach.HSM.hole_st n2r_615 n2st_613.
Local Strategy expand [n2st_615].
Definition n2q_615 : plan := StartupHSMach.HSM.rest 2 n2q_613.
Local Strategy expand [n2q_615].
Lemma n2pc615 : n2r_615 = CErr 4 (PHandoff HZ) n2st_615.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_615)). Qed.
Lemma n2ln615 : StartupHSMach.HSM.lin 2 n2q_613 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e615 : CK 2748 n2st_613 n2q_613 = CK 2746 n2st_615 n2q_615.
Proof. pose proof n2pc615 as H0. unfold n2r_615 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2746 2748 None n2st_613 n2q_613 n2st_615 hz2 n2ln615 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_613) with n2q_615 in H. exact H. Qed.
Definition n2r_617 : cres := CK 2746 n2st_615 (StartupHSMach.HSM.cutl HZ 2 n2q_615).
Local Strategy expand [n2r_617].
Definition n2st_617 : acs := StartupHSMach.HSM.hole_st n2r_617 n2st_615.
Local Strategy expand [n2st_617].
Definition n2q_617 : plan := StartupHSMach.HSM.rest 2 n2q_615.
Local Strategy expand [n2q_617].
Lemma n2pc617 : n2r_617 = CErr 4 (PHandoff HZ) n2st_617.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_617)). Qed.
Lemma n2ln617 : StartupHSMach.HSM.lin 2 n2q_615 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e617 : CK 2746 n2st_615 n2q_615 = CK 2744 n2st_617 n2q_617.
Proof. pose proof n2pc617 as H0. unfold n2r_617 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2744 2746 None n2st_615 n2q_615 n2st_617 hz2 n2ln617 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_615) with n2q_617 in H. exact H. Qed.
Definition n2r_619 : cres := CK 2744 n2st_617 (StartupHSMach.HSM.cutl HZ 2 n2q_617).
Local Strategy expand [n2r_619].
Definition n2st_619 : acs := StartupHSMach.HSM.hole_st n2r_619 n2st_617.
Local Strategy expand [n2st_619].
Definition n2q_619 : plan := StartupHSMach.HSM.rest 2 n2q_617.
Local Strategy expand [n2q_619].
Lemma n2pc619 : n2r_619 = CErr 4 (PHandoff HZ) n2st_619.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_619)). Qed.
Lemma n2ln619 : StartupHSMach.HSM.lin 2 n2q_617 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e619 : CK 2744 n2st_617 n2q_617 = CK 2742 n2st_619 n2q_619.
Proof. pose proof n2pc619 as H0. unfold n2r_619 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2742 2744 None n2st_617 n2q_617 n2st_619 hz2 n2ln619 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_617) with n2q_619 in H. exact H. Qed.
Definition n2r_621 : cres := CK 2742 n2st_619 (StartupHSMach.HSM.cutl HZ 2 n2q_619).
Local Strategy expand [n2r_621].
Definition n2st_621 : acs := StartupHSMach.HSM.hole_st n2r_621 n2st_619.
Local Strategy expand [n2st_621].
Definition n2q_621 : plan := StartupHSMach.HSM.rest 2 n2q_619.
Local Strategy expand [n2q_621].
Lemma n2pc621 : n2r_621 = CErr 4 (PHandoff HZ) n2st_621.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_621)). Qed.
Lemma n2ln621 : StartupHSMach.HSM.lin 2 n2q_619 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e621 : CK 2742 n2st_619 n2q_619 = CK 2740 n2st_621 n2q_621.
Proof. pose proof n2pc621 as H0. unfold n2r_621 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2740 2742 None n2st_619 n2q_619 n2st_621 hz2 n2ln621 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_619) with n2q_621 in H. exact H. Qed.
Definition n2r_623 : cres := CK 2740 n2st_621 (StartupHSMach.HSM.cutl HZ 2 n2q_621).
Local Strategy expand [n2r_623].
Definition n2st_623 : acs := StartupHSMach.HSM.hole_st n2r_623 n2st_621.
Local Strategy expand [n2st_623].
Definition n2q_623 : plan := StartupHSMach.HSM.rest 2 n2q_621.
Local Strategy expand [n2q_623].
Lemma n2pc623 : n2r_623 = CErr 4 (PHandoff HZ) n2st_623.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_623)). Qed.
Lemma n2ln623 : StartupHSMach.HSM.lin 2 n2q_621 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e623 : CK 2740 n2st_621 n2q_621 = CK 2738 n2st_623 n2q_623.
Proof. pose proof n2pc623 as H0. unfold n2r_623 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2738 2740 None n2st_621 n2q_621 n2st_623 hz2 n2ln623 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_621) with n2q_623 in H. exact H. Qed.
Definition n2r_625 : cres := CK 2738 n2st_623 (StartupHSMach.HSM.cutl HZ 2 n2q_623).
Local Strategy expand [n2r_625].
Definition n2st_625 : acs := StartupHSMach.HSM.hole_st n2r_625 n2st_623.
Local Strategy expand [n2st_625].
Definition n2q_625 : plan := StartupHSMach.HSM.rest 2 n2q_623.
Local Strategy expand [n2q_625].
Lemma n2pc625 : n2r_625 = CErr 4 (PHandoff HZ) n2st_625.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_625)). Qed.
Lemma n2ln625 : StartupHSMach.HSM.lin 2 n2q_623 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e625 : CK 2738 n2st_623 n2q_623 = CK 2736 n2st_625 n2q_625.
Proof. pose proof n2pc625 as H0. unfold n2r_625 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2736 2738 None n2st_623 n2q_623 n2st_625 hz2 n2ln625 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_623) with n2q_625 in H. exact H. Qed.
Definition n2r_627 : cres := CK 2736 n2st_625 (StartupHSMach.HSM.cutl HZ 2 n2q_625).
Local Strategy expand [n2r_627].
Definition n2st_627 : acs := StartupHSMach.HSM.hole_st n2r_627 n2st_625.
Local Strategy expand [n2st_627].
Definition n2q_627 : plan := StartupHSMach.HSM.rest 2 n2q_625.
Local Strategy expand [n2q_627].
Lemma n2pc627 : n2r_627 = CErr 4 (PHandoff HZ) n2st_627.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_627)). Qed.
Lemma n2ln627 : StartupHSMach.HSM.lin 2 n2q_625 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e627 : CK 2736 n2st_625 n2q_625 = CK 2734 n2st_627 n2q_627.
Proof. pose proof n2pc627 as H0. unfold n2r_627 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2734 2736 None n2st_625 n2q_625 n2st_627 hz2 n2ln627 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_625) with n2q_627 in H. exact H. Qed.
Definition n2r_629 : cres := CK 2734 n2st_627 (StartupHSMach.HSM.cutl HZ 2 n2q_627).
Local Strategy expand [n2r_629].
Definition n2st_629 : acs := StartupHSMach.HSM.hole_st n2r_629 n2st_627.
Local Strategy expand [n2st_629].
Definition n2q_629 : plan := StartupHSMach.HSM.rest 2 n2q_627.
Local Strategy expand [n2q_629].
Lemma n2pc629 : n2r_629 = CErr 4 (PHandoff HZ) n2st_629.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_629)). Qed.
Lemma n2ln629 : StartupHSMach.HSM.lin 2 n2q_627 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e629 : CK 2734 n2st_627 n2q_627 = CK 2732 n2st_629 n2q_629.
Proof. pose proof n2pc629 as H0. unfold n2r_629 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2732 2734 None n2st_627 n2q_627 n2st_629 hz2 n2ln629 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_627) with n2q_629 in H. exact H. Qed.
Definition n2r_631 : cres := CK 2732 n2st_629 (StartupHSMach.HSM.cutl HZ 2 n2q_629).
Local Strategy expand [n2r_631].
Definition n2st_631 : acs := StartupHSMach.HSM.hole_st n2r_631 n2st_629.
Local Strategy expand [n2st_631].
Definition n2q_631 : plan := StartupHSMach.HSM.rest 2 n2q_629.
Local Strategy expand [n2q_631].
Lemma n2pc631 : n2r_631 = CErr 4 (PHandoff HZ) n2st_631.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_631)). Qed.
Lemma n2ln631 : StartupHSMach.HSM.lin 2 n2q_629 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e631 : CK 2732 n2st_629 n2q_629 = CK 2730 n2st_631 n2q_631.
Proof. pose proof n2pc631 as H0. unfold n2r_631 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2730 2732 None n2st_629 n2q_629 n2st_631 hz2 n2ln631 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_629) with n2q_631 in H. exact H. Qed.
Definition n2r_633 : cres := CK 2730 n2st_631 (StartupHSMach.HSM.cutl HZ 2 n2q_631).
Local Strategy expand [n2r_633].
Definition n2st_633 : acs := StartupHSMach.HSM.hole_st n2r_633 n2st_631.
Local Strategy expand [n2st_633].
Definition n2q_633 : plan := StartupHSMach.HSM.rest 2 n2q_631.
Local Strategy expand [n2q_633].
Lemma n2pc633 : n2r_633 = CErr 4 (PHandoff HZ) n2st_633.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_633)). Qed.
Lemma n2ln633 : StartupHSMach.HSM.lin 2 n2q_631 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e633 : CK 2730 n2st_631 n2q_631 = CK 2728 n2st_633 n2q_633.
Proof. pose proof n2pc633 as H0. unfold n2r_633 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2728 2730 None n2st_631 n2q_631 n2st_633 hz2 n2ln633 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_631) with n2q_633 in H. exact H. Qed.
Definition n2r_635 : cres := CK 2728 n2st_633 (StartupHSMach.HSM.cutl HZ 2 n2q_633).
Local Strategy expand [n2r_635].
Definition n2st_635 : acs := StartupHSMach.HSM.hole_st n2r_635 n2st_633.
Local Strategy expand [n2st_635].
Definition n2q_635 : plan := StartupHSMach.HSM.rest 2 n2q_633.
Local Strategy expand [n2q_635].
Lemma n2pc635 : n2r_635 = CErr 4 (PHandoff HZ) n2st_635.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_635)). Qed.
Lemma n2ln635 : StartupHSMach.HSM.lin 2 n2q_633 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e635 : CK 2728 n2st_633 n2q_633 = CK 2726 n2st_635 n2q_635.
Proof. pose proof n2pc635 as H0. unfold n2r_635 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2726 2728 None n2st_633 n2q_633 n2st_635 hz2 n2ln635 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_633) with n2q_635 in H. exact H. Qed.
Definition n2r_637 : cres := CK 2726 n2st_635 (StartupHSMach.HSM.cutl HZ 2 n2q_635).
Local Strategy expand [n2r_637].
Definition n2st_637 : acs := StartupHSMach.HSM.hole_st n2r_637 n2st_635.
Local Strategy expand [n2st_637].
Definition n2q_637 : plan := StartupHSMach.HSM.rest 2 n2q_635.
Local Strategy expand [n2q_637].
Lemma n2pc637 : n2r_637 = CErr 4 (PHandoff HZ) n2st_637.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_637)). Qed.
Lemma n2ln637 : StartupHSMach.HSM.lin 2 n2q_635 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e637 : CK 2726 n2st_635 n2q_635 = CK 2724 n2st_637 n2q_637.
Proof. pose proof n2pc637 as H0. unfold n2r_637 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2724 2726 None n2st_635 n2q_635 n2st_637 hz2 n2ln637 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_635) with n2q_637 in H. exact H. Qed.
Definition n2r_639 : cres := CK 2724 n2st_637 (StartupHSMach.HSM.cutl HZ 2 n2q_637).
Local Strategy expand [n2r_639].
Definition n2st_639 : acs := StartupHSMach.HSM.hole_st n2r_639 n2st_637.
Local Strategy expand [n2st_639].
Definition n2q_639 : plan := StartupHSMach.HSM.rest 2 n2q_637.
Local Strategy expand [n2q_639].
Lemma n2pc639 : n2r_639 = CErr 4 (PHandoff HZ) n2st_639.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_639)). Qed.
Lemma n2ln639 : StartupHSMach.HSM.lin 2 n2q_637 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e639 : CK 2724 n2st_637 n2q_637 = CK 2722 n2st_639 n2q_639.
Proof. pose proof n2pc639 as H0. unfold n2r_639 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2722 2724 None n2st_637 n2q_637 n2st_639 hz2 n2ln639 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_637) with n2q_639 in H. exact H. Qed.
Definition n2r_641 : cres := CK 2722 n2st_639 (StartupHSMach.HSM.cutl HZ 2 n2q_639).
Local Strategy expand [n2r_641].
Definition n2st_641 : acs := StartupHSMach.HSM.hole_st n2r_641 n2st_639.
Local Strategy expand [n2st_641].
Definition n2q_641 : plan := StartupHSMach.HSM.rest 2 n2q_639.
Local Strategy expand [n2q_641].
Lemma n2pc641 : n2r_641 = CErr 4 (PHandoff HZ) n2st_641.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_641)). Qed.
Lemma n2ln641 : StartupHSMach.HSM.lin 2 n2q_639 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e641 : CK 2722 n2st_639 n2q_639 = CK 2720 n2st_641 n2q_641.
Proof. pose proof n2pc641 as H0. unfold n2r_641 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2720 2722 None n2st_639 n2q_639 n2st_641 hz2 n2ln641 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_639) with n2q_641 in H. exact H. Qed.
Definition n2r_643 : cres := CK 2720 n2st_641 (StartupHSMach.HSM.cutl HZ 2 n2q_641).
Local Strategy expand [n2r_643].
Definition n2st_643 : acs := StartupHSMach.HSM.hole_st n2r_643 n2st_641.
Local Strategy expand [n2st_643].
Definition n2q_643 : plan := StartupHSMach.HSM.rest 2 n2q_641.
Local Strategy expand [n2q_643].
Lemma n2pc643 : n2r_643 = CErr 4 (PHandoff HZ) n2st_643.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_643)). Qed.
Lemma n2ln643 : StartupHSMach.HSM.lin 2 n2q_641 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e643 : CK 2720 n2st_641 n2q_641 = CK 2718 n2st_643 n2q_643.
Proof. pose proof n2pc643 as H0. unfold n2r_643 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2718 2720 None n2st_641 n2q_641 n2st_643 hz2 n2ln643 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_641) with n2q_643 in H. exact H. Qed.
Definition n2r_645 : cres := CK 2718 n2st_643 (StartupHSMach.HSM.cutl HZ 2 n2q_643).
Local Strategy expand [n2r_645].
Definition n2st_645 : acs := StartupHSMach.HSM.hole_st n2r_645 n2st_643.
Local Strategy expand [n2st_645].
Definition n2q_645 : plan := StartupHSMach.HSM.rest 2 n2q_643.
Local Strategy expand [n2q_645].
Lemma n2pc645 : n2r_645 = CErr 4 (PHandoff HZ) n2st_645.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_645)). Qed.
Lemma n2ln645 : StartupHSMach.HSM.lin 2 n2q_643 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e645 : CK 2718 n2st_643 n2q_643 = CK 2716 n2st_645 n2q_645.
Proof. pose proof n2pc645 as H0. unfold n2r_645 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2716 2718 None n2st_643 n2q_643 n2st_645 hz2 n2ln645 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_643) with n2q_645 in H. exact H. Qed.
Definition n2r_647 : cres := CK 2716 n2st_645 (StartupHSMach.HSM.cutl HZ 2 n2q_645).
Local Strategy expand [n2r_647].
Definition n2st_647 : acs := StartupHSMach.HSM.hole_st n2r_647 n2st_645.
Local Strategy expand [n2st_647].
Definition n2q_647 : plan := StartupHSMach.HSM.rest 2 n2q_645.
Local Strategy expand [n2q_647].
Lemma n2pc647 : n2r_647 = CErr 4 (PHandoff HZ) n2st_647.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_647)). Qed.
Lemma n2ln647 : StartupHSMach.HSM.lin 2 n2q_645 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e647 : CK 2716 n2st_645 n2q_645 = CK 2714 n2st_647 n2q_647.
Proof. pose proof n2pc647 as H0. unfold n2r_647 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2714 2716 None n2st_645 n2q_645 n2st_647 hz2 n2ln647 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_645) with n2q_647 in H. exact H. Qed.
Definition n2r_649 : cres := CK 2714 n2st_647 (StartupHSMach.HSM.cutl HZ 2 n2q_647).
Local Strategy expand [n2r_649].
Definition n2st_649 : acs := StartupHSMach.HSM.hole_st n2r_649 n2st_647.
Local Strategy expand [n2st_649].
Definition n2q_649 : plan := StartupHSMach.HSM.rest 2 n2q_647.
Local Strategy expand [n2q_649].
Lemma n2pc649 : n2r_649 = CErr 4 (PHandoff HZ) n2st_649.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_649)). Qed.
Lemma n2ln649 : StartupHSMach.HSM.lin 2 n2q_647 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e649 : CK 2714 n2st_647 n2q_647 = CK 2712 n2st_649 n2q_649.
Proof. pose proof n2pc649 as H0. unfold n2r_649 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2712 2714 None n2st_647 n2q_647 n2st_649 hz2 n2ln649 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_647) with n2q_649 in H. exact H. Qed.
Definition n2bc_650 := StartupHSRunCut.RCUT.rcut_bc n2st_649.
Local Strategy expand [n2bc_650].
Definition n2kx_650 := StartupHSRunCut.RCUT.rcut_kx n2st_649.
Local Strategy expand [n2kx_650].
Definition n2l_650_1 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_650 n2kx_650 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_649 ++ STOPS BOTH) 102 (StartupHSRunCut.RCUT.rcut_start n2st_649).
Local Strategy expand [n2l_650_1].
Lemma n2w650_1 : AsanStartupCertNCm.NCM.warm_rcl n2l_650_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_650_2 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_650 n2kx_650 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_649 ++ STOPS BOTH) 102 n2l_650_1.
Local Strategy expand [n2l_650_2].
Lemma n2w650_2 : AsanStartupCertNCm.NCM.warm_rcl n2l_650_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_650_3 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_650 n2kx_650 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_649 ++ STOPS BOTH) 102 n2l_650_2.
Local Strategy expand [n2l_650_3].
Lemma n2w650_3 : AsanStartupCertNCm.NCM.warm_rcl n2l_650_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_650_4 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_650 n2kx_650 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_649 ++ STOPS BOTH) 102 n2l_650_3.
Local Strategy expand [n2l_650_4].
Lemma n2w650_4 : AsanStartupCertNCm.NCM.warm_rcl n2l_650_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2fs_650 : sym_state := StartupHSRunCut.RCUT.rcut_fin SEGS n2bc_650 n2kx_650 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_649 ++ STOPS BOTH) (BF - (102 + (102 + (102 + (102))))%nat) n2l_650_4.
Local Strategy expand [n2fs_650].
Lemma n2wf650 : StartupHSMach.HSM.warm_ss n2fs_650 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2lg_650 : list sentry := StartupHSMach.HSM.cl_log n2fs_650.
Local Strategy expand [n2lg_650].
Lemma n2wg650 : StartupHSMach.HSM.warm_list n2lg_650 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_650_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [n2xc_650_8].
Definition n2xc_650_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_650 (StartupHSMach.HSM.win n2lg_650 7 8 (length n2lg_650)) n2xc_650_8.
Local Strategy expand [n2xc_650_7].
Lemma n2wx650_7 : StartupHSMach.HSM.warm_pair n2xc_650_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_650_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_650 (StartupHSMach.HSM.win n2lg_650 6 8 (length n2lg_650)) n2xc_650_7.
Local Strategy expand [n2xc_650_6].
Lemma n2wx650_6 : StartupHSMach.HSM.warm_pair n2xc_650_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_650_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_650 (StartupHSMach.HSM.win n2lg_650 5 8 (length n2lg_650)) n2xc_650_6.
Local Strategy expand [n2xc_650_5].
Lemma n2wx650_5 : StartupHSMach.HSM.warm_pair n2xc_650_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_650_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_650 (StartupHSMach.HSM.win n2lg_650 4 8 (length n2lg_650)) n2xc_650_5.
Local Strategy expand [n2xc_650_4].
Lemma n2wx650_4 : StartupHSMach.HSM.warm_pair n2xc_650_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_650_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_650 (StartupHSMach.HSM.win n2lg_650 3 8 (length n2lg_650)) n2xc_650_4.
Local Strategy expand [n2xc_650_3].
Lemma n2wx650_3 : StartupHSMach.HSM.warm_pair n2xc_650_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_650_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_650 (StartupHSMach.HSM.win n2lg_650 2 8 (length n2lg_650)) n2xc_650_3.
Local Strategy expand [n2xc_650_2].
Lemma n2wx650_2 : StartupHSMach.HSM.warm_pair n2xc_650_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_650_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_650 (StartupHSMach.HSM.win n2lg_650 1 8 (length n2lg_650)) n2xc_650_2.
Local Strategy expand [n2xc_650_1].
Lemma n2wx650_1 : StartupHSMach.HSM.warm_pair n2xc_650_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_650_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_650 (StartupHSMach.HSM.win n2lg_650 0 8 (length n2lg_650)) n2xc_650_1.
Local Strategy expand [n2xc_650_0].
Lemma n2wx650_0 : StartupHSMach.HSM.warm_pair n2xc_650_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2xE650 : AxSymExec3B.AX2B.mk_stxs n2bc_650 n2lg_650 AxSymExec3B.AX2B.nt_empty = n2xc_650_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win n2bc_650 n2lg_650 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition n2sc_650 := StartupHSMach.HSM.cl_scan n2bc_650 n2fs_650 n2xc_650_0.
Local Strategy expand [n2sc_650].
Lemma n2ws650 : StartupHSMach.HSM.warm_pair n2sc_650 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2gl_650 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_650)) (fst n2xc_650_0).
Local Strategy expand [n2gl_650].
Lemma n2wl650 : AsanStartupCertN2k.N2K.warm_pt n2gl_650 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_650_0 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_650 (fst n2xc_650_0) n2gl_650 (StartupHSMach.HSM.win (s_know n2fs_650) 0 16 (length (s_know n2fs_650))) (StartupHSMach.HSM.win (fst (fst n2sc_650)) 0 16 (length (s_know n2fs_650))).
Local Strategy expand [n2en_650_0].
Lemma n2we650_0 : StartupHSMach.HSM.warm_list n2en_650_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_650_1 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_650 (fst n2xc_650_0) n2gl_650 (StartupHSMach.HSM.win (s_know n2fs_650) 1 16 (length (s_know n2fs_650))) (StartupHSMach.HSM.win (fst (fst n2sc_650)) 1 16 (length (s_know n2fs_650))).
Local Strategy expand [n2en_650_1].
Lemma n2we650_1 : StartupHSMach.HSM.warm_list n2en_650_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_650_2 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_650 (fst n2xc_650_0) n2gl_650 (StartupHSMach.HSM.win (s_know n2fs_650) 2 16 (length (s_know n2fs_650))) (StartupHSMach.HSM.win (fst (fst n2sc_650)) 2 16 (length (s_know n2fs_650))).
Local Strategy expand [n2en_650_2].
Lemma n2we650_2 : StartupHSMach.HSM.warm_list n2en_650_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_650_3 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_650 (fst n2xc_650_0) n2gl_650 (StartupHSMach.HSM.win (s_know n2fs_650) 3 16 (length (s_know n2fs_650))) (StartupHSMach.HSM.win (fst (fst n2sc_650)) 3 16 (length (s_know n2fs_650))).
Local Strategy expand [n2en_650_3].
Lemma n2we650_3 : StartupHSMach.HSM.warm_list n2en_650_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_650_4 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_650 (fst n2xc_650_0) n2gl_650 (StartupHSMach.HSM.win (s_know n2fs_650) 4 16 (length (s_know n2fs_650))) (StartupHSMach.HSM.win (fst (fst n2sc_650)) 4 16 (length (s_know n2fs_650))).
Local Strategy expand [n2en_650_4].
Lemma n2we650_4 : StartupHSMach.HSM.warm_list n2en_650_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_650_5 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_650 (fst n2xc_650_0) n2gl_650 (StartupHSMach.HSM.win (s_know n2fs_650) 5 16 (length (s_know n2fs_650))) (StartupHSMach.HSM.win (fst (fst n2sc_650)) 5 16 (length (s_know n2fs_650))).
Local Strategy expand [n2en_650_5].
Lemma n2we650_5 : StartupHSMach.HSM.warm_list n2en_650_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_650_6 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_650 (fst n2xc_650_0) n2gl_650 (StartupHSMach.HSM.win (s_know n2fs_650) 6 16 (length (s_know n2fs_650))) (StartupHSMach.HSM.win (fst (fst n2sc_650)) 6 16 (length (s_know n2fs_650))).
Local Strategy expand [n2en_650_6].
Lemma n2we650_6 : StartupHSMach.HSM.warm_list n2en_650_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_650_7 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_650 (fst n2xc_650_0) n2gl_650 (StartupHSMach.HSM.win (s_know n2fs_650) 7 16 (length (s_know n2fs_650))) (StartupHSMach.HSM.win (fst (fst n2sc_650)) 7 16 (length (s_know n2fs_650))).
Local Strategy expand [n2en_650_7].
Lemma n2we650_7 : StartupHSMach.HSM.warm_list n2en_650_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_650_8 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_650 (fst n2xc_650_0) n2gl_650 (StartupHSMach.HSM.win (s_know n2fs_650) 8 16 (length (s_know n2fs_650))) (StartupHSMach.HSM.win (fst (fst n2sc_650)) 8 16 (length (s_know n2fs_650))).
Local Strategy expand [n2en_650_8].
Lemma n2we650_8 : StartupHSMach.HSM.warm_list n2en_650_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_650_9 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_650 (fst n2xc_650_0) n2gl_650 (StartupHSMach.HSM.win (s_know n2fs_650) 9 16 (length (s_know n2fs_650))) (StartupHSMach.HSM.win (fst (fst n2sc_650)) 9 16 (length (s_know n2fs_650))).
Local Strategy expand [n2en_650_9].
Lemma n2we650_9 : StartupHSMach.HSM.warm_list n2en_650_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_650_10 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_650 (fst n2xc_650_0) n2gl_650 (StartupHSMach.HSM.win (s_know n2fs_650) 10 16 (length (s_know n2fs_650))) (StartupHSMach.HSM.win (fst (fst n2sc_650)) 10 16 (length (s_know n2fs_650))).
Local Strategy expand [n2en_650_10].
Lemma n2we650_10 : StartupHSMach.HSM.warm_list n2en_650_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_650_11 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_650 (fst n2xc_650_0) n2gl_650 (StartupHSMach.HSM.win (s_know n2fs_650) 11 16 (length (s_know n2fs_650))) (StartupHSMach.HSM.win (fst (fst n2sc_650)) 11 16 (length (s_know n2fs_650))).
Local Strategy expand [n2en_650_11].
Lemma n2we650_11 : StartupHSMach.HSM.warm_list n2en_650_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_650_12 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_650 (fst n2xc_650_0) n2gl_650 (StartupHSMach.HSM.win (s_know n2fs_650) 12 16 (length (s_know n2fs_650))) (StartupHSMach.HSM.win (fst (fst n2sc_650)) 12 16 (length (s_know n2fs_650))).
Local Strategy expand [n2en_650_12].
Lemma n2we650_12 : StartupHSMach.HSM.warm_list n2en_650_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_650_13 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_650 (fst n2xc_650_0) n2gl_650 (StartupHSMach.HSM.win (s_know n2fs_650) 13 16 (length (s_know n2fs_650))) (StartupHSMach.HSM.win (fst (fst n2sc_650)) 13 16 (length (s_know n2fs_650))).
Local Strategy expand [n2en_650_13].
Lemma n2we650_13 : StartupHSMach.HSM.warm_list n2en_650_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_650_14 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_650 (fst n2xc_650_0) n2gl_650 (StartupHSMach.HSM.win (s_know n2fs_650) 14 16 (length (s_know n2fs_650))) (StartupHSMach.HSM.win (fst (fst n2sc_650)) 14 16 (length (s_know n2fs_650))).
Local Strategy expand [n2en_650_14].
Lemma n2we650_14 : StartupHSMach.HSM.warm_list n2en_650_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_650_15 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_650 (fst n2xc_650_0) n2gl_650 (StartupHSMach.HSM.win (s_know n2fs_650) 15 16 (length (s_know n2fs_650))) (StartupHSMach.HSM.win (fst (fst n2sc_650)) 15 16 (length (s_know n2fs_650))).
Local Strategy expand [n2en_650_15].
Lemma n2we650_15 : StartupHSMach.HSM.warm_list n2en_650_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_650 : list kentry := concat [n2en_650_0; n2en_650_1; n2en_650_2; n2en_650_3; n2en_650_4; n2en_650_5; n2en_650_6; n2en_650_7; n2en_650_8; n2en_650_9; n2en_650_10; n2en_650_11; n2en_650_12; n2en_650_13; n2en_650_14; n2en_650_15].
Local Strategy expand [n2en_650].
Lemma n2eE650 : AxSymExec3B.AX2B.entriesG n2bc_650 (fst n2xc_650_0) n2gl_650 (s_know n2fs_650) (fst (fst n2sc_650)) = n2en_650.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win n2bc_650 (fst n2xc_650_0) n2gl_650 (s_know n2fs_650) (fst (fst n2sc_650)) 16 eq_refl). reflexivity. Qed.
Definition n2st_650 : acs := StartupHSMach.HSM.cl_mk 453 n2st_649 n2fs_650 (StartupHSMach.HSM.cl_kn n2fs_650 n2lg_650 (StartupHSMach.HSM.cl_sp n2bc_650 n2xc_650_0) n2en_650).
Local Strategy expand [n2st_650].
Lemma n2wt650 : StartupHSMach.HSM.warm_acs n2st_650 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2q_650 : plan := StartupHSMach.HSM.rest 1 n2q_649.
Local Strategy expand [n2q_650].
Lemma n2gE650 : StartupHSMach.HSM.cl_log n2fs_650 = n2lg_650.
Proof. exact eq_refl. Qed.
Lemma n2xF650 : StartupHSMach.HSM.cl_stx n2bc_650 n2lg_650 = n2xc_650_0.
Proof. exact n2xE650. Qed.
Lemma n2sE650 : StartupHSMach.HSM.cl_scan n2bc_650 n2fs_650 n2xc_650_0 = n2sc_650.
Proof. exact eq_refl. Qed.
Lemma n2lE650 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_650)) (fst n2xc_650_0) = n2gl_650.
Proof. exact eq_refl. Qed.
Lemma n2eF650 : StartupHSMach.HSM.cl_en n2bc_650 n2fs_650 n2xc_650_0 (StartupHSMach.HSM.cl_scan n2bc_650 n2fs_650 n2xc_650_0) = n2en_650.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite n2sE650. rewrite n2lE650. exact n2eE650. Qed.
Lemma n2cc650 : StartupHSRunCut.RCUT.rcut_close 453 n2bc_650 n2st_649 n2fs_650 = Some n2st_650.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts 453 n2bc_650 n2st_649 n2fs_650). rewrite n2gE650. rewrite n2xF650. rewrite n2eF650. exact eq_refl. Qed.
Lemma n2ra650 : StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_650 n2kx_650 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_649 ++ STOPS BOTH) (102 + (102 + (102 + (102))))%nat (StartupHSRunCut.RCUT.rcut_start n2st_649) = n2l_650_4.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_650_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_650_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_650_3; reflexivity|]. unfold n2l_650_4; reflexivity. Qed.
Lemma n2bk650 : StartupHSRunCut.RCUT.rcut_bc n2st_649 = n2bc_650.
Proof. unfold n2bc_650. reflexivity. Qed.
Lemma n2kk650 : StartupHSRunCut.RCUT.rcut_kx n2st_649 = n2kx_650.
Proof. unfold n2kx_650. reflexivity. Qed.
Lemma n2qr650 : n2q_649 = PRun (AsanStartupCertNCm.NCM.pr_stops n2q_649) (AsanStartupCertNCm.NCM.pr_k n2q_649).
Proof. vm_cast_no_check (@eq_refl plan n2q_649). Qed.
Lemma n2fk650 : fresh_ok 453 n2st_649 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2lq650 : Nat.leb (102 + (102 + (102 + (102))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e650 : CK 2712 n2st_649 n2q_649 = CK 2711 n2st_650 n2q_650.
Proof. pose proof n2cc650 as H0. unfold n2fs_650 in H0. refine (eq_trans (f_equal (fun p => CK 2712 n2st_649 p) n2qr650) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF 2711 n2st_649 (AsanStartupCertNCm.NCM.pr_stops n2q_649) (AsanStartupCertNCm.NCM.pr_k n2q_649) (102 + (102 + (102 + (102))))%nat n2bc_650 n2kx_650 n2l_650_4 n2st_650 n2bk650 n2kk650 n2fk650 n2lq650 n2ra650 H0) as H. change (AsanStartupCertNCm.NCM.pr_k n2q_649) with n2q_650 in H. exact H. Qed.
Definition n2ma_651 := StartupHSMmap.HMM.mn_args BOTH 453 LIMIT_T n2st_650 true.
Local Strategy expand [n2ma_651].
Lemma n2wma651 : StartupHSMach.HSM.warm_opt n2ma_651 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2mf_651 := StartupHSMmap.HMM.mo_kf BOTH n2st_650 n2ma_651.
Local Strategy expand [n2mf_651].
Lemma n2wmf651 : StartupHSMach.HSM.warm_list n2mf_651 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2mgq_651_0 := StartupHSMmap.HMM.gk_part BOTH (kn n2st_650) (a_maps n2st_650) (StartupHSMmap.HMM.hq 0 (kn n2st_650)).
Local Strategy expand [n2mgq_651_0].
Lemma n2wmq651_0 : StartupHSMach.HSM.warm_list n2mgq_651_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2mgq_651_1 := StartupHSMmap.HMM.gk_part BOTH (kn n2st_650) (a_maps n2st_650) (StartupHSMmap.HMM.hq 1 (kn n2st_650)).
Local Strategy expand [n2mgq_651_1].
Lemma n2wmq651_1 : StartupHSMach.HSM.warm_list n2mgq_651_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2mgq_651_2 := StartupHSMmap.HMM.gk_part BOTH (kn n2st_650) (a_maps n2st_650) (StartupHSMmap.HMM.hq 2 (kn n2st_650)).
Local Strategy expand [n2mgq_651_2].
Lemma n2wmq651_2 : StartupHSMach.HSM.warm_list n2mgq_651_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2mgq_651_3 := StartupHSMmap.HMM.gk_part BOTH (kn n2st_650) (a_maps n2st_650) (StartupHSMmap.HMM.hq 3 (kn n2st_650)).
Local Strategy expand [n2mgq_651_3].
Lemma n2wmq651_3 : StartupHSMach.HSM.warm_list n2mgq_651_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2mg_651 := StartupHSMmap.HMM.gk_join BOTH [n2mgq_651_0; n2mgq_651_1; n2mgq_651_2; n2mgq_651_3].
Local Strategy expand [n2mg_651].
Lemma n2wmg651 : StartupHSMach.HSM.warm_list n2mg_651 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2mc_651 : acs := StartupHSMmap.HMM.mo_c1 n2st_650 KRW true n2ma_651 n2mf_651 n2mg_651.
Local Strategy expand [n2mc_651].
Lemma n2wmc651 : StartupHSMach.HSM.warm_acs n2mc_651 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2mo_651 := StartupHSMmap.HMM.mo_fin BOTH LIMIT_T n2st_650 true n2ma_651 n2mc_651.
Local Strategy expand [n2mo_651].
Lemma n2wmo651 : StartupHSMach.HSM.warm_opt n2mo_651 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2st_651 : acs := StartupHSMmap.HMM.optd n2mo_651 n2st_650.
Local Strategy expand [n2st_651].
Lemma n2wt651 : StartupHSMach.HSM.warm_acs n2st_651 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2q_651 : plan := StartupHSMach.HSM.rest 1 n2q_650.
Local Strategy expand [n2q_651].
Definition n2ka_651 : plan := AsanStartupCertN2mm.N2MM.pm_ka n2q_650.
Local Strategy expand [n2ka_651].
Lemma n2cq651 : StartupHSMach.HSM.cutl HZ 1 n2q_650 = PMmap n2ka_651 (PHandoff HZ).
Proof. vm_cast_no_check (@eq_refl plan (PMmap n2ka_651 (PHandoff HZ))). Qed.
Lemma n2gt651 : mmap_gate n2st_650 = Some (3%Z, 34%Z, true).
Proof. vm_cast_no_check (@eq_refl (option (Z * Z * bool)) (Some (3%Z, 34%Z, true))). Qed.
Lemma n2ec651 : is_ecall_at SEGS n2st_650 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2moe651 : n2mo_651 = Some n2st_651.
Proof. vm_cast_no_check (@eq_refl (option acs) (Some n2st_651)). Qed.
Lemma n2mn651 : mmap_null BOTH 453 LIMIT_T n2st_650 KRW true true = Some n2st_651.
Proof. rewrite (StartupHSMmap.HMM.mmap_null_staged_o BOTH 453 LIMIT_T n2st_650 KRW true true). rewrite (StartupHSMmap.HMM.mn_kg_windows BOTH n2st_650). exact n2moe651. Qed.
Lemma n2pc651 : CK 2711 n2st_650 (StartupHSMach.HSM.cutl HZ 1 n2q_650) = CErr 4 (PHandoff HZ) n2st_651.
Proof. rewrite n2cq651. refine (AsanStartupCertN2mm.N2MM.pmmap_handoff SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF 2709 n2st_650 n2ka_651 HZ n2st_651 n2ec651 _ hz2). rewrite (AsanStartupCertN2mm.N2MM.node_mmap2_null BOTH 453 LIMIT_T n2st_650 n2gt651). rewrite n2mn651. reflexivity. Qed.
Lemma n2ln651 : StartupHSMach.HSM.lin 1 n2q_650 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e651 : CK 2711 n2st_650 n2q_650 = CK 2710 n2st_651 n2q_651.
Proof. pose proof n2pc651 as H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2710 2711 None n2st_650 n2q_650 n2st_651 hz2 n2ln651 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_650) with n2q_651 in H. exact H. Qed.
Definition n2xz_5 : acs := Eval vm_compute in StartupHSMach.HSM.kn_set_exact n2st_651 [].
Definition n2xk_5_0 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_651) 0 8 (length (kn n2st_651)).
Definition n2xk_5_1 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_651) 1 8 (length (kn n2st_651)).
Definition n2xk_5_2 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_651) 2 8 (length (kn n2st_651)).
Definition n2xk_5_3 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_651) 3 8 (length (kn n2st_651)).
Definition n2xk_5_4 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_651) 4 8 (length (kn n2st_651)).
Definition n2xk_5_5 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_651) 5 8 (length (kn n2st_651)).
Definition n2xk_5_6 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_651) 6 8 (length (kn n2st_651)).
Definition n2xk_5_7 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_651) 7 8 (length (kn n2st_651)).
Definition n2xs_5 : acs := StartupHSMach.HSM.kn_set_exact n2xz_5 (concat [n2xk_5_0; n2xk_5_1; n2xk_5_2; n2xk_5_3; n2xk_5_4; n2xk_5_5; n2xk_5_6; n2xk_5_7]).
Definition n2xq_5 : plan := Eval vm_compute in n2q_651.
Lemma n2xsE_5 : n2st_651 = n2xs_5.
Proof. vm_cast_no_check (@eq_refl acs n2xs_5). Qed.
Lemma n2xqE_5 : n2q_651 = n2xq_5.
Proof. vm_cast_no_check (@eq_refl plan n2xq_5). Qed.
Lemma n2xe_5 : CK 2710 n2st_651 n2q_651 = CK 2710 n2xs_5 n2xq_5.
Proof. exact (f_equal2 (fun s q => CK 2710 s q) n2xsE_5 n2xqE_5). Qed.
