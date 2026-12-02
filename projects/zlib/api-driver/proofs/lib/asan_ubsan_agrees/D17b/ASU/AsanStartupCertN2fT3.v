(* SPDX-License-Identifier: MIT *)
(* Part 3 of 5 of AsanStartupCertN2fT's run (the target-limit twin: the same check at LIMIT_T) on the ASan+UBSan image for CONFIG_RSEQ = false (stage 2, startup2_plan),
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require AsanStartupCertN2fT1 AsanStartupCertN2fT2.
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

Definition n2r_326 : cres := CK 2674 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2xs_2 (StartupHSMach.HSM.cutl HZ 1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2xq_2).
Local Strategy expand [n2r_326].
Definition n2st_326 : acs := StartupHSMach.HSM.hole_st n2r_326 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2xs_2.
Local Strategy expand [n2st_326].
Definition n2q_326 : plan := StartupHSMach.HSM.rest 1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2xq_2.
Local Strategy expand [n2q_326].
Lemma n2pc326 : n2r_326 = CErr 4 (PHandoff HZ) n2st_326.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_326)). Qed.
Lemma n2ln326 : StartupHSMach.HSM.lin 1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2xq_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e326 : CK 2674 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2xs_2 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2xq_2 = CK 2673 n2st_326 n2q_326.
Proof. pose proof n2pc326 as H0. unfold n2r_326 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2673 2674 None OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2xs_2 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2xq_2 n2st_326 hz2 n2ln326 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2xq_2) with n2q_326 in H. exact H. Qed.
Definition n2r_327 : cres := CK 2673 n2st_326 (StartupHSMach.HSM.cutl HZ 1 n2q_326).
Local Strategy expand [n2r_327].
Definition n2st_327 : acs := StartupHSMach.HSM.hole_st n2r_327 n2st_326.
Local Strategy expand [n2st_327].
Definition n2q_327 : plan := StartupHSMach.HSM.rest 1 n2q_326.
Local Strategy expand [n2q_327].
Lemma n2pc327 : n2r_327 = CErr 4 (PHandoff HZ) n2st_327.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_327)). Qed.
Lemma n2ln327 : StartupHSMach.HSM.lin 1 n2q_326 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e327 : CK 2673 n2st_326 n2q_326 = CK 2672 n2st_327 n2q_327.
Proof. pose proof n2pc327 as H0. unfold n2r_327 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2672 2673 None n2st_326 n2q_326 n2st_327 hz2 n2ln327 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_326) with n2q_327 in H. exact H. Qed.
Definition n2r_328 : cres := CK 2672 n2st_327 (StartupHSMach.HSM.cutl HZ 1 n2q_327).
Local Strategy expand [n2r_328].
Definition n2st_328 : acs := StartupHSMach.HSM.hole_st n2r_328 n2st_327.
Local Strategy expand [n2st_328].
Definition n2q_328 : plan := StartupHSMach.HSM.rest 1 n2q_327.
Local Strategy expand [n2q_328].
Lemma n2pc328 : n2r_328 = CErr 4 (PHandoff HZ) n2st_328.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_328)). Qed.
Lemma n2ln328 : StartupHSMach.HSM.lin 1 n2q_327 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e328 : CK 2672 n2st_327 n2q_327 = CK 2671 n2st_328 n2q_328.
Proof. pose proof n2pc328 as H0. unfold n2r_328 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2671 2672 None n2st_327 n2q_327 n2st_328 hz2 n2ln328 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_327) with n2q_328 in H. exact H. Qed.
Definition n2r_329 : cres := CK 2671 n2st_328 (StartupHSMach.HSM.cutl HZ 1 n2q_328).
Local Strategy expand [n2r_329].
Definition n2st_329 : acs := StartupHSMach.HSM.hole_st n2r_329 n2st_328.
Local Strategy expand [n2st_329].
Definition n2q_329 : plan := StartupHSMach.HSM.rest 1 n2q_328.
Local Strategy expand [n2q_329].
Lemma n2pc329 : n2r_329 = CErr 4 (PHandoff HZ) n2st_329.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_329)). Qed.
Lemma n2ln329 : StartupHSMach.HSM.lin 1 n2q_328 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e329 : CK 2671 n2st_328 n2q_328 = CK 2670 n2st_329 n2q_329.
Proof. pose proof n2pc329 as H0. unfold n2r_329 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2670 2671 None n2st_328 n2q_328 n2st_329 hz2 n2ln329 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_328) with n2q_329 in H. exact H. Qed.
Definition n2r_330 : cres := CK 2670 n2st_329 (StartupHSMach.HSM.cutl HZ 1 n2q_329).
Local Strategy expand [n2r_330].
Definition n2st_330 : acs := StartupHSMach.HSM.hole_st n2r_330 n2st_329.
Local Strategy expand [n2st_330].
Definition n2q_330 : plan := StartupHSMach.HSM.rest 1 n2q_329.
Local Strategy expand [n2q_330].
Lemma n2pc330 : n2r_330 = CErr 4 (PHandoff HZ) n2st_330.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_330)). Qed.
Lemma n2ln330 : StartupHSMach.HSM.lin 1 n2q_329 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e330 : CK 2670 n2st_329 n2q_329 = CK 2669 n2st_330 n2q_330.
Proof. pose proof n2pc330 as H0. unfold n2r_330 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2669 2670 None n2st_329 n2q_329 n2st_330 hz2 n2ln330 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_329) with n2q_330 in H. exact H. Qed.
Definition n2r_331 : cres := CK 2669 n2st_330 (StartupHSMach.HSM.cutl HZ 1 n2q_330).
Local Strategy expand [n2r_331].
Definition n2st_331 : acs := StartupHSMach.HSM.hole_st n2r_331 n2st_330.
Local Strategy expand [n2st_331].
Definition n2q_331 : plan := StartupHSMach.HSM.rest 1 n2q_330.
Local Strategy expand [n2q_331].
Lemma n2pc331 : n2r_331 = CErr 4 (PHandoff HZ) n2st_331.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_331)). Qed.
Lemma n2ln331 : StartupHSMach.HSM.lin 1 n2q_330 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e331 : CK 2669 n2st_330 n2q_330 = CK 2668 n2st_331 n2q_331.
Proof. pose proof n2pc331 as H0. unfold n2r_331 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2668 2669 None n2st_330 n2q_330 n2st_331 hz2 n2ln331 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_330) with n2q_331 in H. exact H. Qed.
Definition n2r_332 : cres := CK 2668 n2st_331 (StartupHSMach.HSM.cutl HZ 1 n2q_331).
Local Strategy expand [n2r_332].
Definition n2st_332 : acs := StartupHSMach.HSM.hole_st n2r_332 n2st_331.
Local Strategy expand [n2st_332].
Definition n2q_332 : plan := StartupHSMach.HSM.rest 1 n2q_331.
Local Strategy expand [n2q_332].
Lemma n2pc332 : n2r_332 = CErr 4 (PHandoff HZ) n2st_332.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_332)). Qed.
Lemma n2ln332 : StartupHSMach.HSM.lin 1 n2q_331 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e332 : CK 2668 n2st_331 n2q_331 = CK 2667 n2st_332 n2q_332.
Proof. pose proof n2pc332 as H0. unfold n2r_332 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2667 2668 None n2st_331 n2q_331 n2st_332 hz2 n2ln332 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_331) with n2q_332 in H. exact H. Qed.
Definition n2r_333 : cres := CK 2667 n2st_332 (StartupHSMach.HSM.cutl HZ 1 n2q_332).
Local Strategy expand [n2r_333].
Definition n2st_333 : acs := StartupHSMach.HSM.hole_st n2r_333 n2st_332.
Local Strategy expand [n2st_333].
Definition n2q_333 : plan := StartupHSMach.HSM.rest 1 n2q_332.
Local Strategy expand [n2q_333].
Lemma n2pc333 : n2r_333 = CErr 4 (PHandoff HZ) n2st_333.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_333)). Qed.
Lemma n2ln333 : StartupHSMach.HSM.lin 1 n2q_332 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e333 : CK 2667 n2st_332 n2q_332 = CK 2666 n2st_333 n2q_333.
Proof. pose proof n2pc333 as H0. unfold n2r_333 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2666 2667 None n2st_332 n2q_332 n2st_333 hz2 n2ln333 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_332) with n2q_333 in H. exact H. Qed.
Definition n2r_334 : cres := CK 2666 n2st_333 (StartupHSMach.HSM.cutl HZ 1 n2q_333).
Local Strategy expand [n2r_334].
Definition n2st_334 : acs := StartupHSMach.HSM.hole_st n2r_334 n2st_333.
Local Strategy expand [n2st_334].
Definition n2q_334 : plan := StartupHSMach.HSM.rest 1 n2q_333.
Local Strategy expand [n2q_334].
Lemma n2pc334 : n2r_334 = CErr 4 (PHandoff HZ) n2st_334.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_334)). Qed.
Lemma n2ln334 : StartupHSMach.HSM.lin 1 n2q_333 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e334 : CK 2666 n2st_333 n2q_333 = CK 2665 n2st_334 n2q_334.
Proof. pose proof n2pc334 as H0. unfold n2r_334 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2665 2666 None n2st_333 n2q_333 n2st_334 hz2 n2ln334 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_333) with n2q_334 in H. exact H. Qed.
Definition n2r_335 : cres := CK 2665 n2st_334 (StartupHSMach.HSM.cutl HZ 1 n2q_334).
Local Strategy expand [n2r_335].
Definition n2st_335 : acs := StartupHSMach.HSM.hole_st n2r_335 n2st_334.
Local Strategy expand [n2st_335].
Definition n2q_335 : plan := StartupHSMach.HSM.rest 1 n2q_334.
Local Strategy expand [n2q_335].
Lemma n2pc335 : n2r_335 = CErr 4 (PHandoff HZ) n2st_335.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_335)). Qed.
Lemma n2ln335 : StartupHSMach.HSM.lin 1 n2q_334 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e335 : CK 2665 n2st_334 n2q_334 = CK 2664 n2st_335 n2q_335.
Proof. pose proof n2pc335 as H0. unfold n2r_335 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2664 2665 None n2st_334 n2q_334 n2st_335 hz2 n2ln335 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_334) with n2q_335 in H. exact H. Qed.
Definition n2r_336 : cres := CK 2664 n2st_335 (StartupHSMach.HSM.cutl HZ 1 n2q_335).
Local Strategy expand [n2r_336].
Definition n2st_336 : acs := StartupHSMach.HSM.hole_st n2r_336 n2st_335.
Local Strategy expand [n2st_336].
Definition n2q_336 : plan := StartupHSMach.HSM.rest 1 n2q_335.
Local Strategy expand [n2q_336].
Lemma n2pc336 : n2r_336 = CErr 4 (PHandoff HZ) n2st_336.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_336)). Qed.
Lemma n2ln336 : StartupHSMach.HSM.lin 1 n2q_335 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e336 : CK 2664 n2st_335 n2q_335 = CK 2663 n2st_336 n2q_336.
Proof. pose proof n2pc336 as H0. unfold n2r_336 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2663 2664 None n2st_335 n2q_335 n2st_336 hz2 n2ln336 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_335) with n2q_336 in H. exact H. Qed.
Definition n2r_337 : cres := CK 2663 n2st_336 (StartupHSMach.HSM.cutl HZ 1 n2q_336).
Local Strategy expand [n2r_337].
Definition n2st_337 : acs := StartupHSMach.HSM.hole_st n2r_337 n2st_336.
Local Strategy expand [n2st_337].
Definition n2q_337 : plan := StartupHSMach.HSM.rest 1 n2q_336.
Local Strategy expand [n2q_337].
Lemma n2pc337 : n2r_337 = CErr 4 (PHandoff HZ) n2st_337.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_337)). Qed.
Lemma n2ln337 : StartupHSMach.HSM.lin 1 n2q_336 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e337 : CK 2663 n2st_336 n2q_336 = CK 2662 n2st_337 n2q_337.
Proof. pose proof n2pc337 as H0. unfold n2r_337 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2662 2663 None n2st_336 n2q_336 n2st_337 hz2 n2ln337 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_336) with n2q_337 in H. exact H. Qed.
Definition n2r_338 : cres := CK 2662 n2st_337 (StartupHSMach.HSM.cutl HZ 1 n2q_337).
Local Strategy expand [n2r_338].
Definition n2st_338 : acs := StartupHSMach.HSM.hole_st n2r_338 n2st_337.
Local Strategy expand [n2st_338].
Definition n2q_338 : plan := StartupHSMach.HSM.rest 1 n2q_337.
Local Strategy expand [n2q_338].
Lemma n2pc338 : n2r_338 = CErr 4 (PHandoff HZ) n2st_338.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_338)). Qed.
Lemma n2ln338 : StartupHSMach.HSM.lin 1 n2q_337 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e338 : CK 2662 n2st_337 n2q_337 = CK 2661 n2st_338 n2q_338.
Proof. pose proof n2pc338 as H0. unfold n2r_338 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2661 2662 None n2st_337 n2q_337 n2st_338 hz2 n2ln338 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_337) with n2q_338 in H. exact H. Qed.
Definition n2r_339 : cres := CK 2661 n2st_338 (StartupHSMach.HSM.cutl HZ 1 n2q_338).
Local Strategy expand [n2r_339].
Definition n2st_339 : acs := StartupHSMach.HSM.hole_st n2r_339 n2st_338.
Local Strategy expand [n2st_339].
Definition n2q_339 : plan := StartupHSMach.HSM.rest 1 n2q_338.
Local Strategy expand [n2q_339].
Lemma n2pc339 : n2r_339 = CErr 4 (PHandoff HZ) n2st_339.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_339)). Qed.
Lemma n2ln339 : StartupHSMach.HSM.lin 1 n2q_338 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e339 : CK 2661 n2st_338 n2q_338 = CK 2660 n2st_339 n2q_339.
Proof. pose proof n2pc339 as H0. unfold n2r_339 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2660 2661 None n2st_338 n2q_338 n2st_339 hz2 n2ln339 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_338) with n2q_339 in H. exact H. Qed.
Definition n2bc_340 := StartupHSRunCut.RCUT.rcut_bc n2st_339.
Local Strategy expand [n2bc_340].
Definition n2kx_340 := StartupHSRunCut.RCUT.rcut_kx n2st_339.
Local Strategy expand [n2kx_340].
Definition n2l_340_1 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_340 n2kx_340 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_339 ++ STOPS BOTH) 120 (StartupHSRunCut.RCUT.rcut_start n2st_339).
Local Strategy expand [n2l_340_1].
Lemma n2w340_1 : AsanStartupCertNCm.NCM.warm_rcl n2l_340_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_340_2 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_340 n2kx_340 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_339 ++ STOPS BOTH) 120 n2l_340_1.
Local Strategy expand [n2l_340_2].
Lemma n2w340_2 : AsanStartupCertNCm.NCM.warm_rcl n2l_340_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_340_3 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_340 n2kx_340 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_339 ++ STOPS BOTH) 120 n2l_340_2.
Local Strategy expand [n2l_340_3].
Lemma n2w340_3 : AsanStartupCertNCm.NCM.warm_rcl n2l_340_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2fs_340 : sym_state := StartupHSRunCut.RCUT.rcut_fin SEGS n2bc_340 n2kx_340 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_339 ++ STOPS BOTH) (BF - (120 + (120 + (120)))%nat) n2l_340_3.
Local Strategy expand [n2fs_340].
Lemma n2wf340 : StartupHSMach.HSM.warm_ss n2fs_340 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2lg_340 : list sentry := StartupHSMach.HSM.cl_log n2fs_340.
Local Strategy expand [n2lg_340].
Lemma n2wg340 : StartupHSMach.HSM.warm_list n2lg_340 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_340_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [n2xc_340_8].
Definition n2xc_340_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_340 (StartupHSMach.HSM.win n2lg_340 7 8 (length n2lg_340)) n2xc_340_8.
Local Strategy expand [n2xc_340_7].
Lemma n2wx340_7 : StartupHSMach.HSM.warm_pair n2xc_340_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_340_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_340 (StartupHSMach.HSM.win n2lg_340 6 8 (length n2lg_340)) n2xc_340_7.
Local Strategy expand [n2xc_340_6].
Lemma n2wx340_6 : StartupHSMach.HSM.warm_pair n2xc_340_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_340_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_340 (StartupHSMach.HSM.win n2lg_340 5 8 (length n2lg_340)) n2xc_340_6.
Local Strategy expand [n2xc_340_5].
Lemma n2wx340_5 : StartupHSMach.HSM.warm_pair n2xc_340_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_340_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_340 (StartupHSMach.HSM.win n2lg_340 4 8 (length n2lg_340)) n2xc_340_5.
Local Strategy expand [n2xc_340_4].
Lemma n2wx340_4 : StartupHSMach.HSM.warm_pair n2xc_340_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_340_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_340 (StartupHSMach.HSM.win n2lg_340 3 8 (length n2lg_340)) n2xc_340_4.
Local Strategy expand [n2xc_340_3].
Lemma n2wx340_3 : StartupHSMach.HSM.warm_pair n2xc_340_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_340_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_340 (StartupHSMach.HSM.win n2lg_340 2 8 (length n2lg_340)) n2xc_340_3.
Local Strategy expand [n2xc_340_2].
Lemma n2wx340_2 : StartupHSMach.HSM.warm_pair n2xc_340_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_340_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_340 (StartupHSMach.HSM.win n2lg_340 1 8 (length n2lg_340)) n2xc_340_2.
Local Strategy expand [n2xc_340_1].
Lemma n2wx340_1 : StartupHSMach.HSM.warm_pair n2xc_340_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_340_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_340 (StartupHSMach.HSM.win n2lg_340 0 8 (length n2lg_340)) n2xc_340_1.
Local Strategy expand [n2xc_340_0].
Lemma n2wx340_0 : StartupHSMach.HSM.warm_pair n2xc_340_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2xE340 : AxSymExec3B.AX2B.mk_stxs n2bc_340 n2lg_340 AxSymExec3B.AX2B.nt_empty = n2xc_340_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win n2bc_340 n2lg_340 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition n2sc_340 := StartupHSMach.HSM.cl_scan n2bc_340 n2fs_340 n2xc_340_0.
Local Strategy expand [n2sc_340].
Lemma n2ws340 : StartupHSMach.HSM.warm_pair n2sc_340 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2gl_340 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_340)) (fst n2xc_340_0).
Local Strategy expand [n2gl_340].
Lemma n2wl340 : AsanStartupCertN2k.N2K.warm_pt n2gl_340 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_340_0 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_340 (fst n2xc_340_0) n2gl_340 (StartupHSMach.HSM.win (s_know n2fs_340) 0 16 (length (s_know n2fs_340))) (StartupHSMach.HSM.win (fst (fst n2sc_340)) 0 16 (length (s_know n2fs_340))).
Local Strategy expand [n2en_340_0].
Lemma n2we340_0 : StartupHSMach.HSM.warm_list n2en_340_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_340_1 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_340 (fst n2xc_340_0) n2gl_340 (StartupHSMach.HSM.win (s_know n2fs_340) 1 16 (length (s_know n2fs_340))) (StartupHSMach.HSM.win (fst (fst n2sc_340)) 1 16 (length (s_know n2fs_340))).
Local Strategy expand [n2en_340_1].
Lemma n2we340_1 : StartupHSMach.HSM.warm_list n2en_340_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_340_2 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_340 (fst n2xc_340_0) n2gl_340 (StartupHSMach.HSM.win (s_know n2fs_340) 2 16 (length (s_know n2fs_340))) (StartupHSMach.HSM.win (fst (fst n2sc_340)) 2 16 (length (s_know n2fs_340))).
Local Strategy expand [n2en_340_2].
Lemma n2we340_2 : StartupHSMach.HSM.warm_list n2en_340_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_340_3 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_340 (fst n2xc_340_0) n2gl_340 (StartupHSMach.HSM.win (s_know n2fs_340) 3 16 (length (s_know n2fs_340))) (StartupHSMach.HSM.win (fst (fst n2sc_340)) 3 16 (length (s_know n2fs_340))).
Local Strategy expand [n2en_340_3].
Lemma n2we340_3 : StartupHSMach.HSM.warm_list n2en_340_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_340_4 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_340 (fst n2xc_340_0) n2gl_340 (StartupHSMach.HSM.win (s_know n2fs_340) 4 16 (length (s_know n2fs_340))) (StartupHSMach.HSM.win (fst (fst n2sc_340)) 4 16 (length (s_know n2fs_340))).
Local Strategy expand [n2en_340_4].
Lemma n2we340_4 : StartupHSMach.HSM.warm_list n2en_340_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_340_5 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_340 (fst n2xc_340_0) n2gl_340 (StartupHSMach.HSM.win (s_know n2fs_340) 5 16 (length (s_know n2fs_340))) (StartupHSMach.HSM.win (fst (fst n2sc_340)) 5 16 (length (s_know n2fs_340))).
Local Strategy expand [n2en_340_5].
Lemma n2we340_5 : StartupHSMach.HSM.warm_list n2en_340_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_340_6 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_340 (fst n2xc_340_0) n2gl_340 (StartupHSMach.HSM.win (s_know n2fs_340) 6 16 (length (s_know n2fs_340))) (StartupHSMach.HSM.win (fst (fst n2sc_340)) 6 16 (length (s_know n2fs_340))).
Local Strategy expand [n2en_340_6].
Lemma n2we340_6 : StartupHSMach.HSM.warm_list n2en_340_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_340_7 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_340 (fst n2xc_340_0) n2gl_340 (StartupHSMach.HSM.win (s_know n2fs_340) 7 16 (length (s_know n2fs_340))) (StartupHSMach.HSM.win (fst (fst n2sc_340)) 7 16 (length (s_know n2fs_340))).
Local Strategy expand [n2en_340_7].
Lemma n2we340_7 : StartupHSMach.HSM.warm_list n2en_340_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_340_8 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_340 (fst n2xc_340_0) n2gl_340 (StartupHSMach.HSM.win (s_know n2fs_340) 8 16 (length (s_know n2fs_340))) (StartupHSMach.HSM.win (fst (fst n2sc_340)) 8 16 (length (s_know n2fs_340))).
Local Strategy expand [n2en_340_8].
Lemma n2we340_8 : StartupHSMach.HSM.warm_list n2en_340_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_340_9 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_340 (fst n2xc_340_0) n2gl_340 (StartupHSMach.HSM.win (s_know n2fs_340) 9 16 (length (s_know n2fs_340))) (StartupHSMach.HSM.win (fst (fst n2sc_340)) 9 16 (length (s_know n2fs_340))).
Local Strategy expand [n2en_340_9].
Lemma n2we340_9 : StartupHSMach.HSM.warm_list n2en_340_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_340_10 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_340 (fst n2xc_340_0) n2gl_340 (StartupHSMach.HSM.win (s_know n2fs_340) 10 16 (length (s_know n2fs_340))) (StartupHSMach.HSM.win (fst (fst n2sc_340)) 10 16 (length (s_know n2fs_340))).
Local Strategy expand [n2en_340_10].
Lemma n2we340_10 : StartupHSMach.HSM.warm_list n2en_340_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_340_11 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_340 (fst n2xc_340_0) n2gl_340 (StartupHSMach.HSM.win (s_know n2fs_340) 11 16 (length (s_know n2fs_340))) (StartupHSMach.HSM.win (fst (fst n2sc_340)) 11 16 (length (s_know n2fs_340))).
Local Strategy expand [n2en_340_11].
Lemma n2we340_11 : StartupHSMach.HSM.warm_list n2en_340_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_340_12 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_340 (fst n2xc_340_0) n2gl_340 (StartupHSMach.HSM.win (s_know n2fs_340) 12 16 (length (s_know n2fs_340))) (StartupHSMach.HSM.win (fst (fst n2sc_340)) 12 16 (length (s_know n2fs_340))).
Local Strategy expand [n2en_340_12].
Lemma n2we340_12 : StartupHSMach.HSM.warm_list n2en_340_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_340_13 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_340 (fst n2xc_340_0) n2gl_340 (StartupHSMach.HSM.win (s_know n2fs_340) 13 16 (length (s_know n2fs_340))) (StartupHSMach.HSM.win (fst (fst n2sc_340)) 13 16 (length (s_know n2fs_340))).
Local Strategy expand [n2en_340_13].
Lemma n2we340_13 : StartupHSMach.HSM.warm_list n2en_340_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_340_14 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_340 (fst n2xc_340_0) n2gl_340 (StartupHSMach.HSM.win (s_know n2fs_340) 14 16 (length (s_know n2fs_340))) (StartupHSMach.HSM.win (fst (fst n2sc_340)) 14 16 (length (s_know n2fs_340))).
Local Strategy expand [n2en_340_14].
Lemma n2we340_14 : StartupHSMach.HSM.warm_list n2en_340_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_340_15 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_340 (fst n2xc_340_0) n2gl_340 (StartupHSMach.HSM.win (s_know n2fs_340) 15 16 (length (s_know n2fs_340))) (StartupHSMach.HSM.win (fst (fst n2sc_340)) 15 16 (length (s_know n2fs_340))).
Local Strategy expand [n2en_340_15].
Lemma n2we340_15 : StartupHSMach.HSM.warm_list n2en_340_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_340 : list kentry := concat [n2en_340_0; n2en_340_1; n2en_340_2; n2en_340_3; n2en_340_4; n2en_340_5; n2en_340_6; n2en_340_7; n2en_340_8; n2en_340_9; n2en_340_10; n2en_340_11; n2en_340_12; n2en_340_13; n2en_340_14; n2en_340_15].
Local Strategy expand [n2en_340].
Lemma n2eE340 : AxSymExec3B.AX2B.entriesG n2bc_340 (fst n2xc_340_0) n2gl_340 (s_know n2fs_340) (fst (fst n2sc_340)) = n2en_340.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win n2bc_340 (fst n2xc_340_0) n2gl_340 (s_know n2fs_340) (fst (fst n2sc_340)) 16 eq_refl). reflexivity. Qed.
Definition n2st_340 : acs := StartupHSMach.HSM.cl_mk 453 n2st_339 n2fs_340 (StartupHSMach.HSM.cl_kn n2fs_340 n2lg_340 (StartupHSMach.HSM.cl_sp n2bc_340 n2xc_340_0) n2en_340).
Local Strategy expand [n2st_340].
Lemma n2wt340 : StartupHSMach.HSM.warm_acs n2st_340 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2q_340 : plan := StartupHSMach.HSM.rest 1 n2q_339.
Local Strategy expand [n2q_340].
Lemma n2gE340 : StartupHSMach.HSM.cl_log n2fs_340 = n2lg_340.
Proof. exact eq_refl. Qed.
Lemma n2xF340 : StartupHSMach.HSM.cl_stx n2bc_340 n2lg_340 = n2xc_340_0.
Proof. exact n2xE340. Qed.
Lemma n2sE340 : StartupHSMach.HSM.cl_scan n2bc_340 n2fs_340 n2xc_340_0 = n2sc_340.
Proof. exact eq_refl. Qed.
Lemma n2lE340 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_340)) (fst n2xc_340_0) = n2gl_340.
Proof. exact eq_refl. Qed.
Lemma n2eF340 : StartupHSMach.HSM.cl_en n2bc_340 n2fs_340 n2xc_340_0 (StartupHSMach.HSM.cl_scan n2bc_340 n2fs_340 n2xc_340_0) = n2en_340.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite n2sE340. rewrite n2lE340. exact n2eE340. Qed.
Lemma n2cc340 : StartupHSRunCut.RCUT.rcut_close 453 n2bc_340 n2st_339 n2fs_340 = Some n2st_340.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts 453 n2bc_340 n2st_339 n2fs_340). rewrite n2gE340. rewrite n2xF340. rewrite n2eF340. exact eq_refl. Qed.
Lemma n2ra340 : StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_340 n2kx_340 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_339 ++ STOPS BOTH) (120 + (120 + (120)))%nat (StartupHSRunCut.RCUT.rcut_start n2st_339) = n2l_340_3.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_340_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_340_2; reflexivity|]. unfold n2l_340_3; reflexivity. Qed.
Lemma n2bk340 : StartupHSRunCut.RCUT.rcut_bc n2st_339 = n2bc_340.
Proof. unfold n2bc_340. reflexivity. Qed.
Lemma n2kk340 : StartupHSRunCut.RCUT.rcut_kx n2st_339 = n2kx_340.
Proof. unfold n2kx_340. reflexivity. Qed.
Lemma n2qr340 : n2q_339 = PRun (AsanStartupCertNCm.NCM.pr_stops n2q_339) (AsanStartupCertNCm.NCM.pr_k n2q_339).
Proof. vm_cast_no_check (@eq_refl plan n2q_339). Qed.
Lemma n2fk340 : fresh_ok 453 n2st_339 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2lq340 : Nat.leb (120 + (120 + (120)))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e340 : CK 2660 n2st_339 n2q_339 = CK 2659 n2st_340 n2q_340.
Proof. pose proof n2cc340 as H0. unfold n2fs_340 in H0. refine (eq_trans (f_equal (fun p => CK 2660 n2st_339 p) n2qr340) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF 2659 n2st_339 (AsanStartupCertNCm.NCM.pr_stops n2q_339) (AsanStartupCertNCm.NCM.pr_k n2q_339) (120 + (120 + (120)))%nat n2bc_340 n2kx_340 n2l_340_3 n2st_340 n2bk340 n2kk340 n2fk340 n2lq340 n2ra340 H0) as H. change (AsanStartupCertNCm.NCM.pr_k n2q_339) with n2q_340 in H. exact H. Qed.
Definition n2r_341 : cres := CK 2659 n2st_340 (StartupHSMach.HSM.cutl HZ 1 n2q_340).
Local Strategy expand [n2r_341].
Definition n2st_341 : acs := StartupHSMach.HSM.hole_st n2r_341 n2st_340.
Local Strategy expand [n2st_341].
Definition n2q_341 : plan := StartupHSMach.HSM.rest 1 n2q_340.
Local Strategy expand [n2q_341].
Lemma n2pc341 : n2r_341 = CErr 4 (PHandoff HZ) n2st_341.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_341)). Qed.
Lemma n2ln341 : StartupHSMach.HSM.lin 1 n2q_340 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e341 : CK 2659 n2st_340 n2q_340 = CK 2658 n2st_341 n2q_341.
Proof. pose proof n2pc341 as H0. unfold n2r_341 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2658 2659 None n2st_340 n2q_340 n2st_341 hz2 n2ln341 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_340) with n2q_341 in H. exact H. Qed.
Definition n2bc_342 := StartupHSRunCut.RCUT.rcut_bc n2st_341.
Local Strategy expand [n2bc_342].
Definition n2kx_342 := StartupHSRunCut.RCUT.rcut_kx n2st_341.
Local Strategy expand [n2kx_342].
Definition n2l_342_1 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_342 n2kx_342 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_341 ++ STOPS BOTH) 120 (StartupHSRunCut.RCUT.rcut_start n2st_341).
Local Strategy expand [n2l_342_1].
Lemma n2w342_1 : AsanStartupCertNCm.NCM.warm_rcl n2l_342_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_342_2 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_342 n2kx_342 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_341 ++ STOPS BOTH) 120 n2l_342_1.
Local Strategy expand [n2l_342_2].
Lemma n2w342_2 : AsanStartupCertNCm.NCM.warm_rcl n2l_342_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_342_3 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_342 n2kx_342 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_341 ++ STOPS BOTH) 120 n2l_342_2.
Local Strategy expand [n2l_342_3].
Lemma n2w342_3 : AsanStartupCertNCm.NCM.warm_rcl n2l_342_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2fs_342 : sym_state := StartupHSRunCut.RCUT.rcut_fin SEGS n2bc_342 n2kx_342 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_341 ++ STOPS BOTH) (BF - (120 + (120 + (120)))%nat) n2l_342_3.
Local Strategy expand [n2fs_342].
Lemma n2wf342 : StartupHSMach.HSM.warm_ss n2fs_342 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2lg_342 : list sentry := StartupHSMach.HSM.cl_log n2fs_342.
Local Strategy expand [n2lg_342].
Lemma n2wg342 : StartupHSMach.HSM.warm_list n2lg_342 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_342_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [n2xc_342_8].
Definition n2xc_342_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_342 (StartupHSMach.HSM.win n2lg_342 7 8 (length n2lg_342)) n2xc_342_8.
Local Strategy expand [n2xc_342_7].
Lemma n2wx342_7 : StartupHSMach.HSM.warm_pair n2xc_342_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_342_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_342 (StartupHSMach.HSM.win n2lg_342 6 8 (length n2lg_342)) n2xc_342_7.
Local Strategy expand [n2xc_342_6].
Lemma n2wx342_6 : StartupHSMach.HSM.warm_pair n2xc_342_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_342_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_342 (StartupHSMach.HSM.win n2lg_342 5 8 (length n2lg_342)) n2xc_342_6.
Local Strategy expand [n2xc_342_5].
Lemma n2wx342_5 : StartupHSMach.HSM.warm_pair n2xc_342_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_342_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_342 (StartupHSMach.HSM.win n2lg_342 4 8 (length n2lg_342)) n2xc_342_5.
Local Strategy expand [n2xc_342_4].
Lemma n2wx342_4 : StartupHSMach.HSM.warm_pair n2xc_342_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_342_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_342 (StartupHSMach.HSM.win n2lg_342 3 8 (length n2lg_342)) n2xc_342_4.
Local Strategy expand [n2xc_342_3].
Lemma n2wx342_3 : StartupHSMach.HSM.warm_pair n2xc_342_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_342_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_342 (StartupHSMach.HSM.win n2lg_342 2 8 (length n2lg_342)) n2xc_342_3.
Local Strategy expand [n2xc_342_2].
Lemma n2wx342_2 : StartupHSMach.HSM.warm_pair n2xc_342_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_342_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_342 (StartupHSMach.HSM.win n2lg_342 1 8 (length n2lg_342)) n2xc_342_2.
Local Strategy expand [n2xc_342_1].
Lemma n2wx342_1 : StartupHSMach.HSM.warm_pair n2xc_342_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_342_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_342 (StartupHSMach.HSM.win n2lg_342 0 8 (length n2lg_342)) n2xc_342_1.
Local Strategy expand [n2xc_342_0].
Lemma n2wx342_0 : StartupHSMach.HSM.warm_pair n2xc_342_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2xE342 : AxSymExec3B.AX2B.mk_stxs n2bc_342 n2lg_342 AxSymExec3B.AX2B.nt_empty = n2xc_342_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win n2bc_342 n2lg_342 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition n2sc_342 := StartupHSMach.HSM.cl_scan n2bc_342 n2fs_342 n2xc_342_0.
Local Strategy expand [n2sc_342].
Lemma n2ws342 : StartupHSMach.HSM.warm_pair n2sc_342 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2gl_342 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_342)) (fst n2xc_342_0).
Local Strategy expand [n2gl_342].
Lemma n2wl342 : AsanStartupCertN2k.N2K.warm_pt n2gl_342 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_342_0 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_342 (fst n2xc_342_0) n2gl_342 (StartupHSMach.HSM.win (s_know n2fs_342) 0 16 (length (s_know n2fs_342))) (StartupHSMach.HSM.win (fst (fst n2sc_342)) 0 16 (length (s_know n2fs_342))).
Local Strategy expand [n2en_342_0].
Lemma n2we342_0 : StartupHSMach.HSM.warm_list n2en_342_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_342_1 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_342 (fst n2xc_342_0) n2gl_342 (StartupHSMach.HSM.win (s_know n2fs_342) 1 16 (length (s_know n2fs_342))) (StartupHSMach.HSM.win (fst (fst n2sc_342)) 1 16 (length (s_know n2fs_342))).
Local Strategy expand [n2en_342_1].
Lemma n2we342_1 : StartupHSMach.HSM.warm_list n2en_342_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_342_2 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_342 (fst n2xc_342_0) n2gl_342 (StartupHSMach.HSM.win (s_know n2fs_342) 2 16 (length (s_know n2fs_342))) (StartupHSMach.HSM.win (fst (fst n2sc_342)) 2 16 (length (s_know n2fs_342))).
Local Strategy expand [n2en_342_2].
Lemma n2we342_2 : StartupHSMach.HSM.warm_list n2en_342_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_342_3 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_342 (fst n2xc_342_0) n2gl_342 (StartupHSMach.HSM.win (s_know n2fs_342) 3 16 (length (s_know n2fs_342))) (StartupHSMach.HSM.win (fst (fst n2sc_342)) 3 16 (length (s_know n2fs_342))).
Local Strategy expand [n2en_342_3].
Lemma n2we342_3 : StartupHSMach.HSM.warm_list n2en_342_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_342_4 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_342 (fst n2xc_342_0) n2gl_342 (StartupHSMach.HSM.win (s_know n2fs_342) 4 16 (length (s_know n2fs_342))) (StartupHSMach.HSM.win (fst (fst n2sc_342)) 4 16 (length (s_know n2fs_342))).
Local Strategy expand [n2en_342_4].
Lemma n2we342_4 : StartupHSMach.HSM.warm_list n2en_342_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_342_5 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_342 (fst n2xc_342_0) n2gl_342 (StartupHSMach.HSM.win (s_know n2fs_342) 5 16 (length (s_know n2fs_342))) (StartupHSMach.HSM.win (fst (fst n2sc_342)) 5 16 (length (s_know n2fs_342))).
Local Strategy expand [n2en_342_5].
Lemma n2we342_5 : StartupHSMach.HSM.warm_list n2en_342_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_342_6 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_342 (fst n2xc_342_0) n2gl_342 (StartupHSMach.HSM.win (s_know n2fs_342) 6 16 (length (s_know n2fs_342))) (StartupHSMach.HSM.win (fst (fst n2sc_342)) 6 16 (length (s_know n2fs_342))).
Local Strategy expand [n2en_342_6].
Lemma n2we342_6 : StartupHSMach.HSM.warm_list n2en_342_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_342_7 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_342 (fst n2xc_342_0) n2gl_342 (StartupHSMach.HSM.win (s_know n2fs_342) 7 16 (length (s_know n2fs_342))) (StartupHSMach.HSM.win (fst (fst n2sc_342)) 7 16 (length (s_know n2fs_342))).
Local Strategy expand [n2en_342_7].
Lemma n2we342_7 : StartupHSMach.HSM.warm_list n2en_342_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_342_8 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_342 (fst n2xc_342_0) n2gl_342 (StartupHSMach.HSM.win (s_know n2fs_342) 8 16 (length (s_know n2fs_342))) (StartupHSMach.HSM.win (fst (fst n2sc_342)) 8 16 (length (s_know n2fs_342))).
Local Strategy expand [n2en_342_8].
Lemma n2we342_8 : StartupHSMach.HSM.warm_list n2en_342_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_342_9 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_342 (fst n2xc_342_0) n2gl_342 (StartupHSMach.HSM.win (s_know n2fs_342) 9 16 (length (s_know n2fs_342))) (StartupHSMach.HSM.win (fst (fst n2sc_342)) 9 16 (length (s_know n2fs_342))).
Local Strategy expand [n2en_342_9].
Lemma n2we342_9 : StartupHSMach.HSM.warm_list n2en_342_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_342_10 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_342 (fst n2xc_342_0) n2gl_342 (StartupHSMach.HSM.win (s_know n2fs_342) 10 16 (length (s_know n2fs_342))) (StartupHSMach.HSM.win (fst (fst n2sc_342)) 10 16 (length (s_know n2fs_342))).
Local Strategy expand [n2en_342_10].
Lemma n2we342_10 : StartupHSMach.HSM.warm_list n2en_342_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_342_11 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_342 (fst n2xc_342_0) n2gl_342 (StartupHSMach.HSM.win (s_know n2fs_342) 11 16 (length (s_know n2fs_342))) (StartupHSMach.HSM.win (fst (fst n2sc_342)) 11 16 (length (s_know n2fs_342))).
Local Strategy expand [n2en_342_11].
Lemma n2we342_11 : StartupHSMach.HSM.warm_list n2en_342_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_342_12 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_342 (fst n2xc_342_0) n2gl_342 (StartupHSMach.HSM.win (s_know n2fs_342) 12 16 (length (s_know n2fs_342))) (StartupHSMach.HSM.win (fst (fst n2sc_342)) 12 16 (length (s_know n2fs_342))).
Local Strategy expand [n2en_342_12].
Lemma n2we342_12 : StartupHSMach.HSM.warm_list n2en_342_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_342_13 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_342 (fst n2xc_342_0) n2gl_342 (StartupHSMach.HSM.win (s_know n2fs_342) 13 16 (length (s_know n2fs_342))) (StartupHSMach.HSM.win (fst (fst n2sc_342)) 13 16 (length (s_know n2fs_342))).
Local Strategy expand [n2en_342_13].
Lemma n2we342_13 : StartupHSMach.HSM.warm_list n2en_342_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_342_14 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_342 (fst n2xc_342_0) n2gl_342 (StartupHSMach.HSM.win (s_know n2fs_342) 14 16 (length (s_know n2fs_342))) (StartupHSMach.HSM.win (fst (fst n2sc_342)) 14 16 (length (s_know n2fs_342))).
Local Strategy expand [n2en_342_14].
Lemma n2we342_14 : StartupHSMach.HSM.warm_list n2en_342_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_342_15 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_342 (fst n2xc_342_0) n2gl_342 (StartupHSMach.HSM.win (s_know n2fs_342) 15 16 (length (s_know n2fs_342))) (StartupHSMach.HSM.win (fst (fst n2sc_342)) 15 16 (length (s_know n2fs_342))).
Local Strategy expand [n2en_342_15].
Lemma n2we342_15 : StartupHSMach.HSM.warm_list n2en_342_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_342 : list kentry := concat [n2en_342_0; n2en_342_1; n2en_342_2; n2en_342_3; n2en_342_4; n2en_342_5; n2en_342_6; n2en_342_7; n2en_342_8; n2en_342_9; n2en_342_10; n2en_342_11; n2en_342_12; n2en_342_13; n2en_342_14; n2en_342_15].
Local Strategy expand [n2en_342].
Lemma n2eE342 : AxSymExec3B.AX2B.entriesG n2bc_342 (fst n2xc_342_0) n2gl_342 (s_know n2fs_342) (fst (fst n2sc_342)) = n2en_342.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win n2bc_342 (fst n2xc_342_0) n2gl_342 (s_know n2fs_342) (fst (fst n2sc_342)) 16 eq_refl). reflexivity. Qed.
Definition n2st_342 : acs := StartupHSMach.HSM.cl_mk 453 n2st_341 n2fs_342 (StartupHSMach.HSM.cl_kn n2fs_342 n2lg_342 (StartupHSMach.HSM.cl_sp n2bc_342 n2xc_342_0) n2en_342).
Local Strategy expand [n2st_342].
Lemma n2wt342 : StartupHSMach.HSM.warm_acs n2st_342 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2q_342 : plan := StartupHSMach.HSM.rest 1 n2q_341.
Local Strategy expand [n2q_342].
Lemma n2gE342 : StartupHSMach.HSM.cl_log n2fs_342 = n2lg_342.
Proof. exact eq_refl. Qed.
Lemma n2xF342 : StartupHSMach.HSM.cl_stx n2bc_342 n2lg_342 = n2xc_342_0.
Proof. exact n2xE342. Qed.
Lemma n2sE342 : StartupHSMach.HSM.cl_scan n2bc_342 n2fs_342 n2xc_342_0 = n2sc_342.
Proof. exact eq_refl. Qed.
Lemma n2lE342 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_342)) (fst n2xc_342_0) = n2gl_342.
Proof. exact eq_refl. Qed.
Lemma n2eF342 : StartupHSMach.HSM.cl_en n2bc_342 n2fs_342 n2xc_342_0 (StartupHSMach.HSM.cl_scan n2bc_342 n2fs_342 n2xc_342_0) = n2en_342.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite n2sE342. rewrite n2lE342. exact n2eE342. Qed.
Lemma n2cc342 : StartupHSRunCut.RCUT.rcut_close 453 n2bc_342 n2st_341 n2fs_342 = Some n2st_342.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts 453 n2bc_342 n2st_341 n2fs_342). rewrite n2gE342. rewrite n2xF342. rewrite n2eF342. exact eq_refl. Qed.
Lemma n2ra342 : StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_342 n2kx_342 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_341 ++ STOPS BOTH) (120 + (120 + (120)))%nat (StartupHSRunCut.RCUT.rcut_start n2st_341) = n2l_342_3.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_342_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_342_2; reflexivity|]. unfold n2l_342_3; reflexivity. Qed.
Lemma n2bk342 : StartupHSRunCut.RCUT.rcut_bc n2st_341 = n2bc_342.
Proof. unfold n2bc_342. reflexivity. Qed.
Lemma n2kk342 : StartupHSRunCut.RCUT.rcut_kx n2st_341 = n2kx_342.
Proof. unfold n2kx_342. reflexivity. Qed.
Lemma n2qr342 : n2q_341 = PRun (AsanStartupCertNCm.NCM.pr_stops n2q_341) (AsanStartupCertNCm.NCM.pr_k n2q_341).
Proof. vm_cast_no_check (@eq_refl plan n2q_341). Qed.
Lemma n2fk342 : fresh_ok 453 n2st_341 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2lq342 : Nat.leb (120 + (120 + (120)))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e342 : CK 2658 n2st_341 n2q_341 = CK 2657 n2st_342 n2q_342.
Proof. pose proof n2cc342 as H0. unfold n2fs_342 in H0. refine (eq_trans (f_equal (fun p => CK 2658 n2st_341 p) n2qr342) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF 2657 n2st_341 (AsanStartupCertNCm.NCM.pr_stops n2q_341) (AsanStartupCertNCm.NCM.pr_k n2q_341) (120 + (120 + (120)))%nat n2bc_342 n2kx_342 n2l_342_3 n2st_342 n2bk342 n2kk342 n2fk342 n2lq342 n2ra342 H0) as H. change (AsanStartupCertNCm.NCM.pr_k n2q_341) with n2q_342 in H. exact H. Qed.
Definition n2r_343 : cres := CK 2657 n2st_342 (StartupHSMach.HSM.cutl HZ 1 n2q_342).
Local Strategy expand [n2r_343].
Definition n2st_343 : acs := StartupHSMach.HSM.hole_st n2r_343 n2st_342.
Local Strategy expand [n2st_343].
Definition n2q_343 : plan := StartupHSMach.HSM.rest 1 n2q_342.
Local Strategy expand [n2q_343].
Lemma n2pc343 : n2r_343 = CErr 4 (PHandoff HZ) n2st_343.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_343)). Qed.
Lemma n2ln343 : StartupHSMach.HSM.lin 1 n2q_342 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e343 : CK 2657 n2st_342 n2q_342 = CK 2656 n2st_343 n2q_343.
Proof. pose proof n2pc343 as H0. unfold n2r_343 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2656 2657 None n2st_342 n2q_342 n2st_343 hz2 n2ln343 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_342) with n2q_343 in H. exact H. Qed.
Definition n2r_344 : cres := CK 2656 n2st_343 (StartupHSMach.HSM.cutl HZ 1 n2q_343).
Local Strategy expand [n2r_344].
Definition n2st_344 : acs := StartupHSMach.HSM.hole_st n2r_344 n2st_343.
Local Strategy expand [n2st_344].
Definition n2q_344 : plan := StartupHSMach.HSM.rest 1 n2q_343.
Local Strategy expand [n2q_344].
Lemma n2pc344 : n2r_344 = CErr 4 (PHandoff HZ) n2st_344.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_344)). Qed.
Lemma n2ln344 : StartupHSMach.HSM.lin 1 n2q_343 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e344 : CK 2656 n2st_343 n2q_343 = CK 2655 n2st_344 n2q_344.
Proof. pose proof n2pc344 as H0. unfold n2r_344 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2655 2656 None n2st_343 n2q_343 n2st_344 hz2 n2ln344 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_343) with n2q_344 in H. exact H. Qed.
Definition n2r_345 : cres := CK 2655 n2st_344 (StartupHSMach.HSM.cutl HZ 1 n2q_344).
Local Strategy expand [n2r_345].
Definition n2st_345 : acs := StartupHSMach.HSM.hole_st n2r_345 n2st_344.
Local Strategy expand [n2st_345].
Definition n2q_345 : plan := StartupHSMach.HSM.rest 1 n2q_344.
Local Strategy expand [n2q_345].
Lemma n2pc345 : n2r_345 = CErr 4 (PHandoff HZ) n2st_345.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_345)). Qed.
Lemma n2ln345 : StartupHSMach.HSM.lin 1 n2q_344 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e345 : CK 2655 n2st_344 n2q_344 = CK 2654 n2st_345 n2q_345.
Proof. pose proof n2pc345 as H0. unfold n2r_345 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2654 2655 None n2st_344 n2q_344 n2st_345 hz2 n2ln345 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_344) with n2q_345 in H. exact H. Qed.
Definition n2r_346 : cres := CK 2654 n2st_345 (StartupHSMach.HSM.cutl HZ 1 n2q_345).
Local Strategy expand [n2r_346].
Definition n2st_346 : acs := StartupHSMach.HSM.hole_st n2r_346 n2st_345.
Local Strategy expand [n2st_346].
Definition n2q_346 : plan := StartupHSMach.HSM.rest 1 n2q_345.
Local Strategy expand [n2q_346].
Lemma n2pc346 : n2r_346 = CErr 4 (PHandoff HZ) n2st_346.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_346)). Qed.
Lemma n2ln346 : StartupHSMach.HSM.lin 1 n2q_345 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e346 : CK 2654 n2st_345 n2q_345 = CK 2653 n2st_346 n2q_346.
Proof. pose proof n2pc346 as H0. unfold n2r_346 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2653 2654 None n2st_345 n2q_345 n2st_346 hz2 n2ln346 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_345) with n2q_346 in H. exact H. Qed.
Definition n2r_347 : cres := CK 2653 n2st_346 (StartupHSMach.HSM.cutl HZ 1 n2q_346).
Local Strategy expand [n2r_347].
Definition n2st_347 : acs := StartupHSMach.HSM.hole_st n2r_347 n2st_346.
Local Strategy expand [n2st_347].
Definition n2q_347 : plan := StartupHSMach.HSM.rest 1 n2q_346.
Local Strategy expand [n2q_347].
Lemma n2pc347 : n2r_347 = CErr 4 (PHandoff HZ) n2st_347.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_347)). Qed.
Lemma n2ln347 : StartupHSMach.HSM.lin 1 n2q_346 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e347 : CK 2653 n2st_346 n2q_346 = CK 2652 n2st_347 n2q_347.
Proof. pose proof n2pc347 as H0. unfold n2r_347 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2652 2653 None n2st_346 n2q_346 n2st_347 hz2 n2ln347 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_346) with n2q_347 in H. exact H. Qed.
Definition n2r_348 : cres := CK 2652 n2st_347 (StartupHSMach.HSM.cutl HZ 1 n2q_347).
Local Strategy expand [n2r_348].
Definition n2st_348 : acs := StartupHSMach.HSM.hole_st n2r_348 n2st_347.
Local Strategy expand [n2st_348].
Definition n2q_348 : plan := StartupHSMach.HSM.rest 1 n2q_347.
Local Strategy expand [n2q_348].
Lemma n2pc348 : n2r_348 = CErr 4 (PHandoff HZ) n2st_348.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_348)). Qed.
Lemma n2ln348 : StartupHSMach.HSM.lin 1 n2q_347 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e348 : CK 2652 n2st_347 n2q_347 = CK 2651 n2st_348 n2q_348.
Proof. pose proof n2pc348 as H0. unfold n2r_348 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2651 2652 None n2st_347 n2q_347 n2st_348 hz2 n2ln348 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_347) with n2q_348 in H. exact H. Qed.
Definition n2r_349 : cres := CK 2651 n2st_348 (StartupHSMach.HSM.cutl HZ 1 n2q_348).
Local Strategy expand [n2r_349].
Definition n2st_349 : acs := StartupHSMach.HSM.hole_st n2r_349 n2st_348.
Local Strategy expand [n2st_349].
Definition n2q_349 : plan := StartupHSMach.HSM.rest 1 n2q_348.
Local Strategy expand [n2q_349].
Lemma n2pc349 : n2r_349 = CErr 4 (PHandoff HZ) n2st_349.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_349)). Qed.
Lemma n2ln349 : StartupHSMach.HSM.lin 1 n2q_348 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e349 : CK 2651 n2st_348 n2q_348 = CK 2650 n2st_349 n2q_349.
Proof. pose proof n2pc349 as H0. unfold n2r_349 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2650 2651 None n2st_348 n2q_348 n2st_349 hz2 n2ln349 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_348) with n2q_349 in H. exact H. Qed.
Definition n2r_350 : cres := CK 2650 n2st_349 (StartupHSMach.HSM.cutl HZ 1 n2q_349).
Local Strategy expand [n2r_350].
Definition n2st_350 : acs := StartupHSMach.HSM.hole_st n2r_350 n2st_349.
Local Strategy expand [n2st_350].
Definition n2q_350 : plan := StartupHSMach.HSM.rest 1 n2q_349.
Local Strategy expand [n2q_350].
Lemma n2pc350 : n2r_350 = CErr 4 (PHandoff HZ) n2st_350.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_350)). Qed.
Lemma n2ln350 : StartupHSMach.HSM.lin 1 n2q_349 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e350 : CK 2650 n2st_349 n2q_349 = CK 2649 n2st_350 n2q_350.
Proof. pose proof n2pc350 as H0. unfold n2r_350 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2649 2650 None n2st_349 n2q_349 n2st_350 hz2 n2ln350 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_349) with n2q_350 in H. exact H. Qed.
Definition n2r_351 : cres := CK 2649 n2st_350 (StartupHSMach.HSM.cutl HZ 1 n2q_350).
Local Strategy expand [n2r_351].
Definition n2st_351 : acs := StartupHSMach.HSM.hole_st n2r_351 n2st_350.
Local Strategy expand [n2st_351].
Definition n2q_351 : plan := StartupHSMach.HSM.rest 1 n2q_350.
Local Strategy expand [n2q_351].
Lemma n2pc351 : n2r_351 = CErr 4 (PHandoff HZ) n2st_351.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_351)). Qed.
Lemma n2ln351 : StartupHSMach.HSM.lin 1 n2q_350 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e351 : CK 2649 n2st_350 n2q_350 = CK 2648 n2st_351 n2q_351.
Proof. pose proof n2pc351 as H0. unfold n2r_351 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2648 2649 None n2st_350 n2q_350 n2st_351 hz2 n2ln351 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_350) with n2q_351 in H. exact H. Qed.
Definition n2r_352 : cres := CK 2648 n2st_351 (StartupHSMach.HSM.cutl HZ 1 n2q_351).
Local Strategy expand [n2r_352].
Definition n2st_352 : acs := StartupHSMach.HSM.hole_st n2r_352 n2st_351.
Local Strategy expand [n2st_352].
Definition n2q_352 : plan := StartupHSMach.HSM.rest 1 n2q_351.
Local Strategy expand [n2q_352].
Lemma n2pc352 : n2r_352 = CErr 4 (PHandoff HZ) n2st_352.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_352)). Qed.
Lemma n2ln352 : StartupHSMach.HSM.lin 1 n2q_351 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e352 : CK 2648 n2st_351 n2q_351 = CK 2647 n2st_352 n2q_352.
Proof. pose proof n2pc352 as H0. unfold n2r_352 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2647 2648 None n2st_351 n2q_351 n2st_352 hz2 n2ln352 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_351) with n2q_352 in H. exact H. Qed.
Definition n2r_353 : cres := CK 2647 n2st_352 (StartupHSMach.HSM.cutl HZ 1 n2q_352).
Local Strategy expand [n2r_353].
Definition n2st_353 : acs := StartupHSMach.HSM.hole_st n2r_353 n2st_352.
Local Strategy expand [n2st_353].
Definition n2q_353 : plan := StartupHSMach.HSM.rest 1 n2q_352.
Local Strategy expand [n2q_353].
Lemma n2pc353 : n2r_353 = CErr 4 (PHandoff HZ) n2st_353.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_353)). Qed.
Lemma n2ln353 : StartupHSMach.HSM.lin 1 n2q_352 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e353 : CK 2647 n2st_352 n2q_352 = CK 2646 n2st_353 n2q_353.
Proof. pose proof n2pc353 as H0. unfold n2r_353 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2646 2647 None n2st_352 n2q_352 n2st_353 hz2 n2ln353 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_352) with n2q_353 in H. exact H. Qed.
Definition n2r_354 : cres := CK 2646 n2st_353 (StartupHSMach.HSM.cutl HZ 1 n2q_353).
Local Strategy expand [n2r_354].
Definition n2st_354 : acs := StartupHSMach.HSM.hole_st n2r_354 n2st_353.
Local Strategy expand [n2st_354].
Definition n2q_354 : plan := StartupHSMach.HSM.rest 1 n2q_353.
Local Strategy expand [n2q_354].
Lemma n2pc354 : n2r_354 = CErr 4 (PHandoff HZ) n2st_354.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_354)). Qed.
Lemma n2ln354 : StartupHSMach.HSM.lin 1 n2q_353 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e354 : CK 2646 n2st_353 n2q_353 = CK 2645 n2st_354 n2q_354.
Proof. pose proof n2pc354 as H0. unfold n2r_354 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2645 2646 None n2st_353 n2q_353 n2st_354 hz2 n2ln354 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_353) with n2q_354 in H. exact H. Qed.
Definition n2r_355 : cres := CK 2645 n2st_354 (StartupHSMach.HSM.cutl HZ 1 n2q_354).
Local Strategy expand [n2r_355].
Definition n2st_355 : acs := StartupHSMach.HSM.hole_st n2r_355 n2st_354.
Local Strategy expand [n2st_355].
Definition n2q_355 : plan := StartupHSMach.HSM.rest 1 n2q_354.
Local Strategy expand [n2q_355].
Lemma n2pc355 : n2r_355 = CErr 4 (PHandoff HZ) n2st_355.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_355)). Qed.
Lemma n2ln355 : StartupHSMach.HSM.lin 1 n2q_354 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e355 : CK 2645 n2st_354 n2q_354 = CK 2644 n2st_355 n2q_355.
Proof. pose proof n2pc355 as H0. unfold n2r_355 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2644 2645 None n2st_354 n2q_354 n2st_355 hz2 n2ln355 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_354) with n2q_355 in H. exact H. Qed.
Definition n2r_356 : cres := CK 2644 n2st_355 (StartupHSMach.HSM.cutl HZ 1 n2q_355).
Local Strategy expand [n2r_356].
Definition n2st_356 : acs := StartupHSMach.HSM.hole_st n2r_356 n2st_355.
Local Strategy expand [n2st_356].
Definition n2q_356 : plan := StartupHSMach.HSM.rest 1 n2q_355.
Local Strategy expand [n2q_356].
Lemma n2pc356 : n2r_356 = CErr 4 (PHandoff HZ) n2st_356.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_356)). Qed.
Lemma n2ln356 : StartupHSMach.HSM.lin 1 n2q_355 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e356 : CK 2644 n2st_355 n2q_355 = CK 2643 n2st_356 n2q_356.
Proof. pose proof n2pc356 as H0. unfold n2r_356 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2643 2644 None n2st_355 n2q_355 n2st_356 hz2 n2ln356 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_355) with n2q_356 in H. exact H. Qed.
Definition n2r_357 : cres := CK 2643 n2st_356 (StartupHSMach.HSM.cutl HZ 1 n2q_356).
Local Strategy expand [n2r_357].
Definition n2st_357 : acs := StartupHSMach.HSM.hole_st n2r_357 n2st_356.
Local Strategy expand [n2st_357].
Definition n2q_357 : plan := StartupHSMach.HSM.rest 1 n2q_356.
Local Strategy expand [n2q_357].
Lemma n2pc357 : n2r_357 = CErr 4 (PHandoff HZ) n2st_357.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_357)). Qed.
Lemma n2ln357 : StartupHSMach.HSM.lin 1 n2q_356 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e357 : CK 2643 n2st_356 n2q_356 = CK 2642 n2st_357 n2q_357.
Proof. pose proof n2pc357 as H0. unfold n2r_357 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2642 2643 None n2st_356 n2q_356 n2st_357 hz2 n2ln357 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_356) with n2q_357 in H. exact H. Qed.
Definition n2r_358 : cres := CK 2642 n2st_357 (StartupHSMach.HSM.cutl HZ 1 n2q_357).
Local Strategy expand [n2r_358].
Definition n2st_358 : acs := StartupHSMach.HSM.hole_st n2r_358 n2st_357.
Local Strategy expand [n2st_358].
Definition n2q_358 : plan := StartupHSMach.HSM.rest 1 n2q_357.
Local Strategy expand [n2q_358].
Lemma n2pc358 : n2r_358 = CErr 4 (PHandoff HZ) n2st_358.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_358)). Qed.
Lemma n2ln358 : StartupHSMach.HSM.lin 1 n2q_357 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e358 : CK 2642 n2st_357 n2q_357 = CK 2641 n2st_358 n2q_358.
Proof. pose proof n2pc358 as H0. unfold n2r_358 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2641 2642 None n2st_357 n2q_357 n2st_358 hz2 n2ln358 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_357) with n2q_358 in H. exact H. Qed.
Definition n2r_359 : cres := CK 2641 n2st_358 (StartupHSMach.HSM.cutl HZ 1 n2q_358).
Local Strategy expand [n2r_359].
Definition n2st_359 : acs := StartupHSMach.HSM.hole_st n2r_359 n2st_358.
Local Strategy expand [n2st_359].
Definition n2q_359 : plan := StartupHSMach.HSM.rest 1 n2q_358.
Local Strategy expand [n2q_359].
Lemma n2pc359 : n2r_359 = CErr 4 (PHandoff HZ) n2st_359.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_359)). Qed.
Lemma n2ln359 : StartupHSMach.HSM.lin 1 n2q_358 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e359 : CK 2641 n2st_358 n2q_358 = CK 2640 n2st_359 n2q_359.
Proof. pose proof n2pc359 as H0. unfold n2r_359 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2640 2641 None n2st_358 n2q_358 n2st_359 hz2 n2ln359 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_358) with n2q_359 in H. exact H. Qed.
Definition n2r_360 : cres := CK 2640 n2st_359 (StartupHSMach.HSM.cutl HZ 1 n2q_359).
Local Strategy expand [n2r_360].
Definition n2st_360 : acs := StartupHSMach.HSM.hole_st n2r_360 n2st_359.
Local Strategy expand [n2st_360].
Definition n2q_360 : plan := StartupHSMach.HSM.rest 1 n2q_359.
Local Strategy expand [n2q_360].
Lemma n2pc360 : n2r_360 = CErr 4 (PHandoff HZ) n2st_360.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_360)). Qed.
Lemma n2ln360 : StartupHSMach.HSM.lin 1 n2q_359 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e360 : CK 2640 n2st_359 n2q_359 = CK 2639 n2st_360 n2q_360.
Proof. pose proof n2pc360 as H0. unfold n2r_360 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2639 2640 None n2st_359 n2q_359 n2st_360 hz2 n2ln360 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_359) with n2q_360 in H. exact H. Qed.
Definition n2r_361 : cres := CK 2639 n2st_360 (StartupHSMach.HSM.cutl HZ 1 n2q_360).
Local Strategy expand [n2r_361].
Definition n2st_361 : acs := StartupHSMach.HSM.hole_st n2r_361 n2st_360.
Local Strategy expand [n2st_361].
Definition n2q_361 : plan := StartupHSMach.HSM.rest 1 n2q_360.
Local Strategy expand [n2q_361].
Lemma n2pc361 : n2r_361 = CErr 4 (PHandoff HZ) n2st_361.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_361)). Qed.
Lemma n2ln361 : StartupHSMach.HSM.lin 1 n2q_360 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e361 : CK 2639 n2st_360 n2q_360 = CK 2638 n2st_361 n2q_361.
Proof. pose proof n2pc361 as H0. unfold n2r_361 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2638 2639 None n2st_360 n2q_360 n2st_361 hz2 n2ln361 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_360) with n2q_361 in H. exact H. Qed.
Definition n2bc_362 := StartupHSRunCut.RCUT.rcut_bc n2st_361.
Local Strategy expand [n2bc_362].
Definition n2kx_362 := StartupHSRunCut.RCUT.rcut_kx n2st_361.
Local Strategy expand [n2kx_362].
Definition n2l_362_1 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_362 n2kx_362 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_361 ++ STOPS BOTH) 300 (StartupHSRunCut.RCUT.rcut_start n2st_361).
Local Strategy expand [n2l_362_1].
Lemma n2w362_1 : AsanStartupCertNCm.NCM.warm_rcl n2l_362_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_362_2 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_362 n2kx_362 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_361 ++ STOPS BOTH) 300 n2l_362_1.
Local Strategy expand [n2l_362_2].
Lemma n2w362_2 : AsanStartupCertNCm.NCM.warm_rcl n2l_362_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_362_3 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_362 n2kx_362 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_361 ++ STOPS BOTH) 300 n2l_362_2.
Local Strategy expand [n2l_362_3].
Lemma n2w362_3 : AsanStartupCertNCm.NCM.warm_rcl n2l_362_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_362_4 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_362 n2kx_362 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_361 ++ STOPS BOTH) 300 n2l_362_3.
Local Strategy expand [n2l_362_4].
Lemma n2w362_4 : AsanStartupCertNCm.NCM.warm_rcl n2l_362_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2fs_362 : sym_state := StartupHSRunCut.RCUT.rcut_fin SEGS n2bc_362 n2kx_362 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_361 ++ STOPS BOTH) (BF - (300 + (300 + (300 + (300))))%nat) n2l_362_4.
Local Strategy expand [n2fs_362].
Lemma n2wf362 : StartupHSMach.HSM.warm_ss n2fs_362 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2lg_362 : list sentry := StartupHSMach.HSM.cl_log n2fs_362.
Local Strategy expand [n2lg_362].
Lemma n2wg362 : StartupHSMach.HSM.warm_list n2lg_362 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_362_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [n2xc_362_8].
Definition n2xc_362_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_362 (StartupHSMach.HSM.win n2lg_362 7 8 (length n2lg_362)) n2xc_362_8.
Local Strategy expand [n2xc_362_7].
Lemma n2wx362_7 : StartupHSMach.HSM.warm_pair n2xc_362_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_362_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_362 (StartupHSMach.HSM.win n2lg_362 6 8 (length n2lg_362)) n2xc_362_7.
Local Strategy expand [n2xc_362_6].
Lemma n2wx362_6 : StartupHSMach.HSM.warm_pair n2xc_362_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_362_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_362 (StartupHSMach.HSM.win n2lg_362 5 8 (length n2lg_362)) n2xc_362_6.
Local Strategy expand [n2xc_362_5].
Lemma n2wx362_5 : StartupHSMach.HSM.warm_pair n2xc_362_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_362_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_362 (StartupHSMach.HSM.win n2lg_362 4 8 (length n2lg_362)) n2xc_362_5.
Local Strategy expand [n2xc_362_4].
Lemma n2wx362_4 : StartupHSMach.HSM.warm_pair n2xc_362_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_362_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_362 (StartupHSMach.HSM.win n2lg_362 3 8 (length n2lg_362)) n2xc_362_4.
Local Strategy expand [n2xc_362_3].
Lemma n2wx362_3 : StartupHSMach.HSM.warm_pair n2xc_362_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_362_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_362 (StartupHSMach.HSM.win n2lg_362 2 8 (length n2lg_362)) n2xc_362_3.
Local Strategy expand [n2xc_362_2].
Lemma n2wx362_2 : StartupHSMach.HSM.warm_pair n2xc_362_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_362_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_362 (StartupHSMach.HSM.win n2lg_362 1 8 (length n2lg_362)) n2xc_362_2.
Local Strategy expand [n2xc_362_1].
Lemma n2wx362_1 : StartupHSMach.HSM.warm_pair n2xc_362_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_362_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_362 (StartupHSMach.HSM.win n2lg_362 0 8 (length n2lg_362)) n2xc_362_1.
Local Strategy expand [n2xc_362_0].
Lemma n2wx362_0 : StartupHSMach.HSM.warm_pair n2xc_362_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2xE362 : AxSymExec3B.AX2B.mk_stxs n2bc_362 n2lg_362 AxSymExec3B.AX2B.nt_empty = n2xc_362_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win n2bc_362 n2lg_362 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition n2sc_362 := StartupHSMach.HSM.cl_scan n2bc_362 n2fs_362 n2xc_362_0.
Local Strategy expand [n2sc_362].
Lemma n2ws362 : StartupHSMach.HSM.warm_pair n2sc_362 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2gl_362 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_362)) (fst n2xc_362_0).
Local Strategy expand [n2gl_362].
Lemma n2wl362 : AsanStartupCertN2k.N2K.warm_pt n2gl_362 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_362_0 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_362 (fst n2xc_362_0) n2gl_362 (StartupHSMach.HSM.win (s_know n2fs_362) 0 16 (length (s_know n2fs_362))) (StartupHSMach.HSM.win (fst (fst n2sc_362)) 0 16 (length (s_know n2fs_362))).
Local Strategy expand [n2en_362_0].
Lemma n2we362_0 : StartupHSMach.HSM.warm_list n2en_362_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_362_1 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_362 (fst n2xc_362_0) n2gl_362 (StartupHSMach.HSM.win (s_know n2fs_362) 1 16 (length (s_know n2fs_362))) (StartupHSMach.HSM.win (fst (fst n2sc_362)) 1 16 (length (s_know n2fs_362))).
Local Strategy expand [n2en_362_1].
Lemma n2we362_1 : StartupHSMach.HSM.warm_list n2en_362_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_362_2 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_362 (fst n2xc_362_0) n2gl_362 (StartupHSMach.HSM.win (s_know n2fs_362) 2 16 (length (s_know n2fs_362))) (StartupHSMach.HSM.win (fst (fst n2sc_362)) 2 16 (length (s_know n2fs_362))).
Local Strategy expand [n2en_362_2].
Lemma n2we362_2 : StartupHSMach.HSM.warm_list n2en_362_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_362_3 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_362 (fst n2xc_362_0) n2gl_362 (StartupHSMach.HSM.win (s_know n2fs_362) 3 16 (length (s_know n2fs_362))) (StartupHSMach.HSM.win (fst (fst n2sc_362)) 3 16 (length (s_know n2fs_362))).
Local Strategy expand [n2en_362_3].
Lemma n2we362_3 : StartupHSMach.HSM.warm_list n2en_362_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_362_4 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_362 (fst n2xc_362_0) n2gl_362 (StartupHSMach.HSM.win (s_know n2fs_362) 4 16 (length (s_know n2fs_362))) (StartupHSMach.HSM.win (fst (fst n2sc_362)) 4 16 (length (s_know n2fs_362))).
Local Strategy expand [n2en_362_4].
Lemma n2we362_4 : StartupHSMach.HSM.warm_list n2en_362_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_362_5 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_362 (fst n2xc_362_0) n2gl_362 (StartupHSMach.HSM.win (s_know n2fs_362) 5 16 (length (s_know n2fs_362))) (StartupHSMach.HSM.win (fst (fst n2sc_362)) 5 16 (length (s_know n2fs_362))).
Local Strategy expand [n2en_362_5].
Lemma n2we362_5 : StartupHSMach.HSM.warm_list n2en_362_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_362_6 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_362 (fst n2xc_362_0) n2gl_362 (StartupHSMach.HSM.win (s_know n2fs_362) 6 16 (length (s_know n2fs_362))) (StartupHSMach.HSM.win (fst (fst n2sc_362)) 6 16 (length (s_know n2fs_362))).
Local Strategy expand [n2en_362_6].
Lemma n2we362_6 : StartupHSMach.HSM.warm_list n2en_362_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_362_7 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_362 (fst n2xc_362_0) n2gl_362 (StartupHSMach.HSM.win (s_know n2fs_362) 7 16 (length (s_know n2fs_362))) (StartupHSMach.HSM.win (fst (fst n2sc_362)) 7 16 (length (s_know n2fs_362))).
Local Strategy expand [n2en_362_7].
Lemma n2we362_7 : StartupHSMach.HSM.warm_list n2en_362_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_362_8 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_362 (fst n2xc_362_0) n2gl_362 (StartupHSMach.HSM.win (s_know n2fs_362) 8 16 (length (s_know n2fs_362))) (StartupHSMach.HSM.win (fst (fst n2sc_362)) 8 16 (length (s_know n2fs_362))).
Local Strategy expand [n2en_362_8].
Lemma n2we362_8 : StartupHSMach.HSM.warm_list n2en_362_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_362_9 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_362 (fst n2xc_362_0) n2gl_362 (StartupHSMach.HSM.win (s_know n2fs_362) 9 16 (length (s_know n2fs_362))) (StartupHSMach.HSM.win (fst (fst n2sc_362)) 9 16 (length (s_know n2fs_362))).
Local Strategy expand [n2en_362_9].
Lemma n2we362_9 : StartupHSMach.HSM.warm_list n2en_362_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_362_10 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_362 (fst n2xc_362_0) n2gl_362 (StartupHSMach.HSM.win (s_know n2fs_362) 10 16 (length (s_know n2fs_362))) (StartupHSMach.HSM.win (fst (fst n2sc_362)) 10 16 (length (s_know n2fs_362))).
Local Strategy expand [n2en_362_10].
Lemma n2we362_10 : StartupHSMach.HSM.warm_list n2en_362_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_362_11 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_362 (fst n2xc_362_0) n2gl_362 (StartupHSMach.HSM.win (s_know n2fs_362) 11 16 (length (s_know n2fs_362))) (StartupHSMach.HSM.win (fst (fst n2sc_362)) 11 16 (length (s_know n2fs_362))).
Local Strategy expand [n2en_362_11].
Lemma n2we362_11 : StartupHSMach.HSM.warm_list n2en_362_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_362_12 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_362 (fst n2xc_362_0) n2gl_362 (StartupHSMach.HSM.win (s_know n2fs_362) 12 16 (length (s_know n2fs_362))) (StartupHSMach.HSM.win (fst (fst n2sc_362)) 12 16 (length (s_know n2fs_362))).
Local Strategy expand [n2en_362_12].
Lemma n2we362_12 : StartupHSMach.HSM.warm_list n2en_362_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_362_13 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_362 (fst n2xc_362_0) n2gl_362 (StartupHSMach.HSM.win (s_know n2fs_362) 13 16 (length (s_know n2fs_362))) (StartupHSMach.HSM.win (fst (fst n2sc_362)) 13 16 (length (s_know n2fs_362))).
Local Strategy expand [n2en_362_13].
Lemma n2we362_13 : StartupHSMach.HSM.warm_list n2en_362_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_362_14 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_362 (fst n2xc_362_0) n2gl_362 (StartupHSMach.HSM.win (s_know n2fs_362) 14 16 (length (s_know n2fs_362))) (StartupHSMach.HSM.win (fst (fst n2sc_362)) 14 16 (length (s_know n2fs_362))).
Local Strategy expand [n2en_362_14].
Lemma n2we362_14 : StartupHSMach.HSM.warm_list n2en_362_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_362_15 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_362 (fst n2xc_362_0) n2gl_362 (StartupHSMach.HSM.win (s_know n2fs_362) 15 16 (length (s_know n2fs_362))) (StartupHSMach.HSM.win (fst (fst n2sc_362)) 15 16 (length (s_know n2fs_362))).
Local Strategy expand [n2en_362_15].
Lemma n2we362_15 : StartupHSMach.HSM.warm_list n2en_362_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_362 : list kentry := concat [n2en_362_0; n2en_362_1; n2en_362_2; n2en_362_3; n2en_362_4; n2en_362_5; n2en_362_6; n2en_362_7; n2en_362_8; n2en_362_9; n2en_362_10; n2en_362_11; n2en_362_12; n2en_362_13; n2en_362_14; n2en_362_15].
Local Strategy expand [n2en_362].
Lemma n2eE362 : AxSymExec3B.AX2B.entriesG n2bc_362 (fst n2xc_362_0) n2gl_362 (s_know n2fs_362) (fst (fst n2sc_362)) = n2en_362.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win n2bc_362 (fst n2xc_362_0) n2gl_362 (s_know n2fs_362) (fst (fst n2sc_362)) 16 eq_refl). reflexivity. Qed.
Definition n2st_362 : acs := StartupHSMach.HSM.cl_mk 453 n2st_361 n2fs_362 (StartupHSMach.HSM.cl_kn n2fs_362 n2lg_362 (StartupHSMach.HSM.cl_sp n2bc_362 n2xc_362_0) n2en_362).
Local Strategy expand [n2st_362].
Lemma n2wt362 : StartupHSMach.HSM.warm_acs n2st_362 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2q_362 : plan := StartupHSMach.HSM.rest 1 n2q_361.
Local Strategy expand [n2q_362].
Lemma n2gE362 : StartupHSMach.HSM.cl_log n2fs_362 = n2lg_362.
Proof. exact eq_refl. Qed.
Lemma n2xF362 : StartupHSMach.HSM.cl_stx n2bc_362 n2lg_362 = n2xc_362_0.
Proof. exact n2xE362. Qed.
Lemma n2sE362 : StartupHSMach.HSM.cl_scan n2bc_362 n2fs_362 n2xc_362_0 = n2sc_362.
Proof. exact eq_refl. Qed.
Lemma n2lE362 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_362)) (fst n2xc_362_0) = n2gl_362.
Proof. exact eq_refl. Qed.
Lemma n2eF362 : StartupHSMach.HSM.cl_en n2bc_362 n2fs_362 n2xc_362_0 (StartupHSMach.HSM.cl_scan n2bc_362 n2fs_362 n2xc_362_0) = n2en_362.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite n2sE362. rewrite n2lE362. exact n2eE362. Qed.
Lemma n2cc362 : StartupHSRunCut.RCUT.rcut_close 453 n2bc_362 n2st_361 n2fs_362 = Some n2st_362.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts 453 n2bc_362 n2st_361 n2fs_362). rewrite n2gE362. rewrite n2xF362. rewrite n2eF362. exact eq_refl. Qed.
Lemma n2ra362 : StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_362 n2kx_362 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_361 ++ STOPS BOTH) (300 + (300 + (300 + (300))))%nat (StartupHSRunCut.RCUT.rcut_start n2st_361) = n2l_362_4.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_362_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_362_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_362_3; reflexivity|]. unfold n2l_362_4; reflexivity. Qed.
Lemma n2bk362 : StartupHSRunCut.RCUT.rcut_bc n2st_361 = n2bc_362.
Proof. unfold n2bc_362. reflexivity. Qed.
Lemma n2kk362 : StartupHSRunCut.RCUT.rcut_kx n2st_361 = n2kx_362.
Proof. unfold n2kx_362. reflexivity. Qed.
Lemma n2qr362 : n2q_361 = PRun (AsanStartupCertNCm.NCM.pr_stops n2q_361) (AsanStartupCertNCm.NCM.pr_k n2q_361).
Proof. vm_cast_no_check (@eq_refl plan n2q_361). Qed.
Lemma n2fk362 : fresh_ok 453 n2st_361 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2lq362 : Nat.leb (300 + (300 + (300 + (300))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e362 : CK 2638 n2st_361 n2q_361 = CK 2637 n2st_362 n2q_362.
Proof. pose proof n2cc362 as H0. unfold n2fs_362 in H0. refine (eq_trans (f_equal (fun p => CK 2638 n2st_361 p) n2qr362) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF 2637 n2st_361 (AsanStartupCertNCm.NCM.pr_stops n2q_361) (AsanStartupCertNCm.NCM.pr_k n2q_361) (300 + (300 + (300 + (300))))%nat n2bc_362 n2kx_362 n2l_362_4 n2st_362 n2bk362 n2kk362 n2fk362 n2lq362 n2ra362 H0) as H. change (AsanStartupCertNCm.NCM.pr_k n2q_361) with n2q_362 in H. exact H. Qed.
Definition n2r_363 : cres := CK 2637 n2st_362 (StartupHSMach.HSM.cutl HZ 1 n2q_362).
Local Strategy expand [n2r_363].
Definition n2st_363 : acs := StartupHSMach.HSM.hole_st n2r_363 n2st_362.
Local Strategy expand [n2st_363].
Definition n2q_363 : plan := StartupHSMach.HSM.rest 1 n2q_362.
Local Strategy expand [n2q_363].
Lemma n2pc363 : n2r_363 = CErr 4 (PHandoff HZ) n2st_363.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_363)). Qed.
Lemma n2ln363 : StartupHSMach.HSM.lin 1 n2q_362 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e363 : CK 2637 n2st_362 n2q_362 = CK 2636 n2st_363 n2q_363.
Proof. pose proof n2pc363 as H0. unfold n2r_363 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2636 2637 None n2st_362 n2q_362 n2st_363 hz2 n2ln363 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_362) with n2q_363 in H. exact H. Qed.
Lemma n2hq1 : n2q_363 = PHandoff (StartupHSMach.HSM.leaf_h n2q_363).
Proof. vm_cast_no_check (@eq_refl plan n2q_363). Qed.
Definition n2ch_1 : acs := StartupHSMach.HSM.opt_st (HSr (StartupHSMach.HSM.leaf_h n2q_363)) n2st_363.
Local Strategy expand [n2ch_1].
Lemma n2hh1 : HSr (StartupHSMach.HSM.leaf_h n2q_363) = Some n2ch_1.
Proof. vm_cast_no_check (@eq_refl (option acs) (Some n2ch_1)). Qed.
Lemma n2hp1 : StartupHSMach.HSM.ent_pre n2st_363 (Some n2ch_1) = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw1_0 : StartupHSMach.HSM.ent_win n2st_363 (Some n2ch_1) 0 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw1_1 : StartupHSMach.HSM.ent_win n2st_363 (Some n2ch_1) 1 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw1_2 : StartupHSMach.HSM.ent_win n2st_363 (Some n2ch_1) 2 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw1_3 : StartupHSMach.HSM.ent_win n2st_363 (Some n2ch_1) 3 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw1_4 : StartupHSMach.HSM.ent_win n2st_363 (Some n2ch_1) 4 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw1_5 : StartupHSMach.HSM.ent_win n2st_363 (Some n2ch_1) 5 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw1_6 : StartupHSMach.HSM.ent_win n2st_363 (Some n2ch_1) 6 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw1_7 : StartupHSMach.HSM.ent_win n2st_363 (Some n2ch_1) 7 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw1_8 : StartupHSMach.HSM.ent_win n2st_363 (Some n2ch_1) 8 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw1_9 : StartupHSMach.HSM.ent_win n2st_363 (Some n2ch_1) 9 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw1_10 : StartupHSMach.HSM.ent_win n2st_363 (Some n2ch_1) 10 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw1_11 : StartupHSMach.HSM.ent_win n2st_363 (Some n2ch_1) 11 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw1_12 : StartupHSMach.HSM.ent_win n2st_363 (Some n2ch_1) 12 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw1_13 : StartupHSMach.HSM.ent_win n2st_363 (Some n2ch_1) 13 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw1_14 : StartupHSMach.HSM.ent_win n2st_363 (Some n2ch_1) 14 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw1_15 : StartupHSMach.HSM.ent_win n2st_363 (Some n2ch_1) 15 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2ha1 : forallb (fun b => b) (map (fun i => StartupHSMach.HSM.ent_win n2st_363 (Some n2ch_1) i 16) (seq 0 16)) = true.
Proof. cbn [seq map forallb]. rewrite n2hw1_0, n2hw1_1, n2hw1_2, n2hw1_3, n2hw1_4, n2hw1_5, n2hw1_6, n2hw1_7, n2hw1_8, n2hw1_9, n2hw1_10, n2hw1_11, n2hw1_12, n2hw1_13, n2hw1_14, n2hw1_15. reflexivity. Qed.
Lemma n2lf1 : CK 2636 n2st_363 n2q_363 = COk (AsanStartupCertNCm.NCM.lf_sh n2q_363).
Proof. refine (eq_trans (f_equal (fun p => CK 2636 n2st_363 p) n2hq1) _). refine (eq_trans (AsanStartupCertN2k.N2K.leaf_ok SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF 2635 n2st_363 (StartupHSMach.HSM.leaf_h n2q_363) n2ch_1 16 eq_refl n2hh1 n2hp1 n2ha1) _). vm_cast_no_check (@eq_refl cres (COk (AsanStartupCertNCm.NCM.lf_sh n2q_363))). Qed.
Definition n2bc_364 := StartupHSRunCut.RCUT.rcut_bc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xs_3.
Local Strategy expand [n2bc_364].
Definition n2kx_364 := StartupHSRunCut.RCUT.rcut_kx OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xs_3.
Local Strategy expand [n2kx_364].
Definition n2l_364_1 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_364 n2kx_364 ITv 0 (AsanStartupCertNCm.NCM.pr_stops OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xq_3 ++ STOPS BOTH) 40 (StartupHSRunCut.RCUT.rcut_start OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xs_3).
Local Strategy expand [n2l_364_1].
Lemma n2w364_1 : AsanStartupCertNCm.NCM.warm_rcl n2l_364_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_364_2 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_364 n2kx_364 ITv 0 (AsanStartupCertNCm.NCM.pr_stops OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xq_3 ++ STOPS BOTH) 40 n2l_364_1.
Local Strategy expand [n2l_364_2].
Lemma n2w364_2 : AsanStartupCertNCm.NCM.warm_rcl n2l_364_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_364_3 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_364 n2kx_364 ITv 0 (AsanStartupCertNCm.NCM.pr_stops OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xq_3 ++ STOPS BOTH) 40 n2l_364_2.
Local Strategy expand [n2l_364_3].
Lemma n2w364_3 : AsanStartupCertNCm.NCM.warm_rcl n2l_364_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_364_4 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_364 n2kx_364 ITv 0 (AsanStartupCertNCm.NCM.pr_stops OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xq_3 ++ STOPS BOTH) 40 n2l_364_3.
Local Strategy expand [n2l_364_4].
Lemma n2w364_4 : AsanStartupCertNCm.NCM.warm_rcl n2l_364_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2fs_364 : sym_state := StartupHSRunCut.RCUT.rcut_fin SEGS n2bc_364 n2kx_364 ITv 0 (AsanStartupCertNCm.NCM.pr_stops OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xq_3 ++ STOPS BOTH) (BF - (40 + (40 + (40 + (40))))%nat) n2l_364_4.
Local Strategy expand [n2fs_364].
Lemma n2wf364 : StartupHSMach.HSM.warm_ss n2fs_364 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2lg_364 : list sentry := StartupHSMach.HSM.cl_log n2fs_364.
Local Strategy expand [n2lg_364].
Lemma n2wg364 : StartupHSMach.HSM.warm_list n2lg_364 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_364_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [n2xc_364_8].
Definition n2xc_364_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_364 (StartupHSMach.HSM.win n2lg_364 7 8 (length n2lg_364)) n2xc_364_8.
Local Strategy expand [n2xc_364_7].
Lemma n2wx364_7 : StartupHSMach.HSM.warm_pair n2xc_364_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_364_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_364 (StartupHSMach.HSM.win n2lg_364 6 8 (length n2lg_364)) n2xc_364_7.
Local Strategy expand [n2xc_364_6].
Lemma n2wx364_6 : StartupHSMach.HSM.warm_pair n2xc_364_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_364_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_364 (StartupHSMach.HSM.win n2lg_364 5 8 (length n2lg_364)) n2xc_364_6.
Local Strategy expand [n2xc_364_5].
Lemma n2wx364_5 : StartupHSMach.HSM.warm_pair n2xc_364_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_364_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_364 (StartupHSMach.HSM.win n2lg_364 4 8 (length n2lg_364)) n2xc_364_5.
Local Strategy expand [n2xc_364_4].
Lemma n2wx364_4 : StartupHSMach.HSM.warm_pair n2xc_364_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_364_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_364 (StartupHSMach.HSM.win n2lg_364 3 8 (length n2lg_364)) n2xc_364_4.
Local Strategy expand [n2xc_364_3].
Lemma n2wx364_3 : StartupHSMach.HSM.warm_pair n2xc_364_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_364_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_364 (StartupHSMach.HSM.win n2lg_364 2 8 (length n2lg_364)) n2xc_364_3.
Local Strategy expand [n2xc_364_2].
Lemma n2wx364_2 : StartupHSMach.HSM.warm_pair n2xc_364_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_364_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_364 (StartupHSMach.HSM.win n2lg_364 1 8 (length n2lg_364)) n2xc_364_2.
Local Strategy expand [n2xc_364_1].
Lemma n2wx364_1 : StartupHSMach.HSM.warm_pair n2xc_364_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_364_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_364 (StartupHSMach.HSM.win n2lg_364 0 8 (length n2lg_364)) n2xc_364_1.
Local Strategy expand [n2xc_364_0].
Lemma n2wx364_0 : StartupHSMach.HSM.warm_pair n2xc_364_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2xE364 : AxSymExec3B.AX2B.mk_stxs n2bc_364 n2lg_364 AxSymExec3B.AX2B.nt_empty = n2xc_364_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win n2bc_364 n2lg_364 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition n2sc_364 := StartupHSMach.HSM.cl_scan n2bc_364 n2fs_364 n2xc_364_0.
Local Strategy expand [n2sc_364].
Lemma n2ws364 : StartupHSMach.HSM.warm_pair n2sc_364 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2gl_364 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_364)) (fst n2xc_364_0).
Local Strategy expand [n2gl_364].
Lemma n2wl364 : AsanStartupCertN2k.N2K.warm_pt n2gl_364 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_364_0 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_364 (fst n2xc_364_0) n2gl_364 (StartupHSMach.HSM.win (s_know n2fs_364) 0 16 (length (s_know n2fs_364))) (StartupHSMach.HSM.win (fst (fst n2sc_364)) 0 16 (length (s_know n2fs_364))).
Local Strategy expand [n2en_364_0].
Lemma n2we364_0 : StartupHSMach.HSM.warm_list n2en_364_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_364_1 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_364 (fst n2xc_364_0) n2gl_364 (StartupHSMach.HSM.win (s_know n2fs_364) 1 16 (length (s_know n2fs_364))) (StartupHSMach.HSM.win (fst (fst n2sc_364)) 1 16 (length (s_know n2fs_364))).
Local Strategy expand [n2en_364_1].
Lemma n2we364_1 : StartupHSMach.HSM.warm_list n2en_364_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_364_2 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_364 (fst n2xc_364_0) n2gl_364 (StartupHSMach.HSM.win (s_know n2fs_364) 2 16 (length (s_know n2fs_364))) (StartupHSMach.HSM.win (fst (fst n2sc_364)) 2 16 (length (s_know n2fs_364))).
Local Strategy expand [n2en_364_2].
Lemma n2we364_2 : StartupHSMach.HSM.warm_list n2en_364_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_364_3 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_364 (fst n2xc_364_0) n2gl_364 (StartupHSMach.HSM.win (s_know n2fs_364) 3 16 (length (s_know n2fs_364))) (StartupHSMach.HSM.win (fst (fst n2sc_364)) 3 16 (length (s_know n2fs_364))).
Local Strategy expand [n2en_364_3].
Lemma n2we364_3 : StartupHSMach.HSM.warm_list n2en_364_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_364_4 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_364 (fst n2xc_364_0) n2gl_364 (StartupHSMach.HSM.win (s_know n2fs_364) 4 16 (length (s_know n2fs_364))) (StartupHSMach.HSM.win (fst (fst n2sc_364)) 4 16 (length (s_know n2fs_364))).
Local Strategy expand [n2en_364_4].
Lemma n2we364_4 : StartupHSMach.HSM.warm_list n2en_364_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_364_5 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_364 (fst n2xc_364_0) n2gl_364 (StartupHSMach.HSM.win (s_know n2fs_364) 5 16 (length (s_know n2fs_364))) (StartupHSMach.HSM.win (fst (fst n2sc_364)) 5 16 (length (s_know n2fs_364))).
Local Strategy expand [n2en_364_5].
Lemma n2we364_5 : StartupHSMach.HSM.warm_list n2en_364_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_364_6 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_364 (fst n2xc_364_0) n2gl_364 (StartupHSMach.HSM.win (s_know n2fs_364) 6 16 (length (s_know n2fs_364))) (StartupHSMach.HSM.win (fst (fst n2sc_364)) 6 16 (length (s_know n2fs_364))).
Local Strategy expand [n2en_364_6].
Lemma n2we364_6 : StartupHSMach.HSM.warm_list n2en_364_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_364_7 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_364 (fst n2xc_364_0) n2gl_364 (StartupHSMach.HSM.win (s_know n2fs_364) 7 16 (length (s_know n2fs_364))) (StartupHSMach.HSM.win (fst (fst n2sc_364)) 7 16 (length (s_know n2fs_364))).
Local Strategy expand [n2en_364_7].
Lemma n2we364_7 : StartupHSMach.HSM.warm_list n2en_364_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_364_8 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_364 (fst n2xc_364_0) n2gl_364 (StartupHSMach.HSM.win (s_know n2fs_364) 8 16 (length (s_know n2fs_364))) (StartupHSMach.HSM.win (fst (fst n2sc_364)) 8 16 (length (s_know n2fs_364))).
Local Strategy expand [n2en_364_8].
Lemma n2we364_8 : StartupHSMach.HSM.warm_list n2en_364_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_364_9 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_364 (fst n2xc_364_0) n2gl_364 (StartupHSMach.HSM.win (s_know n2fs_364) 9 16 (length (s_know n2fs_364))) (StartupHSMach.HSM.win (fst (fst n2sc_364)) 9 16 (length (s_know n2fs_364))).
Local Strategy expand [n2en_364_9].
Lemma n2we364_9 : StartupHSMach.HSM.warm_list n2en_364_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_364_10 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_364 (fst n2xc_364_0) n2gl_364 (StartupHSMach.HSM.win (s_know n2fs_364) 10 16 (length (s_know n2fs_364))) (StartupHSMach.HSM.win (fst (fst n2sc_364)) 10 16 (length (s_know n2fs_364))).
Local Strategy expand [n2en_364_10].
Lemma n2we364_10 : StartupHSMach.HSM.warm_list n2en_364_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_364_11 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_364 (fst n2xc_364_0) n2gl_364 (StartupHSMach.HSM.win (s_know n2fs_364) 11 16 (length (s_know n2fs_364))) (StartupHSMach.HSM.win (fst (fst n2sc_364)) 11 16 (length (s_know n2fs_364))).
Local Strategy expand [n2en_364_11].
Lemma n2we364_11 : StartupHSMach.HSM.warm_list n2en_364_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_364_12 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_364 (fst n2xc_364_0) n2gl_364 (StartupHSMach.HSM.win (s_know n2fs_364) 12 16 (length (s_know n2fs_364))) (StartupHSMach.HSM.win (fst (fst n2sc_364)) 12 16 (length (s_know n2fs_364))).
Local Strategy expand [n2en_364_12].
Lemma n2we364_12 : StartupHSMach.HSM.warm_list n2en_364_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_364_13 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_364 (fst n2xc_364_0) n2gl_364 (StartupHSMach.HSM.win (s_know n2fs_364) 13 16 (length (s_know n2fs_364))) (StartupHSMach.HSM.win (fst (fst n2sc_364)) 13 16 (length (s_know n2fs_364))).
Local Strategy expand [n2en_364_13].
Lemma n2we364_13 : StartupHSMach.HSM.warm_list n2en_364_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_364_14 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_364 (fst n2xc_364_0) n2gl_364 (StartupHSMach.HSM.win (s_know n2fs_364) 14 16 (length (s_know n2fs_364))) (StartupHSMach.HSM.win (fst (fst n2sc_364)) 14 16 (length (s_know n2fs_364))).
Local Strategy expand [n2en_364_14].
Lemma n2we364_14 : StartupHSMach.HSM.warm_list n2en_364_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_364_15 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_364 (fst n2xc_364_0) n2gl_364 (StartupHSMach.HSM.win (s_know n2fs_364) 15 16 (length (s_know n2fs_364))) (StartupHSMach.HSM.win (fst (fst n2sc_364)) 15 16 (length (s_know n2fs_364))).
Local Strategy expand [n2en_364_15].
Lemma n2we364_15 : StartupHSMach.HSM.warm_list n2en_364_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_364 : list kentry := concat [n2en_364_0; n2en_364_1; n2en_364_2; n2en_364_3; n2en_364_4; n2en_364_5; n2en_364_6; n2en_364_7; n2en_364_8; n2en_364_9; n2en_364_10; n2en_364_11; n2en_364_12; n2en_364_13; n2en_364_14; n2en_364_15].
Local Strategy expand [n2en_364].
Lemma n2eE364 : AxSymExec3B.AX2B.entriesG n2bc_364 (fst n2xc_364_0) n2gl_364 (s_know n2fs_364) (fst (fst n2sc_364)) = n2en_364.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win n2bc_364 (fst n2xc_364_0) n2gl_364 (s_know n2fs_364) (fst (fst n2sc_364)) 16 eq_refl). reflexivity. Qed.
Definition n2st_364 : acs := StartupHSMach.HSM.cl_mk 453 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xs_3 n2fs_364 (StartupHSMach.HSM.cl_kn n2fs_364 n2lg_364 (StartupHSMach.HSM.cl_sp n2bc_364 n2xc_364_0) n2en_364).
Local Strategy expand [n2st_364].
Lemma n2wt364 : StartupHSMach.HSM.warm_acs n2st_364 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2q_364 : plan := StartupHSMach.HSM.rest 1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xq_3.
Local Strategy expand [n2q_364].
Lemma n2gE364 : StartupHSMach.HSM.cl_log n2fs_364 = n2lg_364.
Proof. exact eq_refl. Qed.
Lemma n2xF364 : StartupHSMach.HSM.cl_stx n2bc_364 n2lg_364 = n2xc_364_0.
Proof. exact n2xE364. Qed.
Lemma n2sE364 : StartupHSMach.HSM.cl_scan n2bc_364 n2fs_364 n2xc_364_0 = n2sc_364.
Proof. exact eq_refl. Qed.
Lemma n2lE364 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_364)) (fst n2xc_364_0) = n2gl_364.
Proof. exact eq_refl. Qed.
Lemma n2eF364 : StartupHSMach.HSM.cl_en n2bc_364 n2fs_364 n2xc_364_0 (StartupHSMach.HSM.cl_scan n2bc_364 n2fs_364 n2xc_364_0) = n2en_364.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite n2sE364. rewrite n2lE364. exact n2eE364. Qed.
Lemma n2cc364 : StartupHSRunCut.RCUT.rcut_close 453 n2bc_364 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xs_3 n2fs_364 = Some n2st_364.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts 453 n2bc_364 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xs_3 n2fs_364). rewrite n2gE364. rewrite n2xF364. rewrite n2eF364. exact eq_refl. Qed.
Lemma n2ra364 : StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_364 n2kx_364 ITv 0 (AsanStartupCertNCm.NCM.pr_stops OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xq_3 ++ STOPS BOTH) (40 + (40 + (40 + (40))))%nat (StartupHSRunCut.RCUT.rcut_start OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xs_3) = n2l_364_4.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_364_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_364_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_364_3; reflexivity|]. unfold n2l_364_4; reflexivity. Qed.
Lemma n2bk364 : StartupHSRunCut.RCUT.rcut_bc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xs_3 = n2bc_364.
Proof. unfold n2bc_364. reflexivity. Qed.
Lemma n2kk364 : StartupHSRunCut.RCUT.rcut_kx OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xs_3 = n2kx_364.
Proof. unfold n2kx_364. reflexivity. Qed.
Lemma n2qr364 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xq_3 = PRun (AsanStartupCertNCm.NCM.pr_stops OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xq_3) (AsanStartupCertNCm.NCM.pr_k OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xq_3).
Proof. vm_cast_no_check (@eq_refl plan OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xq_3). Qed.
Lemma n2fk364 : fresh_ok 453 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xs_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2lq364 : Nat.leb (40 + (40 + (40 + (40))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e364 : CK 2998 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xs_3 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xq_3 = CK 2997 n2st_364 n2q_364.
Proof. pose proof n2cc364 as H0. unfold n2fs_364 in H0. refine (eq_trans (f_equal (fun p => CK 2998 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xs_3 p) n2qr364) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF 2997 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xs_3 (AsanStartupCertNCm.NCM.pr_stops OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xq_3) (AsanStartupCertNCm.NCM.pr_k OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xq_3) (40 + (40 + (40 + (40))))%nat n2bc_364 n2kx_364 n2l_364_4 n2st_364 n2bk364 n2kk364 n2fk364 n2lq364 n2ra364 H0) as H. change (AsanStartupCertNCm.NCM.pr_k OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xq_3) with n2q_364 in H. exact H. Qed.
Definition n2r_365 : cres := CK 2997 n2st_364 (StartupHSMach.HSM.cutl HZ 1 n2q_364).
Local Strategy expand [n2r_365].
Definition n2st_365 : acs := StartupHSMach.HSM.hole_st n2r_365 n2st_364.
Local Strategy expand [n2st_365].
Definition n2q_365 : plan := StartupHSMach.HSM.rest 1 n2q_364.
Local Strategy expand [n2q_365].
Lemma n2pc365 : n2r_365 = CErr 4 (PHandoff HZ) n2st_365.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_365)). Qed.
Lemma n2ln365 : StartupHSMach.HSM.lin 1 n2q_364 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e365 : CK 2997 n2st_364 n2q_364 = CK 2996 n2st_365 n2q_365.
Proof. pose proof n2pc365 as H0. unfold n2r_365 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2996 2997 None n2st_364 n2q_364 n2st_365 hz2 n2ln365 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_364) with n2q_365 in H. exact H. Qed.
Definition n2r_366 : cres := CK 2996 n2st_365 (StartupHSMach.HSM.cutl HZ 1 n2q_365).
Local Strategy expand [n2r_366].
Definition n2st_366 : acs := StartupHSMach.HSM.hole_st n2r_366 n2st_365.
Local Strategy expand [n2st_366].
Definition n2q_366 : plan := StartupHSMach.HSM.rest 1 n2q_365.
Local Strategy expand [n2q_366].
Lemma n2pc366 : n2r_366 = CErr 4 (PHandoff HZ) n2st_366.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_366)). Qed.
Lemma n2ln366 : StartupHSMach.HSM.lin 1 n2q_365 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e366 : CK 2996 n2st_365 n2q_365 = CK 2995 n2st_366 n2q_366.
Proof. pose proof n2pc366 as H0. unfold n2r_366 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2995 2996 None n2st_365 n2q_365 n2st_366 hz2 n2ln366 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_365) with n2q_366 in H. exact H. Qed.
Definition n2r_367 : cres := CK 2995 n2st_366 (StartupHSMach.HSM.cutl HZ 1 n2q_366).
Local Strategy expand [n2r_367].
Definition n2st_367 : acs := StartupHSMach.HSM.hole_st n2r_367 n2st_366.
Local Strategy expand [n2st_367].
Definition n2q_367 : plan := StartupHSMach.HSM.rest 1 n2q_366.
Local Strategy expand [n2q_367].
Lemma n2pc367 : n2r_367 = CErr 4 (PHandoff HZ) n2st_367.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_367)). Qed.
Lemma n2ln367 : StartupHSMach.HSM.lin 1 n2q_366 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e367 : CK 2995 n2st_366 n2q_366 = CK 2994 n2st_367 n2q_367.
Proof. pose proof n2pc367 as H0. unfold n2r_367 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2994 2995 None n2st_366 n2q_366 n2st_367 hz2 n2ln367 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_366) with n2q_367 in H. exact H. Qed.
Definition n2bc_368 := StartupHSRunCut.RCUT.rcut_bc n2st_367.
Local Strategy expand [n2bc_368].
Definition n2kx_368 := StartupHSRunCut.RCUT.rcut_kx n2st_367.
Local Strategy expand [n2kx_368].
Definition n2l_368_1 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_368 n2kx_368 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_367 ++ STOPS BOTH) 110 (StartupHSRunCut.RCUT.rcut_start n2st_367).
Local Strategy expand [n2l_368_1].
Lemma n2w368_1 : AsanStartupCertNCm.NCM.warm_rcl n2l_368_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_368_2 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_368 n2kx_368 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_367 ++ STOPS BOTH) 110 n2l_368_1.
Local Strategy expand [n2l_368_2].
Lemma n2w368_2 : AsanStartupCertNCm.NCM.warm_rcl n2l_368_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_368_3 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_368 n2kx_368 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_367 ++ STOPS BOTH) 110 n2l_368_2.
Local Strategy expand [n2l_368_3].
Lemma n2w368_3 : AsanStartupCertNCm.NCM.warm_rcl n2l_368_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2fs_368 : sym_state := StartupHSRunCut.RCUT.rcut_fin SEGS n2bc_368 n2kx_368 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_367 ++ STOPS BOTH) (BF - (110 + (110 + (110)))%nat) n2l_368_3.
Local Strategy expand [n2fs_368].
Lemma n2wf368 : StartupHSMach.HSM.warm_ss n2fs_368 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2lg_368 : list sentry := StartupHSMach.HSM.cl_log n2fs_368.
Local Strategy expand [n2lg_368].
Lemma n2wg368 : StartupHSMach.HSM.warm_list n2lg_368 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_368_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [n2xc_368_8].
Definition n2xc_368_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_368 (StartupHSMach.HSM.win n2lg_368 7 8 (length n2lg_368)) n2xc_368_8.
Local Strategy expand [n2xc_368_7].
Lemma n2wx368_7 : StartupHSMach.HSM.warm_pair n2xc_368_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_368_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_368 (StartupHSMach.HSM.win n2lg_368 6 8 (length n2lg_368)) n2xc_368_7.
Local Strategy expand [n2xc_368_6].
Lemma n2wx368_6 : StartupHSMach.HSM.warm_pair n2xc_368_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_368_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_368 (StartupHSMach.HSM.win n2lg_368 5 8 (length n2lg_368)) n2xc_368_6.
Local Strategy expand [n2xc_368_5].
Lemma n2wx368_5 : StartupHSMach.HSM.warm_pair n2xc_368_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_368_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_368 (StartupHSMach.HSM.win n2lg_368 4 8 (length n2lg_368)) n2xc_368_5.
Local Strategy expand [n2xc_368_4].
Lemma n2wx368_4 : StartupHSMach.HSM.warm_pair n2xc_368_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_368_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_368 (StartupHSMach.HSM.win n2lg_368 3 8 (length n2lg_368)) n2xc_368_4.
Local Strategy expand [n2xc_368_3].
Lemma n2wx368_3 : StartupHSMach.HSM.warm_pair n2xc_368_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_368_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_368 (StartupHSMach.HSM.win n2lg_368 2 8 (length n2lg_368)) n2xc_368_3.
Local Strategy expand [n2xc_368_2].
Lemma n2wx368_2 : StartupHSMach.HSM.warm_pair n2xc_368_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_368_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_368 (StartupHSMach.HSM.win n2lg_368 1 8 (length n2lg_368)) n2xc_368_2.
Local Strategy expand [n2xc_368_1].
Lemma n2wx368_1 : StartupHSMach.HSM.warm_pair n2xc_368_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_368_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_368 (StartupHSMach.HSM.win n2lg_368 0 8 (length n2lg_368)) n2xc_368_1.
Local Strategy expand [n2xc_368_0].
Lemma n2wx368_0 : StartupHSMach.HSM.warm_pair n2xc_368_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2xE368 : AxSymExec3B.AX2B.mk_stxs n2bc_368 n2lg_368 AxSymExec3B.AX2B.nt_empty = n2xc_368_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win n2bc_368 n2lg_368 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition n2sc_368 := StartupHSMach.HSM.cl_scan n2bc_368 n2fs_368 n2xc_368_0.
Local Strategy expand [n2sc_368].
Lemma n2ws368 : StartupHSMach.HSM.warm_pair n2sc_368 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2gl_368 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_368)) (fst n2xc_368_0).
Local Strategy expand [n2gl_368].
Lemma n2wl368 : AsanStartupCertN2k.N2K.warm_pt n2gl_368 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_368_0 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_368 (fst n2xc_368_0) n2gl_368 (StartupHSMach.HSM.win (s_know n2fs_368) 0 16 (length (s_know n2fs_368))) (StartupHSMach.HSM.win (fst (fst n2sc_368)) 0 16 (length (s_know n2fs_368))).
Local Strategy expand [n2en_368_0].
Lemma n2we368_0 : StartupHSMach.HSM.warm_list n2en_368_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_368_1 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_368 (fst n2xc_368_0) n2gl_368 (StartupHSMach.HSM.win (s_know n2fs_368) 1 16 (length (s_know n2fs_368))) (StartupHSMach.HSM.win (fst (fst n2sc_368)) 1 16 (length (s_know n2fs_368))).
Local Strategy expand [n2en_368_1].
Lemma n2we368_1 : StartupHSMach.HSM.warm_list n2en_368_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_368_2 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_368 (fst n2xc_368_0) n2gl_368 (StartupHSMach.HSM.win (s_know n2fs_368) 2 16 (length (s_know n2fs_368))) (StartupHSMach.HSM.win (fst (fst n2sc_368)) 2 16 (length (s_know n2fs_368))).
Local Strategy expand [n2en_368_2].
Lemma n2we368_2 : StartupHSMach.HSM.warm_list n2en_368_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_368_3 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_368 (fst n2xc_368_0) n2gl_368 (StartupHSMach.HSM.win (s_know n2fs_368) 3 16 (length (s_know n2fs_368))) (StartupHSMach.HSM.win (fst (fst n2sc_368)) 3 16 (length (s_know n2fs_368))).
Local Strategy expand [n2en_368_3].
Lemma n2we368_3 : StartupHSMach.HSM.warm_list n2en_368_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_368_4 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_368 (fst n2xc_368_0) n2gl_368 (StartupHSMach.HSM.win (s_know n2fs_368) 4 16 (length (s_know n2fs_368))) (StartupHSMach.HSM.win (fst (fst n2sc_368)) 4 16 (length (s_know n2fs_368))).
Local Strategy expand [n2en_368_4].
Lemma n2we368_4 : StartupHSMach.HSM.warm_list n2en_368_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_368_5 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_368 (fst n2xc_368_0) n2gl_368 (StartupHSMach.HSM.win (s_know n2fs_368) 5 16 (length (s_know n2fs_368))) (StartupHSMach.HSM.win (fst (fst n2sc_368)) 5 16 (length (s_know n2fs_368))).
Local Strategy expand [n2en_368_5].
Lemma n2we368_5 : StartupHSMach.HSM.warm_list n2en_368_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_368_6 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_368 (fst n2xc_368_0) n2gl_368 (StartupHSMach.HSM.win (s_know n2fs_368) 6 16 (length (s_know n2fs_368))) (StartupHSMach.HSM.win (fst (fst n2sc_368)) 6 16 (length (s_know n2fs_368))).
Local Strategy expand [n2en_368_6].
Lemma n2we368_6 : StartupHSMach.HSM.warm_list n2en_368_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_368_7 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_368 (fst n2xc_368_0) n2gl_368 (StartupHSMach.HSM.win (s_know n2fs_368) 7 16 (length (s_know n2fs_368))) (StartupHSMach.HSM.win (fst (fst n2sc_368)) 7 16 (length (s_know n2fs_368))).
Local Strategy expand [n2en_368_7].
Lemma n2we368_7 : StartupHSMach.HSM.warm_list n2en_368_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_368_8 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_368 (fst n2xc_368_0) n2gl_368 (StartupHSMach.HSM.win (s_know n2fs_368) 8 16 (length (s_know n2fs_368))) (StartupHSMach.HSM.win (fst (fst n2sc_368)) 8 16 (length (s_know n2fs_368))).
Local Strategy expand [n2en_368_8].
Lemma n2we368_8 : StartupHSMach.HSM.warm_list n2en_368_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_368_9 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_368 (fst n2xc_368_0) n2gl_368 (StartupHSMach.HSM.win (s_know n2fs_368) 9 16 (length (s_know n2fs_368))) (StartupHSMach.HSM.win (fst (fst n2sc_368)) 9 16 (length (s_know n2fs_368))).
Local Strategy expand [n2en_368_9].
Lemma n2we368_9 : StartupHSMach.HSM.warm_list n2en_368_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_368_10 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_368 (fst n2xc_368_0) n2gl_368 (StartupHSMach.HSM.win (s_know n2fs_368) 10 16 (length (s_know n2fs_368))) (StartupHSMach.HSM.win (fst (fst n2sc_368)) 10 16 (length (s_know n2fs_368))).
Local Strategy expand [n2en_368_10].
Lemma n2we368_10 : StartupHSMach.HSM.warm_list n2en_368_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_368_11 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_368 (fst n2xc_368_0) n2gl_368 (StartupHSMach.HSM.win (s_know n2fs_368) 11 16 (length (s_know n2fs_368))) (StartupHSMach.HSM.win (fst (fst n2sc_368)) 11 16 (length (s_know n2fs_368))).
Local Strategy expand [n2en_368_11].
Lemma n2we368_11 : StartupHSMach.HSM.warm_list n2en_368_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_368_12 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_368 (fst n2xc_368_0) n2gl_368 (StartupHSMach.HSM.win (s_know n2fs_368) 12 16 (length (s_know n2fs_368))) (StartupHSMach.HSM.win (fst (fst n2sc_368)) 12 16 (length (s_know n2fs_368))).
Local Strategy expand [n2en_368_12].
Lemma n2we368_12 : StartupHSMach.HSM.warm_list n2en_368_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_368_13 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_368 (fst n2xc_368_0) n2gl_368 (StartupHSMach.HSM.win (s_know n2fs_368) 13 16 (length (s_know n2fs_368))) (StartupHSMach.HSM.win (fst (fst n2sc_368)) 13 16 (length (s_know n2fs_368))).
Local Strategy expand [n2en_368_13].
Lemma n2we368_13 : StartupHSMach.HSM.warm_list n2en_368_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_368_14 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_368 (fst n2xc_368_0) n2gl_368 (StartupHSMach.HSM.win (s_know n2fs_368) 14 16 (length (s_know n2fs_368))) (StartupHSMach.HSM.win (fst (fst n2sc_368)) 14 16 (length (s_know n2fs_368))).
Local Strategy expand [n2en_368_14].
Lemma n2we368_14 : StartupHSMach.HSM.warm_list n2en_368_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_368_15 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_368 (fst n2xc_368_0) n2gl_368 (StartupHSMach.HSM.win (s_know n2fs_368) 15 16 (length (s_know n2fs_368))) (StartupHSMach.HSM.win (fst (fst n2sc_368)) 15 16 (length (s_know n2fs_368))).
Local Strategy expand [n2en_368_15].
Lemma n2we368_15 : StartupHSMach.HSM.warm_list n2en_368_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_368 : list kentry := concat [n2en_368_0; n2en_368_1; n2en_368_2; n2en_368_3; n2en_368_4; n2en_368_5; n2en_368_6; n2en_368_7; n2en_368_8; n2en_368_9; n2en_368_10; n2en_368_11; n2en_368_12; n2en_368_13; n2en_368_14; n2en_368_15].
Local Strategy expand [n2en_368].
Lemma n2eE368 : AxSymExec3B.AX2B.entriesG n2bc_368 (fst n2xc_368_0) n2gl_368 (s_know n2fs_368) (fst (fst n2sc_368)) = n2en_368.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win n2bc_368 (fst n2xc_368_0) n2gl_368 (s_know n2fs_368) (fst (fst n2sc_368)) 16 eq_refl). reflexivity. Qed.
Definition n2st_368 : acs := StartupHSMach.HSM.cl_mk 453 n2st_367 n2fs_368 (StartupHSMach.HSM.cl_kn n2fs_368 n2lg_368 (StartupHSMach.HSM.cl_sp n2bc_368 n2xc_368_0) n2en_368).
Local Strategy expand [n2st_368].
Lemma n2wt368 : StartupHSMach.HSM.warm_acs n2st_368 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2q_368 : plan := StartupHSMach.HSM.rest 1 n2q_367.
Local Strategy expand [n2q_368].
Lemma n2gE368 : StartupHSMach.HSM.cl_log n2fs_368 = n2lg_368.
Proof. exact eq_refl. Qed.
Lemma n2xF368 : StartupHSMach.HSM.cl_stx n2bc_368 n2lg_368 = n2xc_368_0.
Proof. exact n2xE368. Qed.
Lemma n2sE368 : StartupHSMach.HSM.cl_scan n2bc_368 n2fs_368 n2xc_368_0 = n2sc_368.
Proof. exact eq_refl. Qed.
Lemma n2lE368 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_368)) (fst n2xc_368_0) = n2gl_368.
Proof. exact eq_refl. Qed.
Lemma n2eF368 : StartupHSMach.HSM.cl_en n2bc_368 n2fs_368 n2xc_368_0 (StartupHSMach.HSM.cl_scan n2bc_368 n2fs_368 n2xc_368_0) = n2en_368.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite n2sE368. rewrite n2lE368. exact n2eE368. Qed.
Lemma n2cc368 : StartupHSRunCut.RCUT.rcut_close 453 n2bc_368 n2st_367 n2fs_368 = Some n2st_368.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts 453 n2bc_368 n2st_367 n2fs_368). rewrite n2gE368. rewrite n2xF368. rewrite n2eF368. exact eq_refl. Qed.
Lemma n2ra368 : StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_368 n2kx_368 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_367 ++ STOPS BOTH) (110 + (110 + (110)))%nat (StartupHSRunCut.RCUT.rcut_start n2st_367) = n2l_368_3.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_368_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_368_2; reflexivity|]. unfold n2l_368_3; reflexivity. Qed.
Lemma n2bk368 : StartupHSRunCut.RCUT.rcut_bc n2st_367 = n2bc_368.
Proof. unfold n2bc_368. reflexivity. Qed.
Lemma n2kk368 : StartupHSRunCut.RCUT.rcut_kx n2st_367 = n2kx_368.
Proof. unfold n2kx_368. reflexivity. Qed.
Lemma n2qr368 : n2q_367 = PRun (AsanStartupCertNCm.NCM.pr_stops n2q_367) (AsanStartupCertNCm.NCM.pr_k n2q_367).
Proof. vm_cast_no_check (@eq_refl plan n2q_367). Qed.
Lemma n2fk368 : fresh_ok 453 n2st_367 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2lq368 : Nat.leb (110 + (110 + (110)))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e368 : CK 2994 n2st_367 n2q_367 = CK 2993 n2st_368 n2q_368.
Proof. pose proof n2cc368 as H0. unfold n2fs_368 in H0. refine (eq_trans (f_equal (fun p => CK 2994 n2st_367 p) n2qr368) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF 2993 n2st_367 (AsanStartupCertNCm.NCM.pr_stops n2q_367) (AsanStartupCertNCm.NCM.pr_k n2q_367) (110 + (110 + (110)))%nat n2bc_368 n2kx_368 n2l_368_3 n2st_368 n2bk368 n2kk368 n2fk368 n2lq368 n2ra368 H0) as H. change (AsanStartupCertNCm.NCM.pr_k n2q_367) with n2q_368 in H. exact H. Qed.
Definition n2r_370 : cres := CK 2993 n2st_368 (StartupHSMach.HSM.cutl HZ 2 n2q_368).
Local Strategy expand [n2r_370].
Definition n2st_370 : acs := StartupHSMach.HSM.hole_st n2r_370 n2st_368.
Local Strategy expand [n2st_370].
Definition n2q_370 : plan := StartupHSMach.HSM.rest 2 n2q_368.
Local Strategy expand [n2q_370].
Lemma n2pc370 : n2r_370 = CErr 4 (PHandoff HZ) n2st_370.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_370)). Qed.
Lemma n2ln370 : StartupHSMach.HSM.lin 2 n2q_368 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e370 : CK 2993 n2st_368 n2q_368 = CK 2991 n2st_370 n2q_370.
Proof. pose proof n2pc370 as H0. unfold n2r_370 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2991 2993 None n2st_368 n2q_368 n2st_370 hz2 n2ln370 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_368) with n2q_370 in H. exact H. Qed.
Definition n2r_371 : cres := CK 2991 n2st_370 (StartupHSMach.HSM.cutl HZ 1 n2q_370).
Local Strategy expand [n2r_371].
Definition n2st_371 : acs := StartupHSMach.HSM.hole_st n2r_371 n2st_370.
Local Strategy expand [n2st_371].
Definition n2q_371 : plan := StartupHSMach.HSM.rest 1 n2q_370.
Local Strategy expand [n2q_371].
Lemma n2pc371 : n2r_371 = CErr 4 (PHandoff HZ) n2st_371.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_371)). Qed.
Lemma n2ln371 : StartupHSMach.HSM.lin 1 n2q_370 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e371 : CK 2991 n2st_370 n2q_370 = CK 2990 n2st_371 n2q_371.
Proof. pose proof n2pc371 as H0. unfold n2r_371 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2990 2991 None n2st_370 n2q_370 n2st_371 hz2 n2ln371 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_370) with n2q_371 in H. exact H. Qed.
Definition n2r_372 : cres := CK 2990 n2st_371 (StartupHSMach.HSM.cutl HZ 1 n2q_371).
Local Strategy expand [n2r_372].
Definition n2st_372 : acs := StartupHSMach.HSM.hole_st n2r_372 n2st_371.
Local Strategy expand [n2st_372].
Definition n2q_372 : plan := StartupHSMach.HSM.rest 1 n2q_371.
Local Strategy expand [n2q_372].
Lemma n2pc372 : n2r_372 = CErr 4 (PHandoff HZ) n2st_372.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_372)). Qed.
Lemma n2ln372 : StartupHSMach.HSM.lin 1 n2q_371 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e372 : CK 2990 n2st_371 n2q_371 = CK 2989 n2st_372 n2q_372.
Proof. pose proof n2pc372 as H0. unfold n2r_372 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2989 2990 None n2st_371 n2q_371 n2st_372 hz2 n2ln372 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_371) with n2q_372 in H. exact H. Qed.
Definition n2r_375 : cres := CK 2989 n2st_372 (StartupHSMach.HSM.cutl HZ 3 n2q_372).
Local Strategy expand [n2r_375].
Definition n2st_375 : acs := StartupHSMach.HSM.hole_st n2r_375 n2st_372.
Local Strategy expand [n2st_375].
Definition n2q_375 : plan := StartupHSMach.HSM.rest 3 n2q_372.
Local Strategy expand [n2q_375].
Lemma n2pc375 : n2r_375 = CErr 4 (PHandoff HZ) n2st_375.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_375)). Qed.
Lemma n2ln375 : StartupHSMach.HSM.lin 3 n2q_372 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e375 : CK 2989 n2st_372 n2q_372 = CK 2986 n2st_375 n2q_375.
Proof. pose proof n2pc375 as H0. unfold n2r_375 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 3 2986 2989 None n2st_372 n2q_372 n2st_375 hz2 n2ln375 eq_refl H0) as H. change (StartupHSMach.HSM.rest 3 n2q_372) with n2q_375 in H. exact H. Qed.
Definition n2r_377 : cres := CK 2986 n2st_375 (StartupHSMach.HSM.cutl HZ 2 n2q_375).
Local Strategy expand [n2r_377].
Definition n2st_377 : acs := StartupHSMach.HSM.hole_st n2r_377 n2st_375.
Local Strategy expand [n2st_377].
Definition n2q_377 : plan := StartupHSMach.HSM.rest 2 n2q_375.
Local Strategy expand [n2q_377].
Lemma n2pc377 : n2r_377 = CErr 4 (PHandoff HZ) n2st_377.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_377)). Qed.
Lemma n2ln377 : StartupHSMach.HSM.lin 2 n2q_375 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e377 : CK 2986 n2st_375 n2q_375 = CK 2984 n2st_377 n2q_377.
Proof. pose proof n2pc377 as H0. unfold n2r_377 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2984 2986 None n2st_375 n2q_375 n2st_377 hz2 n2ln377 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_375) with n2q_377 in H. exact H. Qed.
Definition n2r_381 : cres := CK 2984 n2st_377 (StartupHSMach.HSM.cutl HZ 4 n2q_377).
Local Strategy expand [n2r_381].
Definition n2st_381 : acs := StartupHSMach.HSM.hole_st n2r_381 n2st_377.
Local Strategy expand [n2st_381].
Definition n2q_381 : plan := StartupHSMach.HSM.rest 4 n2q_377.
Local Strategy expand [n2q_381].
Lemma n2pc381 : n2r_381 = CErr 4 (PHandoff HZ) n2st_381.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_381)). Qed.
Lemma n2ln381 : StartupHSMach.HSM.lin 4 n2q_377 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e381 : CK 2984 n2st_377 n2q_377 = CK 2980 n2st_381 n2q_381.
Proof. pose proof n2pc381 as H0. unfold n2r_381 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 4 2980 2984 None n2st_377 n2q_377 n2st_381 hz2 n2ln381 eq_refl H0) as H. change (StartupHSMach.HSM.rest 4 n2q_377) with n2q_381 in H. exact H. Qed.
Definition n2r_384 : cres := CK 2980 n2st_381 (StartupHSMach.HSM.cutl HZ 3 n2q_381).
Local Strategy expand [n2r_384].
Definition n2st_384 : acs := StartupHSMach.HSM.hole_st n2r_384 n2st_381.
Local Strategy expand [n2st_384].
Definition n2q_384 : plan := StartupHSMach.HSM.rest 3 n2q_381.
Local Strategy expand [n2q_384].
Lemma n2pc384 : n2r_384 = CErr 4 (PHandoff HZ) n2st_384.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_384)). Qed.
Lemma n2ln384 : StartupHSMach.HSM.lin 3 n2q_381 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e384 : CK 2980 n2st_381 n2q_381 = CK 2977 n2st_384 n2q_384.
Proof. pose proof n2pc384 as H0. unfold n2r_384 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 3 2977 2980 None n2st_381 n2q_381 n2st_384 hz2 n2ln384 eq_refl H0) as H. change (StartupHSMach.HSM.rest 3 n2q_381) with n2q_384 in H. exact H. Qed.
Definition n2r_387 : cres := CK 2977 n2st_384 (StartupHSMach.HSM.cutl HZ 3 n2q_384).
Local Strategy expand [n2r_387].
Definition n2st_387 : acs := StartupHSMach.HSM.hole_st n2r_387 n2st_384.
Local Strategy expand [n2st_387].
Definition n2q_387 : plan := StartupHSMach.HSM.rest 3 n2q_384.
Local Strategy expand [n2q_387].
Lemma n2pc387 : n2r_387 = CErr 4 (PHandoff HZ) n2st_387.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_387)). Qed.
Lemma n2ln387 : StartupHSMach.HSM.lin 3 n2q_384 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e387 : CK 2977 n2st_384 n2q_384 = CK 2974 n2st_387 n2q_387.
Proof. pose proof n2pc387 as H0. unfold n2r_387 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 3 2974 2977 None n2st_384 n2q_384 n2st_387 hz2 n2ln387 eq_refl H0) as H. change (StartupHSMach.HSM.rest 3 n2q_384) with n2q_387 in H. exact H. Qed.
Definition n2r_390 : cres := CK 2974 n2st_387 (StartupHSMach.HSM.cutl HZ 3 n2q_387).
Local Strategy expand [n2r_390].
Definition n2st_390 : acs := StartupHSMach.HSM.hole_st n2r_390 n2st_387.
Local Strategy expand [n2st_390].
Definition n2q_390 : plan := StartupHSMach.HSM.rest 3 n2q_387.
Local Strategy expand [n2q_390].
Lemma n2pc390 : n2r_390 = CErr 4 (PHandoff HZ) n2st_390.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_390)). Qed.
Lemma n2ln390 : StartupHSMach.HSM.lin 3 n2q_387 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e390 : CK 2974 n2st_387 n2q_387 = CK 2971 n2st_390 n2q_390.
Proof. pose proof n2pc390 as H0. unfold n2r_390 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 3 2971 2974 None n2st_387 n2q_387 n2st_390 hz2 n2ln390 eq_refl H0) as H. change (StartupHSMach.HSM.rest 3 n2q_387) with n2q_390 in H. exact H. Qed.
Definition n2r_393 : cres := CK 2971 n2st_390 (StartupHSMach.HSM.cutl HZ 3 n2q_390).
Local Strategy expand [n2r_393].
Definition n2st_393 : acs := StartupHSMach.HSM.hole_st n2r_393 n2st_390.
Local Strategy expand [n2st_393].
Definition n2q_393 : plan := StartupHSMach.HSM.rest 3 n2q_390.
Local Strategy expand [n2q_393].
Lemma n2pc393 : n2r_393 = CErr 4 (PHandoff HZ) n2st_393.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_393)). Qed.
Lemma n2ln393 : StartupHSMach.HSM.lin 3 n2q_390 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e393 : CK 2971 n2st_390 n2q_390 = CK 2968 n2st_393 n2q_393.
Proof. pose proof n2pc393 as H0. unfold n2r_393 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 3 2968 2971 None n2st_390 n2q_390 n2st_393 hz2 n2ln393 eq_refl H0) as H. change (StartupHSMach.HSM.rest 3 n2q_390) with n2q_393 in H. exact H. Qed.
Definition n2r_396 : cres := CK 2968 n2st_393 (StartupHSMach.HSM.cutl HZ 3 n2q_393).
Local Strategy expand [n2r_396].
Definition n2st_396 : acs := StartupHSMach.HSM.hole_st n2r_396 n2st_393.
Local Strategy expand [n2st_396].
Definition n2q_396 : plan := StartupHSMach.HSM.rest 3 n2q_393.
Local Strategy expand [n2q_396].
Lemma n2pc396 : n2r_396 = CErr 4 (PHandoff HZ) n2st_396.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_396)). Qed.
Lemma n2ln396 : StartupHSMach.HSM.lin 3 n2q_393 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e396 : CK 2968 n2st_393 n2q_393 = CK 2965 n2st_396 n2q_396.
Proof. pose proof n2pc396 as H0. unfold n2r_396 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 3 2965 2968 None n2st_393 n2q_393 n2st_396 hz2 n2ln396 eq_refl H0) as H. change (StartupHSMach.HSM.rest 3 n2q_393) with n2q_396 in H. exact H. Qed.
Definition n2r_399 : cres := CK 2965 n2st_396 (StartupHSMach.HSM.cutl HZ 3 n2q_396).
Local Strategy expand [n2r_399].
Definition n2st_399 : acs := StartupHSMach.HSM.hole_st n2r_399 n2st_396.
Local Strategy expand [n2st_399].
Definition n2q_399 : plan := StartupHSMach.HSM.rest 3 n2q_396.
Local Strategy expand [n2q_399].
Lemma n2pc399 : n2r_399 = CErr 4 (PHandoff HZ) n2st_399.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_399)). Qed.
Lemma n2ln399 : StartupHSMach.HSM.lin 3 n2q_396 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e399 : CK 2965 n2st_396 n2q_396 = CK 2962 n2st_399 n2q_399.
Proof. pose proof n2pc399 as H0. unfold n2r_399 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 3 2962 2965 None n2st_396 n2q_396 n2st_399 hz2 n2ln399 eq_refl H0) as H. change (StartupHSMach.HSM.rest 3 n2q_396) with n2q_399 in H. exact H. Qed.
Definition n2r_402 : cres := CK 2962 n2st_399 (StartupHSMach.HSM.cutl HZ 3 n2q_399).
Local Strategy expand [n2r_402].
Definition n2st_402 : acs := StartupHSMach.HSM.hole_st n2r_402 n2st_399.
Local Strategy expand [n2st_402].
Definition n2q_402 : plan := StartupHSMach.HSM.rest 3 n2q_399.
Local Strategy expand [n2q_402].
Lemma n2pc402 : n2r_402 = CErr 4 (PHandoff HZ) n2st_402.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_402)). Qed.
Lemma n2ln402 : StartupHSMach.HSM.lin 3 n2q_399 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e402 : CK 2962 n2st_399 n2q_399 = CK 2959 n2st_402 n2q_402.
Proof. pose proof n2pc402 as H0. unfold n2r_402 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 3 2959 2962 None n2st_399 n2q_399 n2st_402 hz2 n2ln402 eq_refl H0) as H. change (StartupHSMach.HSM.rest 3 n2q_399) with n2q_402 in H. exact H. Qed.
Definition n2r_405 : cres := CK 2959 n2st_402 (StartupHSMach.HSM.cutl HZ 3 n2q_402).
Local Strategy expand [n2r_405].
Definition n2st_405 : acs := StartupHSMach.HSM.hole_st n2r_405 n2st_402.
Local Strategy expand [n2st_405].
Definition n2q_405 : plan := StartupHSMach.HSM.rest 3 n2q_402.
Local Strategy expand [n2q_405].
Lemma n2pc405 : n2r_405 = CErr 4 (PHandoff HZ) n2st_405.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_405)). Qed.
Lemma n2ln405 : StartupHSMach.HSM.lin 3 n2q_402 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e405 : CK 2959 n2st_402 n2q_402 = CK 2956 n2st_405 n2q_405.
Proof. pose proof n2pc405 as H0. unfold n2r_405 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 3 2956 2959 None n2st_402 n2q_402 n2st_405 hz2 n2ln405 eq_refl H0) as H. change (StartupHSMach.HSM.rest 3 n2q_402) with n2q_405 in H. exact H. Qed.
Definition n2r_408 : cres := CK 2956 n2st_405 (StartupHSMach.HSM.cutl HZ 3 n2q_405).
Local Strategy expand [n2r_408].
Definition n2st_408 : acs := StartupHSMach.HSM.hole_st n2r_408 n2st_405.
Local Strategy expand [n2st_408].
Definition n2q_408 : plan := StartupHSMach.HSM.rest 3 n2q_405.
Local Strategy expand [n2q_408].
Lemma n2pc408 : n2r_408 = CErr 4 (PHandoff HZ) n2st_408.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_408)). Qed.
Lemma n2ln408 : StartupHSMach.HSM.lin 3 n2q_405 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e408 : CK 2956 n2st_405 n2q_405 = CK 2953 n2st_408 n2q_408.
Proof. pose proof n2pc408 as H0. unfold n2r_408 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 3 2953 2956 None n2st_405 n2q_405 n2st_408 hz2 n2ln408 eq_refl H0) as H. change (StartupHSMach.HSM.rest 3 n2q_405) with n2q_408 in H. exact H. Qed.
Definition n2r_411 : cres := CK 2953 n2st_408 (StartupHSMach.HSM.cutl HZ 3 n2q_408).
Local Strategy expand [n2r_411].
Definition n2st_411 : acs := StartupHSMach.HSM.hole_st n2r_411 n2st_408.
Local Strategy expand [n2st_411].
Definition n2q_411 : plan := StartupHSMach.HSM.rest 3 n2q_408.
Local Strategy expand [n2q_411].
Lemma n2pc411 : n2r_411 = CErr 4 (PHandoff HZ) n2st_411.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_411)). Qed.
Lemma n2ln411 : StartupHSMach.HSM.lin 3 n2q_408 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e411 : CK 2953 n2st_408 n2q_408 = CK 2950 n2st_411 n2q_411.
Proof. pose proof n2pc411 as H0. unfold n2r_411 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 3 2950 2953 None n2st_408 n2q_408 n2st_411 hz2 n2ln411 eq_refl H0) as H. change (StartupHSMach.HSM.rest 3 n2q_408) with n2q_411 in H. exact H. Qed.
Definition n2r_414 : cres := CK 2950 n2st_411 (StartupHSMach.HSM.cutl HZ 3 n2q_411).
Local Strategy expand [n2r_414].
Definition n2st_414 : acs := StartupHSMach.HSM.hole_st n2r_414 n2st_411.
Local Strategy expand [n2st_414].
Definition n2q_414 : plan := StartupHSMach.HSM.rest 3 n2q_411.
Local Strategy expand [n2q_414].
Lemma n2pc414 : n2r_414 = CErr 4 (PHandoff HZ) n2st_414.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_414)). Qed.
Lemma n2ln414 : StartupHSMach.HSM.lin 3 n2q_411 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e414 : CK 2950 n2st_411 n2q_411 = CK 2947 n2st_414 n2q_414.
Proof. pose proof n2pc414 as H0. unfold n2r_414 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 3 2947 2950 None n2st_411 n2q_411 n2st_414 hz2 n2ln414 eq_refl H0) as H. change (StartupHSMach.HSM.rest 3 n2q_411) with n2q_414 in H. exact H. Qed.
Definition n2r_417 : cres := CK 2947 n2st_414 (StartupHSMach.HSM.cutl HZ 3 n2q_414).
Local Strategy expand [n2r_417].
Definition n2st_417 : acs := StartupHSMach.HSM.hole_st n2r_417 n2st_414.
Local Strategy expand [n2st_417].
Definition n2q_417 : plan := StartupHSMach.HSM.rest 3 n2q_414.
Local Strategy expand [n2q_417].
Lemma n2pc417 : n2r_417 = CErr 4 (PHandoff HZ) n2st_417.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_417)). Qed.
Lemma n2ln417 : StartupHSMach.HSM.lin 3 n2q_414 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e417 : CK 2947 n2st_414 n2q_414 = CK 2944 n2st_417 n2q_417.
Proof. pose proof n2pc417 as H0. unfold n2r_417 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 3 2944 2947 None n2st_414 n2q_414 n2st_417 hz2 n2ln417 eq_refl H0) as H. change (StartupHSMach.HSM.rest 3 n2q_414) with n2q_417 in H. exact H. Qed.
Definition n2r_419 : cres := CK 2944 n2st_417 (StartupHSMach.HSM.cutl HZ 2 n2q_417).
Local Strategy expand [n2r_419].
Definition n2st_419 : acs := StartupHSMach.HSM.hole_st n2r_419 n2st_417.
Local Strategy expand [n2st_419].
Definition n2q_419 : plan := StartupHSMach.HSM.rest 2 n2q_417.
Local Strategy expand [n2q_419].
Lemma n2pc419 : n2r_419 = CErr 4 (PHandoff HZ) n2st_419.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_419)). Qed.
Lemma n2ln419 : StartupHSMach.HSM.lin 2 n2q_417 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e419 : CK 2944 n2st_417 n2q_417 = CK 2942 n2st_419 n2q_419.
Proof. pose proof n2pc419 as H0. unfold n2r_419 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2942 2944 None n2st_417 n2q_417 n2st_419 hz2 n2ln419 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_417) with n2q_419 in H. exact H. Qed.
Definition n2r_421 : cres := CK 2942 n2st_419 (StartupHSMach.HSM.cutl HZ 2 n2q_419).
Local Strategy expand [n2r_421].
Definition n2st_421 : acs := StartupHSMach.HSM.hole_st n2r_421 n2st_419.
Local Strategy expand [n2st_421].
Definition n2q_421 : plan := StartupHSMach.HSM.rest 2 n2q_419.
Local Strategy expand [n2q_421].
Lemma n2pc421 : n2r_421 = CErr 4 (PHandoff HZ) n2st_421.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_421)). Qed.
Lemma n2ln421 : StartupHSMach.HSM.lin 2 n2q_419 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e421 : CK 2942 n2st_419 n2q_419 = CK 2940 n2st_421 n2q_421.
Proof. pose proof n2pc421 as H0. unfold n2r_421 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2940 2942 None n2st_419 n2q_419 n2st_421 hz2 n2ln421 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_419) with n2q_421 in H. exact H. Qed.
Definition n2r_423 : cres := CK 2940 n2st_421 (StartupHSMach.HSM.cutl HZ 2 n2q_421).
Local Strategy expand [n2r_423].
Definition n2st_423 : acs := StartupHSMach.HSM.hole_st n2r_423 n2st_421.
Local Strategy expand [n2st_423].
Definition n2q_423 : plan := StartupHSMach.HSM.rest 2 n2q_421.
Local Strategy expand [n2q_423].
Lemma n2pc423 : n2r_423 = CErr 4 (PHandoff HZ) n2st_423.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_423)). Qed.
Lemma n2ln423 : StartupHSMach.HSM.lin 2 n2q_421 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e423 : CK 2940 n2st_421 n2q_421 = CK 2938 n2st_423 n2q_423.
Proof. pose proof n2pc423 as H0. unfold n2r_423 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2938 2940 None n2st_421 n2q_421 n2st_423 hz2 n2ln423 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_421) with n2q_423 in H. exact H. Qed.
Definition n2r_425 : cres := CK 2938 n2st_423 (StartupHSMach.HSM.cutl HZ 2 n2q_423).
Local Strategy expand [n2r_425].
Definition n2st_425 : acs := StartupHSMach.HSM.hole_st n2r_425 n2st_423.
Local Strategy expand [n2st_425].
Definition n2q_425 : plan := StartupHSMach.HSM.rest 2 n2q_423.
Local Strategy expand [n2q_425].
Lemma n2pc425 : n2r_425 = CErr 4 (PHandoff HZ) n2st_425.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_425)). Qed.
Lemma n2ln425 : StartupHSMach.HSM.lin 2 n2q_423 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e425 : CK 2938 n2st_423 n2q_423 = CK 2936 n2st_425 n2q_425.
Proof. pose proof n2pc425 as H0. unfold n2r_425 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2936 2938 None n2st_423 n2q_423 n2st_425 hz2 n2ln425 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_423) with n2q_425 in H. exact H. Qed.
Definition n2r_427 : cres := CK 2936 n2st_425 (StartupHSMach.HSM.cutl HZ 2 n2q_425).
Local Strategy expand [n2r_427].
Definition n2st_427 : acs := StartupHSMach.HSM.hole_st n2r_427 n2st_425.
Local Strategy expand [n2st_427].
Definition n2q_427 : plan := StartupHSMach.HSM.rest 2 n2q_425.
Local Strategy expand [n2q_427].
Lemma n2pc427 : n2r_427 = CErr 4 (PHandoff HZ) n2st_427.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_427)). Qed.
Lemma n2ln427 : StartupHSMach.HSM.lin 2 n2q_425 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e427 : CK 2936 n2st_425 n2q_425 = CK 2934 n2st_427 n2q_427.
Proof. pose proof n2pc427 as H0. unfold n2r_427 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2934 2936 None n2st_425 n2q_425 n2st_427 hz2 n2ln427 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_425) with n2q_427 in H. exact H. Qed.
Definition n2r_429 : cres := CK 2934 n2st_427 (StartupHSMach.HSM.cutl HZ 2 n2q_427).
Local Strategy expand [n2r_429].
Definition n2st_429 : acs := StartupHSMach.HSM.hole_st n2r_429 n2st_427.
Local Strategy expand [n2st_429].
Definition n2q_429 : plan := StartupHSMach.HSM.rest 2 n2q_427.
Local Strategy expand [n2q_429].
Lemma n2pc429 : n2r_429 = CErr 4 (PHandoff HZ) n2st_429.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_429)). Qed.
Lemma n2ln429 : StartupHSMach.HSM.lin 2 n2q_427 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e429 : CK 2934 n2st_427 n2q_427 = CK 2932 n2st_429 n2q_429.
Proof. pose proof n2pc429 as H0. unfold n2r_429 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2932 2934 None n2st_427 n2q_427 n2st_429 hz2 n2ln429 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_427) with n2q_429 in H. exact H. Qed.
Definition n2r_431 : cres := CK 2932 n2st_429 (StartupHSMach.HSM.cutl HZ 2 n2q_429).
Local Strategy expand [n2r_431].
Definition n2st_431 : acs := StartupHSMach.HSM.hole_st n2r_431 n2st_429.
Local Strategy expand [n2st_431].
Definition n2q_431 : plan := StartupHSMach.HSM.rest 2 n2q_429.
Local Strategy expand [n2q_431].
Lemma n2pc431 : n2r_431 = CErr 4 (PHandoff HZ) n2st_431.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_431)). Qed.
Lemma n2ln431 : StartupHSMach.HSM.lin 2 n2q_429 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e431 : CK 2932 n2st_429 n2q_429 = CK 2930 n2st_431 n2q_431.
Proof. pose proof n2pc431 as H0. unfold n2r_431 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2930 2932 None n2st_429 n2q_429 n2st_431 hz2 n2ln431 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_429) with n2q_431 in H. exact H. Qed.
Definition n2r_433 : cres := CK 2930 n2st_431 (StartupHSMach.HSM.cutl HZ 2 n2q_431).
Local Strategy expand [n2r_433].
Definition n2st_433 : acs := StartupHSMach.HSM.hole_st n2r_433 n2st_431.
Local Strategy expand [n2st_433].
Definition n2q_433 : plan := StartupHSMach.HSM.rest 2 n2q_431.
Local Strategy expand [n2q_433].
Lemma n2pc433 : n2r_433 = CErr 4 (PHandoff HZ) n2st_433.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_433)). Qed.
Lemma n2ln433 : StartupHSMach.HSM.lin 2 n2q_431 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e433 : CK 2930 n2st_431 n2q_431 = CK 2928 n2st_433 n2q_433.
Proof. pose proof n2pc433 as H0. unfold n2r_433 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2928 2930 None n2st_431 n2q_431 n2st_433 hz2 n2ln433 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_431) with n2q_433 in H. exact H. Qed.
Definition n2r_435 : cres := CK 2928 n2st_433 (StartupHSMach.HSM.cutl HZ 2 n2q_433).
Local Strategy expand [n2r_435].
Definition n2st_435 : acs := StartupHSMach.HSM.hole_st n2r_435 n2st_433.
Local Strategy expand [n2st_435].
Definition n2q_435 : plan := StartupHSMach.HSM.rest 2 n2q_433.
Local Strategy expand [n2q_435].
Lemma n2pc435 : n2r_435 = CErr 4 (PHandoff HZ) n2st_435.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_435)). Qed.
Lemma n2ln435 : StartupHSMach.HSM.lin 2 n2q_433 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e435 : CK 2928 n2st_433 n2q_433 = CK 2926 n2st_435 n2q_435.
Proof. pose proof n2pc435 as H0. unfold n2r_435 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2926 2928 None n2st_433 n2q_433 n2st_435 hz2 n2ln435 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_433) with n2q_435 in H. exact H. Qed.
Definition n2r_437 : cres := CK 2926 n2st_435 (StartupHSMach.HSM.cutl HZ 2 n2q_435).
Local Strategy expand [n2r_437].
Definition n2st_437 : acs := StartupHSMach.HSM.hole_st n2r_437 n2st_435.
Local Strategy expand [n2st_437].
Definition n2q_437 : plan := StartupHSMach.HSM.rest 2 n2q_435.
Local Strategy expand [n2q_437].
Lemma n2pc437 : n2r_437 = CErr 4 (PHandoff HZ) n2st_437.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_437)). Qed.
Lemma n2ln437 : StartupHSMach.HSM.lin 2 n2q_435 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e437 : CK 2926 n2st_435 n2q_435 = CK 2924 n2st_437 n2q_437.
Proof. pose proof n2pc437 as H0. unfold n2r_437 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2924 2926 None n2st_435 n2q_435 n2st_437 hz2 n2ln437 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_435) with n2q_437 in H. exact H. Qed.
Definition n2r_439 : cres := CK 2924 n2st_437 (StartupHSMach.HSM.cutl HZ 2 n2q_437).
Local Strategy expand [n2r_439].
Definition n2st_439 : acs := StartupHSMach.HSM.hole_st n2r_439 n2st_437.
Local Strategy expand [n2st_439].
Definition n2q_439 : plan := StartupHSMach.HSM.rest 2 n2q_437.
Local Strategy expand [n2q_439].
Lemma n2pc439 : n2r_439 = CErr 4 (PHandoff HZ) n2st_439.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_439)). Qed.
Lemma n2ln439 : StartupHSMach.HSM.lin 2 n2q_437 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e439 : CK 2924 n2st_437 n2q_437 = CK 2922 n2st_439 n2q_439.
Proof. pose proof n2pc439 as H0. unfold n2r_439 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2922 2924 None n2st_437 n2q_437 n2st_439 hz2 n2ln439 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_437) with n2q_439 in H. exact H. Qed.
Definition n2r_441 : cres := CK 2922 n2st_439 (StartupHSMach.HSM.cutl HZ 2 n2q_439).
Local Strategy expand [n2r_441].
Definition n2st_441 : acs := StartupHSMach.HSM.hole_st n2r_441 n2st_439.
Local Strategy expand [n2st_441].
Definition n2q_441 : plan := StartupHSMach.HSM.rest 2 n2q_439.
Local Strategy expand [n2q_441].
Lemma n2pc441 : n2r_441 = CErr 4 (PHandoff HZ) n2st_441.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_441)). Qed.
Lemma n2ln441 : StartupHSMach.HSM.lin 2 n2q_439 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e441 : CK 2922 n2st_439 n2q_439 = CK 2920 n2st_441 n2q_441.
Proof. pose proof n2pc441 as H0. unfold n2r_441 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2920 2922 None n2st_439 n2q_439 n2st_441 hz2 n2ln441 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_439) with n2q_441 in H. exact H. Qed.
Definition n2r_443 : cres := CK 2920 n2st_441 (StartupHSMach.HSM.cutl HZ 2 n2q_441).
Local Strategy expand [n2r_443].
Definition n2st_443 : acs := StartupHSMach.HSM.hole_st n2r_443 n2st_441.
Local Strategy expand [n2st_443].
Definition n2q_443 : plan := StartupHSMach.HSM.rest 2 n2q_441.
Local Strategy expand [n2q_443].
Lemma n2pc443 : n2r_443 = CErr 4 (PHandoff HZ) n2st_443.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_443)). Qed.
Lemma n2ln443 : StartupHSMach.HSM.lin 2 n2q_441 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e443 : CK 2920 n2st_441 n2q_441 = CK 2918 n2st_443 n2q_443.
Proof. pose proof n2pc443 as H0. unfold n2r_443 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2918 2920 None n2st_441 n2q_441 n2st_443 hz2 n2ln443 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_441) with n2q_443 in H. exact H. Qed.
Definition n2r_445 : cres := CK 2918 n2st_443 (StartupHSMach.HSM.cutl HZ 2 n2q_443).
Local Strategy expand [n2r_445].
Definition n2st_445 : acs := StartupHSMach.HSM.hole_st n2r_445 n2st_443.
Local Strategy expand [n2st_445].
Definition n2q_445 : plan := StartupHSMach.HSM.rest 2 n2q_443.
Local Strategy expand [n2q_445].
Lemma n2pc445 : n2r_445 = CErr 4 (PHandoff HZ) n2st_445.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_445)). Qed.
Lemma n2ln445 : StartupHSMach.HSM.lin 2 n2q_443 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e445 : CK 2918 n2st_443 n2q_443 = CK 2916 n2st_445 n2q_445.
Proof. pose proof n2pc445 as H0. unfold n2r_445 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2916 2918 None n2st_443 n2q_443 n2st_445 hz2 n2ln445 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_443) with n2q_445 in H. exact H. Qed.
Definition n2r_447 : cres := CK 2916 n2st_445 (StartupHSMach.HSM.cutl HZ 2 n2q_445).
Local Strategy expand [n2r_447].
Definition n2st_447 : acs := StartupHSMach.HSM.hole_st n2r_447 n2st_445.
Local Strategy expand [n2st_447].
Definition n2q_447 : plan := StartupHSMach.HSM.rest 2 n2q_445.
Local Strategy expand [n2q_447].
Lemma n2pc447 : n2r_447 = CErr 4 (PHandoff HZ) n2st_447.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_447)). Qed.
Lemma n2ln447 : StartupHSMach.HSM.lin 2 n2q_445 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e447 : CK 2916 n2st_445 n2q_445 = CK 2914 n2st_447 n2q_447.
Proof. pose proof n2pc447 as H0. unfold n2r_447 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2914 2916 None n2st_445 n2q_445 n2st_447 hz2 n2ln447 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_445) with n2q_447 in H. exact H. Qed.
Definition n2r_449 : cres := CK 2914 n2st_447 (StartupHSMach.HSM.cutl HZ 2 n2q_447).
Local Strategy expand [n2r_449].
Definition n2st_449 : acs := StartupHSMach.HSM.hole_st n2r_449 n2st_447.
Local Strategy expand [n2st_449].
Definition n2q_449 : plan := StartupHSMach.HSM.rest 2 n2q_447.
Local Strategy expand [n2q_449].
Lemma n2pc449 : n2r_449 = CErr 4 (PHandoff HZ) n2st_449.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_449)). Qed.
Lemma n2ln449 : StartupHSMach.HSM.lin 2 n2q_447 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e449 : CK 2914 n2st_447 n2q_447 = CK 2912 n2st_449 n2q_449.
Proof. pose proof n2pc449 as H0. unfold n2r_449 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2912 2914 None n2st_447 n2q_447 n2st_449 hz2 n2ln449 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_447) with n2q_449 in H. exact H. Qed.
Definition n2r_451 : cres := CK 2912 n2st_449 (StartupHSMach.HSM.cutl HZ 2 n2q_449).
Local Strategy expand [n2r_451].
Definition n2st_451 : acs := StartupHSMach.HSM.hole_st n2r_451 n2st_449.
Local Strategy expand [n2st_451].
Definition n2q_451 : plan := StartupHSMach.HSM.rest 2 n2q_449.
Local Strategy expand [n2q_451].
Lemma n2pc451 : n2r_451 = CErr 4 (PHandoff HZ) n2st_451.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_451)). Qed.
Lemma n2ln451 : StartupHSMach.HSM.lin 2 n2q_449 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e451 : CK 2912 n2st_449 n2q_449 = CK 2910 n2st_451 n2q_451.
Proof. pose proof n2pc451 as H0. unfold n2r_451 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2910 2912 None n2st_449 n2q_449 n2st_451 hz2 n2ln451 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_449) with n2q_451 in H. exact H. Qed.
Definition n2r_453 : cres := CK 2910 n2st_451 (StartupHSMach.HSM.cutl HZ 2 n2q_451).
Local Strategy expand [n2r_453].
Definition n2st_453 : acs := StartupHSMach.HSM.hole_st n2r_453 n2st_451.
Local Strategy expand [n2st_453].
Definition n2q_453 : plan := StartupHSMach.HSM.rest 2 n2q_451.
Local Strategy expand [n2q_453].
Lemma n2pc453 : n2r_453 = CErr 4 (PHandoff HZ) n2st_453.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_453)). Qed.
Lemma n2ln453 : StartupHSMach.HSM.lin 2 n2q_451 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e453 : CK 2910 n2st_451 n2q_451 = CK 2908 n2st_453 n2q_453.
Proof. pose proof n2pc453 as H0. unfold n2r_453 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2908 2910 None n2st_451 n2q_451 n2st_453 hz2 n2ln453 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_451) with n2q_453 in H. exact H. Qed.
Definition n2r_455 : cres := CK 2908 n2st_453 (StartupHSMach.HSM.cutl HZ 2 n2q_453).
Local Strategy expand [n2r_455].
Definition n2st_455 : acs := StartupHSMach.HSM.hole_st n2r_455 n2st_453.
Local Strategy expand [n2st_455].
Definition n2q_455 : plan := StartupHSMach.HSM.rest 2 n2q_453.
Local Strategy expand [n2q_455].
Lemma n2pc455 : n2r_455 = CErr 4 (PHandoff HZ) n2st_455.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_455)). Qed.
Lemma n2ln455 : StartupHSMach.HSM.lin 2 n2q_453 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e455 : CK 2908 n2st_453 n2q_453 = CK 2906 n2st_455 n2q_455.
Proof. pose proof n2pc455 as H0. unfold n2r_455 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2906 2908 None n2st_453 n2q_453 n2st_455 hz2 n2ln455 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_453) with n2q_455 in H. exact H. Qed.
Definition n2r_457 : cres := CK 2906 n2st_455 (StartupHSMach.HSM.cutl HZ 2 n2q_455).
Local Strategy expand [n2r_457].
Definition n2st_457 : acs := StartupHSMach.HSM.hole_st n2r_457 n2st_455.
Local Strategy expand [n2st_457].
Definition n2q_457 : plan := StartupHSMach.HSM.rest 2 n2q_455.
Local Strategy expand [n2q_457].
Lemma n2pc457 : n2r_457 = CErr 4 (PHandoff HZ) n2st_457.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_457)). Qed.
Lemma n2ln457 : StartupHSMach.HSM.lin 2 n2q_455 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e457 : CK 2906 n2st_455 n2q_455 = CK 2904 n2st_457 n2q_457.
Proof. pose proof n2pc457 as H0. unfold n2r_457 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2904 2906 None n2st_455 n2q_455 n2st_457 hz2 n2ln457 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_455) with n2q_457 in H. exact H. Qed.
Definition n2r_459 : cres := CK 2904 n2st_457 (StartupHSMach.HSM.cutl HZ 2 n2q_457).
Local Strategy expand [n2r_459].
Definition n2st_459 : acs := StartupHSMach.HSM.hole_st n2r_459 n2st_457.
Local Strategy expand [n2st_459].
Definition n2q_459 : plan := StartupHSMach.HSM.rest 2 n2q_457.
Local Strategy expand [n2q_459].
Lemma n2pc459 : n2r_459 = CErr 4 (PHandoff HZ) n2st_459.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_459)). Qed.
Lemma n2ln459 : StartupHSMach.HSM.lin 2 n2q_457 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e459 : CK 2904 n2st_457 n2q_457 = CK 2902 n2st_459 n2q_459.
Proof. pose proof n2pc459 as H0. unfold n2r_459 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2902 2904 None n2st_457 n2q_457 n2st_459 hz2 n2ln459 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_457) with n2q_459 in H. exact H. Qed.
Definition n2r_461 : cres := CK 2902 n2st_459 (StartupHSMach.HSM.cutl HZ 2 n2q_459).
Local Strategy expand [n2r_461].
Definition n2st_461 : acs := StartupHSMach.HSM.hole_st n2r_461 n2st_459.
Local Strategy expand [n2st_461].
Definition n2q_461 : plan := StartupHSMach.HSM.rest 2 n2q_459.
Local Strategy expand [n2q_461].
Lemma n2pc461 : n2r_461 = CErr 4 (PHandoff HZ) n2st_461.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_461)). Qed.
Lemma n2ln461 : StartupHSMach.HSM.lin 2 n2q_459 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e461 : CK 2902 n2st_459 n2q_459 = CK 2900 n2st_461 n2q_461.
Proof. pose proof n2pc461 as H0. unfold n2r_461 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2900 2902 None n2st_459 n2q_459 n2st_461 hz2 n2ln461 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_459) with n2q_461 in H. exact H. Qed.
Definition n2r_463 : cres := CK 2900 n2st_461 (StartupHSMach.HSM.cutl HZ 2 n2q_461).
Local Strategy expand [n2r_463].
Definition n2st_463 : acs := StartupHSMach.HSM.hole_st n2r_463 n2st_461.
Local Strategy expand [n2st_463].
Definition n2q_463 : plan := StartupHSMach.HSM.rest 2 n2q_461.
Local Strategy expand [n2q_463].
Lemma n2pc463 : n2r_463 = CErr 4 (PHandoff HZ) n2st_463.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_463)). Qed.
Lemma n2ln463 : StartupHSMach.HSM.lin 2 n2q_461 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e463 : CK 2900 n2st_461 n2q_461 = CK 2898 n2st_463 n2q_463.
Proof. pose proof n2pc463 as H0. unfold n2r_463 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2898 2900 None n2st_461 n2q_461 n2st_463 hz2 n2ln463 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_461) with n2q_463 in H. exact H. Qed.
Definition n2r_465 : cres := CK 2898 n2st_463 (StartupHSMach.HSM.cutl HZ 2 n2q_463).
Local Strategy expand [n2r_465].
Definition n2st_465 : acs := StartupHSMach.HSM.hole_st n2r_465 n2st_463.
Local Strategy expand [n2st_465].
Definition n2q_465 : plan := StartupHSMach.HSM.rest 2 n2q_463.
Local Strategy expand [n2q_465].
Lemma n2pc465 : n2r_465 = CErr 4 (PHandoff HZ) n2st_465.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_465)). Qed.
Lemma n2ln465 : StartupHSMach.HSM.lin 2 n2q_463 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e465 : CK 2898 n2st_463 n2q_463 = CK 2896 n2st_465 n2q_465.
Proof. pose proof n2pc465 as H0. unfold n2r_465 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2896 2898 None n2st_463 n2q_463 n2st_465 hz2 n2ln465 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_463) with n2q_465 in H. exact H. Qed.
Definition n2r_467 : cres := CK 2896 n2st_465 (StartupHSMach.HSM.cutl HZ 2 n2q_465).
Local Strategy expand [n2r_467].
Definition n2st_467 : acs := StartupHSMach.HSM.hole_st n2r_467 n2st_465.
Local Strategy expand [n2st_467].
Definition n2q_467 : plan := StartupHSMach.HSM.rest 2 n2q_465.
Local Strategy expand [n2q_467].
Lemma n2pc467 : n2r_467 = CErr 4 (PHandoff HZ) n2st_467.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_467)). Qed.
Lemma n2ln467 : StartupHSMach.HSM.lin 2 n2q_465 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e467 : CK 2896 n2st_465 n2q_465 = CK 2894 n2st_467 n2q_467.
Proof. pose proof n2pc467 as H0. unfold n2r_467 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2894 2896 None n2st_465 n2q_465 n2st_467 hz2 n2ln467 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_465) with n2q_467 in H. exact H. Qed.
Definition n2r_469 : cres := CK 2894 n2st_467 (StartupHSMach.HSM.cutl HZ 2 n2q_467).
Local Strategy expand [n2r_469].
Definition n2st_469 : acs := StartupHSMach.HSM.hole_st n2r_469 n2st_467.
Local Strategy expand [n2st_469].
Definition n2q_469 : plan := StartupHSMach.HSM.rest 2 n2q_467.
Local Strategy expand [n2q_469].
Lemma n2pc469 : n2r_469 = CErr 4 (PHandoff HZ) n2st_469.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_469)). Qed.
Lemma n2ln469 : StartupHSMach.HSM.lin 2 n2q_467 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e469 : CK 2894 n2st_467 n2q_467 = CK 2892 n2st_469 n2q_469.
Proof. pose proof n2pc469 as H0. unfold n2r_469 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2892 2894 None n2st_467 n2q_467 n2st_469 hz2 n2ln469 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_467) with n2q_469 in H. exact H. Qed.
Definition n2r_471 : cres := CK 2892 n2st_469 (StartupHSMach.HSM.cutl HZ 2 n2q_469).
Local Strategy expand [n2r_471].
Definition n2st_471 : acs := StartupHSMach.HSM.hole_st n2r_471 n2st_469.
Local Strategy expand [n2st_471].
Definition n2q_471 : plan := StartupHSMach.HSM.rest 2 n2q_469.
Local Strategy expand [n2q_471].
Lemma n2pc471 : n2r_471 = CErr 4 (PHandoff HZ) n2st_471.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_471)). Qed.
Lemma n2ln471 : StartupHSMach.HSM.lin 2 n2q_469 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e471 : CK 2892 n2st_469 n2q_469 = CK 2890 n2st_471 n2q_471.
Proof. pose proof n2pc471 as H0. unfold n2r_471 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2890 2892 None n2st_469 n2q_469 n2st_471 hz2 n2ln471 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_469) with n2q_471 in H. exact H. Qed.
Definition n2r_473 : cres := CK 2890 n2st_471 (StartupHSMach.HSM.cutl HZ 2 n2q_471).
Local Strategy expand [n2r_473].
Definition n2st_473 : acs := StartupHSMach.HSM.hole_st n2r_473 n2st_471.
Local Strategy expand [n2st_473].
Definition n2q_473 : plan := StartupHSMach.HSM.rest 2 n2q_471.
Local Strategy expand [n2q_473].
Lemma n2pc473 : n2r_473 = CErr 4 (PHandoff HZ) n2st_473.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_473)). Qed.
Lemma n2ln473 : StartupHSMach.HSM.lin 2 n2q_471 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e473 : CK 2890 n2st_471 n2q_471 = CK 2888 n2st_473 n2q_473.
Proof. pose proof n2pc473 as H0. unfold n2r_473 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2888 2890 None n2st_471 n2q_471 n2st_473 hz2 n2ln473 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_471) with n2q_473 in H. exact H. Qed.
Definition n2r_475 : cres := CK 2888 n2st_473 (StartupHSMach.HSM.cutl HZ 2 n2q_473).
Local Strategy expand [n2r_475].
Definition n2st_475 : acs := StartupHSMach.HSM.hole_st n2r_475 n2st_473.
Local Strategy expand [n2st_475].
Definition n2q_475 : plan := StartupHSMach.HSM.rest 2 n2q_473.
Local Strategy expand [n2q_475].
Lemma n2pc475 : n2r_475 = CErr 4 (PHandoff HZ) n2st_475.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_475)). Qed.
Lemma n2ln475 : StartupHSMach.HSM.lin 2 n2q_473 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e475 : CK 2888 n2st_473 n2q_473 = CK 2886 n2st_475 n2q_475.
Proof. pose proof n2pc475 as H0. unfold n2r_475 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2886 2888 None n2st_473 n2q_473 n2st_475 hz2 n2ln475 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_473) with n2q_475 in H. exact H. Qed.
Definition n2r_477 : cres := CK 2886 n2st_475 (StartupHSMach.HSM.cutl HZ 2 n2q_475).
Local Strategy expand [n2r_477].
Definition n2st_477 : acs := StartupHSMach.HSM.hole_st n2r_477 n2st_475.
Local Strategy expand [n2st_477].
Definition n2q_477 : plan := StartupHSMach.HSM.rest 2 n2q_475.
Local Strategy expand [n2q_477].
Lemma n2pc477 : n2r_477 = CErr 4 (PHandoff HZ) n2st_477.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_477)). Qed.
Lemma n2ln477 : StartupHSMach.HSM.lin 2 n2q_475 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e477 : CK 2886 n2st_475 n2q_475 = CK 2884 n2st_477 n2q_477.
Proof. pose proof n2pc477 as H0. unfold n2r_477 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2884 2886 None n2st_475 n2q_475 n2st_477 hz2 n2ln477 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_475) with n2q_477 in H. exact H. Qed.
Definition n2r_479 : cres := CK 2884 n2st_477 (StartupHSMach.HSM.cutl HZ 2 n2q_477).
Local Strategy expand [n2r_479].
Definition n2st_479 : acs := StartupHSMach.HSM.hole_st n2r_479 n2st_477.
Local Strategy expand [n2st_479].
Definition n2q_479 : plan := StartupHSMach.HSM.rest 2 n2q_477.
Local Strategy expand [n2q_479].
Lemma n2pc479 : n2r_479 = CErr 4 (PHandoff HZ) n2st_479.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_479)). Qed.
Lemma n2ln479 : StartupHSMach.HSM.lin 2 n2q_477 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e479 : CK 2884 n2st_477 n2q_477 = CK 2882 n2st_479 n2q_479.
Proof. pose proof n2pc479 as H0. unfold n2r_479 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2882 2884 None n2st_477 n2q_477 n2st_479 hz2 n2ln479 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_477) with n2q_479 in H. exact H. Qed.
Definition n2r_481 : cres := CK 2882 n2st_479 (StartupHSMach.HSM.cutl HZ 2 n2q_479).
Local Strategy expand [n2r_481].
Definition n2st_481 : acs := StartupHSMach.HSM.hole_st n2r_481 n2st_479.
Local Strategy expand [n2st_481].
Definition n2q_481 : plan := StartupHSMach.HSM.rest 2 n2q_479.
Local Strategy expand [n2q_481].
Lemma n2pc481 : n2r_481 = CErr 4 (PHandoff HZ) n2st_481.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_481)). Qed.
Lemma n2ln481 : StartupHSMach.HSM.lin 2 n2q_479 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e481 : CK 2882 n2st_479 n2q_479 = CK 2880 n2st_481 n2q_481.
Proof. pose proof n2pc481 as H0. unfold n2r_481 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2880 2882 None n2st_479 n2q_479 n2st_481 hz2 n2ln481 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_479) with n2q_481 in H. exact H. Qed.
Definition n2r_483 : cres := CK 2880 n2st_481 (StartupHSMach.HSM.cutl HZ 2 n2q_481).
Local Strategy expand [n2r_483].
Definition n2st_483 : acs := StartupHSMach.HSM.hole_st n2r_483 n2st_481.
Local Strategy expand [n2st_483].
Definition n2q_483 : plan := StartupHSMach.HSM.rest 2 n2q_481.
Local Strategy expand [n2q_483].
Lemma n2pc483 : n2r_483 = CErr 4 (PHandoff HZ) n2st_483.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_483)). Qed.
Lemma n2ln483 : StartupHSMach.HSM.lin 2 n2q_481 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e483 : CK 2880 n2st_481 n2q_481 = CK 2878 n2st_483 n2q_483.
Proof. pose proof n2pc483 as H0. unfold n2r_483 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2878 2880 None n2st_481 n2q_481 n2st_483 hz2 n2ln483 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_481) with n2q_483 in H. exact H. Qed.
Definition n2r_485 : cres := CK 2878 n2st_483 (StartupHSMach.HSM.cutl HZ 2 n2q_483).
Local Strategy expand [n2r_485].
Definition n2st_485 : acs := StartupHSMach.HSM.hole_st n2r_485 n2st_483.
Local Strategy expand [n2st_485].
Definition n2q_485 : plan := StartupHSMach.HSM.rest 2 n2q_483.
Local Strategy expand [n2q_485].
Lemma n2pc485 : n2r_485 = CErr 4 (PHandoff HZ) n2st_485.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_485)). Qed.
Lemma n2ln485 : StartupHSMach.HSM.lin 2 n2q_483 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e485 : CK 2878 n2st_483 n2q_483 = CK 2876 n2st_485 n2q_485.
Proof. pose proof n2pc485 as H0. unfold n2r_485 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2876 2878 None n2st_483 n2q_483 n2st_485 hz2 n2ln485 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_483) with n2q_485 in H. exact H. Qed.
Definition n2r_487 : cres := CK 2876 n2st_485 (StartupHSMach.HSM.cutl HZ 2 n2q_485).
Local Strategy expand [n2r_487].
Definition n2st_487 : acs := StartupHSMach.HSM.hole_st n2r_487 n2st_485.
Local Strategy expand [n2st_487].
Definition n2q_487 : plan := StartupHSMach.HSM.rest 2 n2q_485.
Local Strategy expand [n2q_487].
Lemma n2pc487 : n2r_487 = CErr 4 (PHandoff HZ) n2st_487.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_487)). Qed.
Lemma n2ln487 : StartupHSMach.HSM.lin 2 n2q_485 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e487 : CK 2876 n2st_485 n2q_485 = CK 2874 n2st_487 n2q_487.
Proof. pose proof n2pc487 as H0. unfold n2r_487 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2874 2876 None n2st_485 n2q_485 n2st_487 hz2 n2ln487 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_485) with n2q_487 in H. exact H. Qed.
Definition n2r_489 : cres := CK 2874 n2st_487 (StartupHSMach.HSM.cutl HZ 2 n2q_487).
Local Strategy expand [n2r_489].
Definition n2st_489 : acs := StartupHSMach.HSM.hole_st n2r_489 n2st_487.
Local Strategy expand [n2st_489].
Definition n2q_489 : plan := StartupHSMach.HSM.rest 2 n2q_487.
Local Strategy expand [n2q_489].
Lemma n2pc489 : n2r_489 = CErr 4 (PHandoff HZ) n2st_489.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_489)). Qed.
Lemma n2ln489 : StartupHSMach.HSM.lin 2 n2q_487 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e489 : CK 2874 n2st_487 n2q_487 = CK 2872 n2st_489 n2q_489.
Proof. pose proof n2pc489 as H0. unfold n2r_489 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2872 2874 None n2st_487 n2q_487 n2st_489 hz2 n2ln489 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_487) with n2q_489 in H. exact H. Qed.
Definition n2r_491 : cres := CK 2872 n2st_489 (StartupHSMach.HSM.cutl HZ 2 n2q_489).
Local Strategy expand [n2r_491].
Definition n2st_491 : acs := StartupHSMach.HSM.hole_st n2r_491 n2st_489.
Local Strategy expand [n2st_491].
Definition n2q_491 : plan := StartupHSMach.HSM.rest 2 n2q_489.
Local Strategy expand [n2q_491].
Lemma n2pc491 : n2r_491 = CErr 4 (PHandoff HZ) n2st_491.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_491)). Qed.
Lemma n2ln491 : StartupHSMach.HSM.lin 2 n2q_489 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e491 : CK 2872 n2st_489 n2q_489 = CK 2870 n2st_491 n2q_491.
Proof. pose proof n2pc491 as H0. unfold n2r_491 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2870 2872 None n2st_489 n2q_489 n2st_491 hz2 n2ln491 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_489) with n2q_491 in H. exact H. Qed.
Definition n2r_493 : cres := CK 2870 n2st_491 (StartupHSMach.HSM.cutl HZ 2 n2q_491).
Local Strategy expand [n2r_493].
Definition n2st_493 : acs := StartupHSMach.HSM.hole_st n2r_493 n2st_491.
Local Strategy expand [n2st_493].
Definition n2q_493 : plan := StartupHSMach.HSM.rest 2 n2q_491.
Local Strategy expand [n2q_493].
Lemma n2pc493 : n2r_493 = CErr 4 (PHandoff HZ) n2st_493.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_493)). Qed.
Lemma n2ln493 : StartupHSMach.HSM.lin 2 n2q_491 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e493 : CK 2870 n2st_491 n2q_491 = CK 2868 n2st_493 n2q_493.
Proof. pose proof n2pc493 as H0. unfold n2r_493 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2868 2870 None n2st_491 n2q_491 n2st_493 hz2 n2ln493 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_491) with n2q_493 in H. exact H. Qed.
Definition n2r_495 : cres := CK 2868 n2st_493 (StartupHSMach.HSM.cutl HZ 2 n2q_493).
Local Strategy expand [n2r_495].
Definition n2st_495 : acs := StartupHSMach.HSM.hole_st n2r_495 n2st_493.
Local Strategy expand [n2st_495].
Definition n2q_495 : plan := StartupHSMach.HSM.rest 2 n2q_493.
Local Strategy expand [n2q_495].
Lemma n2pc495 : n2r_495 = CErr 4 (PHandoff HZ) n2st_495.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_495)). Qed.
Lemma n2ln495 : StartupHSMach.HSM.lin 2 n2q_493 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e495 : CK 2868 n2st_493 n2q_493 = CK 2866 n2st_495 n2q_495.
Proof. pose proof n2pc495 as H0. unfold n2r_495 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2866 2868 None n2st_493 n2q_493 n2st_495 hz2 n2ln495 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_493) with n2q_495 in H. exact H. Qed.
Definition n2r_497 : cres := CK 2866 n2st_495 (StartupHSMach.HSM.cutl HZ 2 n2q_495).
Local Strategy expand [n2r_497].
Definition n2st_497 : acs := StartupHSMach.HSM.hole_st n2r_497 n2st_495.
Local Strategy expand [n2st_497].
Definition n2q_497 : plan := StartupHSMach.HSM.rest 2 n2q_495.
Local Strategy expand [n2q_497].
Lemma n2pc497 : n2r_497 = CErr 4 (PHandoff HZ) n2st_497.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_497)). Qed.
Lemma n2ln497 : StartupHSMach.HSM.lin 2 n2q_495 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e497 : CK 2866 n2st_495 n2q_495 = CK 2864 n2st_497 n2q_497.
Proof. pose proof n2pc497 as H0. unfold n2r_497 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2864 2866 None n2st_495 n2q_495 n2st_497 hz2 n2ln497 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_495) with n2q_497 in H. exact H. Qed.
Definition n2r_499 : cres := CK 2864 n2st_497 (StartupHSMach.HSM.cutl HZ 2 n2q_497).
Local Strategy expand [n2r_499].
Definition n2st_499 : acs := StartupHSMach.HSM.hole_st n2r_499 n2st_497.
Local Strategy expand [n2st_499].
Definition n2q_499 : plan := StartupHSMach.HSM.rest 2 n2q_497.
Local Strategy expand [n2q_499].
Lemma n2pc499 : n2r_499 = CErr 4 (PHandoff HZ) n2st_499.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_499)). Qed.
Lemma n2ln499 : StartupHSMach.HSM.lin 2 n2q_497 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e499 : CK 2864 n2st_497 n2q_497 = CK 2862 n2st_499 n2q_499.
Proof. pose proof n2pc499 as H0. unfold n2r_499 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2862 2864 None n2st_497 n2q_497 n2st_499 hz2 n2ln499 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_497) with n2q_499 in H. exact H. Qed.
Definition n2r_501 : cres := CK 2862 n2st_499 (StartupHSMach.HSM.cutl HZ 2 n2q_499).
Local Strategy expand [n2r_501].
Definition n2st_501 : acs := StartupHSMach.HSM.hole_st n2r_501 n2st_499.
Local Strategy expand [n2st_501].
Definition n2q_501 : plan := StartupHSMach.HSM.rest 2 n2q_499.
Local Strategy expand [n2q_501].
Lemma n2pc501 : n2r_501 = CErr 4 (PHandoff HZ) n2st_501.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_501)). Qed.
Lemma n2ln501 : StartupHSMach.HSM.lin 2 n2q_499 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e501 : CK 2862 n2st_499 n2q_499 = CK 2860 n2st_501 n2q_501.
Proof. pose proof n2pc501 as H0. unfold n2r_501 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2860 2862 None n2st_499 n2q_499 n2st_501 hz2 n2ln501 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_499) with n2q_501 in H. exact H. Qed.
Definition n2r_503 : cres := CK 2860 n2st_501 (StartupHSMach.HSM.cutl HZ 2 n2q_501).
Local Strategy expand [n2r_503].
Definition n2st_503 : acs := StartupHSMach.HSM.hole_st n2r_503 n2st_501.
Local Strategy expand [n2st_503].
Definition n2q_503 : plan := StartupHSMach.HSM.rest 2 n2q_501.
Local Strategy expand [n2q_503].
Lemma n2pc503 : n2r_503 = CErr 4 (PHandoff HZ) n2st_503.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_503)). Qed.
Lemma n2ln503 : StartupHSMach.HSM.lin 2 n2q_501 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e503 : CK 2860 n2st_501 n2q_501 = CK 2858 n2st_503 n2q_503.
Proof. pose proof n2pc503 as H0. unfold n2r_503 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2858 2860 None n2st_501 n2q_501 n2st_503 hz2 n2ln503 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_501) with n2q_503 in H. exact H. Qed.
Definition n2r_505 : cres := CK 2858 n2st_503 (StartupHSMach.HSM.cutl HZ 2 n2q_503).
Local Strategy expand [n2r_505].
Definition n2st_505 : acs := StartupHSMach.HSM.hole_st n2r_505 n2st_503.
Local Strategy expand [n2st_505].
Definition n2q_505 : plan := StartupHSMach.HSM.rest 2 n2q_503.
Local Strategy expand [n2q_505].
Lemma n2pc505 : n2r_505 = CErr 4 (PHandoff HZ) n2st_505.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_505)). Qed.
Lemma n2ln505 : StartupHSMach.HSM.lin 2 n2q_503 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e505 : CK 2858 n2st_503 n2q_503 = CK 2856 n2st_505 n2q_505.
Proof. pose proof n2pc505 as H0. unfold n2r_505 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2856 2858 None n2st_503 n2q_503 n2st_505 hz2 n2ln505 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_503) with n2q_505 in H. exact H. Qed.
Definition n2r_507 : cres := CK 2856 n2st_505 (StartupHSMach.HSM.cutl HZ 2 n2q_505).
Local Strategy expand [n2r_507].
Definition n2st_507 : acs := StartupHSMach.HSM.hole_st n2r_507 n2st_505.
Local Strategy expand [n2st_507].
Definition n2q_507 : plan := StartupHSMach.HSM.rest 2 n2q_505.
Local Strategy expand [n2q_507].
Lemma n2pc507 : n2r_507 = CErr 4 (PHandoff HZ) n2st_507.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_507)). Qed.
Lemma n2ln507 : StartupHSMach.HSM.lin 2 n2q_505 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e507 : CK 2856 n2st_505 n2q_505 = CK 2854 n2st_507 n2q_507.
Proof. pose proof n2pc507 as H0. unfold n2r_507 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 2 2854 2856 None n2st_505 n2q_505 n2st_507 hz2 n2ln507 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_505) with n2q_507 in H. exact H. Qed.
Definition n2xz_4 : acs := Eval vm_compute in StartupHSMach.HSM.kn_set_exact n2st_507 [].
Definition n2xk_4_0 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_507) 0 8 (length (kn n2st_507)).
Definition n2xk_4_1 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_507) 1 8 (length (kn n2st_507)).
Definition n2xk_4_2 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_507) 2 8 (length (kn n2st_507)).
Definition n2xk_4_3 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_507) 3 8 (length (kn n2st_507)).
Definition n2xk_4_4 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_507) 4 8 (length (kn n2st_507)).
Definition n2xk_4_5 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_507) 5 8 (length (kn n2st_507)).
Definition n2xk_4_6 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_507) 6 8 (length (kn n2st_507)).
Definition n2xk_4_7 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_507) 7 8 (length (kn n2st_507)).
Definition n2xs_4 : acs := StartupHSMach.HSM.kn_set_exact n2xz_4 (concat [n2xk_4_0; n2xk_4_1; n2xk_4_2; n2xk_4_3; n2xk_4_4; n2xk_4_5; n2xk_4_6; n2xk_4_7]).
Definition n2xq_4 : plan := Eval vm_compute in n2q_507.
Lemma n2xsE_4 : n2st_507 = n2xs_4.
Proof. vm_cast_no_check (@eq_refl acs n2xs_4). Qed.
Lemma n2xqE_4 : n2q_507 = n2xq_4.
Proof. vm_cast_no_check (@eq_refl plan n2xq_4). Qed.
Lemma n2xe_4 : CK 2854 n2st_507 n2q_507 = CK 2854 n2xs_4 n2xq_4.
Proof. exact (f_equal2 (fun s q => CK 2854 s q) n2xsE_4 n2xqE_4). Qed.
