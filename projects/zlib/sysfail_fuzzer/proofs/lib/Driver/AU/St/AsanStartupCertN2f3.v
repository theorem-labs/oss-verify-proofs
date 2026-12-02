(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require AxSymExec3B.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import AsanPlanCore AsanPlan StartupPlan2Asan AsanHoleStates AsanHSChains.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require StartupHSMach StartupHSTab2_4 StartupHSRunCut AsanStartupCertNCm AsanStartupCertN2k.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require AsanStartupCertN2f1 AsanStartupCertN2f2.
Import ListNotations. Import AX2. Import AP. Import AHS.
Open Scope Z_scope.

Local Notation HZ := StartupHSMach.HSM.HZ.
Local Notation ITv := StartupHSTab2_4.HST2L.IT2L.
Local Notation HSr := (AHC.HS2 false).
 
Local Notation BF := StartupHSMach.HSM.BFUEL.
Local Notation CK F cs p := (check SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF F None cs p).

Definition n2wt : bool := Eval vm_compute in StartupHSMach.HSM.warm StartupHSTab2_4.HST2L.IT2L.
Lemma hz2 : HSr HZ = None.
Proof. vm_cast_no_check (@eq_refl (option acs) None). Qed.

Definition n2r_317 : cres := CK 2683 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanStartupCertN2f2.n2xs_2 (StartupHSMach.HSM.cutl HZ 1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanStartupCertN2f2.n2xq_2).
Local Strategy expand [n2r_317].
Definition n2st_317 : acs := StartupHSMach.HSM.hole_st n2r_317 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanStartupCertN2f2.n2xs_2.
Local Strategy expand [n2st_317].
Definition n2q_317 : plan := StartupHSMach.HSM.rest 1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanStartupCertN2f2.n2xq_2.
Local Strategy expand [n2q_317].
Lemma n2pc317 : n2r_317 = CErr 4 (PHandoff HZ) n2st_317.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_317)). Qed.
Lemma n2ln317 : StartupHSMach.HSM.lin 1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanStartupCertN2f2.n2xq_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e317 : CK 2683 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanStartupCertN2f2.n2xs_2 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanStartupCertN2f2.n2xq_2 = CK 2682 n2st_317 n2q_317.
Proof. pose proof n2pc317 as H0. unfold n2r_317 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2682 2683 None OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanStartupCertN2f2.n2xs_2 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanStartupCertN2f2.n2xq_2 n2st_317 hz2 n2ln317 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanStartupCertN2f2.n2xq_2) with n2q_317 in H. exact H. Qed.
Definition n2r_318 : cres := CK 2682 n2st_317 (StartupHSMach.HSM.cutl HZ 1 n2q_317).
Local Strategy expand [n2r_318].
Definition n2st_318 : acs := StartupHSMach.HSM.hole_st n2r_318 n2st_317.
Local Strategy expand [n2st_318].
Definition n2q_318 : plan := StartupHSMach.HSM.rest 1 n2q_317.
Local Strategy expand [n2q_318].
Lemma n2pc318 : n2r_318 = CErr 4 (PHandoff HZ) n2st_318.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_318)). Qed.
Lemma n2ln318 : StartupHSMach.HSM.lin 1 n2q_317 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e318 : CK 2682 n2st_317 n2q_317 = CK 2681 n2st_318 n2q_318.
Proof. pose proof n2pc318 as H0. unfold n2r_318 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2681 2682 None n2st_317 n2q_317 n2st_318 hz2 n2ln318 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_317) with n2q_318 in H. exact H. Qed.
Definition n2r_319 : cres := CK 2681 n2st_318 (StartupHSMach.HSM.cutl HZ 1 n2q_318).
Local Strategy expand [n2r_319].
Definition n2st_319 : acs := StartupHSMach.HSM.hole_st n2r_319 n2st_318.
Local Strategy expand [n2st_319].
Definition n2q_319 : plan := StartupHSMach.HSM.rest 1 n2q_318.
Local Strategy expand [n2q_319].
Lemma n2pc319 : n2r_319 = CErr 4 (PHandoff HZ) n2st_319.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_319)). Qed.
Lemma n2ln319 : StartupHSMach.HSM.lin 1 n2q_318 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e319 : CK 2681 n2st_318 n2q_318 = CK 2680 n2st_319 n2q_319.
Proof. pose proof n2pc319 as H0. unfold n2r_319 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2680 2681 None n2st_318 n2q_318 n2st_319 hz2 n2ln319 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_318) with n2q_319 in H. exact H. Qed.
Definition n2r_320 : cres := CK 2680 n2st_319 (StartupHSMach.HSM.cutl HZ 1 n2q_319).
Local Strategy expand [n2r_320].
Definition n2st_320 : acs := StartupHSMach.HSM.hole_st n2r_320 n2st_319.
Local Strategy expand [n2st_320].
Definition n2q_320 : plan := StartupHSMach.HSM.rest 1 n2q_319.
Local Strategy expand [n2q_320].
Lemma n2pc320 : n2r_320 = CErr 4 (PHandoff HZ) n2st_320.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_320)). Qed.
Lemma n2ln320 : StartupHSMach.HSM.lin 1 n2q_319 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e320 : CK 2680 n2st_319 n2q_319 = CK 2679 n2st_320 n2q_320.
Proof. pose proof n2pc320 as H0. unfold n2r_320 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2679 2680 None n2st_319 n2q_319 n2st_320 hz2 n2ln320 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_319) with n2q_320 in H. exact H. Qed.
Definition n2r_321 : cres := CK 2679 n2st_320 (StartupHSMach.HSM.cutl HZ 1 n2q_320).
Local Strategy expand [n2r_321].
Definition n2st_321 : acs := StartupHSMach.HSM.hole_st n2r_321 n2st_320.
Local Strategy expand [n2st_321].
Definition n2q_321 : plan := StartupHSMach.HSM.rest 1 n2q_320.
Local Strategy expand [n2q_321].
Lemma n2pc321 : n2r_321 = CErr 4 (PHandoff HZ) n2st_321.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_321)). Qed.
Lemma n2ln321 : StartupHSMach.HSM.lin 1 n2q_320 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e321 : CK 2679 n2st_320 n2q_320 = CK 2678 n2st_321 n2q_321.
Proof. pose proof n2pc321 as H0. unfold n2r_321 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2678 2679 None n2st_320 n2q_320 n2st_321 hz2 n2ln321 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_320) with n2q_321 in H. exact H. Qed.
Definition n2r_322 : cres := CK 2678 n2st_321 (StartupHSMach.HSM.cutl HZ 1 n2q_321).
Local Strategy expand [n2r_322].
Definition n2st_322 : acs := StartupHSMach.HSM.hole_st n2r_322 n2st_321.
Local Strategy expand [n2st_322].
Definition n2q_322 : plan := StartupHSMach.HSM.rest 1 n2q_321.
Local Strategy expand [n2q_322].
Lemma n2pc322 : n2r_322 = CErr 4 (PHandoff HZ) n2st_322.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_322)). Qed.
Lemma n2ln322 : StartupHSMach.HSM.lin 1 n2q_321 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e322 : CK 2678 n2st_321 n2q_321 = CK 2677 n2st_322 n2q_322.
Proof. pose proof n2pc322 as H0. unfold n2r_322 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2677 2678 None n2st_321 n2q_321 n2st_322 hz2 n2ln322 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_321) with n2q_322 in H. exact H. Qed.
Definition n2r_323 : cres := CK 2677 n2st_322 (StartupHSMach.HSM.cutl HZ 1 n2q_322).
Local Strategy expand [n2r_323].
Definition n2st_323 : acs := StartupHSMach.HSM.hole_st n2r_323 n2st_322.
Local Strategy expand [n2st_323].
Definition n2q_323 : plan := StartupHSMach.HSM.rest 1 n2q_322.
Local Strategy expand [n2q_323].
Lemma n2pc323 : n2r_323 = CErr 4 (PHandoff HZ) n2st_323.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_323)). Qed.
Lemma n2ln323 : StartupHSMach.HSM.lin 1 n2q_322 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e323 : CK 2677 n2st_322 n2q_322 = CK 2676 n2st_323 n2q_323.
Proof. pose proof n2pc323 as H0. unfold n2r_323 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2676 2677 None n2st_322 n2q_322 n2st_323 hz2 n2ln323 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_322) with n2q_323 in H. exact H. Qed.
Definition n2r_324 : cres := CK 2676 n2st_323 (StartupHSMach.HSM.cutl HZ 1 n2q_323).
Local Strategy expand [n2r_324].
Definition n2st_324 : acs := StartupHSMach.HSM.hole_st n2r_324 n2st_323.
Local Strategy expand [n2st_324].
Definition n2q_324 : plan := StartupHSMach.HSM.rest 1 n2q_323.
Local Strategy expand [n2q_324].
Lemma n2pc324 : n2r_324 = CErr 4 (PHandoff HZ) n2st_324.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_324)). Qed.
Lemma n2ln324 : StartupHSMach.HSM.lin 1 n2q_323 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e324 : CK 2676 n2st_323 n2q_323 = CK 2675 n2st_324 n2q_324.
Proof. pose proof n2pc324 as H0. unfold n2r_324 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2675 2676 None n2st_323 n2q_323 n2st_324 hz2 n2ln324 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_323) with n2q_324 in H. exact H. Qed.
Definition n2r_325 : cres := CK 2675 n2st_324 (StartupHSMach.HSM.cutl HZ 1 n2q_324).
Local Strategy expand [n2r_325].
Definition n2st_325 : acs := StartupHSMach.HSM.hole_st n2r_325 n2st_324.
Local Strategy expand [n2st_325].
Definition n2q_325 : plan := StartupHSMach.HSM.rest 1 n2q_324.
Local Strategy expand [n2q_325].
Lemma n2pc325 : n2r_325 = CErr 4 (PHandoff HZ) n2st_325.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_325)). Qed.
Lemma n2ln325 : StartupHSMach.HSM.lin 1 n2q_324 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e325 : CK 2675 n2st_324 n2q_324 = CK 2674 n2st_325 n2q_325.
Proof. pose proof n2pc325 as H0. unfold n2r_325 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2674 2675 None n2st_324 n2q_324 n2st_325 hz2 n2ln325 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_324) with n2q_325 in H. exact H. Qed.
Definition n2r_326 : cres := CK 2674 n2st_325 (StartupHSMach.HSM.cutl HZ 1 n2q_325).
Local Strategy expand [n2r_326].
Definition n2st_326 : acs := StartupHSMach.HSM.hole_st n2r_326 n2st_325.
Local Strategy expand [n2st_326].
Definition n2q_326 : plan := StartupHSMach.HSM.rest 1 n2q_325.
Local Strategy expand [n2q_326].
Lemma n2pc326 : n2r_326 = CErr 4 (PHandoff HZ) n2st_326.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_326)). Qed.
Lemma n2ln326 : StartupHSMach.HSM.lin 1 n2q_325 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e326 : CK 2674 n2st_325 n2q_325 = CK 2673 n2st_326 n2q_326.
Proof. pose proof n2pc326 as H0. unfold n2r_326 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2673 2674 None n2st_325 n2q_325 n2st_326 hz2 n2ln326 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_325) with n2q_326 in H. exact H. Qed.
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
Proof. pose proof n2pc327 as H0. unfold n2r_327 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2672 2673 None n2st_326 n2q_326 n2st_327 hz2 n2ln327 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_326) with n2q_327 in H. exact H. Qed.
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
Proof. pose proof n2pc328 as H0. unfold n2r_328 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2671 2672 None n2st_327 n2q_327 n2st_328 hz2 n2ln328 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_327) with n2q_328 in H. exact H. Qed.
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
Proof. pose proof n2pc329 as H0. unfold n2r_329 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2670 2671 None n2st_328 n2q_328 n2st_329 hz2 n2ln329 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_328) with n2q_329 in H. exact H. Qed.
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
Proof. pose proof n2pc330 as H0. unfold n2r_330 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2669 2670 None n2st_329 n2q_329 n2st_330 hz2 n2ln330 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_329) with n2q_330 in H. exact H. Qed.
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
Proof. pose proof n2pc331 as H0. unfold n2r_331 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2668 2669 None n2st_330 n2q_330 n2st_331 hz2 n2ln331 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_330) with n2q_331 in H. exact H. Qed.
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
Proof. pose proof n2pc332 as H0. unfold n2r_332 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2667 2668 None n2st_331 n2q_331 n2st_332 hz2 n2ln332 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_331) with n2q_332 in H. exact H. Qed.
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
Proof. pose proof n2pc333 as H0. unfold n2r_333 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2666 2667 None n2st_332 n2q_332 n2st_333 hz2 n2ln333 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_332) with n2q_333 in H. exact H. Qed.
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
Proof. pose proof n2pc334 as H0. unfold n2r_334 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2665 2666 None n2st_333 n2q_333 n2st_334 hz2 n2ln334 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_333) with n2q_334 in H. exact H. Qed.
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
Proof. pose proof n2pc335 as H0. unfold n2r_335 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2664 2665 None n2st_334 n2q_334 n2st_335 hz2 n2ln335 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_334) with n2q_335 in H. exact H. Qed.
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
Proof. pose proof n2pc336 as H0. unfold n2r_336 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2663 2664 None n2st_335 n2q_335 n2st_336 hz2 n2ln336 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_335) with n2q_336 in H. exact H. Qed.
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
Proof. pose proof n2pc337 as H0. unfold n2r_337 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2662 2663 None n2st_336 n2q_336 n2st_337 hz2 n2ln337 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_336) with n2q_337 in H. exact H. Qed.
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
Proof. pose proof n2pc338 as H0. unfold n2r_338 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2661 2662 None n2st_337 n2q_337 n2st_338 hz2 n2ln338 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_337) with n2q_338 in H. exact H. Qed.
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
Proof. pose proof n2pc339 as H0. unfold n2r_339 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2660 2661 None n2st_338 n2q_338 n2st_339 hz2 n2ln339 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_338) with n2q_339 in H. exact H. Qed.
Definition n2r_340 : cres := CK 2660 n2st_339 (StartupHSMach.HSM.cutl HZ 1 n2q_339).
Local Strategy expand [n2r_340].
Definition n2st_340 : acs := StartupHSMach.HSM.hole_st n2r_340 n2st_339.
Local Strategy expand [n2st_340].
Definition n2q_340 : plan := StartupHSMach.HSM.rest 1 n2q_339.
Local Strategy expand [n2q_340].
Lemma n2pc340 : n2r_340 = CErr 4 (PHandoff HZ) n2st_340.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_340)). Qed.
Lemma n2ln340 : StartupHSMach.HSM.lin 1 n2q_339 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e340 : CK 2660 n2st_339 n2q_339 = CK 2659 n2st_340 n2q_340.
Proof. pose proof n2pc340 as H0. unfold n2r_340 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2659 2660 None n2st_339 n2q_339 n2st_340 hz2 n2ln340 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_339) with n2q_340 in H. exact H. Qed.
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
Proof. pose proof n2pc341 as H0. unfold n2r_341 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2658 2659 None n2st_340 n2q_340 n2st_341 hz2 n2ln341 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_340) with n2q_341 in H. exact H. Qed.
Definition n2r_342 : cres := CK 2658 n2st_341 (StartupHSMach.HSM.cutl HZ 1 n2q_341).
Local Strategy expand [n2r_342].
Definition n2st_342 : acs := StartupHSMach.HSM.hole_st n2r_342 n2st_341.
Local Strategy expand [n2st_342].
Definition n2q_342 : plan := StartupHSMach.HSM.rest 1 n2q_341.
Local Strategy expand [n2q_342].
Lemma n2pc342 : n2r_342 = CErr 4 (PHandoff HZ) n2st_342.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_342)). Qed.
Lemma n2ln342 : StartupHSMach.HSM.lin 1 n2q_341 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e342 : CK 2658 n2st_341 n2q_341 = CK 2657 n2st_342 n2q_342.
Proof. pose proof n2pc342 as H0. unfold n2r_342 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2657 2658 None n2st_341 n2q_341 n2st_342 hz2 n2ln342 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_341) with n2q_342 in H. exact H. Qed.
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
Proof. pose proof n2pc343 as H0. unfold n2r_343 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2656 2657 None n2st_342 n2q_342 n2st_343 hz2 n2ln343 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_342) with n2q_343 in H. exact H. Qed.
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
Proof. pose proof n2pc344 as H0. unfold n2r_344 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2655 2656 None n2st_343 n2q_343 n2st_344 hz2 n2ln344 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_343) with n2q_344 in H. exact H. Qed.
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
Proof. pose proof n2pc345 as H0. unfold n2r_345 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2654 2655 None n2st_344 n2q_344 n2st_345 hz2 n2ln345 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_344) with n2q_345 in H. exact H. Qed.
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
Proof. pose proof n2pc346 as H0. unfold n2r_346 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2653 2654 None n2st_345 n2q_345 n2st_346 hz2 n2ln346 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_345) with n2q_346 in H. exact H. Qed.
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
Proof. pose proof n2pc347 as H0. unfold n2r_347 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2652 2653 None n2st_346 n2q_346 n2st_347 hz2 n2ln347 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_346) with n2q_347 in H. exact H. Qed.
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
Proof. pose proof n2pc348 as H0. unfold n2r_348 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2651 2652 None n2st_347 n2q_347 n2st_348 hz2 n2ln348 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_347) with n2q_348 in H. exact H. Qed.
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
Proof. pose proof n2pc349 as H0. unfold n2r_349 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2650 2651 None n2st_348 n2q_348 n2st_349 hz2 n2ln349 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_348) with n2q_349 in H. exact H. Qed.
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
Proof. pose proof n2pc350 as H0. unfold n2r_350 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2649 2650 None n2st_349 n2q_349 n2st_350 hz2 n2ln350 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_349) with n2q_350 in H. exact H. Qed.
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
Proof. pose proof n2pc351 as H0. unfold n2r_351 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2648 2649 None n2st_350 n2q_350 n2st_351 hz2 n2ln351 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_350) with n2q_351 in H. exact H. Qed.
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
Proof. pose proof n2pc352 as H0. unfold n2r_352 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2647 2648 None n2st_351 n2q_351 n2st_352 hz2 n2ln352 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_351) with n2q_352 in H. exact H. Qed.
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
Proof. pose proof n2pc353 as H0. unfold n2r_353 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2646 2647 None n2st_352 n2q_352 n2st_353 hz2 n2ln353 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_352) with n2q_353 in H. exact H. Qed.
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
Proof. pose proof n2pc354 as H0. unfold n2r_354 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2645 2646 None n2st_353 n2q_353 n2st_354 hz2 n2ln354 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_353) with n2q_354 in H. exact H. Qed.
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
Proof. pose proof n2pc355 as H0. unfold n2r_355 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2644 2645 None n2st_354 n2q_354 n2st_355 hz2 n2ln355 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_354) with n2q_355 in H. exact H. Qed.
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
Proof. pose proof n2pc356 as H0. unfold n2r_356 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2643 2644 None n2st_355 n2q_355 n2st_356 hz2 n2ln356 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_355) with n2q_356 in H. exact H. Qed.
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
Proof. pose proof n2pc357 as H0. unfold n2r_357 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2642 2643 None n2st_356 n2q_356 n2st_357 hz2 n2ln357 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_356) with n2q_357 in H. exact H. Qed.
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
Proof. pose proof n2pc358 as H0. unfold n2r_358 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2641 2642 None n2st_357 n2q_357 n2st_358 hz2 n2ln358 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_357) with n2q_358 in H. exact H. Qed.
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
Proof. pose proof n2pc359 as H0. unfold n2r_359 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2640 2641 None n2st_358 n2q_358 n2st_359 hz2 n2ln359 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_358) with n2q_359 in H. exact H. Qed.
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
Proof. pose proof n2pc360 as H0. unfold n2r_360 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2639 2640 None n2st_359 n2q_359 n2st_360 hz2 n2ln360 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_359) with n2q_360 in H. exact H. Qed.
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
Proof. pose proof n2pc361 as H0. unfold n2r_361 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2638 2639 None n2st_360 n2q_360 n2st_361 hz2 n2ln361 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_360) with n2q_361 in H. exact H. Qed.
Definition n2r_362 : cres := CK 2638 n2st_361 (StartupHSMach.HSM.cutl HZ 1 n2q_361).
Local Strategy expand [n2r_362].
Definition n2st_362 : acs := StartupHSMach.HSM.hole_st n2r_362 n2st_361.
Local Strategy expand [n2st_362].
Definition n2q_362 : plan := StartupHSMach.HSM.rest 1 n2q_361.
Local Strategy expand [n2q_362].
Lemma n2pc362 : n2r_362 = CErr 4 (PHandoff HZ) n2st_362.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_362)). Qed.
Lemma n2ln362 : StartupHSMach.HSM.lin 1 n2q_361 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e362 : CK 2638 n2st_361 n2q_361 = CK 2637 n2st_362 n2q_362.
Proof. pose proof n2pc362 as H0. unfold n2r_362 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2637 2638 None n2st_361 n2q_361 n2st_362 hz2 n2ln362 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_361) with n2q_362 in H. exact H. Qed.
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
Proof. pose proof n2pc363 as H0. unfold n2r_363 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2636 2637 None n2st_362 n2q_362 n2st_363 hz2 n2ln363 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_362) with n2q_363 in H. exact H. Qed.
Definition n2r_364 : cres := CK 2636 n2st_363 (StartupHSMach.HSM.cutl HZ 1 n2q_363).
Local Strategy expand [n2r_364].
Definition n2st_364 : acs := StartupHSMach.HSM.hole_st n2r_364 n2st_363.
Local Strategy expand [n2st_364].
Definition n2q_364 : plan := StartupHSMach.HSM.rest 1 n2q_363.
Local Strategy expand [n2q_364].
Lemma n2pc364 : n2r_364 = CErr 4 (PHandoff HZ) n2st_364.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_364)). Qed.
Lemma n2ln364 : StartupHSMach.HSM.lin 1 n2q_363 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e364 : CK 2636 n2st_363 n2q_363 = CK 2635 n2st_364 n2q_364.
Proof. pose proof n2pc364 as H0. unfold n2r_364 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2635 2636 None n2st_363 n2q_363 n2st_364 hz2 n2ln364 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_363) with n2q_364 in H. exact H. Qed.
Definition n2r_365 : cres := CK 2635 n2st_364 (StartupHSMach.HSM.cutl HZ 1 n2q_364).
Local Strategy expand [n2r_365].
Definition n2st_365 : acs := StartupHSMach.HSM.hole_st n2r_365 n2st_364.
Local Strategy expand [n2st_365].
Definition n2q_365 : plan := StartupHSMach.HSM.rest 1 n2q_364.
Local Strategy expand [n2q_365].
Lemma n2pc365 : n2r_365 = CErr 4 (PHandoff HZ) n2st_365.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_365)). Qed.
Lemma n2ln365 : StartupHSMach.HSM.lin 1 n2q_364 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e365 : CK 2635 n2st_364 n2q_364 = CK 2634 n2st_365 n2q_365.
Proof. pose proof n2pc365 as H0. unfold n2r_365 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2634 2635 None n2st_364 n2q_364 n2st_365 hz2 n2ln365 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_364) with n2q_365 in H. exact H. Qed.
Definition n2r_366 : cres := CK 2634 n2st_365 (StartupHSMach.HSM.cutl HZ 1 n2q_365).
Local Strategy expand [n2r_366].
Definition n2st_366 : acs := StartupHSMach.HSM.hole_st n2r_366 n2st_365.
Local Strategy expand [n2st_366].
Definition n2q_366 : plan := StartupHSMach.HSM.rest 1 n2q_365.
Local Strategy expand [n2q_366].
Lemma n2pc366 : n2r_366 = CErr 4 (PHandoff HZ) n2st_366.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_366)). Qed.
Lemma n2ln366 : StartupHSMach.HSM.lin 1 n2q_365 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e366 : CK 2634 n2st_365 n2q_365 = CK 2633 n2st_366 n2q_366.
Proof. pose proof n2pc366 as H0. unfold n2r_366 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2633 2634 None n2st_365 n2q_365 n2st_366 hz2 n2ln366 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_365) with n2q_366 in H. exact H. Qed.
Definition n2r_367 : cres := CK 2633 n2st_366 (StartupHSMach.HSM.cutl HZ 1 n2q_366).
Local Strategy expand [n2r_367].
Definition n2st_367 : acs := StartupHSMach.HSM.hole_st n2r_367 n2st_366.
Local Strategy expand [n2st_367].
Definition n2q_367 : plan := StartupHSMach.HSM.rest 1 n2q_366.
Local Strategy expand [n2q_367].
Lemma n2pc367 : n2r_367 = CErr 4 (PHandoff HZ) n2st_367.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_367)). Qed.
Lemma n2ln367 : StartupHSMach.HSM.lin 1 n2q_366 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e367 : CK 2633 n2st_366 n2q_366 = CK 2632 n2st_367 n2q_367.
Proof. pose proof n2pc367 as H0. unfold n2r_367 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2632 2633 None n2st_366 n2q_366 n2st_367 hz2 n2ln367 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_366) with n2q_367 in H. exact H. Qed.
Definition n2r_368 : cres := CK 2632 n2st_367 (StartupHSMach.HSM.cutl HZ 1 n2q_367).
Local Strategy expand [n2r_368].
Definition n2st_368 : acs := StartupHSMach.HSM.hole_st n2r_368 n2st_367.
Local Strategy expand [n2st_368].
Definition n2q_368 : plan := StartupHSMach.HSM.rest 1 n2q_367.
Local Strategy expand [n2q_368].
Lemma n2pc368 : n2r_368 = CErr 4 (PHandoff HZ) n2st_368.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_368)). Qed.
Lemma n2ln368 : StartupHSMach.HSM.lin 1 n2q_367 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e368 : CK 2632 n2st_367 n2q_367 = CK 2631 n2st_368 n2q_368.
Proof. pose proof n2pc368 as H0. unfold n2r_368 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2631 2632 None n2st_367 n2q_367 n2st_368 hz2 n2ln368 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_367) with n2q_368 in H. exact H. Qed.
Definition n2r_369 : cres := CK 2631 n2st_368 (StartupHSMach.HSM.cutl HZ 1 n2q_368).
Local Strategy expand [n2r_369].
Definition n2st_369 : acs := StartupHSMach.HSM.hole_st n2r_369 n2st_368.
Local Strategy expand [n2st_369].
Definition n2q_369 : plan := StartupHSMach.HSM.rest 1 n2q_368.
Local Strategy expand [n2q_369].
Lemma n2pc369 : n2r_369 = CErr 4 (PHandoff HZ) n2st_369.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_369)). Qed.
Lemma n2ln369 : StartupHSMach.HSM.lin 1 n2q_368 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e369 : CK 2631 n2st_368 n2q_368 = CK 2630 n2st_369 n2q_369.
Proof. pose proof n2pc369 as H0. unfold n2r_369 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2630 2631 None n2st_368 n2q_368 n2st_369 hz2 n2ln369 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_368) with n2q_369 in H. exact H. Qed.
Definition n2r_370 : cres := CK 2630 n2st_369 (StartupHSMach.HSM.cutl HZ 1 n2q_369).
Local Strategy expand [n2r_370].
Definition n2st_370 : acs := StartupHSMach.HSM.hole_st n2r_370 n2st_369.
Local Strategy expand [n2st_370].
Definition n2q_370 : plan := StartupHSMach.HSM.rest 1 n2q_369.
Local Strategy expand [n2q_370].
Lemma n2pc370 : n2r_370 = CErr 4 (PHandoff HZ) n2st_370.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_370)). Qed.
Lemma n2ln370 : StartupHSMach.HSM.lin 1 n2q_369 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e370 : CK 2630 n2st_369 n2q_369 = CK 2629 n2st_370 n2q_370.
Proof. pose proof n2pc370 as H0. unfold n2r_370 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2629 2630 None n2st_369 n2q_369 n2st_370 hz2 n2ln370 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_369) with n2q_370 in H. exact H. Qed.
Definition n2r_371 : cres := CK 2629 n2st_370 (StartupHSMach.HSM.cutl HZ 1 n2q_370).
Local Strategy expand [n2r_371].
Definition n2st_371 : acs := StartupHSMach.HSM.hole_st n2r_371 n2st_370.
Local Strategy expand [n2st_371].
Definition n2q_371 : plan := StartupHSMach.HSM.rest 1 n2q_370.
Local Strategy expand [n2q_371].
Lemma n2pc371 : n2r_371 = CErr 4 (PHandoff HZ) n2st_371.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_371)). Qed.
Lemma n2ln371 : StartupHSMach.HSM.lin 1 n2q_370 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e371 : CK 2629 n2st_370 n2q_370 = CK 2628 n2st_371 n2q_371.
Proof. pose proof n2pc371 as H0. unfold n2r_371 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2628 2629 None n2st_370 n2q_370 n2st_371 hz2 n2ln371 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_370) with n2q_371 in H. exact H. Qed.
Definition n2r_372 : cres := CK 2628 n2st_371 (StartupHSMach.HSM.cutl HZ 1 n2q_371).
Local Strategy expand [n2r_372].
Definition n2st_372 : acs := StartupHSMach.HSM.hole_st n2r_372 n2st_371.
Local Strategy expand [n2st_372].
Definition n2q_372 : plan := StartupHSMach.HSM.rest 1 n2q_371.
Local Strategy expand [n2q_372].
Lemma n2pc372 : n2r_372 = CErr 4 (PHandoff HZ) n2st_372.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_372)). Qed.
Lemma n2ln372 : StartupHSMach.HSM.lin 1 n2q_371 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e372 : CK 2628 n2st_371 n2q_371 = CK 2627 n2st_372 n2q_372.
Proof. pose proof n2pc372 as H0. unfold n2r_372 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2627 2628 None n2st_371 n2q_371 n2st_372 hz2 n2ln372 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_371) with n2q_372 in H. exact H. Qed.
Definition n2r_373 : cres := CK 2627 n2st_372 (StartupHSMach.HSM.cutl HZ 1 n2q_372).
Local Strategy expand [n2r_373].
Definition n2st_373 : acs := StartupHSMach.HSM.hole_st n2r_373 n2st_372.
Local Strategy expand [n2st_373].
Definition n2q_373 : plan := StartupHSMach.HSM.rest 1 n2q_372.
Local Strategy expand [n2q_373].
Lemma n2pc373 : n2r_373 = CErr 4 (PHandoff HZ) n2st_373.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_373)). Qed.
Lemma n2ln373 : StartupHSMach.HSM.lin 1 n2q_372 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e373 : CK 2627 n2st_372 n2q_372 = CK 2626 n2st_373 n2q_373.
Proof. pose proof n2pc373 as H0. unfold n2r_373 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2626 2627 None n2st_372 n2q_372 n2st_373 hz2 n2ln373 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_372) with n2q_373 in H. exact H. Qed.
Definition n2r_374 : cres := CK 2626 n2st_373 (StartupHSMach.HSM.cutl HZ 1 n2q_373).
Local Strategy expand [n2r_374].
Definition n2st_374 : acs := StartupHSMach.HSM.hole_st n2r_374 n2st_373.
Local Strategy expand [n2st_374].
Definition n2q_374 : plan := StartupHSMach.HSM.rest 1 n2q_373.
Local Strategy expand [n2q_374].
Lemma n2pc374 : n2r_374 = CErr 4 (PHandoff HZ) n2st_374.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_374)). Qed.
Lemma n2ln374 : StartupHSMach.HSM.lin 1 n2q_373 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e374 : CK 2626 n2st_373 n2q_373 = CK 2625 n2st_374 n2q_374.
Proof. pose proof n2pc374 as H0. unfold n2r_374 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2625 2626 None n2st_373 n2q_373 n2st_374 hz2 n2ln374 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_373) with n2q_374 in H. exact H. Qed.
Definition n2r_375 : cres := CK 2625 n2st_374 (StartupHSMach.HSM.cutl HZ 1 n2q_374).
Local Strategy expand [n2r_375].
Definition n2st_375 : acs := StartupHSMach.HSM.hole_st n2r_375 n2st_374.
Local Strategy expand [n2st_375].
Definition n2q_375 : plan := StartupHSMach.HSM.rest 1 n2q_374.
Local Strategy expand [n2q_375].
Lemma n2pc375 : n2r_375 = CErr 4 (PHandoff HZ) n2st_375.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_375)). Qed.
Lemma n2ln375 : StartupHSMach.HSM.lin 1 n2q_374 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e375 : CK 2625 n2st_374 n2q_374 = CK 2624 n2st_375 n2q_375.
Proof. pose proof n2pc375 as H0. unfold n2r_375 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2624 2625 None n2st_374 n2q_374 n2st_375 hz2 n2ln375 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_374) with n2q_375 in H. exact H. Qed.
Definition n2r_376 : cres := CK 2624 n2st_375 (StartupHSMach.HSM.cutl HZ 1 n2q_375).
Local Strategy expand [n2r_376].
Definition n2st_376 : acs := StartupHSMach.HSM.hole_st n2r_376 n2st_375.
Local Strategy expand [n2st_376].
Definition n2q_376 : plan := StartupHSMach.HSM.rest 1 n2q_375.
Local Strategy expand [n2q_376].
Lemma n2pc376 : n2r_376 = CErr 4 (PHandoff HZ) n2st_376.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_376)). Qed.
Lemma n2ln376 : StartupHSMach.HSM.lin 1 n2q_375 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e376 : CK 2624 n2st_375 n2q_375 = CK 2623 n2st_376 n2q_376.
Proof. pose proof n2pc376 as H0. unfold n2r_376 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2623 2624 None n2st_375 n2q_375 n2st_376 hz2 n2ln376 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_375) with n2q_376 in H. exact H. Qed.
Definition n2r_377 : cres := CK 2623 n2st_376 (StartupHSMach.HSM.cutl HZ 1 n2q_376).
Local Strategy expand [n2r_377].
Definition n2st_377 : acs := StartupHSMach.HSM.hole_st n2r_377 n2st_376.
Local Strategy expand [n2st_377].
Definition n2q_377 : plan := StartupHSMach.HSM.rest 1 n2q_376.
Local Strategy expand [n2q_377].
Lemma n2pc377 : n2r_377 = CErr 4 (PHandoff HZ) n2st_377.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_377)). Qed.
Lemma n2ln377 : StartupHSMach.HSM.lin 1 n2q_376 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e377 : CK 2623 n2st_376 n2q_376 = CK 2622 n2st_377 n2q_377.
Proof. pose proof n2pc377 as H0. unfold n2r_377 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2622 2623 None n2st_376 n2q_376 n2st_377 hz2 n2ln377 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_376) with n2q_377 in H. exact H. Qed.
Definition n2r_378 : cres := CK 2622 n2st_377 (StartupHSMach.HSM.cutl HZ 1 n2q_377).
Local Strategy expand [n2r_378].
Definition n2st_378 : acs := StartupHSMach.HSM.hole_st n2r_378 n2st_377.
Local Strategy expand [n2st_378].
Definition n2q_378 : plan := StartupHSMach.HSM.rest 1 n2q_377.
Local Strategy expand [n2q_378].
Lemma n2pc378 : n2r_378 = CErr 4 (PHandoff HZ) n2st_378.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_378)). Qed.
Lemma n2ln378 : StartupHSMach.HSM.lin 1 n2q_377 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e378 : CK 2622 n2st_377 n2q_377 = CK 2621 n2st_378 n2q_378.
Proof. pose proof n2pc378 as H0. unfold n2r_378 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2621 2622 None n2st_377 n2q_377 n2st_378 hz2 n2ln378 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_377) with n2q_378 in H. exact H. Qed.
Definition n2r_379 : cres := CK 2621 n2st_378 (StartupHSMach.HSM.cutl HZ 1 n2q_378).
Local Strategy expand [n2r_379].
Definition n2st_379 : acs := StartupHSMach.HSM.hole_st n2r_379 n2st_378.
Local Strategy expand [n2st_379].
Definition n2q_379 : plan := StartupHSMach.HSM.rest 1 n2q_378.
Local Strategy expand [n2q_379].
Lemma n2pc379 : n2r_379 = CErr 4 (PHandoff HZ) n2st_379.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_379)). Qed.
Lemma n2ln379 : StartupHSMach.HSM.lin 1 n2q_378 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e379 : CK 2621 n2st_378 n2q_378 = CK 2620 n2st_379 n2q_379.
Proof. pose proof n2pc379 as H0. unfold n2r_379 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2620 2621 None n2st_378 n2q_378 n2st_379 hz2 n2ln379 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_378) with n2q_379 in H. exact H. Qed.
Definition n2r_380 : cres := CK 2620 n2st_379 (StartupHSMach.HSM.cutl HZ 1 n2q_379).
Local Strategy expand [n2r_380].
Definition n2st_380 : acs := StartupHSMach.HSM.hole_st n2r_380 n2st_379.
Local Strategy expand [n2st_380].
Definition n2q_380 : plan := StartupHSMach.HSM.rest 1 n2q_379.
Local Strategy expand [n2q_380].
Lemma n2pc380 : n2r_380 = CErr 4 (PHandoff HZ) n2st_380.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_380)). Qed.
Lemma n2ln380 : StartupHSMach.HSM.lin 1 n2q_379 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e380 : CK 2620 n2st_379 n2q_379 = CK 2619 n2st_380 n2q_380.
Proof. pose proof n2pc380 as H0. unfold n2r_380 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2619 2620 None n2st_379 n2q_379 n2st_380 hz2 n2ln380 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_379) with n2q_380 in H. exact H. Qed.
Definition n2r_381 : cres := CK 2619 n2st_380 (StartupHSMach.HSM.cutl HZ 1 n2q_380).
Local Strategy expand [n2r_381].
Definition n2st_381 : acs := StartupHSMach.HSM.hole_st n2r_381 n2st_380.
Local Strategy expand [n2st_381].
Definition n2q_381 : plan := StartupHSMach.HSM.rest 1 n2q_380.
Local Strategy expand [n2q_381].
Lemma n2pc381 : n2r_381 = CErr 4 (PHandoff HZ) n2st_381.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_381)). Qed.
Lemma n2ln381 : StartupHSMach.HSM.lin 1 n2q_380 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e381 : CK 2619 n2st_380 n2q_380 = CK 2618 n2st_381 n2q_381.
Proof. pose proof n2pc381 as H0. unfold n2r_381 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2618 2619 None n2st_380 n2q_380 n2st_381 hz2 n2ln381 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_380) with n2q_381 in H. exact H. Qed.
Definition n2r_382 : cres := CK 2618 n2st_381 (StartupHSMach.HSM.cutl HZ 1 n2q_381).
Local Strategy expand [n2r_382].
Definition n2st_382 : acs := StartupHSMach.HSM.hole_st n2r_382 n2st_381.
Local Strategy expand [n2st_382].
Definition n2q_382 : plan := StartupHSMach.HSM.rest 1 n2q_381.
Local Strategy expand [n2q_382].
Lemma n2pc382 : n2r_382 = CErr 4 (PHandoff HZ) n2st_382.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_382)). Qed.
Lemma n2ln382 : StartupHSMach.HSM.lin 1 n2q_381 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e382 : CK 2618 n2st_381 n2q_381 = CK 2617 n2st_382 n2q_382.
Proof. pose proof n2pc382 as H0. unfold n2r_382 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2617 2618 None n2st_381 n2q_381 n2st_382 hz2 n2ln382 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_381) with n2q_382 in H. exact H. Qed.
Definition n2r_383 : cres := CK 2617 n2st_382 (StartupHSMach.HSM.cutl HZ 1 n2q_382).
Local Strategy expand [n2r_383].
Definition n2st_383 : acs := StartupHSMach.HSM.hole_st n2r_383 n2st_382.
Local Strategy expand [n2st_383].
Definition n2q_383 : plan := StartupHSMach.HSM.rest 1 n2q_382.
Local Strategy expand [n2q_383].
Lemma n2pc383 : n2r_383 = CErr 4 (PHandoff HZ) n2st_383.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_383)). Qed.
Lemma n2ln383 : StartupHSMach.HSM.lin 1 n2q_382 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e383 : CK 2617 n2st_382 n2q_382 = CK 2616 n2st_383 n2q_383.
Proof. pose proof n2pc383 as H0. unfold n2r_383 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2616 2617 None n2st_382 n2q_382 n2st_383 hz2 n2ln383 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_382) with n2q_383 in H. exact H. Qed.
Definition n2r_384 : cres := CK 2616 n2st_383 (StartupHSMach.HSM.cutl HZ 1 n2q_383).
Local Strategy expand [n2r_384].
Definition n2st_384 : acs := StartupHSMach.HSM.hole_st n2r_384 n2st_383.
Local Strategy expand [n2st_384].
Definition n2q_384 : plan := StartupHSMach.HSM.rest 1 n2q_383.
Local Strategy expand [n2q_384].
Lemma n2pc384 : n2r_384 = CErr 4 (PHandoff HZ) n2st_384.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_384)). Qed.
Lemma n2ln384 : StartupHSMach.HSM.lin 1 n2q_383 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e384 : CK 2616 n2st_383 n2q_383 = CK 2615 n2st_384 n2q_384.
Proof. pose proof n2pc384 as H0. unfold n2r_384 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2615 2616 None n2st_383 n2q_383 n2st_384 hz2 n2ln384 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_383) with n2q_384 in H. exact H. Qed.
Definition n2r_385 : cres := CK 2615 n2st_384 (StartupHSMach.HSM.cutl HZ 1 n2q_384).
Local Strategy expand [n2r_385].
Definition n2st_385 : acs := StartupHSMach.HSM.hole_st n2r_385 n2st_384.
Local Strategy expand [n2st_385].
Definition n2q_385 : plan := StartupHSMach.HSM.rest 1 n2q_384.
Local Strategy expand [n2q_385].
Lemma n2pc385 : n2r_385 = CErr 4 (PHandoff HZ) n2st_385.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_385)). Qed.
Lemma n2ln385 : StartupHSMach.HSM.lin 1 n2q_384 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e385 : CK 2615 n2st_384 n2q_384 = CK 2614 n2st_385 n2q_385.
Proof. pose proof n2pc385 as H0. unfold n2r_385 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2614 2615 None n2st_384 n2q_384 n2st_385 hz2 n2ln385 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_384) with n2q_385 in H. exact H. Qed.
Definition n2r_386 : cres := CK 2614 n2st_385 (StartupHSMach.HSM.cutl HZ 1 n2q_385).
Local Strategy expand [n2r_386].
Definition n2st_386 : acs := StartupHSMach.HSM.hole_st n2r_386 n2st_385.
Local Strategy expand [n2st_386].
Definition n2q_386 : plan := StartupHSMach.HSM.rest 1 n2q_385.
Local Strategy expand [n2q_386].
Lemma n2pc386 : n2r_386 = CErr 4 (PHandoff HZ) n2st_386.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_386)). Qed.
Lemma n2ln386 : StartupHSMach.HSM.lin 1 n2q_385 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e386 : CK 2614 n2st_385 n2q_385 = CK 2613 n2st_386 n2q_386.
Proof. pose proof n2pc386 as H0. unfold n2r_386 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2613 2614 None n2st_385 n2q_385 n2st_386 hz2 n2ln386 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_385) with n2q_386 in H. exact H. Qed.
Definition n2r_387 : cres := CK 2613 n2st_386 (StartupHSMach.HSM.cutl HZ 1 n2q_386).
Local Strategy expand [n2r_387].
Definition n2st_387 : acs := StartupHSMach.HSM.hole_st n2r_387 n2st_386.
Local Strategy expand [n2st_387].
Definition n2q_387 : plan := StartupHSMach.HSM.rest 1 n2q_386.
Local Strategy expand [n2q_387].
Lemma n2pc387 : n2r_387 = CErr 4 (PHandoff HZ) n2st_387.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_387)). Qed.
Lemma n2ln387 : StartupHSMach.HSM.lin 1 n2q_386 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e387 : CK 2613 n2st_386 n2q_386 = CK 2612 n2st_387 n2q_387.
Proof. pose proof n2pc387 as H0. unfold n2r_387 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2612 2613 None n2st_386 n2q_386 n2st_387 hz2 n2ln387 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_386) with n2q_387 in H. exact H. Qed.
Definition n2r_388 : cres := CK 2612 n2st_387 (StartupHSMach.HSM.cutl HZ 1 n2q_387).
Local Strategy expand [n2r_388].
Definition n2st_388 : acs := StartupHSMach.HSM.hole_st n2r_388 n2st_387.
Local Strategy expand [n2st_388].
Definition n2q_388 : plan := StartupHSMach.HSM.rest 1 n2q_387.
Local Strategy expand [n2q_388].
Lemma n2pc388 : n2r_388 = CErr 4 (PHandoff HZ) n2st_388.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_388)). Qed.
Lemma n2ln388 : StartupHSMach.HSM.lin 1 n2q_387 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e388 : CK 2612 n2st_387 n2q_387 = CK 2611 n2st_388 n2q_388.
Proof. pose proof n2pc388 as H0. unfold n2r_388 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2611 2612 None n2st_387 n2q_387 n2st_388 hz2 n2ln388 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_387) with n2q_388 in H. exact H. Qed.
Definition n2r_389 : cres := CK 2611 n2st_388 (StartupHSMach.HSM.cutl HZ 1 n2q_388).
Local Strategy expand [n2r_389].
Definition n2st_389 : acs := StartupHSMach.HSM.hole_st n2r_389 n2st_388.
Local Strategy expand [n2st_389].
Definition n2q_389 : plan := StartupHSMach.HSM.rest 1 n2q_388.
Local Strategy expand [n2q_389].
Lemma n2pc389 : n2r_389 = CErr 4 (PHandoff HZ) n2st_389.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_389)). Qed.
Lemma n2ln389 : StartupHSMach.HSM.lin 1 n2q_388 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e389 : CK 2611 n2st_388 n2q_388 = CK 2610 n2st_389 n2q_389.
Proof. pose proof n2pc389 as H0. unfold n2r_389 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2610 2611 None n2st_388 n2q_388 n2st_389 hz2 n2ln389 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_388) with n2q_389 in H. exact H. Qed.
Definition n2r_390 : cres := CK 2610 n2st_389 (StartupHSMach.HSM.cutl HZ 1 n2q_389).
Local Strategy expand [n2r_390].
Definition n2st_390 : acs := StartupHSMach.HSM.hole_st n2r_390 n2st_389.
Local Strategy expand [n2st_390].
Definition n2q_390 : plan := StartupHSMach.HSM.rest 1 n2q_389.
Local Strategy expand [n2q_390].
Lemma n2pc390 : n2r_390 = CErr 4 (PHandoff HZ) n2st_390.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_390)). Qed.
Lemma n2ln390 : StartupHSMach.HSM.lin 1 n2q_389 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e390 : CK 2610 n2st_389 n2q_389 = CK 2609 n2st_390 n2q_390.
Proof. pose proof n2pc390 as H0. unfold n2r_390 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2609 2610 None n2st_389 n2q_389 n2st_390 hz2 n2ln390 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_389) with n2q_390 in H. exact H. Qed.
Definition n2r_391 : cres := CK 2609 n2st_390 (StartupHSMach.HSM.cutl HZ 1 n2q_390).
Local Strategy expand [n2r_391].
Definition n2st_391 : acs := StartupHSMach.HSM.hole_st n2r_391 n2st_390.
Local Strategy expand [n2st_391].
Definition n2q_391 : plan := StartupHSMach.HSM.rest 1 n2q_390.
Local Strategy expand [n2q_391].
Lemma n2pc391 : n2r_391 = CErr 4 (PHandoff HZ) n2st_391.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_391)). Qed.
Lemma n2ln391 : StartupHSMach.HSM.lin 1 n2q_390 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e391 : CK 2609 n2st_390 n2q_390 = CK 2608 n2st_391 n2q_391.
Proof. pose proof n2pc391 as H0. unfold n2r_391 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2608 2609 None n2st_390 n2q_390 n2st_391 hz2 n2ln391 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_390) with n2q_391 in H. exact H. Qed.
Definition n2r_392 : cres := CK 2608 n2st_391 (StartupHSMach.HSM.cutl HZ 1 n2q_391).
Local Strategy expand [n2r_392].
Definition n2st_392 : acs := StartupHSMach.HSM.hole_st n2r_392 n2st_391.
Local Strategy expand [n2st_392].
Definition n2q_392 : plan := StartupHSMach.HSM.rest 1 n2q_391.
Local Strategy expand [n2q_392].
Lemma n2pc392 : n2r_392 = CErr 4 (PHandoff HZ) n2st_392.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_392)). Qed.
Lemma n2ln392 : StartupHSMach.HSM.lin 1 n2q_391 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e392 : CK 2608 n2st_391 n2q_391 = CK 2607 n2st_392 n2q_392.
Proof. pose proof n2pc392 as H0. unfold n2r_392 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2607 2608 None n2st_391 n2q_391 n2st_392 hz2 n2ln392 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_391) with n2q_392 in H. exact H. Qed.
Definition n2r_393 : cres := CK 2607 n2st_392 (StartupHSMach.HSM.cutl HZ 1 n2q_392).
Local Strategy expand [n2r_393].
Definition n2st_393 : acs := StartupHSMach.HSM.hole_st n2r_393 n2st_392.
Local Strategy expand [n2st_393].
Definition n2q_393 : plan := StartupHSMach.HSM.rest 1 n2q_392.
Local Strategy expand [n2q_393].
Lemma n2pc393 : n2r_393 = CErr 4 (PHandoff HZ) n2st_393.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_393)). Qed.
Lemma n2ln393 : StartupHSMach.HSM.lin 1 n2q_392 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e393 : CK 2607 n2st_392 n2q_392 = CK 2606 n2st_393 n2q_393.
Proof. pose proof n2pc393 as H0. unfold n2r_393 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2606 2607 None n2st_392 n2q_392 n2st_393 hz2 n2ln393 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_392) with n2q_393 in H. exact H. Qed.
Definition n2r_394 : cres := CK 2606 n2st_393 (StartupHSMach.HSM.cutl HZ 1 n2q_393).
Local Strategy expand [n2r_394].
Definition n2st_394 : acs := StartupHSMach.HSM.hole_st n2r_394 n2st_393.
Local Strategy expand [n2st_394].
Definition n2q_394 : plan := StartupHSMach.HSM.rest 1 n2q_393.
Local Strategy expand [n2q_394].
Lemma n2pc394 : n2r_394 = CErr 4 (PHandoff HZ) n2st_394.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_394)). Qed.
Lemma n2ln394 : StartupHSMach.HSM.lin 1 n2q_393 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e394 : CK 2606 n2st_393 n2q_393 = CK 2605 n2st_394 n2q_394.
Proof. pose proof n2pc394 as H0. unfold n2r_394 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2605 2606 None n2st_393 n2q_393 n2st_394 hz2 n2ln394 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_393) with n2q_394 in H. exact H. Qed.
Definition n2r_395 : cres := CK 2605 n2st_394 (StartupHSMach.HSM.cutl HZ 1 n2q_394).
Local Strategy expand [n2r_395].
Definition n2st_395 : acs := StartupHSMach.HSM.hole_st n2r_395 n2st_394.
Local Strategy expand [n2st_395].
Definition n2q_395 : plan := StartupHSMach.HSM.rest 1 n2q_394.
Local Strategy expand [n2q_395].
Lemma n2pc395 : n2r_395 = CErr 4 (PHandoff HZ) n2st_395.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_395)). Qed.
Lemma n2ln395 : StartupHSMach.HSM.lin 1 n2q_394 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e395 : CK 2605 n2st_394 n2q_394 = CK 2604 n2st_395 n2q_395.
Proof. pose proof n2pc395 as H0. unfold n2r_395 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2604 2605 None n2st_394 n2q_394 n2st_395 hz2 n2ln395 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_394) with n2q_395 in H. exact H. Qed.
Definition n2r_396 : cres := CK 2604 n2st_395 (StartupHSMach.HSM.cutl HZ 1 n2q_395).
Local Strategy expand [n2r_396].
Definition n2st_396 : acs := StartupHSMach.HSM.hole_st n2r_396 n2st_395.
Local Strategy expand [n2st_396].
Definition n2q_396 : plan := StartupHSMach.HSM.rest 1 n2q_395.
Local Strategy expand [n2q_396].
Lemma n2pc396 : n2r_396 = CErr 4 (PHandoff HZ) n2st_396.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_396)). Qed.
Lemma n2ln396 : StartupHSMach.HSM.lin 1 n2q_395 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e396 : CK 2604 n2st_395 n2q_395 = CK 2603 n2st_396 n2q_396.
Proof. pose proof n2pc396 as H0. unfold n2r_396 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2603 2604 None n2st_395 n2q_395 n2st_396 hz2 n2ln396 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_395) with n2q_396 in H. exact H. Qed.
Definition n2r_397 : cres := CK 2603 n2st_396 (StartupHSMach.HSM.cutl HZ 1 n2q_396).
Local Strategy expand [n2r_397].
Definition n2st_397 : acs := StartupHSMach.HSM.hole_st n2r_397 n2st_396.
Local Strategy expand [n2st_397].
Definition n2q_397 : plan := StartupHSMach.HSM.rest 1 n2q_396.
Local Strategy expand [n2q_397].
Lemma n2pc397 : n2r_397 = CErr 4 (PHandoff HZ) n2st_397.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_397)). Qed.
Lemma n2ln397 : StartupHSMach.HSM.lin 1 n2q_396 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e397 : CK 2603 n2st_396 n2q_396 = CK 2602 n2st_397 n2q_397.
Proof. pose proof n2pc397 as H0. unfold n2r_397 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2602 2603 None n2st_396 n2q_396 n2st_397 hz2 n2ln397 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_396) with n2q_397 in H. exact H. Qed.
Definition n2r_398 : cres := CK 2602 n2st_397 (StartupHSMach.HSM.cutl HZ 1 n2q_397).
Local Strategy expand [n2r_398].
Definition n2st_398 : acs := StartupHSMach.HSM.hole_st n2r_398 n2st_397.
Local Strategy expand [n2st_398].
Definition n2q_398 : plan := StartupHSMach.HSM.rest 1 n2q_397.
Local Strategy expand [n2q_398].
Lemma n2pc398 : n2r_398 = CErr 4 (PHandoff HZ) n2st_398.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_398)). Qed.
Lemma n2ln398 : StartupHSMach.HSM.lin 1 n2q_397 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e398 : CK 2602 n2st_397 n2q_397 = CK 2601 n2st_398 n2q_398.
Proof. pose proof n2pc398 as H0. unfold n2r_398 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2601 2602 None n2st_397 n2q_397 n2st_398 hz2 n2ln398 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_397) with n2q_398 in H. exact H. Qed.
Definition n2r_399 : cres := CK 2601 n2st_398 (StartupHSMach.HSM.cutl HZ 1 n2q_398).
Local Strategy expand [n2r_399].
Definition n2st_399 : acs := StartupHSMach.HSM.hole_st n2r_399 n2st_398.
Local Strategy expand [n2st_399].
Definition n2q_399 : plan := StartupHSMach.HSM.rest 1 n2q_398.
Local Strategy expand [n2q_399].
Lemma n2pc399 : n2r_399 = CErr 4 (PHandoff HZ) n2st_399.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_399)). Qed.
Lemma n2ln399 : StartupHSMach.HSM.lin 1 n2q_398 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e399 : CK 2601 n2st_398 n2q_398 = CK 2600 n2st_399 n2q_399.
Proof. pose proof n2pc399 as H0. unfold n2r_399 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2600 2601 None n2st_398 n2q_398 n2st_399 hz2 n2ln399 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_398) with n2q_399 in H. exact H. Qed.
Definition n2r_400 : cres := CK 2600 n2st_399 (StartupHSMach.HSM.cutl HZ 1 n2q_399).
Local Strategy expand [n2r_400].
Definition n2st_400 : acs := StartupHSMach.HSM.hole_st n2r_400 n2st_399.
Local Strategy expand [n2st_400].
Definition n2q_400 : plan := StartupHSMach.HSM.rest 1 n2q_399.
Local Strategy expand [n2q_400].
Lemma n2pc400 : n2r_400 = CErr 4 (PHandoff HZ) n2st_400.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_400)). Qed.
Lemma n2ln400 : StartupHSMach.HSM.lin 1 n2q_399 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e400 : CK 2600 n2st_399 n2q_399 = CK 2599 n2st_400 n2q_400.
Proof. pose proof n2pc400 as H0. unfold n2r_400 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2599 2600 None n2st_399 n2q_399 n2st_400 hz2 n2ln400 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_399) with n2q_400 in H. exact H. Qed.
Definition n2r_401 : cres := CK 2599 n2st_400 (StartupHSMach.HSM.cutl HZ 1 n2q_400).
Local Strategy expand [n2r_401].
Definition n2st_401 : acs := StartupHSMach.HSM.hole_st n2r_401 n2st_400.
Local Strategy expand [n2st_401].
Definition n2q_401 : plan := StartupHSMach.HSM.rest 1 n2q_400.
Local Strategy expand [n2q_401].
Lemma n2pc401 : n2r_401 = CErr 4 (PHandoff HZ) n2st_401.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_401)). Qed.
Lemma n2ln401 : StartupHSMach.HSM.lin 1 n2q_400 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e401 : CK 2599 n2st_400 n2q_400 = CK 2598 n2st_401 n2q_401.
Proof. pose proof n2pc401 as H0. unfold n2r_401 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2598 2599 None n2st_400 n2q_400 n2st_401 hz2 n2ln401 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_400) with n2q_401 in H. exact H. Qed.
Definition n2r_402 : cres := CK 2598 n2st_401 (StartupHSMach.HSM.cutl HZ 1 n2q_401).
Local Strategy expand [n2r_402].
Definition n2st_402 : acs := StartupHSMach.HSM.hole_st n2r_402 n2st_401.
Local Strategy expand [n2st_402].
Definition n2q_402 : plan := StartupHSMach.HSM.rest 1 n2q_401.
Local Strategy expand [n2q_402].
Lemma n2pc402 : n2r_402 = CErr 4 (PHandoff HZ) n2st_402.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_402)). Qed.
Lemma n2ln402 : StartupHSMach.HSM.lin 1 n2q_401 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e402 : CK 2598 n2st_401 n2q_401 = CK 2597 n2st_402 n2q_402.
Proof. pose proof n2pc402 as H0. unfold n2r_402 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2597 2598 None n2st_401 n2q_401 n2st_402 hz2 n2ln402 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_401) with n2q_402 in H. exact H. Qed.
Definition n2r_403 : cres := CK 2597 n2st_402 (StartupHSMach.HSM.cutl HZ 1 n2q_402).
Local Strategy expand [n2r_403].
Definition n2st_403 : acs := StartupHSMach.HSM.hole_st n2r_403 n2st_402.
Local Strategy expand [n2st_403].
Definition n2q_403 : plan := StartupHSMach.HSM.rest 1 n2q_402.
Local Strategy expand [n2q_403].
Lemma n2pc403 : n2r_403 = CErr 4 (PHandoff HZ) n2st_403.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_403)). Qed.
Lemma n2ln403 : StartupHSMach.HSM.lin 1 n2q_402 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e403 : CK 2597 n2st_402 n2q_402 = CK 2596 n2st_403 n2q_403.
Proof. pose proof n2pc403 as H0. unfold n2r_403 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2596 2597 None n2st_402 n2q_402 n2st_403 hz2 n2ln403 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_402) with n2q_403 in H. exact H. Qed.
Definition n2r_404 : cres := CK 2596 n2st_403 (StartupHSMach.HSM.cutl HZ 1 n2q_403).
Local Strategy expand [n2r_404].
Definition n2st_404 : acs := StartupHSMach.HSM.hole_st n2r_404 n2st_403.
Local Strategy expand [n2st_404].
Definition n2q_404 : plan := StartupHSMach.HSM.rest 1 n2q_403.
Local Strategy expand [n2q_404].
Lemma n2pc404 : n2r_404 = CErr 4 (PHandoff HZ) n2st_404.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_404)). Qed.
Lemma n2ln404 : StartupHSMach.HSM.lin 1 n2q_403 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e404 : CK 2596 n2st_403 n2q_403 = CK 2595 n2st_404 n2q_404.
Proof. pose proof n2pc404 as H0. unfold n2r_404 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2595 2596 None n2st_403 n2q_403 n2st_404 hz2 n2ln404 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_403) with n2q_404 in H. exact H. Qed.
Definition n2r_405 : cres := CK 2595 n2st_404 (StartupHSMach.HSM.cutl HZ 1 n2q_404).
Local Strategy expand [n2r_405].
Definition n2st_405 : acs := StartupHSMach.HSM.hole_st n2r_405 n2st_404.
Local Strategy expand [n2st_405].
Definition n2q_405 : plan := StartupHSMach.HSM.rest 1 n2q_404.
Local Strategy expand [n2q_405].
Lemma n2pc405 : n2r_405 = CErr 4 (PHandoff HZ) n2st_405.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_405)). Qed.
Lemma n2ln405 : StartupHSMach.HSM.lin 1 n2q_404 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e405 : CK 2595 n2st_404 n2q_404 = CK 2594 n2st_405 n2q_405.
Proof. pose proof n2pc405 as H0. unfold n2r_405 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2594 2595 None n2st_404 n2q_404 n2st_405 hz2 n2ln405 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_404) with n2q_405 in H. exact H. Qed.
Definition n2r_406 : cres := CK 2594 n2st_405 (StartupHSMach.HSM.cutl HZ 1 n2q_405).
Local Strategy expand [n2r_406].
Definition n2st_406 : acs := StartupHSMach.HSM.hole_st n2r_406 n2st_405.
Local Strategy expand [n2st_406].
Definition n2q_406 : plan := StartupHSMach.HSM.rest 1 n2q_405.
Local Strategy expand [n2q_406].
Lemma n2pc406 : n2r_406 = CErr 4 (PHandoff HZ) n2st_406.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_406)). Qed.
Lemma n2ln406 : StartupHSMach.HSM.lin 1 n2q_405 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e406 : CK 2594 n2st_405 n2q_405 = CK 2593 n2st_406 n2q_406.
Proof. pose proof n2pc406 as H0. unfold n2r_406 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2593 2594 None n2st_405 n2q_405 n2st_406 hz2 n2ln406 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_405) with n2q_406 in H. exact H. Qed.
Definition n2r_407 : cres := CK 2593 n2st_406 (StartupHSMach.HSM.cutl HZ 1 n2q_406).
Local Strategy expand [n2r_407].
Definition n2st_407 : acs := StartupHSMach.HSM.hole_st n2r_407 n2st_406.
Local Strategy expand [n2st_407].
Definition n2q_407 : plan := StartupHSMach.HSM.rest 1 n2q_406.
Local Strategy expand [n2q_407].
Lemma n2pc407 : n2r_407 = CErr 4 (PHandoff HZ) n2st_407.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_407)). Qed.
Lemma n2ln407 : StartupHSMach.HSM.lin 1 n2q_406 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e407 : CK 2593 n2st_406 n2q_406 = CK 2592 n2st_407 n2q_407.
Proof. pose proof n2pc407 as H0. unfold n2r_407 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2592 2593 None n2st_406 n2q_406 n2st_407 hz2 n2ln407 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_406) with n2q_407 in H. exact H. Qed.
Definition n2r_408 : cres := CK 2592 n2st_407 (StartupHSMach.HSM.cutl HZ 1 n2q_407).
Local Strategy expand [n2r_408].
Definition n2st_408 : acs := StartupHSMach.HSM.hole_st n2r_408 n2st_407.
Local Strategy expand [n2st_408].
Definition n2q_408 : plan := StartupHSMach.HSM.rest 1 n2q_407.
Local Strategy expand [n2q_408].
Lemma n2pc408 : n2r_408 = CErr 4 (PHandoff HZ) n2st_408.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_408)). Qed.
Lemma n2ln408 : StartupHSMach.HSM.lin 1 n2q_407 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e408 : CK 2592 n2st_407 n2q_407 = CK 2591 n2st_408 n2q_408.
Proof. pose proof n2pc408 as H0. unfold n2r_408 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2591 2592 None n2st_407 n2q_407 n2st_408 hz2 n2ln408 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_407) with n2q_408 in H. exact H. Qed.
Definition n2r_409 : cres := CK 2591 n2st_408 (StartupHSMach.HSM.cutl HZ 1 n2q_408).
Local Strategy expand [n2r_409].
Definition n2st_409 : acs := StartupHSMach.HSM.hole_st n2r_409 n2st_408.
Local Strategy expand [n2st_409].
Definition n2q_409 : plan := StartupHSMach.HSM.rest 1 n2q_408.
Local Strategy expand [n2q_409].
Lemma n2pc409 : n2r_409 = CErr 4 (PHandoff HZ) n2st_409.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_409)). Qed.
Lemma n2ln409 : StartupHSMach.HSM.lin 1 n2q_408 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e409 : CK 2591 n2st_408 n2q_408 = CK 2590 n2st_409 n2q_409.
Proof. pose proof n2pc409 as H0. unfold n2r_409 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2590 2591 None n2st_408 n2q_408 n2st_409 hz2 n2ln409 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_408) with n2q_409 in H. exact H. Qed.
Definition n2r_410 : cres := CK 2590 n2st_409 (StartupHSMach.HSM.cutl HZ 1 n2q_409).
Local Strategy expand [n2r_410].
Definition n2st_410 : acs := StartupHSMach.HSM.hole_st n2r_410 n2st_409.
Local Strategy expand [n2st_410].
Definition n2q_410 : plan := StartupHSMach.HSM.rest 1 n2q_409.
Local Strategy expand [n2q_410].
Lemma n2pc410 : n2r_410 = CErr 4 (PHandoff HZ) n2st_410.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_410)). Qed.
Lemma n2ln410 : StartupHSMach.HSM.lin 1 n2q_409 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e410 : CK 2590 n2st_409 n2q_409 = CK 2589 n2st_410 n2q_410.
Proof. pose proof n2pc410 as H0. unfold n2r_410 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2589 2590 None n2st_409 n2q_409 n2st_410 hz2 n2ln410 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_409) with n2q_410 in H. exact H. Qed.
Definition n2r_411 : cres := CK 2589 n2st_410 (StartupHSMach.HSM.cutl HZ 1 n2q_410).
Local Strategy expand [n2r_411].
Definition n2st_411 : acs := StartupHSMach.HSM.hole_st n2r_411 n2st_410.
Local Strategy expand [n2st_411].
Definition n2q_411 : plan := StartupHSMach.HSM.rest 1 n2q_410.
Local Strategy expand [n2q_411].
Lemma n2pc411 : n2r_411 = CErr 4 (PHandoff HZ) n2st_411.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_411)). Qed.
Lemma n2ln411 : StartupHSMach.HSM.lin 1 n2q_410 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e411 : CK 2589 n2st_410 n2q_410 = CK 2588 n2st_411 n2q_411.
Proof. pose proof n2pc411 as H0. unfold n2r_411 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2588 2589 None n2st_410 n2q_410 n2st_411 hz2 n2ln411 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_410) with n2q_411 in H. exact H. Qed.
Definition n2r_412 : cres := CK 2588 n2st_411 (StartupHSMach.HSM.cutl HZ 1 n2q_411).
Local Strategy expand [n2r_412].
Definition n2st_412 : acs := StartupHSMach.HSM.hole_st n2r_412 n2st_411.
Local Strategy expand [n2st_412].
Definition n2q_412 : plan := StartupHSMach.HSM.rest 1 n2q_411.
Local Strategy expand [n2q_412].
Lemma n2pc412 : n2r_412 = CErr 4 (PHandoff HZ) n2st_412.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_412)). Qed.
Lemma n2ln412 : StartupHSMach.HSM.lin 1 n2q_411 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e412 : CK 2588 n2st_411 n2q_411 = CK 2587 n2st_412 n2q_412.
Proof. pose proof n2pc412 as H0. unfold n2r_412 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2587 2588 None n2st_411 n2q_411 n2st_412 hz2 n2ln412 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_411) with n2q_412 in H. exact H. Qed.
Definition n2r_413 : cres := CK 2587 n2st_412 (StartupHSMach.HSM.cutl HZ 1 n2q_412).
Local Strategy expand [n2r_413].
Definition n2st_413 : acs := StartupHSMach.HSM.hole_st n2r_413 n2st_412.
Local Strategy expand [n2st_413].
Definition n2q_413 : plan := StartupHSMach.HSM.rest 1 n2q_412.
Local Strategy expand [n2q_413].
Lemma n2pc413 : n2r_413 = CErr 4 (PHandoff HZ) n2st_413.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_413)). Qed.
Lemma n2ln413 : StartupHSMach.HSM.lin 1 n2q_412 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e413 : CK 2587 n2st_412 n2q_412 = CK 2586 n2st_413 n2q_413.
Proof. pose proof n2pc413 as H0. unfold n2r_413 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2586 2587 None n2st_412 n2q_412 n2st_413 hz2 n2ln413 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_412) with n2q_413 in H. exact H. Qed.
Definition n2r_414 : cres := CK 2586 n2st_413 (StartupHSMach.HSM.cutl HZ 1 n2q_413).
Local Strategy expand [n2r_414].
Definition n2st_414 : acs := StartupHSMach.HSM.hole_st n2r_414 n2st_413.
Local Strategy expand [n2st_414].
Definition n2q_414 : plan := StartupHSMach.HSM.rest 1 n2q_413.
Local Strategy expand [n2q_414].
Lemma n2pc414 : n2r_414 = CErr 4 (PHandoff HZ) n2st_414.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_414)). Qed.
Lemma n2ln414 : StartupHSMach.HSM.lin 1 n2q_413 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e414 : CK 2586 n2st_413 n2q_413 = CK 2585 n2st_414 n2q_414.
Proof. pose proof n2pc414 as H0. unfold n2r_414 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2585 2586 None n2st_413 n2q_413 n2st_414 hz2 n2ln414 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_413) with n2q_414 in H. exact H. Qed.
Definition n2r_415 : cres := CK 2585 n2st_414 (StartupHSMach.HSM.cutl HZ 1 n2q_414).
Local Strategy expand [n2r_415].
Definition n2st_415 : acs := StartupHSMach.HSM.hole_st n2r_415 n2st_414.
Local Strategy expand [n2st_415].
Definition n2q_415 : plan := StartupHSMach.HSM.rest 1 n2q_414.
Local Strategy expand [n2q_415].
Lemma n2pc415 : n2r_415 = CErr 4 (PHandoff HZ) n2st_415.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_415)). Qed.
Lemma n2ln415 : StartupHSMach.HSM.lin 1 n2q_414 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e415 : CK 2585 n2st_414 n2q_414 = CK 2584 n2st_415 n2q_415.
Proof. pose proof n2pc415 as H0. unfold n2r_415 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2584 2585 None n2st_414 n2q_414 n2st_415 hz2 n2ln415 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_414) with n2q_415 in H. exact H. Qed.
Definition n2r_416 : cres := CK 2584 n2st_415 (StartupHSMach.HSM.cutl HZ 1 n2q_415).
Local Strategy expand [n2r_416].
Definition n2st_416 : acs := StartupHSMach.HSM.hole_st n2r_416 n2st_415.
Local Strategy expand [n2st_416].
Definition n2q_416 : plan := StartupHSMach.HSM.rest 1 n2q_415.
Local Strategy expand [n2q_416].
Lemma n2pc416 : n2r_416 = CErr 4 (PHandoff HZ) n2st_416.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_416)). Qed.
Lemma n2ln416 : StartupHSMach.HSM.lin 1 n2q_415 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e416 : CK 2584 n2st_415 n2q_415 = CK 2583 n2st_416 n2q_416.
Proof. pose proof n2pc416 as H0. unfold n2r_416 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2583 2584 None n2st_415 n2q_415 n2st_416 hz2 n2ln416 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_415) with n2q_416 in H. exact H. Qed.
Definition n2r_417 : cres := CK 2583 n2st_416 (StartupHSMach.HSM.cutl HZ 1 n2q_416).
Local Strategy expand [n2r_417].
Definition n2st_417 : acs := StartupHSMach.HSM.hole_st n2r_417 n2st_416.
Local Strategy expand [n2st_417].
Definition n2q_417 : plan := StartupHSMach.HSM.rest 1 n2q_416.
Local Strategy expand [n2q_417].
Lemma n2pc417 : n2r_417 = CErr 4 (PHandoff HZ) n2st_417.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_417)). Qed.
Lemma n2ln417 : StartupHSMach.HSM.lin 1 n2q_416 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e417 : CK 2583 n2st_416 n2q_416 = CK 2582 n2st_417 n2q_417.
Proof. pose proof n2pc417 as H0. unfold n2r_417 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2582 2583 None n2st_416 n2q_416 n2st_417 hz2 n2ln417 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_416) with n2q_417 in H. exact H. Qed.
Definition n2r_418 : cres := CK 2582 n2st_417 (StartupHSMach.HSM.cutl HZ 1 n2q_417).
Local Strategy expand [n2r_418].
Definition n2st_418 : acs := StartupHSMach.HSM.hole_st n2r_418 n2st_417.
Local Strategy expand [n2st_418].
Definition n2q_418 : plan := StartupHSMach.HSM.rest 1 n2q_417.
Local Strategy expand [n2q_418].
Lemma n2pc418 : n2r_418 = CErr 4 (PHandoff HZ) n2st_418.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_418)). Qed.
Lemma n2ln418 : StartupHSMach.HSM.lin 1 n2q_417 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e418 : CK 2582 n2st_417 n2q_417 = CK 2581 n2st_418 n2q_418.
Proof. pose proof n2pc418 as H0. unfold n2r_418 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2581 2582 None n2st_417 n2q_417 n2st_418 hz2 n2ln418 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_417) with n2q_418 in H. exact H. Qed.
Definition n2r_419 : cres := CK 2581 n2st_418 (StartupHSMach.HSM.cutl HZ 1 n2q_418).
Local Strategy expand [n2r_419].
Definition n2st_419 : acs := StartupHSMach.HSM.hole_st n2r_419 n2st_418.
Local Strategy expand [n2st_419].
Definition n2q_419 : plan := StartupHSMach.HSM.rest 1 n2q_418.
Local Strategy expand [n2q_419].
Lemma n2pc419 : n2r_419 = CErr 4 (PHandoff HZ) n2st_419.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_419)). Qed.
Lemma n2ln419 : StartupHSMach.HSM.lin 1 n2q_418 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e419 : CK 2581 n2st_418 n2q_418 = CK 2580 n2st_419 n2q_419.
Proof. pose proof n2pc419 as H0. unfold n2r_419 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2580 2581 None n2st_418 n2q_418 n2st_419 hz2 n2ln419 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_418) with n2q_419 in H. exact H. Qed.
Definition n2r_420 : cres := CK 2580 n2st_419 (StartupHSMach.HSM.cutl HZ 1 n2q_419).
Local Strategy expand [n2r_420].
Definition n2st_420 : acs := StartupHSMach.HSM.hole_st n2r_420 n2st_419.
Local Strategy expand [n2st_420].
Definition n2q_420 : plan := StartupHSMach.HSM.rest 1 n2q_419.
Local Strategy expand [n2q_420].
Lemma n2pc420 : n2r_420 = CErr 4 (PHandoff HZ) n2st_420.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_420)). Qed.
Lemma n2ln420 : StartupHSMach.HSM.lin 1 n2q_419 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e420 : CK 2580 n2st_419 n2q_419 = CK 2579 n2st_420 n2q_420.
Proof. pose proof n2pc420 as H0. unfold n2r_420 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2579 2580 None n2st_419 n2q_419 n2st_420 hz2 n2ln420 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_419) with n2q_420 in H. exact H. Qed.
Definition n2r_421 : cres := CK 2579 n2st_420 (StartupHSMach.HSM.cutl HZ 1 n2q_420).
Local Strategy expand [n2r_421].
Definition n2st_421 : acs := StartupHSMach.HSM.hole_st n2r_421 n2st_420.
Local Strategy expand [n2st_421].
Definition n2q_421 : plan := StartupHSMach.HSM.rest 1 n2q_420.
Local Strategy expand [n2q_421].
Lemma n2pc421 : n2r_421 = CErr 4 (PHandoff HZ) n2st_421.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_421)). Qed.
Lemma n2ln421 : StartupHSMach.HSM.lin 1 n2q_420 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e421 : CK 2579 n2st_420 n2q_420 = CK 2578 n2st_421 n2q_421.
Proof. pose proof n2pc421 as H0. unfold n2r_421 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2578 2579 None n2st_420 n2q_420 n2st_421 hz2 n2ln421 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_420) with n2q_421 in H. exact H. Qed.
Definition n2r_422 : cres := CK 2578 n2st_421 (StartupHSMach.HSM.cutl HZ 1 n2q_421).
Local Strategy expand [n2r_422].
Definition n2st_422 : acs := StartupHSMach.HSM.hole_st n2r_422 n2st_421.
Local Strategy expand [n2st_422].
Definition n2q_422 : plan := StartupHSMach.HSM.rest 1 n2q_421.
Local Strategy expand [n2q_422].
Lemma n2pc422 : n2r_422 = CErr 4 (PHandoff HZ) n2st_422.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_422)). Qed.
Lemma n2ln422 : StartupHSMach.HSM.lin 1 n2q_421 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e422 : CK 2578 n2st_421 n2q_421 = CK 2577 n2st_422 n2q_422.
Proof. pose proof n2pc422 as H0. unfold n2r_422 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2577 2578 None n2st_421 n2q_421 n2st_422 hz2 n2ln422 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_421) with n2q_422 in H. exact H. Qed.
Definition n2r_423 : cres := CK 2577 n2st_422 (StartupHSMach.HSM.cutl HZ 1 n2q_422).
Local Strategy expand [n2r_423].
Definition n2st_423 : acs := StartupHSMach.HSM.hole_st n2r_423 n2st_422.
Local Strategy expand [n2st_423].
Definition n2q_423 : plan := StartupHSMach.HSM.rest 1 n2q_422.
Local Strategy expand [n2q_423].
Lemma n2pc423 : n2r_423 = CErr 4 (PHandoff HZ) n2st_423.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_423)). Qed.
Lemma n2ln423 : StartupHSMach.HSM.lin 1 n2q_422 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e423 : CK 2577 n2st_422 n2q_422 = CK 2576 n2st_423 n2q_423.
Proof. pose proof n2pc423 as H0. unfold n2r_423 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2576 2577 None n2st_422 n2q_422 n2st_423 hz2 n2ln423 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_422) with n2q_423 in H. exact H. Qed.
Definition n2r_424 : cres := CK 2576 n2st_423 (StartupHSMach.HSM.cutl HZ 1 n2q_423).
Local Strategy expand [n2r_424].
Definition n2st_424 : acs := StartupHSMach.HSM.hole_st n2r_424 n2st_423.
Local Strategy expand [n2st_424].
Definition n2q_424 : plan := StartupHSMach.HSM.rest 1 n2q_423.
Local Strategy expand [n2q_424].
Lemma n2pc424 : n2r_424 = CErr 4 (PHandoff HZ) n2st_424.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_424)). Qed.
Lemma n2ln424 : StartupHSMach.HSM.lin 1 n2q_423 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e424 : CK 2576 n2st_423 n2q_423 = CK 2575 n2st_424 n2q_424.
Proof. pose proof n2pc424 as H0. unfold n2r_424 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2575 2576 None n2st_423 n2q_423 n2st_424 hz2 n2ln424 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_423) with n2q_424 in H. exact H. Qed.
Definition n2r_425 : cres := CK 2575 n2st_424 (StartupHSMach.HSM.cutl HZ 1 n2q_424).
Local Strategy expand [n2r_425].
Definition n2st_425 : acs := StartupHSMach.HSM.hole_st n2r_425 n2st_424.
Local Strategy expand [n2st_425].
Definition n2q_425 : plan := StartupHSMach.HSM.rest 1 n2q_424.
Local Strategy expand [n2q_425].
Lemma n2pc425 : n2r_425 = CErr 4 (PHandoff HZ) n2st_425.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_425)). Qed.
Lemma n2ln425 : StartupHSMach.HSM.lin 1 n2q_424 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e425 : CK 2575 n2st_424 n2q_424 = CK 2574 n2st_425 n2q_425.
Proof. pose proof n2pc425 as H0. unfold n2r_425 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2574 2575 None n2st_424 n2q_424 n2st_425 hz2 n2ln425 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_424) with n2q_425 in H. exact H. Qed.
Definition n2r_426 : cres := CK 2574 n2st_425 (StartupHSMach.HSM.cutl HZ 1 n2q_425).
Local Strategy expand [n2r_426].
Definition n2st_426 : acs := StartupHSMach.HSM.hole_st n2r_426 n2st_425.
Local Strategy expand [n2st_426].
Definition n2q_426 : plan := StartupHSMach.HSM.rest 1 n2q_425.
Local Strategy expand [n2q_426].
Lemma n2pc426 : n2r_426 = CErr 4 (PHandoff HZ) n2st_426.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_426)). Qed.
Lemma n2ln426 : StartupHSMach.HSM.lin 1 n2q_425 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e426 : CK 2574 n2st_425 n2q_425 = CK 2573 n2st_426 n2q_426.
Proof. pose proof n2pc426 as H0. unfold n2r_426 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2573 2574 None n2st_425 n2q_425 n2st_426 hz2 n2ln426 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_425) with n2q_426 in H. exact H. Qed.
Definition n2r_427 : cres := CK 2573 n2st_426 (StartupHSMach.HSM.cutl HZ 1 n2q_426).
Local Strategy expand [n2r_427].
Definition n2st_427 : acs := StartupHSMach.HSM.hole_st n2r_427 n2st_426.
Local Strategy expand [n2st_427].
Definition n2q_427 : plan := StartupHSMach.HSM.rest 1 n2q_426.
Local Strategy expand [n2q_427].
Lemma n2pc427 : n2r_427 = CErr 4 (PHandoff HZ) n2st_427.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_427)). Qed.
Lemma n2ln427 : StartupHSMach.HSM.lin 1 n2q_426 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e427 : CK 2573 n2st_426 n2q_426 = CK 2572 n2st_427 n2q_427.
Proof. pose proof n2pc427 as H0. unfold n2r_427 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2572 2573 None n2st_426 n2q_426 n2st_427 hz2 n2ln427 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_426) with n2q_427 in H. exact H. Qed.
Definition n2r_428 : cres := CK 2572 n2st_427 (StartupHSMach.HSM.cutl HZ 1 n2q_427).
Local Strategy expand [n2r_428].
Definition n2st_428 : acs := StartupHSMach.HSM.hole_st n2r_428 n2st_427.
Local Strategy expand [n2st_428].
Definition n2q_428 : plan := StartupHSMach.HSM.rest 1 n2q_427.
Local Strategy expand [n2q_428].
Lemma n2pc428 : n2r_428 = CErr 4 (PHandoff HZ) n2st_428.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_428)). Qed.
Lemma n2ln428 : StartupHSMach.HSM.lin 1 n2q_427 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e428 : CK 2572 n2st_427 n2q_427 = CK 2571 n2st_428 n2q_428.
Proof. pose proof n2pc428 as H0. unfold n2r_428 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2571 2572 None n2st_427 n2q_427 n2st_428 hz2 n2ln428 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_427) with n2q_428 in H. exact H. Qed.
Definition n2r_429 : cres := CK 2571 n2st_428 (StartupHSMach.HSM.cutl HZ 1 n2q_428).
Local Strategy expand [n2r_429].
Definition n2st_429 : acs := StartupHSMach.HSM.hole_st n2r_429 n2st_428.
Local Strategy expand [n2st_429].
Definition n2q_429 : plan := StartupHSMach.HSM.rest 1 n2q_428.
Local Strategy expand [n2q_429].
Lemma n2pc429 : n2r_429 = CErr 4 (PHandoff HZ) n2st_429.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_429)). Qed.
Lemma n2ln429 : StartupHSMach.HSM.lin 1 n2q_428 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e429 : CK 2571 n2st_428 n2q_428 = CK 2570 n2st_429 n2q_429.
Proof. pose proof n2pc429 as H0. unfold n2r_429 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2570 2571 None n2st_428 n2q_428 n2st_429 hz2 n2ln429 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_428) with n2q_429 in H. exact H. Qed.
Definition n2r_430 : cres := CK 2570 n2st_429 (StartupHSMach.HSM.cutl HZ 1 n2q_429).
Local Strategy expand [n2r_430].
Definition n2st_430 : acs := StartupHSMach.HSM.hole_st n2r_430 n2st_429.
Local Strategy expand [n2st_430].
Definition n2q_430 : plan := StartupHSMach.HSM.rest 1 n2q_429.
Local Strategy expand [n2q_430].
Lemma n2pc430 : n2r_430 = CErr 4 (PHandoff HZ) n2st_430.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_430)). Qed.
Lemma n2ln430 : StartupHSMach.HSM.lin 1 n2q_429 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e430 : CK 2570 n2st_429 n2q_429 = CK 2569 n2st_430 n2q_430.
Proof. pose proof n2pc430 as H0. unfold n2r_430 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2569 2570 None n2st_429 n2q_429 n2st_430 hz2 n2ln430 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_429) with n2q_430 in H. exact H. Qed.
Definition n2r_431 : cres := CK 2569 n2st_430 (StartupHSMach.HSM.cutl HZ 1 n2q_430).
Local Strategy expand [n2r_431].
Definition n2st_431 : acs := StartupHSMach.HSM.hole_st n2r_431 n2st_430.
Local Strategy expand [n2st_431].
Definition n2q_431 : plan := StartupHSMach.HSM.rest 1 n2q_430.
Local Strategy expand [n2q_431].
Lemma n2pc431 : n2r_431 = CErr 4 (PHandoff HZ) n2st_431.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_431)). Qed.
Lemma n2ln431 : StartupHSMach.HSM.lin 1 n2q_430 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e431 : CK 2569 n2st_430 n2q_430 = CK 2568 n2st_431 n2q_431.
Proof. pose proof n2pc431 as H0. unfold n2r_431 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2568 2569 None n2st_430 n2q_430 n2st_431 hz2 n2ln431 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_430) with n2q_431 in H. exact H. Qed.
Definition n2r_432 : cres := CK 2568 n2st_431 (StartupHSMach.HSM.cutl HZ 1 n2q_431).
Local Strategy expand [n2r_432].
Definition n2st_432 : acs := StartupHSMach.HSM.hole_st n2r_432 n2st_431.
Local Strategy expand [n2st_432].
Definition n2q_432 : plan := StartupHSMach.HSM.rest 1 n2q_431.
Local Strategy expand [n2q_432].
Lemma n2pc432 : n2r_432 = CErr 4 (PHandoff HZ) n2st_432.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_432)). Qed.
Lemma n2ln432 : StartupHSMach.HSM.lin 1 n2q_431 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e432 : CK 2568 n2st_431 n2q_431 = CK 2567 n2st_432 n2q_432.
Proof. pose proof n2pc432 as H0. unfold n2r_432 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2567 2568 None n2st_431 n2q_431 n2st_432 hz2 n2ln432 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_431) with n2q_432 in H. exact H. Qed.
Definition n2r_433 : cres := CK 2567 n2st_432 (StartupHSMach.HSM.cutl HZ 1 n2q_432).
Local Strategy expand [n2r_433].
Definition n2st_433 : acs := StartupHSMach.HSM.hole_st n2r_433 n2st_432.
Local Strategy expand [n2st_433].
Definition n2q_433 : plan := StartupHSMach.HSM.rest 1 n2q_432.
Local Strategy expand [n2q_433].
Lemma n2pc433 : n2r_433 = CErr 4 (PHandoff HZ) n2st_433.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_433)). Qed.
Lemma n2ln433 : StartupHSMach.HSM.lin 1 n2q_432 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e433 : CK 2567 n2st_432 n2q_432 = CK 2566 n2st_433 n2q_433.
Proof. pose proof n2pc433 as H0. unfold n2r_433 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2566 2567 None n2st_432 n2q_432 n2st_433 hz2 n2ln433 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_432) with n2q_433 in H. exact H. Qed.
Definition n2r_434 : cres := CK 2566 n2st_433 (StartupHSMach.HSM.cutl HZ 1 n2q_433).
Local Strategy expand [n2r_434].
Definition n2st_434 : acs := StartupHSMach.HSM.hole_st n2r_434 n2st_433.
Local Strategy expand [n2st_434].
Definition n2q_434 : plan := StartupHSMach.HSM.rest 1 n2q_433.
Local Strategy expand [n2q_434].
Lemma n2pc434 : n2r_434 = CErr 4 (PHandoff HZ) n2st_434.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_434)). Qed.
Lemma n2ln434 : StartupHSMach.HSM.lin 1 n2q_433 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e434 : CK 2566 n2st_433 n2q_433 = CK 2565 n2st_434 n2q_434.
Proof. pose proof n2pc434 as H0. unfold n2r_434 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2565 2566 None n2st_433 n2q_433 n2st_434 hz2 n2ln434 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_433) with n2q_434 in H. exact H. Qed.
Definition n2r_435 : cres := CK 2565 n2st_434 (StartupHSMach.HSM.cutl HZ 1 n2q_434).
Local Strategy expand [n2r_435].
Definition n2st_435 : acs := StartupHSMach.HSM.hole_st n2r_435 n2st_434.
Local Strategy expand [n2st_435].
Definition n2q_435 : plan := StartupHSMach.HSM.rest 1 n2q_434.
Local Strategy expand [n2q_435].
Lemma n2pc435 : n2r_435 = CErr 4 (PHandoff HZ) n2st_435.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_435)). Qed.
Lemma n2ln435 : StartupHSMach.HSM.lin 1 n2q_434 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e435 : CK 2565 n2st_434 n2q_434 = CK 2564 n2st_435 n2q_435.
Proof. pose proof n2pc435 as H0. unfold n2r_435 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2564 2565 None n2st_434 n2q_434 n2st_435 hz2 n2ln435 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_434) with n2q_435 in H. exact H. Qed.
Definition n2r_436 : cres := CK 2564 n2st_435 (StartupHSMach.HSM.cutl HZ 1 n2q_435).
Local Strategy expand [n2r_436].
Definition n2st_436 : acs := StartupHSMach.HSM.hole_st n2r_436 n2st_435.
Local Strategy expand [n2st_436].
Definition n2q_436 : plan := StartupHSMach.HSM.rest 1 n2q_435.
Local Strategy expand [n2q_436].
Lemma n2pc436 : n2r_436 = CErr 4 (PHandoff HZ) n2st_436.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_436)). Qed.
Lemma n2ln436 : StartupHSMach.HSM.lin 1 n2q_435 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e436 : CK 2564 n2st_435 n2q_435 = CK 2563 n2st_436 n2q_436.
Proof. pose proof n2pc436 as H0. unfold n2r_436 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2563 2564 None n2st_435 n2q_435 n2st_436 hz2 n2ln436 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_435) with n2q_436 in H. exact H. Qed.
Definition n2r_437 : cres := CK 2563 n2st_436 (StartupHSMach.HSM.cutl HZ 1 n2q_436).
Local Strategy expand [n2r_437].
Definition n2st_437 : acs := StartupHSMach.HSM.hole_st n2r_437 n2st_436.
Local Strategy expand [n2st_437].
Definition n2q_437 : plan := StartupHSMach.HSM.rest 1 n2q_436.
Local Strategy expand [n2q_437].
Lemma n2pc437 : n2r_437 = CErr 4 (PHandoff HZ) n2st_437.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_437)). Qed.
Lemma n2ln437 : StartupHSMach.HSM.lin 1 n2q_436 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e437 : CK 2563 n2st_436 n2q_436 = CK 2562 n2st_437 n2q_437.
Proof. pose proof n2pc437 as H0. unfold n2r_437 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2562 2563 None n2st_436 n2q_436 n2st_437 hz2 n2ln437 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_436) with n2q_437 in H. exact H. Qed.
Definition n2r_438 : cres := CK 2562 n2st_437 (StartupHSMach.HSM.cutl HZ 1 n2q_437).
Local Strategy expand [n2r_438].
Definition n2st_438 : acs := StartupHSMach.HSM.hole_st n2r_438 n2st_437.
Local Strategy expand [n2st_438].
Definition n2q_438 : plan := StartupHSMach.HSM.rest 1 n2q_437.
Local Strategy expand [n2q_438].
Lemma n2pc438 : n2r_438 = CErr 4 (PHandoff HZ) n2st_438.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_438)). Qed.
Lemma n2ln438 : StartupHSMach.HSM.lin 1 n2q_437 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e438 : CK 2562 n2st_437 n2q_437 = CK 2561 n2st_438 n2q_438.
Proof. pose proof n2pc438 as H0. unfold n2r_438 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2561 2562 None n2st_437 n2q_437 n2st_438 hz2 n2ln438 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_437) with n2q_438 in H. exact H. Qed.
Definition n2r_439 : cres := CK 2561 n2st_438 (StartupHSMach.HSM.cutl HZ 1 n2q_438).
Local Strategy expand [n2r_439].
Definition n2st_439 : acs := StartupHSMach.HSM.hole_st n2r_439 n2st_438.
Local Strategy expand [n2st_439].
Definition n2q_439 : plan := StartupHSMach.HSM.rest 1 n2q_438.
Local Strategy expand [n2q_439].
Lemma n2pc439 : n2r_439 = CErr 4 (PHandoff HZ) n2st_439.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_439)). Qed.
Lemma n2ln439 : StartupHSMach.HSM.lin 1 n2q_438 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e439 : CK 2561 n2st_438 n2q_438 = CK 2560 n2st_439 n2q_439.
Proof. pose proof n2pc439 as H0. unfold n2r_439 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2560 2561 None n2st_438 n2q_438 n2st_439 hz2 n2ln439 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_438) with n2q_439 in H. exact H. Qed.
Definition n2r_440 : cres := CK 2560 n2st_439 (StartupHSMach.HSM.cutl HZ 1 n2q_439).
Local Strategy expand [n2r_440].
Definition n2st_440 : acs := StartupHSMach.HSM.hole_st n2r_440 n2st_439.
Local Strategy expand [n2st_440].
Definition n2q_440 : plan := StartupHSMach.HSM.rest 1 n2q_439.
Local Strategy expand [n2q_440].
Lemma n2pc440 : n2r_440 = CErr 4 (PHandoff HZ) n2st_440.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_440)). Qed.
Lemma n2ln440 : StartupHSMach.HSM.lin 1 n2q_439 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e440 : CK 2560 n2st_439 n2q_439 = CK 2559 n2st_440 n2q_440.
Proof. pose proof n2pc440 as H0. unfold n2r_440 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2559 2560 None n2st_439 n2q_439 n2st_440 hz2 n2ln440 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_439) with n2q_440 in H. exact H. Qed.
Definition n2r_441 : cres := CK 2559 n2st_440 (StartupHSMach.HSM.cutl HZ 1 n2q_440).
Local Strategy expand [n2r_441].
Definition n2st_441 : acs := StartupHSMach.HSM.hole_st n2r_441 n2st_440.
Local Strategy expand [n2st_441].
Definition n2q_441 : plan := StartupHSMach.HSM.rest 1 n2q_440.
Local Strategy expand [n2q_441].
Lemma n2pc441 : n2r_441 = CErr 4 (PHandoff HZ) n2st_441.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_441)). Qed.
Lemma n2ln441 : StartupHSMach.HSM.lin 1 n2q_440 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e441 : CK 2559 n2st_440 n2q_440 = CK 2558 n2st_441 n2q_441.
Proof. pose proof n2pc441 as H0. unfold n2r_441 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2558 2559 None n2st_440 n2q_440 n2st_441 hz2 n2ln441 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_440) with n2q_441 in H. exact H. Qed.
Definition n2r_442 : cres := CK 2558 n2st_441 (StartupHSMach.HSM.cutl HZ 1 n2q_441).
Local Strategy expand [n2r_442].
Definition n2st_442 : acs := StartupHSMach.HSM.hole_st n2r_442 n2st_441.
Local Strategy expand [n2st_442].
Definition n2q_442 : plan := StartupHSMach.HSM.rest 1 n2q_441.
Local Strategy expand [n2q_442].
Lemma n2pc442 : n2r_442 = CErr 4 (PHandoff HZ) n2st_442.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_442)). Qed.
Lemma n2ln442 : StartupHSMach.HSM.lin 1 n2q_441 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e442 : CK 2558 n2st_441 n2q_441 = CK 2557 n2st_442 n2q_442.
Proof. pose proof n2pc442 as H0. unfold n2r_442 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2557 2558 None n2st_441 n2q_441 n2st_442 hz2 n2ln442 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_441) with n2q_442 in H. exact H. Qed.
Definition n2r_443 : cres := CK 2557 n2st_442 (StartupHSMach.HSM.cutl HZ 1 n2q_442).
Local Strategy expand [n2r_443].
Definition n2st_443 : acs := StartupHSMach.HSM.hole_st n2r_443 n2st_442.
Local Strategy expand [n2st_443].
Definition n2q_443 : plan := StartupHSMach.HSM.rest 1 n2q_442.
Local Strategy expand [n2q_443].
Lemma n2pc443 : n2r_443 = CErr 4 (PHandoff HZ) n2st_443.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_443)). Qed.
Lemma n2ln443 : StartupHSMach.HSM.lin 1 n2q_442 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e443 : CK 2557 n2st_442 n2q_442 = CK 2556 n2st_443 n2q_443.
Proof. pose proof n2pc443 as H0. unfold n2r_443 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2556 2557 None n2st_442 n2q_442 n2st_443 hz2 n2ln443 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_442) with n2q_443 in H. exact H. Qed.
Definition n2r_444 : cres := CK 2556 n2st_443 (StartupHSMach.HSM.cutl HZ 1 n2q_443).
Local Strategy expand [n2r_444].
Definition n2st_444 : acs := StartupHSMach.HSM.hole_st n2r_444 n2st_443.
Local Strategy expand [n2st_444].
Definition n2q_444 : plan := StartupHSMach.HSM.rest 1 n2q_443.
Local Strategy expand [n2q_444].
Lemma n2pc444 : n2r_444 = CErr 4 (PHandoff HZ) n2st_444.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_444)). Qed.
Lemma n2ln444 : StartupHSMach.HSM.lin 1 n2q_443 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e444 : CK 2556 n2st_443 n2q_443 = CK 2555 n2st_444 n2q_444.
Proof. pose proof n2pc444 as H0. unfold n2r_444 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2555 2556 None n2st_443 n2q_443 n2st_444 hz2 n2ln444 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_443) with n2q_444 in H. exact H. Qed.
Definition n2r_445 : cres := CK 2555 n2st_444 (StartupHSMach.HSM.cutl HZ 1 n2q_444).
Local Strategy expand [n2r_445].
Definition n2st_445 : acs := StartupHSMach.HSM.hole_st n2r_445 n2st_444.
Local Strategy expand [n2st_445].
Definition n2q_445 : plan := StartupHSMach.HSM.rest 1 n2q_444.
Local Strategy expand [n2q_445].
Lemma n2pc445 : n2r_445 = CErr 4 (PHandoff HZ) n2st_445.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_445)). Qed.
Lemma n2ln445 : StartupHSMach.HSM.lin 1 n2q_444 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e445 : CK 2555 n2st_444 n2q_444 = CK 2554 n2st_445 n2q_445.
Proof. pose proof n2pc445 as H0. unfold n2r_445 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2554 2555 None n2st_444 n2q_444 n2st_445 hz2 n2ln445 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_444) with n2q_445 in H. exact H. Qed.
Definition n2r_446 : cres := CK 2554 n2st_445 (StartupHSMach.HSM.cutl HZ 1 n2q_445).
Local Strategy expand [n2r_446].
Definition n2st_446 : acs := StartupHSMach.HSM.hole_st n2r_446 n2st_445.
Local Strategy expand [n2st_446].
Definition n2q_446 : plan := StartupHSMach.HSM.rest 1 n2q_445.
Local Strategy expand [n2q_446].
Lemma n2pc446 : n2r_446 = CErr 4 (PHandoff HZ) n2st_446.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_446)). Qed.
Lemma n2ln446 : StartupHSMach.HSM.lin 1 n2q_445 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e446 : CK 2554 n2st_445 n2q_445 = CK 2553 n2st_446 n2q_446.
Proof. pose proof n2pc446 as H0. unfold n2r_446 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2553 2554 None n2st_445 n2q_445 n2st_446 hz2 n2ln446 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_445) with n2q_446 in H. exact H. Qed.
Definition n2r_447 : cres := CK 2553 n2st_446 (StartupHSMach.HSM.cutl HZ 1 n2q_446).
Local Strategy expand [n2r_447].
Definition n2st_447 : acs := StartupHSMach.HSM.hole_st n2r_447 n2st_446.
Local Strategy expand [n2st_447].
Definition n2q_447 : plan := StartupHSMach.HSM.rest 1 n2q_446.
Local Strategy expand [n2q_447].
Lemma n2pc447 : n2r_447 = CErr 4 (PHandoff HZ) n2st_447.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_447)). Qed.
Lemma n2ln447 : StartupHSMach.HSM.lin 1 n2q_446 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e447 : CK 2553 n2st_446 n2q_446 = CK 2552 n2st_447 n2q_447.
Proof. pose proof n2pc447 as H0. unfold n2r_447 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2552 2553 None n2st_446 n2q_446 n2st_447 hz2 n2ln447 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_446) with n2q_447 in H. exact H. Qed.
Definition n2r_448 : cres := CK 2552 n2st_447 (StartupHSMach.HSM.cutl HZ 1 n2q_447).
Local Strategy expand [n2r_448].
Definition n2st_448 : acs := StartupHSMach.HSM.hole_st n2r_448 n2st_447.
Local Strategy expand [n2st_448].
Definition n2q_448 : plan := StartupHSMach.HSM.rest 1 n2q_447.
Local Strategy expand [n2q_448].
Lemma n2pc448 : n2r_448 = CErr 4 (PHandoff HZ) n2st_448.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_448)). Qed.
Lemma n2ln448 : StartupHSMach.HSM.lin 1 n2q_447 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e448 : CK 2552 n2st_447 n2q_447 = CK 2551 n2st_448 n2q_448.
Proof. pose proof n2pc448 as H0. unfold n2r_448 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2551 2552 None n2st_447 n2q_447 n2st_448 hz2 n2ln448 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_447) with n2q_448 in H. exact H. Qed.
Definition n2r_449 : cres := CK 2551 n2st_448 (StartupHSMach.HSM.cutl HZ 1 n2q_448).
Local Strategy expand [n2r_449].
Definition n2st_449 : acs := StartupHSMach.HSM.hole_st n2r_449 n2st_448.
Local Strategy expand [n2st_449].
Definition n2q_449 : plan := StartupHSMach.HSM.rest 1 n2q_448.
Local Strategy expand [n2q_449].
Lemma n2pc449 : n2r_449 = CErr 4 (PHandoff HZ) n2st_449.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_449)). Qed.
Lemma n2ln449 : StartupHSMach.HSM.lin 1 n2q_448 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e449 : CK 2551 n2st_448 n2q_448 = CK 2550 n2st_449 n2q_449.
Proof. pose proof n2pc449 as H0. unfold n2r_449 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2550 2551 None n2st_448 n2q_448 n2st_449 hz2 n2ln449 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_448) with n2q_449 in H. exact H. Qed.
Definition n2r_450 : cres := CK 2550 n2st_449 (StartupHSMach.HSM.cutl HZ 1 n2q_449).
Local Strategy expand [n2r_450].
Definition n2st_450 : acs := StartupHSMach.HSM.hole_st n2r_450 n2st_449.
Local Strategy expand [n2st_450].
Definition n2q_450 : plan := StartupHSMach.HSM.rest 1 n2q_449.
Local Strategy expand [n2q_450].
Lemma n2pc450 : n2r_450 = CErr 4 (PHandoff HZ) n2st_450.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_450)). Qed.
Lemma n2ln450 : StartupHSMach.HSM.lin 1 n2q_449 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e450 : CK 2550 n2st_449 n2q_449 = CK 2549 n2st_450 n2q_450.
Proof. pose proof n2pc450 as H0. unfold n2r_450 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2549 2550 None n2st_449 n2q_449 n2st_450 hz2 n2ln450 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_449) with n2q_450 in H. exact H. Qed.
Definition n2r_451 : cres := CK 2549 n2st_450 (StartupHSMach.HSM.cutl HZ 1 n2q_450).
Local Strategy expand [n2r_451].
Definition n2st_451 : acs := StartupHSMach.HSM.hole_st n2r_451 n2st_450.
Local Strategy expand [n2st_451].
Definition n2q_451 : plan := StartupHSMach.HSM.rest 1 n2q_450.
Local Strategy expand [n2q_451].
Lemma n2pc451 : n2r_451 = CErr 4 (PHandoff HZ) n2st_451.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_451)). Qed.
Lemma n2ln451 : StartupHSMach.HSM.lin 1 n2q_450 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e451 : CK 2549 n2st_450 n2q_450 = CK 2548 n2st_451 n2q_451.
Proof. pose proof n2pc451 as H0. unfold n2r_451 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2548 2549 None n2st_450 n2q_450 n2st_451 hz2 n2ln451 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_450) with n2q_451 in H. exact H. Qed.
Definition n2r_452 : cres := CK 2548 n2st_451 (StartupHSMach.HSM.cutl HZ 1 n2q_451).
Local Strategy expand [n2r_452].
Definition n2st_452 : acs := StartupHSMach.HSM.hole_st n2r_452 n2st_451.
Local Strategy expand [n2st_452].
Definition n2q_452 : plan := StartupHSMach.HSM.rest 1 n2q_451.
Local Strategy expand [n2q_452].
Lemma n2pc452 : n2r_452 = CErr 4 (PHandoff HZ) n2st_452.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_452)). Qed.
Lemma n2ln452 : StartupHSMach.HSM.lin 1 n2q_451 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e452 : CK 2548 n2st_451 n2q_451 = CK 2547 n2st_452 n2q_452.
Proof. pose proof n2pc452 as H0. unfold n2r_452 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2547 2548 None n2st_451 n2q_451 n2st_452 hz2 n2ln452 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_451) with n2q_452 in H. exact H. Qed.
Definition n2r_453 : cres := CK 2547 n2st_452 (StartupHSMach.HSM.cutl HZ 1 n2q_452).
Local Strategy expand [n2r_453].
Definition n2st_453 : acs := StartupHSMach.HSM.hole_st n2r_453 n2st_452.
Local Strategy expand [n2st_453].
Definition n2q_453 : plan := StartupHSMach.HSM.rest 1 n2q_452.
Local Strategy expand [n2q_453].
Lemma n2pc453 : n2r_453 = CErr 4 (PHandoff HZ) n2st_453.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_453)). Qed.
Lemma n2ln453 : StartupHSMach.HSM.lin 1 n2q_452 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e453 : CK 2547 n2st_452 n2q_452 = CK 2546 n2st_453 n2q_453.
Proof. pose proof n2pc453 as H0. unfold n2r_453 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2546 2547 None n2st_452 n2q_452 n2st_453 hz2 n2ln453 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_452) with n2q_453 in H. exact H. Qed.
Definition n2r_454 : cres := CK 2546 n2st_453 (StartupHSMach.HSM.cutl HZ 1 n2q_453).
Local Strategy expand [n2r_454].
Definition n2st_454 : acs := StartupHSMach.HSM.hole_st n2r_454 n2st_453.
Local Strategy expand [n2st_454].
Definition n2q_454 : plan := StartupHSMach.HSM.rest 1 n2q_453.
Local Strategy expand [n2q_454].
Lemma n2pc454 : n2r_454 = CErr 4 (PHandoff HZ) n2st_454.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_454)). Qed.
Lemma n2ln454 : StartupHSMach.HSM.lin 1 n2q_453 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e454 : CK 2546 n2st_453 n2q_453 = CK 2545 n2st_454 n2q_454.
Proof. pose proof n2pc454 as H0. unfold n2r_454 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2545 2546 None n2st_453 n2q_453 n2st_454 hz2 n2ln454 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_453) with n2q_454 in H. exact H. Qed.
Definition n2r_455 : cres := CK 2545 n2st_454 (StartupHSMach.HSM.cutl HZ 1 n2q_454).
Local Strategy expand [n2r_455].
Definition n2st_455 : acs := StartupHSMach.HSM.hole_st n2r_455 n2st_454.
Local Strategy expand [n2st_455].
Definition n2q_455 : plan := StartupHSMach.HSM.rest 1 n2q_454.
Local Strategy expand [n2q_455].
Lemma n2pc455 : n2r_455 = CErr 4 (PHandoff HZ) n2st_455.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_455)). Qed.
Lemma n2ln455 : StartupHSMach.HSM.lin 1 n2q_454 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e455 : CK 2545 n2st_454 n2q_454 = CK 2544 n2st_455 n2q_455.
Proof. pose proof n2pc455 as H0. unfold n2r_455 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2544 2545 None n2st_454 n2q_454 n2st_455 hz2 n2ln455 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_454) with n2q_455 in H. exact H. Qed.
Definition n2r_456 : cres := CK 2544 n2st_455 (StartupHSMach.HSM.cutl HZ 1 n2q_455).
Local Strategy expand [n2r_456].
Definition n2st_456 : acs := StartupHSMach.HSM.hole_st n2r_456 n2st_455.
Local Strategy expand [n2st_456].
Definition n2q_456 : plan := StartupHSMach.HSM.rest 1 n2q_455.
Local Strategy expand [n2q_456].
Lemma n2pc456 : n2r_456 = CErr 4 (PHandoff HZ) n2st_456.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_456)). Qed.
Lemma n2ln456 : StartupHSMach.HSM.lin 1 n2q_455 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e456 : CK 2544 n2st_455 n2q_455 = CK 2543 n2st_456 n2q_456.
Proof. pose proof n2pc456 as H0. unfold n2r_456 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2543 2544 None n2st_455 n2q_455 n2st_456 hz2 n2ln456 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_455) with n2q_456 in H. exact H. Qed.
Definition n2r_457 : cres := CK 2543 n2st_456 (StartupHSMach.HSM.cutl HZ 1 n2q_456).
Local Strategy expand [n2r_457].
Definition n2st_457 : acs := StartupHSMach.HSM.hole_st n2r_457 n2st_456.
Local Strategy expand [n2st_457].
Definition n2q_457 : plan := StartupHSMach.HSM.rest 1 n2q_456.
Local Strategy expand [n2q_457].
Lemma n2pc457 : n2r_457 = CErr 4 (PHandoff HZ) n2st_457.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_457)). Qed.
Lemma n2ln457 : StartupHSMach.HSM.lin 1 n2q_456 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e457 : CK 2543 n2st_456 n2q_456 = CK 2542 n2st_457 n2q_457.
Proof. pose proof n2pc457 as H0. unfold n2r_457 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2542 2543 None n2st_456 n2q_456 n2st_457 hz2 n2ln457 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_456) with n2q_457 in H. exact H. Qed.
Definition n2r_458 : cres := CK 2542 n2st_457 (StartupHSMach.HSM.cutl HZ 1 n2q_457).
Local Strategy expand [n2r_458].
Definition n2st_458 : acs := StartupHSMach.HSM.hole_st n2r_458 n2st_457.
Local Strategy expand [n2st_458].
Definition n2q_458 : plan := StartupHSMach.HSM.rest 1 n2q_457.
Local Strategy expand [n2q_458].
Lemma n2pc458 : n2r_458 = CErr 4 (PHandoff HZ) n2st_458.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_458)). Qed.
Lemma n2ln458 : StartupHSMach.HSM.lin 1 n2q_457 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e458 : CK 2542 n2st_457 n2q_457 = CK 2541 n2st_458 n2q_458.
Proof. pose proof n2pc458 as H0. unfold n2r_458 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2541 2542 None n2st_457 n2q_457 n2st_458 hz2 n2ln458 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_457) with n2q_458 in H. exact H. Qed.
Definition n2r_459 : cres := CK 2541 n2st_458 (StartupHSMach.HSM.cutl HZ 1 n2q_458).
Local Strategy expand [n2r_459].
Definition n2st_459 : acs := StartupHSMach.HSM.hole_st n2r_459 n2st_458.
Local Strategy expand [n2st_459].
Definition n2q_459 : plan := StartupHSMach.HSM.rest 1 n2q_458.
Local Strategy expand [n2q_459].
Lemma n2pc459 : n2r_459 = CErr 4 (PHandoff HZ) n2st_459.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_459)). Qed.
Lemma n2ln459 : StartupHSMach.HSM.lin 1 n2q_458 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e459 : CK 2541 n2st_458 n2q_458 = CK 2540 n2st_459 n2q_459.
Proof. pose proof n2pc459 as H0. unfold n2r_459 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2540 2541 None n2st_458 n2q_458 n2st_459 hz2 n2ln459 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_458) with n2q_459 in H. exact H. Qed.
Definition n2r_460 : cres := CK 2540 n2st_459 (StartupHSMach.HSM.cutl HZ 1 n2q_459).
Local Strategy expand [n2r_460].
Definition n2st_460 : acs := StartupHSMach.HSM.hole_st n2r_460 n2st_459.
Local Strategy expand [n2st_460].
Definition n2q_460 : plan := StartupHSMach.HSM.rest 1 n2q_459.
Local Strategy expand [n2q_460].
Lemma n2pc460 : n2r_460 = CErr 4 (PHandoff HZ) n2st_460.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_460)). Qed.
Lemma n2ln460 : StartupHSMach.HSM.lin 1 n2q_459 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e460 : CK 2540 n2st_459 n2q_459 = CK 2539 n2st_460 n2q_460.
Proof. pose proof n2pc460 as H0. unfold n2r_460 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2539 2540 None n2st_459 n2q_459 n2st_460 hz2 n2ln460 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_459) with n2q_460 in H. exact H. Qed.
Definition n2r_461 : cres := CK 2539 n2st_460 (StartupHSMach.HSM.cutl HZ 1 n2q_460).
Local Strategy expand [n2r_461].
Definition n2st_461 : acs := StartupHSMach.HSM.hole_st n2r_461 n2st_460.
Local Strategy expand [n2st_461].
Definition n2q_461 : plan := StartupHSMach.HSM.rest 1 n2q_460.
Local Strategy expand [n2q_461].
Lemma n2pc461 : n2r_461 = CErr 4 (PHandoff HZ) n2st_461.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_461)). Qed.
Lemma n2ln461 : StartupHSMach.HSM.lin 1 n2q_460 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e461 : CK 2539 n2st_460 n2q_460 = CK 2538 n2st_461 n2q_461.
Proof. pose proof n2pc461 as H0. unfold n2r_461 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2538 2539 None n2st_460 n2q_460 n2st_461 hz2 n2ln461 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_460) with n2q_461 in H. exact H. Qed.
Definition n2r_462 : cres := CK 2538 n2st_461 (StartupHSMach.HSM.cutl HZ 1 n2q_461).
Local Strategy expand [n2r_462].
Definition n2st_462 : acs := StartupHSMach.HSM.hole_st n2r_462 n2st_461.
Local Strategy expand [n2st_462].
Definition n2q_462 : plan := StartupHSMach.HSM.rest 1 n2q_461.
Local Strategy expand [n2q_462].
Lemma n2pc462 : n2r_462 = CErr 4 (PHandoff HZ) n2st_462.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_462)). Qed.
Lemma n2ln462 : StartupHSMach.HSM.lin 1 n2q_461 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e462 : CK 2538 n2st_461 n2q_461 = CK 2537 n2st_462 n2q_462.
Proof. pose proof n2pc462 as H0. unfold n2r_462 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2537 2538 None n2st_461 n2q_461 n2st_462 hz2 n2ln462 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_461) with n2q_462 in H. exact H. Qed.
Definition n2r_463 : cres := CK 2537 n2st_462 (StartupHSMach.HSM.cutl HZ 1 n2q_462).
Local Strategy expand [n2r_463].
Definition n2st_463 : acs := StartupHSMach.HSM.hole_st n2r_463 n2st_462.
Local Strategy expand [n2st_463].
Definition n2q_463 : plan := StartupHSMach.HSM.rest 1 n2q_462.
Local Strategy expand [n2q_463].
Lemma n2pc463 : n2r_463 = CErr 4 (PHandoff HZ) n2st_463.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_463)). Qed.
Lemma n2ln463 : StartupHSMach.HSM.lin 1 n2q_462 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e463 : CK 2537 n2st_462 n2q_462 = CK 2536 n2st_463 n2q_463.
Proof. pose proof n2pc463 as H0. unfold n2r_463 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2536 2537 None n2st_462 n2q_462 n2st_463 hz2 n2ln463 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_462) with n2q_463 in H. exact H. Qed.
Definition n2r_464 : cres := CK 2536 n2st_463 (StartupHSMach.HSM.cutl HZ 1 n2q_463).
Local Strategy expand [n2r_464].
Definition n2st_464 : acs := StartupHSMach.HSM.hole_st n2r_464 n2st_463.
Local Strategy expand [n2st_464].
Definition n2q_464 : plan := StartupHSMach.HSM.rest 1 n2q_463.
Local Strategy expand [n2q_464].
Lemma n2pc464 : n2r_464 = CErr 4 (PHandoff HZ) n2st_464.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_464)). Qed.
Lemma n2ln464 : StartupHSMach.HSM.lin 1 n2q_463 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e464 : CK 2536 n2st_463 n2q_463 = CK 2535 n2st_464 n2q_464.
Proof. pose proof n2pc464 as H0. unfold n2r_464 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2535 2536 None n2st_463 n2q_463 n2st_464 hz2 n2ln464 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_463) with n2q_464 in H. exact H. Qed.
Definition n2r_465 : cres := CK 2535 n2st_464 (StartupHSMach.HSM.cutl HZ 1 n2q_464).
Local Strategy expand [n2r_465].
Definition n2st_465 : acs := StartupHSMach.HSM.hole_st n2r_465 n2st_464.
Local Strategy expand [n2st_465].
Definition n2q_465 : plan := StartupHSMach.HSM.rest 1 n2q_464.
Local Strategy expand [n2q_465].
Lemma n2pc465 : n2r_465 = CErr 4 (PHandoff HZ) n2st_465.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_465)). Qed.
Lemma n2ln465 : StartupHSMach.HSM.lin 1 n2q_464 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e465 : CK 2535 n2st_464 n2q_464 = CK 2534 n2st_465 n2q_465.
Proof. pose proof n2pc465 as H0. unfold n2r_465 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2534 2535 None n2st_464 n2q_464 n2st_465 hz2 n2ln465 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_464) with n2q_465 in H. exact H. Qed.
Definition n2r_466 : cres := CK 2534 n2st_465 (StartupHSMach.HSM.cutl HZ 1 n2q_465).
Local Strategy expand [n2r_466].
Definition n2st_466 : acs := StartupHSMach.HSM.hole_st n2r_466 n2st_465.
Local Strategy expand [n2st_466].
Definition n2q_466 : plan := StartupHSMach.HSM.rest 1 n2q_465.
Local Strategy expand [n2q_466].
Lemma n2pc466 : n2r_466 = CErr 4 (PHandoff HZ) n2st_466.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_466)). Qed.
Lemma n2ln466 : StartupHSMach.HSM.lin 1 n2q_465 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e466 : CK 2534 n2st_465 n2q_465 = CK 2533 n2st_466 n2q_466.
Proof. pose proof n2pc466 as H0. unfold n2r_466 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2533 2534 None n2st_465 n2q_465 n2st_466 hz2 n2ln466 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_465) with n2q_466 in H. exact H. Qed.
Definition n2xz_3 : acs := Eval vm_compute in StartupHSMach.HSM.kn_set_exact n2st_466 [].
Definition n2xk_3_0 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_466) 0 8 (length (kn n2st_466)).
Definition n2xk_3_1 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_466) 1 8 (length (kn n2st_466)).
Definition n2xk_3_2 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_466) 2 8 (length (kn n2st_466)).
Definition n2xk_3_3 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_466) 3 8 (length (kn n2st_466)).
Definition n2xk_3_4 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_466) 4 8 (length (kn n2st_466)).
Definition n2xk_3_5 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_466) 5 8 (length (kn n2st_466)).
Definition n2xk_3_6 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_466) 6 8 (length (kn n2st_466)).
Definition n2xk_3_7 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_466) 7 8 (length (kn n2st_466)).
Definition n2xs_3 : acs := StartupHSMach.HSM.kn_set_exact n2xz_3 (concat [n2xk_3_0; n2xk_3_1; n2xk_3_2; n2xk_3_3; n2xk_3_4; n2xk_3_5; n2xk_3_6; n2xk_3_7]).
Definition n2xq_3 : plan := Eval vm_compute in n2q_466.
Lemma n2xsE_3 : n2st_466 = n2xs_3.
Proof. vm_cast_no_check (@eq_refl acs n2xs_3). Qed.
Lemma n2xqE_3 : n2q_466 = n2xq_3.
Proof. vm_cast_no_check (@eq_refl plan n2xq_3). Qed.
Lemma n2xe_3 : CK 2533 n2st_466 n2q_466 = CK 2533 n2xs_3 n2xq_3.
Proof. exact (f_equal2 (fun s q => CK 2533 s q) n2xsE_3 n2xqE_3). Qed.
