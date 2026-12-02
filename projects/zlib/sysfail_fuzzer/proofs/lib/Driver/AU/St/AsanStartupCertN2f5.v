(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require AxSymExec3B.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import AsanPlanCore AsanPlan StartupPlan2Asan AsanHoleStates AsanHSChains.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require StartupHSMach StartupHSTab2_4 StartupHSRunCut AsanStartupCertNCm AsanStartupCertN2k.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require AsanStartupCertN2f1 AsanStartupCertN2f2 AsanStartupCertN2f3 AsanStartupCertN2f4.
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

Definition n2r_533 : cres := CK 2467 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanStartupCertN2f4.n2xs_4 (StartupHSMach.HSM.cutl HZ 1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanStartupCertN2f4.n2xq_4).
Local Strategy expand [n2r_533].
Definition n2st_533 : acs := StartupHSMach.HSM.hole_st n2r_533 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanStartupCertN2f4.n2xs_4.
Local Strategy expand [n2st_533].
Definition n2q_533 : plan := StartupHSMach.HSM.rest 1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanStartupCertN2f4.n2xq_4.
Local Strategy expand [n2q_533].
Lemma n2pc533 : n2r_533 = CErr 4 (PHandoff HZ) n2st_533.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_533)). Qed.
Lemma n2ln533 : StartupHSMach.HSM.lin 1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanStartupCertN2f4.n2xq_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e533 : CK 2467 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanStartupCertN2f4.n2xs_4 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanStartupCertN2f4.n2xq_4 = CK 2466 n2st_533 n2q_533.
Proof. pose proof n2pc533 as H0. unfold n2r_533 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2466 2467 None OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanStartupCertN2f4.n2xs_4 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanStartupCertN2f4.n2xq_4 n2st_533 hz2 n2ln533 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanStartupCertN2f4.n2xq_4) with n2q_533 in H. exact H. Qed.
Definition n2r_534 : cres := CK 2466 n2st_533 (StartupHSMach.HSM.cutl HZ 1 n2q_533).
Local Strategy expand [n2r_534].
Definition n2st_534 : acs := StartupHSMach.HSM.hole_st n2r_534 n2st_533.
Local Strategy expand [n2st_534].
Definition n2q_534 : plan := StartupHSMach.HSM.rest 1 n2q_533.
Local Strategy expand [n2q_534].
Lemma n2pc534 : n2r_534 = CErr 4 (PHandoff HZ) n2st_534.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_534)). Qed.
Lemma n2ln534 : StartupHSMach.HSM.lin 1 n2q_533 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e534 : CK 2466 n2st_533 n2q_533 = CK 2465 n2st_534 n2q_534.
Proof. pose proof n2pc534 as H0. unfold n2r_534 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2465 2466 None n2st_533 n2q_533 n2st_534 hz2 n2ln534 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_533) with n2q_534 in H. exact H. Qed.
Definition n2r_535 : cres := CK 2465 n2st_534 (StartupHSMach.HSM.cutl HZ 1 n2q_534).
Local Strategy expand [n2r_535].
Definition n2st_535 : acs := StartupHSMach.HSM.hole_st n2r_535 n2st_534.
Local Strategy expand [n2st_535].
Definition n2q_535 : plan := StartupHSMach.HSM.rest 1 n2q_534.
Local Strategy expand [n2q_535].
Lemma n2pc535 : n2r_535 = CErr 4 (PHandoff HZ) n2st_535.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_535)). Qed.
Lemma n2ln535 : StartupHSMach.HSM.lin 1 n2q_534 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e535 : CK 2465 n2st_534 n2q_534 = CK 2464 n2st_535 n2q_535.
Proof. pose proof n2pc535 as H0. unfold n2r_535 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2464 2465 None n2st_534 n2q_534 n2st_535 hz2 n2ln535 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_534) with n2q_535 in H. exact H. Qed.
Definition n2r_536 : cres := CK 2464 n2st_535 (StartupHSMach.HSM.cutl HZ 1 n2q_535).
Local Strategy expand [n2r_536].
Definition n2st_536 : acs := StartupHSMach.HSM.hole_st n2r_536 n2st_535.
Local Strategy expand [n2st_536].
Definition n2q_536 : plan := StartupHSMach.HSM.rest 1 n2q_535.
Local Strategy expand [n2q_536].
Lemma n2pc536 : n2r_536 = CErr 4 (PHandoff HZ) n2st_536.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_536)). Qed.
Lemma n2ln536 : StartupHSMach.HSM.lin 1 n2q_535 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e536 : CK 2464 n2st_535 n2q_535 = CK 2463 n2st_536 n2q_536.
Proof. pose proof n2pc536 as H0. unfold n2r_536 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2463 2464 None n2st_535 n2q_535 n2st_536 hz2 n2ln536 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_535) with n2q_536 in H. exact H. Qed.
Definition n2r_537 : cres := CK 2463 n2st_536 (StartupHSMach.HSM.cutl HZ 1 n2q_536).
Local Strategy expand [n2r_537].
Definition n2st_537 : acs := StartupHSMach.HSM.hole_st n2r_537 n2st_536.
Local Strategy expand [n2st_537].
Definition n2q_537 : plan := StartupHSMach.HSM.rest 1 n2q_536.
Local Strategy expand [n2q_537].
Lemma n2pc537 : n2r_537 = CErr 4 (PHandoff HZ) n2st_537.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_537)). Qed.
Lemma n2ln537 : StartupHSMach.HSM.lin 1 n2q_536 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e537 : CK 2463 n2st_536 n2q_536 = CK 2462 n2st_537 n2q_537.
Proof. pose proof n2pc537 as H0. unfold n2r_537 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2462 2463 None n2st_536 n2q_536 n2st_537 hz2 n2ln537 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_536) with n2q_537 in H. exact H. Qed.
Definition n2r_538 : cres := CK 2462 n2st_537 (StartupHSMach.HSM.cutl HZ 1 n2q_537).
Local Strategy expand [n2r_538].
Definition n2st_538 : acs := StartupHSMach.HSM.hole_st n2r_538 n2st_537.
Local Strategy expand [n2st_538].
Definition n2q_538 : plan := StartupHSMach.HSM.rest 1 n2q_537.
Local Strategy expand [n2q_538].
Lemma n2pc538 : n2r_538 = CErr 4 (PHandoff HZ) n2st_538.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_538)). Qed.
Lemma n2ln538 : StartupHSMach.HSM.lin 1 n2q_537 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e538 : CK 2462 n2st_537 n2q_537 = CK 2461 n2st_538 n2q_538.
Proof. pose proof n2pc538 as H0. unfold n2r_538 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2461 2462 None n2st_537 n2q_537 n2st_538 hz2 n2ln538 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_537) with n2q_538 in H. exact H. Qed.
Definition n2r_539 : cres := CK 2461 n2st_538 (StartupHSMach.HSM.cutl HZ 1 n2q_538).
Local Strategy expand [n2r_539].
Definition n2st_539 : acs := StartupHSMach.HSM.hole_st n2r_539 n2st_538.
Local Strategy expand [n2st_539].
Definition n2q_539 : plan := StartupHSMach.HSM.rest 1 n2q_538.
Local Strategy expand [n2q_539].
Lemma n2pc539 : n2r_539 = CErr 4 (PHandoff HZ) n2st_539.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_539)). Qed.
Lemma n2ln539 : StartupHSMach.HSM.lin 1 n2q_538 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e539 : CK 2461 n2st_538 n2q_538 = CK 2460 n2st_539 n2q_539.
Proof. pose proof n2pc539 as H0. unfold n2r_539 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2460 2461 None n2st_538 n2q_538 n2st_539 hz2 n2ln539 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_538) with n2q_539 in H. exact H. Qed.
Definition n2r_540 : cres := CK 2460 n2st_539 (StartupHSMach.HSM.cutl HZ 1 n2q_539).
Local Strategy expand [n2r_540].
Definition n2st_540 : acs := StartupHSMach.HSM.hole_st n2r_540 n2st_539.
Local Strategy expand [n2st_540].
Definition n2q_540 : plan := StartupHSMach.HSM.rest 1 n2q_539.
Local Strategy expand [n2q_540].
Lemma n2pc540 : n2r_540 = CErr 4 (PHandoff HZ) n2st_540.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_540)). Qed.
Lemma n2ln540 : StartupHSMach.HSM.lin 1 n2q_539 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e540 : CK 2460 n2st_539 n2q_539 = CK 2459 n2st_540 n2q_540.
Proof. pose proof n2pc540 as H0. unfold n2r_540 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2459 2460 None n2st_539 n2q_539 n2st_540 hz2 n2ln540 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_539) with n2q_540 in H. exact H. Qed.
Definition n2r_541 : cres := CK 2459 n2st_540 (StartupHSMach.HSM.cutl HZ 1 n2q_540).
Local Strategy expand [n2r_541].
Definition n2st_541 : acs := StartupHSMach.HSM.hole_st n2r_541 n2st_540.
Local Strategy expand [n2st_541].
Definition n2q_541 : plan := StartupHSMach.HSM.rest 1 n2q_540.
Local Strategy expand [n2q_541].
Lemma n2pc541 : n2r_541 = CErr 4 (PHandoff HZ) n2st_541.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_541)). Qed.
Lemma n2ln541 : StartupHSMach.HSM.lin 1 n2q_540 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e541 : CK 2459 n2st_540 n2q_540 = CK 2458 n2st_541 n2q_541.
Proof. pose proof n2pc541 as H0. unfold n2r_541 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2458 2459 None n2st_540 n2q_540 n2st_541 hz2 n2ln541 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_540) with n2q_541 in H. exact H. Qed.
Definition n2r_542 : cres := CK 2458 n2st_541 (StartupHSMach.HSM.cutl HZ 1 n2q_541).
Local Strategy expand [n2r_542].
Definition n2st_542 : acs := StartupHSMach.HSM.hole_st n2r_542 n2st_541.
Local Strategy expand [n2st_542].
Definition n2q_542 : plan := StartupHSMach.HSM.rest 1 n2q_541.
Local Strategy expand [n2q_542].
Lemma n2pc542 : n2r_542 = CErr 4 (PHandoff HZ) n2st_542.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_542)). Qed.
Lemma n2ln542 : StartupHSMach.HSM.lin 1 n2q_541 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e542 : CK 2458 n2st_541 n2q_541 = CK 2457 n2st_542 n2q_542.
Proof. pose proof n2pc542 as H0. unfold n2r_542 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2457 2458 None n2st_541 n2q_541 n2st_542 hz2 n2ln542 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_541) with n2q_542 in H. exact H. Qed.
Definition n2r_543 : cres := CK 2457 n2st_542 (StartupHSMach.HSM.cutl HZ 1 n2q_542).
Local Strategy expand [n2r_543].
Definition n2st_543 : acs := StartupHSMach.HSM.hole_st n2r_543 n2st_542.
Local Strategy expand [n2st_543].
Definition n2q_543 : plan := StartupHSMach.HSM.rest 1 n2q_542.
Local Strategy expand [n2q_543].
Lemma n2pc543 : n2r_543 = CErr 4 (PHandoff HZ) n2st_543.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_543)). Qed.
Lemma n2ln543 : StartupHSMach.HSM.lin 1 n2q_542 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e543 : CK 2457 n2st_542 n2q_542 = CK 2456 n2st_543 n2q_543.
Proof. pose proof n2pc543 as H0. unfold n2r_543 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2456 2457 None n2st_542 n2q_542 n2st_543 hz2 n2ln543 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_542) with n2q_543 in H. exact H. Qed.
Definition n2r_544 : cres := CK 2456 n2st_543 (StartupHSMach.HSM.cutl HZ 1 n2q_543).
Local Strategy expand [n2r_544].
Definition n2st_544 : acs := StartupHSMach.HSM.hole_st n2r_544 n2st_543.
Local Strategy expand [n2st_544].
Definition n2q_544 : plan := StartupHSMach.HSM.rest 1 n2q_543.
Local Strategy expand [n2q_544].
Lemma n2pc544 : n2r_544 = CErr 4 (PHandoff HZ) n2st_544.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_544)). Qed.
Lemma n2ln544 : StartupHSMach.HSM.lin 1 n2q_543 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e544 : CK 2456 n2st_543 n2q_543 = CK 2455 n2st_544 n2q_544.
Proof. pose proof n2pc544 as H0. unfold n2r_544 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2455 2456 None n2st_543 n2q_543 n2st_544 hz2 n2ln544 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_543) with n2q_544 in H. exact H. Qed.
Definition n2r_545 : cres := CK 2455 n2st_544 (StartupHSMach.HSM.cutl HZ 1 n2q_544).
Local Strategy expand [n2r_545].
Definition n2st_545 : acs := StartupHSMach.HSM.hole_st n2r_545 n2st_544.
Local Strategy expand [n2st_545].
Definition n2q_545 : plan := StartupHSMach.HSM.rest 1 n2q_544.
Local Strategy expand [n2q_545].
Lemma n2pc545 : n2r_545 = CErr 4 (PHandoff HZ) n2st_545.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_545)). Qed.
Lemma n2ln545 : StartupHSMach.HSM.lin 1 n2q_544 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e545 : CK 2455 n2st_544 n2q_544 = CK 2454 n2st_545 n2q_545.
Proof. pose proof n2pc545 as H0. unfold n2r_545 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2454 2455 None n2st_544 n2q_544 n2st_545 hz2 n2ln545 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_544) with n2q_545 in H. exact H. Qed.
Definition n2r_546 : cres := CK 2454 n2st_545 (StartupHSMach.HSM.cutl HZ 1 n2q_545).
Local Strategy expand [n2r_546].
Definition n2st_546 : acs := StartupHSMach.HSM.hole_st n2r_546 n2st_545.
Local Strategy expand [n2st_546].
Definition n2q_546 : plan := StartupHSMach.HSM.rest 1 n2q_545.
Local Strategy expand [n2q_546].
Lemma n2pc546 : n2r_546 = CErr 4 (PHandoff HZ) n2st_546.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_546)). Qed.
Lemma n2ln546 : StartupHSMach.HSM.lin 1 n2q_545 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e546 : CK 2454 n2st_545 n2q_545 = CK 2453 n2st_546 n2q_546.
Proof. pose proof n2pc546 as H0. unfold n2r_546 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2453 2454 None n2st_545 n2q_545 n2st_546 hz2 n2ln546 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_545) with n2q_546 in H. exact H. Qed.
Definition n2r_547 : cres := CK 2453 n2st_546 (StartupHSMach.HSM.cutl HZ 1 n2q_546).
Local Strategy expand [n2r_547].
Definition n2st_547 : acs := StartupHSMach.HSM.hole_st n2r_547 n2st_546.
Local Strategy expand [n2st_547].
Definition n2q_547 : plan := StartupHSMach.HSM.rest 1 n2q_546.
Local Strategy expand [n2q_547].
Lemma n2pc547 : n2r_547 = CErr 4 (PHandoff HZ) n2st_547.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_547)). Qed.
Lemma n2ln547 : StartupHSMach.HSM.lin 1 n2q_546 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e547 : CK 2453 n2st_546 n2q_546 = CK 2452 n2st_547 n2q_547.
Proof. pose proof n2pc547 as H0. unfold n2r_547 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2452 2453 None n2st_546 n2q_546 n2st_547 hz2 n2ln547 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_546) with n2q_547 in H. exact H. Qed.
Definition n2r_548 : cres := CK 2452 n2st_547 (StartupHSMach.HSM.cutl HZ 1 n2q_547).
Local Strategy expand [n2r_548].
Definition n2st_548 : acs := StartupHSMach.HSM.hole_st n2r_548 n2st_547.
Local Strategy expand [n2st_548].
Definition n2q_548 : plan := StartupHSMach.HSM.rest 1 n2q_547.
Local Strategy expand [n2q_548].
Lemma n2pc548 : n2r_548 = CErr 4 (PHandoff HZ) n2st_548.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_548)). Qed.
Lemma n2ln548 : StartupHSMach.HSM.lin 1 n2q_547 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e548 : CK 2452 n2st_547 n2q_547 = CK 2451 n2st_548 n2q_548.
Proof. pose proof n2pc548 as H0. unfold n2r_548 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2451 2452 None n2st_547 n2q_547 n2st_548 hz2 n2ln548 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_547) with n2q_548 in H. exact H. Qed.
Definition n2r_549 : cres := CK 2451 n2st_548 (StartupHSMach.HSM.cutl HZ 1 n2q_548).
Local Strategy expand [n2r_549].
Definition n2st_549 : acs := StartupHSMach.HSM.hole_st n2r_549 n2st_548.
Local Strategy expand [n2st_549].
Definition n2q_549 : plan := StartupHSMach.HSM.rest 1 n2q_548.
Local Strategy expand [n2q_549].
Lemma n2pc549 : n2r_549 = CErr 4 (PHandoff HZ) n2st_549.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_549)). Qed.
Lemma n2ln549 : StartupHSMach.HSM.lin 1 n2q_548 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e549 : CK 2451 n2st_548 n2q_548 = CK 2450 n2st_549 n2q_549.
Proof. pose proof n2pc549 as H0. unfold n2r_549 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2450 2451 None n2st_548 n2q_548 n2st_549 hz2 n2ln549 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_548) with n2q_549 in H. exact H. Qed.
Definition n2r_550 : cres := CK 2450 n2st_549 (StartupHSMach.HSM.cutl HZ 1 n2q_549).
Local Strategy expand [n2r_550].
Definition n2st_550 : acs := StartupHSMach.HSM.hole_st n2r_550 n2st_549.
Local Strategy expand [n2st_550].
Definition n2q_550 : plan := StartupHSMach.HSM.rest 1 n2q_549.
Local Strategy expand [n2q_550].
Lemma n2pc550 : n2r_550 = CErr 4 (PHandoff HZ) n2st_550.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_550)). Qed.
Lemma n2ln550 : StartupHSMach.HSM.lin 1 n2q_549 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e550 : CK 2450 n2st_549 n2q_549 = CK 2449 n2st_550 n2q_550.
Proof. pose proof n2pc550 as H0. unfold n2r_550 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2449 2450 None n2st_549 n2q_549 n2st_550 hz2 n2ln550 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_549) with n2q_550 in H. exact H. Qed.
Definition n2r_551 : cres := CK 2449 n2st_550 (StartupHSMach.HSM.cutl HZ 1 n2q_550).
Local Strategy expand [n2r_551].
Definition n2st_551 : acs := StartupHSMach.HSM.hole_st n2r_551 n2st_550.
Local Strategy expand [n2st_551].
Definition n2q_551 : plan := StartupHSMach.HSM.rest 1 n2q_550.
Local Strategy expand [n2q_551].
Lemma n2pc551 : n2r_551 = CErr 4 (PHandoff HZ) n2st_551.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_551)). Qed.
Lemma n2ln551 : StartupHSMach.HSM.lin 1 n2q_550 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e551 : CK 2449 n2st_550 n2q_550 = CK 2448 n2st_551 n2q_551.
Proof. pose proof n2pc551 as H0. unfold n2r_551 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2448 2449 None n2st_550 n2q_550 n2st_551 hz2 n2ln551 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_550) with n2q_551 in H. exact H. Qed.
Definition n2r_552 : cres := CK 2448 n2st_551 (StartupHSMach.HSM.cutl HZ 1 n2q_551).
Local Strategy expand [n2r_552].
Definition n2st_552 : acs := StartupHSMach.HSM.hole_st n2r_552 n2st_551.
Local Strategy expand [n2st_552].
Definition n2q_552 : plan := StartupHSMach.HSM.rest 1 n2q_551.
Local Strategy expand [n2q_552].
Lemma n2pc552 : n2r_552 = CErr 4 (PHandoff HZ) n2st_552.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_552)). Qed.
Lemma n2ln552 : StartupHSMach.HSM.lin 1 n2q_551 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e552 : CK 2448 n2st_551 n2q_551 = CK 2447 n2st_552 n2q_552.
Proof. pose proof n2pc552 as H0. unfold n2r_552 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2447 2448 None n2st_551 n2q_551 n2st_552 hz2 n2ln552 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_551) with n2q_552 in H. exact H. Qed.
Definition n2r_553 : cres := CK 2447 n2st_552 (StartupHSMach.HSM.cutl HZ 1 n2q_552).
Local Strategy expand [n2r_553].
Definition n2st_553 : acs := StartupHSMach.HSM.hole_st n2r_553 n2st_552.
Local Strategy expand [n2st_553].
Definition n2q_553 : plan := StartupHSMach.HSM.rest 1 n2q_552.
Local Strategy expand [n2q_553].
Lemma n2pc553 : n2r_553 = CErr 4 (PHandoff HZ) n2st_553.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_553)). Qed.
Lemma n2ln553 : StartupHSMach.HSM.lin 1 n2q_552 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e553 : CK 2447 n2st_552 n2q_552 = CK 2446 n2st_553 n2q_553.
Proof. pose proof n2pc553 as H0. unfold n2r_553 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2446 2447 None n2st_552 n2q_552 n2st_553 hz2 n2ln553 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_552) with n2q_553 in H. exact H. Qed.
Definition n2r_554 : cres := CK 2446 n2st_553 (StartupHSMach.HSM.cutl HZ 1 n2q_553).
Local Strategy expand [n2r_554].
Definition n2st_554 : acs := StartupHSMach.HSM.hole_st n2r_554 n2st_553.
Local Strategy expand [n2st_554].
Definition n2q_554 : plan := StartupHSMach.HSM.rest 1 n2q_553.
Local Strategy expand [n2q_554].
Lemma n2pc554 : n2r_554 = CErr 4 (PHandoff HZ) n2st_554.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_554)). Qed.
Lemma n2ln554 : StartupHSMach.HSM.lin 1 n2q_553 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e554 : CK 2446 n2st_553 n2q_553 = CK 2445 n2st_554 n2q_554.
Proof. pose proof n2pc554 as H0. unfold n2r_554 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2445 2446 None n2st_553 n2q_553 n2st_554 hz2 n2ln554 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_553) with n2q_554 in H. exact H. Qed.
Definition n2r_555 : cres := CK 2445 n2st_554 (StartupHSMach.HSM.cutl HZ 1 n2q_554).
Local Strategy expand [n2r_555].
Definition n2st_555 : acs := StartupHSMach.HSM.hole_st n2r_555 n2st_554.
Local Strategy expand [n2st_555].
Definition n2q_555 : plan := StartupHSMach.HSM.rest 1 n2q_554.
Local Strategy expand [n2q_555].
Lemma n2pc555 : n2r_555 = CErr 4 (PHandoff HZ) n2st_555.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_555)). Qed.
Lemma n2ln555 : StartupHSMach.HSM.lin 1 n2q_554 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e555 : CK 2445 n2st_554 n2q_554 = CK 2444 n2st_555 n2q_555.
Proof. pose proof n2pc555 as H0. unfold n2r_555 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2444 2445 None n2st_554 n2q_554 n2st_555 hz2 n2ln555 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_554) with n2q_555 in H. exact H. Qed.
Definition n2r_556 : cres := CK 2444 n2st_555 (StartupHSMach.HSM.cutl HZ 1 n2q_555).
Local Strategy expand [n2r_556].
Definition n2st_556 : acs := StartupHSMach.HSM.hole_st n2r_556 n2st_555.
Local Strategy expand [n2st_556].
Definition n2q_556 : plan := StartupHSMach.HSM.rest 1 n2q_555.
Local Strategy expand [n2q_556].
Lemma n2pc556 : n2r_556 = CErr 4 (PHandoff HZ) n2st_556.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_556)). Qed.
Lemma n2ln556 : StartupHSMach.HSM.lin 1 n2q_555 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e556 : CK 2444 n2st_555 n2q_555 = CK 2443 n2st_556 n2q_556.
Proof. pose proof n2pc556 as H0. unfold n2r_556 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2443 2444 None n2st_555 n2q_555 n2st_556 hz2 n2ln556 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_555) with n2q_556 in H. exact H. Qed.
Definition n2r_557 : cres := CK 2443 n2st_556 (StartupHSMach.HSM.cutl HZ 1 n2q_556).
Local Strategy expand [n2r_557].
Definition n2st_557 : acs := StartupHSMach.HSM.hole_st n2r_557 n2st_556.
Local Strategy expand [n2st_557].
Definition n2q_557 : plan := StartupHSMach.HSM.rest 1 n2q_556.
Local Strategy expand [n2q_557].
Lemma n2pc557 : n2r_557 = CErr 4 (PHandoff HZ) n2st_557.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_557)). Qed.
Lemma n2ln557 : StartupHSMach.HSM.lin 1 n2q_556 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e557 : CK 2443 n2st_556 n2q_556 = CK 2442 n2st_557 n2q_557.
Proof. pose proof n2pc557 as H0. unfold n2r_557 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2442 2443 None n2st_556 n2q_556 n2st_557 hz2 n2ln557 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_556) with n2q_557 in H. exact H. Qed.
Definition n2r_558 : cres := CK 2442 n2st_557 (StartupHSMach.HSM.cutl HZ 1 n2q_557).
Local Strategy expand [n2r_558].
Definition n2st_558 : acs := StartupHSMach.HSM.hole_st n2r_558 n2st_557.
Local Strategy expand [n2st_558].
Definition n2q_558 : plan := StartupHSMach.HSM.rest 1 n2q_557.
Local Strategy expand [n2q_558].
Lemma n2pc558 : n2r_558 = CErr 4 (PHandoff HZ) n2st_558.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_558)). Qed.
Lemma n2ln558 : StartupHSMach.HSM.lin 1 n2q_557 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e558 : CK 2442 n2st_557 n2q_557 = CK 2441 n2st_558 n2q_558.
Proof. pose proof n2pc558 as H0. unfold n2r_558 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2441 2442 None n2st_557 n2q_557 n2st_558 hz2 n2ln558 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_557) with n2q_558 in H. exact H. Qed.
Definition n2r_559 : cres := CK 2441 n2st_558 (StartupHSMach.HSM.cutl HZ 1 n2q_558).
Local Strategy expand [n2r_559].
Definition n2st_559 : acs := StartupHSMach.HSM.hole_st n2r_559 n2st_558.
Local Strategy expand [n2st_559].
Definition n2q_559 : plan := StartupHSMach.HSM.rest 1 n2q_558.
Local Strategy expand [n2q_559].
Lemma n2pc559 : n2r_559 = CErr 4 (PHandoff HZ) n2st_559.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_559)). Qed.
Lemma n2ln559 : StartupHSMach.HSM.lin 1 n2q_558 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e559 : CK 2441 n2st_558 n2q_558 = CK 2440 n2st_559 n2q_559.
Proof. pose proof n2pc559 as H0. unfold n2r_559 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2440 2441 None n2st_558 n2q_558 n2st_559 hz2 n2ln559 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_558) with n2q_559 in H. exact H. Qed.
Definition n2r_560 : cres := CK 2440 n2st_559 (StartupHSMach.HSM.cutl HZ 1 n2q_559).
Local Strategy expand [n2r_560].
Definition n2st_560 : acs := StartupHSMach.HSM.hole_st n2r_560 n2st_559.
Local Strategy expand [n2st_560].
Definition n2q_560 : plan := StartupHSMach.HSM.rest 1 n2q_559.
Local Strategy expand [n2q_560].
Lemma n2pc560 : n2r_560 = CErr 4 (PHandoff HZ) n2st_560.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_560)). Qed.
Lemma n2ln560 : StartupHSMach.HSM.lin 1 n2q_559 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e560 : CK 2440 n2st_559 n2q_559 = CK 2439 n2st_560 n2q_560.
Proof. pose proof n2pc560 as H0. unfold n2r_560 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2439 2440 None n2st_559 n2q_559 n2st_560 hz2 n2ln560 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_559) with n2q_560 in H. exact H. Qed.
Definition n2r_561 : cres := CK 2439 n2st_560 (StartupHSMach.HSM.cutl HZ 1 n2q_560).
Local Strategy expand [n2r_561].
Definition n2st_561 : acs := StartupHSMach.HSM.hole_st n2r_561 n2st_560.
Local Strategy expand [n2st_561].
Definition n2q_561 : plan := StartupHSMach.HSM.rest 1 n2q_560.
Local Strategy expand [n2q_561].
Lemma n2pc561 : n2r_561 = CErr 4 (PHandoff HZ) n2st_561.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_561)). Qed.
Lemma n2ln561 : StartupHSMach.HSM.lin 1 n2q_560 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e561 : CK 2439 n2st_560 n2q_560 = CK 2438 n2st_561 n2q_561.
Proof. pose proof n2pc561 as H0. unfold n2r_561 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2438 2439 None n2st_560 n2q_560 n2st_561 hz2 n2ln561 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_560) with n2q_561 in H. exact H. Qed.
Definition n2r_562 : cres := CK 2438 n2st_561 (StartupHSMach.HSM.cutl HZ 1 n2q_561).
Local Strategy expand [n2r_562].
Definition n2st_562 : acs := StartupHSMach.HSM.hole_st n2r_562 n2st_561.
Local Strategy expand [n2st_562].
Definition n2q_562 : plan := StartupHSMach.HSM.rest 1 n2q_561.
Local Strategy expand [n2q_562].
Lemma n2pc562 : n2r_562 = CErr 4 (PHandoff HZ) n2st_562.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_562)). Qed.
Lemma n2ln562 : StartupHSMach.HSM.lin 1 n2q_561 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e562 : CK 2438 n2st_561 n2q_561 = CK 2437 n2st_562 n2q_562.
Proof. pose proof n2pc562 as H0. unfold n2r_562 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2437 2438 None n2st_561 n2q_561 n2st_562 hz2 n2ln562 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_561) with n2q_562 in H. exact H. Qed.
Definition n2r_563 : cres := CK 2437 n2st_562 (StartupHSMach.HSM.cutl HZ 1 n2q_562).
Local Strategy expand [n2r_563].
Definition n2st_563 : acs := StartupHSMach.HSM.hole_st n2r_563 n2st_562.
Local Strategy expand [n2st_563].
Definition n2q_563 : plan := StartupHSMach.HSM.rest 1 n2q_562.
Local Strategy expand [n2q_563].
Lemma n2pc563 : n2r_563 = CErr 4 (PHandoff HZ) n2st_563.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_563)). Qed.
Lemma n2ln563 : StartupHSMach.HSM.lin 1 n2q_562 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e563 : CK 2437 n2st_562 n2q_562 = CK 2436 n2st_563 n2q_563.
Proof. pose proof n2pc563 as H0. unfold n2r_563 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2436 2437 None n2st_562 n2q_562 n2st_563 hz2 n2ln563 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_562) with n2q_563 in H. exact H. Qed.
Definition n2r_564 : cres := CK 2436 n2st_563 (StartupHSMach.HSM.cutl HZ 1 n2q_563).
Local Strategy expand [n2r_564].
Definition n2st_564 : acs := StartupHSMach.HSM.hole_st n2r_564 n2st_563.
Local Strategy expand [n2st_564].
Definition n2q_564 : plan := StartupHSMach.HSM.rest 1 n2q_563.
Local Strategy expand [n2q_564].
Lemma n2pc564 : n2r_564 = CErr 4 (PHandoff HZ) n2st_564.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_564)). Qed.
Lemma n2ln564 : StartupHSMach.HSM.lin 1 n2q_563 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e564 : CK 2436 n2st_563 n2q_563 = CK 2435 n2st_564 n2q_564.
Proof. pose proof n2pc564 as H0. unfold n2r_564 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2435 2436 None n2st_563 n2q_563 n2st_564 hz2 n2ln564 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_563) with n2q_564 in H. exact H. Qed.
Definition n2r_565 : cres := CK 2435 n2st_564 (StartupHSMach.HSM.cutl HZ 1 n2q_564).
Local Strategy expand [n2r_565].
Definition n2st_565 : acs := StartupHSMach.HSM.hole_st n2r_565 n2st_564.
Local Strategy expand [n2st_565].
Definition n2q_565 : plan := StartupHSMach.HSM.rest 1 n2q_564.
Local Strategy expand [n2q_565].
Lemma n2pc565 : n2r_565 = CErr 4 (PHandoff HZ) n2st_565.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_565)). Qed.
Lemma n2ln565 : StartupHSMach.HSM.lin 1 n2q_564 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e565 : CK 2435 n2st_564 n2q_564 = CK 2434 n2st_565 n2q_565.
Proof. pose proof n2pc565 as H0. unfold n2r_565 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2434 2435 None n2st_564 n2q_564 n2st_565 hz2 n2ln565 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_564) with n2q_565 in H. exact H. Qed.
Definition n2r_566 : cres := CK 2434 n2st_565 (StartupHSMach.HSM.cutl HZ 1 n2q_565).
Local Strategy expand [n2r_566].
Definition n2st_566 : acs := StartupHSMach.HSM.hole_st n2r_566 n2st_565.
Local Strategy expand [n2st_566].
Definition n2q_566 : plan := StartupHSMach.HSM.rest 1 n2q_565.
Local Strategy expand [n2q_566].
Lemma n2pc566 : n2r_566 = CErr 4 (PHandoff HZ) n2st_566.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_566)). Qed.
Lemma n2ln566 : StartupHSMach.HSM.lin 1 n2q_565 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e566 : CK 2434 n2st_565 n2q_565 = CK 2433 n2st_566 n2q_566.
Proof. pose proof n2pc566 as H0. unfold n2r_566 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2433 2434 None n2st_565 n2q_565 n2st_566 hz2 n2ln566 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_565) with n2q_566 in H. exact H. Qed.
Definition n2r_567 : cres := CK 2433 n2st_566 (StartupHSMach.HSM.cutl HZ 1 n2q_566).
Local Strategy expand [n2r_567].
Definition n2st_567 : acs := StartupHSMach.HSM.hole_st n2r_567 n2st_566.
Local Strategy expand [n2st_567].
Definition n2q_567 : plan := StartupHSMach.HSM.rest 1 n2q_566.
Local Strategy expand [n2q_567].
Lemma n2pc567 : n2r_567 = CErr 4 (PHandoff HZ) n2st_567.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_567)). Qed.
Lemma n2ln567 : StartupHSMach.HSM.lin 1 n2q_566 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e567 : CK 2433 n2st_566 n2q_566 = CK 2432 n2st_567 n2q_567.
Proof. pose proof n2pc567 as H0. unfold n2r_567 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2432 2433 None n2st_566 n2q_566 n2st_567 hz2 n2ln567 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_566) with n2q_567 in H. exact H. Qed.
Definition n2r_568 : cres := CK 2432 n2st_567 (StartupHSMach.HSM.cutl HZ 1 n2q_567).
Local Strategy expand [n2r_568].
Definition n2st_568 : acs := StartupHSMach.HSM.hole_st n2r_568 n2st_567.
Local Strategy expand [n2st_568].
Definition n2q_568 : plan := StartupHSMach.HSM.rest 1 n2q_567.
Local Strategy expand [n2q_568].
Lemma n2pc568 : n2r_568 = CErr 4 (PHandoff HZ) n2st_568.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_568)). Qed.
Lemma n2ln568 : StartupHSMach.HSM.lin 1 n2q_567 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e568 : CK 2432 n2st_567 n2q_567 = CK 2431 n2st_568 n2q_568.
Proof. pose proof n2pc568 as H0. unfold n2r_568 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2431 2432 None n2st_567 n2q_567 n2st_568 hz2 n2ln568 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_567) with n2q_568 in H. exact H. Qed.
Definition n2r_569 : cres := CK 2431 n2st_568 (StartupHSMach.HSM.cutl HZ 1 n2q_568).
Local Strategy expand [n2r_569].
Definition n2st_569 : acs := StartupHSMach.HSM.hole_st n2r_569 n2st_568.
Local Strategy expand [n2st_569].
Definition n2q_569 : plan := StartupHSMach.HSM.rest 1 n2q_568.
Local Strategy expand [n2q_569].
Lemma n2pc569 : n2r_569 = CErr 4 (PHandoff HZ) n2st_569.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_569)). Qed.
Lemma n2ln569 : StartupHSMach.HSM.lin 1 n2q_568 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e569 : CK 2431 n2st_568 n2q_568 = CK 2430 n2st_569 n2q_569.
Proof. pose proof n2pc569 as H0. unfold n2r_569 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2430 2431 None n2st_568 n2q_568 n2st_569 hz2 n2ln569 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_568) with n2q_569 in H. exact H. Qed.
Definition n2r_570 : cres := CK 2430 n2st_569 (StartupHSMach.HSM.cutl HZ 1 n2q_569).
Local Strategy expand [n2r_570].
Definition n2st_570 : acs := StartupHSMach.HSM.hole_st n2r_570 n2st_569.
Local Strategy expand [n2st_570].
Definition n2q_570 : plan := StartupHSMach.HSM.rest 1 n2q_569.
Local Strategy expand [n2q_570].
Lemma n2pc570 : n2r_570 = CErr 4 (PHandoff HZ) n2st_570.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_570)). Qed.
Lemma n2ln570 : StartupHSMach.HSM.lin 1 n2q_569 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e570 : CK 2430 n2st_569 n2q_569 = CK 2429 n2st_570 n2q_570.
Proof. pose proof n2pc570 as H0. unfold n2r_570 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2429 2430 None n2st_569 n2q_569 n2st_570 hz2 n2ln570 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_569) with n2q_570 in H. exact H. Qed.
Definition n2r_571 : cres := CK 2429 n2st_570 (StartupHSMach.HSM.cutl HZ 1 n2q_570).
Local Strategy expand [n2r_571].
Definition n2st_571 : acs := StartupHSMach.HSM.hole_st n2r_571 n2st_570.
Local Strategy expand [n2st_571].
Definition n2q_571 : plan := StartupHSMach.HSM.rest 1 n2q_570.
Local Strategy expand [n2q_571].
Lemma n2pc571 : n2r_571 = CErr 4 (PHandoff HZ) n2st_571.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_571)). Qed.
Lemma n2ln571 : StartupHSMach.HSM.lin 1 n2q_570 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e571 : CK 2429 n2st_570 n2q_570 = CK 2428 n2st_571 n2q_571.
Proof. pose proof n2pc571 as H0. unfold n2r_571 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2428 2429 None n2st_570 n2q_570 n2st_571 hz2 n2ln571 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_570) with n2q_571 in H. exact H. Qed.
Definition n2r_572 : cres := CK 2428 n2st_571 (StartupHSMach.HSM.cutl HZ 1 n2q_571).
Local Strategy expand [n2r_572].
Definition n2st_572 : acs := StartupHSMach.HSM.hole_st n2r_572 n2st_571.
Local Strategy expand [n2st_572].
Definition n2q_572 : plan := StartupHSMach.HSM.rest 1 n2q_571.
Local Strategy expand [n2q_572].
Lemma n2pc572 : n2r_572 = CErr 4 (PHandoff HZ) n2st_572.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_572)). Qed.
Lemma n2ln572 : StartupHSMach.HSM.lin 1 n2q_571 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e572 : CK 2428 n2st_571 n2q_571 = CK 2427 n2st_572 n2q_572.
Proof. pose proof n2pc572 as H0. unfold n2r_572 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2427 2428 None n2st_571 n2q_571 n2st_572 hz2 n2ln572 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_571) with n2q_572 in H. exact H. Qed.
Definition n2r_573 : cres := CK 2427 n2st_572 (StartupHSMach.HSM.cutl HZ 1 n2q_572).
Local Strategy expand [n2r_573].
Definition n2st_573 : acs := StartupHSMach.HSM.hole_st n2r_573 n2st_572.
Local Strategy expand [n2st_573].
Definition n2q_573 : plan := StartupHSMach.HSM.rest 1 n2q_572.
Local Strategy expand [n2q_573].
Lemma n2pc573 : n2r_573 = CErr 4 (PHandoff HZ) n2st_573.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_573)). Qed.
Lemma n2ln573 : StartupHSMach.HSM.lin 1 n2q_572 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e573 : CK 2427 n2st_572 n2q_572 = CK 2426 n2st_573 n2q_573.
Proof. pose proof n2pc573 as H0. unfold n2r_573 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2426 2427 None n2st_572 n2q_572 n2st_573 hz2 n2ln573 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_572) with n2q_573 in H. exact H. Qed.
Definition n2bc_574 := StartupHSRunCut.RCUT.rcut_bc n2st_573.
Local Strategy expand [n2bc_574].
Definition n2kx_574 := StartupHSRunCut.RCUT.rcut_kx n2st_573.
Local Strategy expand [n2kx_574].
Definition n2l_574_1 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_574 n2kx_574 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_573 ++ STOPS ASAN) 120 (StartupHSRunCut.RCUT.rcut_start n2st_573).
Local Strategy expand [n2l_574_1].
Lemma n2w574_1 : AsanStartupCertNCm.NCM.warm_rcl n2l_574_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_574_2 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_574 n2kx_574 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_573 ++ STOPS ASAN) 120 n2l_574_1.
Local Strategy expand [n2l_574_2].
Lemma n2w574_2 : AsanStartupCertNCm.NCM.warm_rcl n2l_574_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_574_3 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_574 n2kx_574 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_573 ++ STOPS ASAN) 120 n2l_574_2.
Local Strategy expand [n2l_574_3].
Lemma n2w574_3 : AsanStartupCertNCm.NCM.warm_rcl n2l_574_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2fs_574 : sym_state := StartupHSRunCut.RCUT.rcut_fin SEGS n2bc_574 n2kx_574 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_573 ++ STOPS ASAN) (BF - (120 + (120 + (120)))%nat) n2l_574_3.
Local Strategy expand [n2fs_574].
Lemma n2wf574 : StartupHSMach.HSM.warm_ss n2fs_574 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2lg_574 : list sentry := StartupHSMach.HSM.cl_log n2fs_574.
Local Strategy expand [n2lg_574].
Lemma n2wg574 : StartupHSMach.HSM.warm_list n2lg_574 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_574_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [n2xc_574_8].
Definition n2xc_574_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_574 (StartupHSMach.HSM.win n2lg_574 7 8 (length n2lg_574)) n2xc_574_8.
Local Strategy expand [n2xc_574_7].
Lemma n2wx574_7 : StartupHSMach.HSM.warm_pair n2xc_574_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_574_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_574 (StartupHSMach.HSM.win n2lg_574 6 8 (length n2lg_574)) n2xc_574_7.
Local Strategy expand [n2xc_574_6].
Lemma n2wx574_6 : StartupHSMach.HSM.warm_pair n2xc_574_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_574_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_574 (StartupHSMach.HSM.win n2lg_574 5 8 (length n2lg_574)) n2xc_574_6.
Local Strategy expand [n2xc_574_5].
Lemma n2wx574_5 : StartupHSMach.HSM.warm_pair n2xc_574_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_574_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_574 (StartupHSMach.HSM.win n2lg_574 4 8 (length n2lg_574)) n2xc_574_5.
Local Strategy expand [n2xc_574_4].
Lemma n2wx574_4 : StartupHSMach.HSM.warm_pair n2xc_574_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_574_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_574 (StartupHSMach.HSM.win n2lg_574 3 8 (length n2lg_574)) n2xc_574_4.
Local Strategy expand [n2xc_574_3].
Lemma n2wx574_3 : StartupHSMach.HSM.warm_pair n2xc_574_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_574_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_574 (StartupHSMach.HSM.win n2lg_574 2 8 (length n2lg_574)) n2xc_574_3.
Local Strategy expand [n2xc_574_2].
Lemma n2wx574_2 : StartupHSMach.HSM.warm_pair n2xc_574_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_574_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_574 (StartupHSMach.HSM.win n2lg_574 1 8 (length n2lg_574)) n2xc_574_2.
Local Strategy expand [n2xc_574_1].
Lemma n2wx574_1 : StartupHSMach.HSM.warm_pair n2xc_574_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_574_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_574 (StartupHSMach.HSM.win n2lg_574 0 8 (length n2lg_574)) n2xc_574_1.
Local Strategy expand [n2xc_574_0].
Lemma n2wx574_0 : StartupHSMach.HSM.warm_pair n2xc_574_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2xE574 : AxSymExec3B.AX2B.mk_stxs n2bc_574 n2lg_574 AxSymExec3B.AX2B.nt_empty = n2xc_574_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win n2bc_574 n2lg_574 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition n2sc_574 := StartupHSMach.HSM.cl_scan n2bc_574 n2fs_574 n2xc_574_0.
Local Strategy expand [n2sc_574].
Lemma n2ws574 : StartupHSMach.HSM.warm_pair n2sc_574 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2gl_574 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_574)) (fst n2xc_574_0).
Local Strategy expand [n2gl_574].
Lemma n2wl574 : AsanStartupCertN2k.N2K.warm_pt n2gl_574 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_574_0 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_574 (fst n2xc_574_0) n2gl_574 (StartupHSMach.HSM.win (s_know n2fs_574) 0 16 (length (s_know n2fs_574))) (StartupHSMach.HSM.win (fst (fst n2sc_574)) 0 16 (length (s_know n2fs_574))).
Local Strategy expand [n2en_574_0].
Lemma n2we574_0 : StartupHSMach.HSM.warm_list n2en_574_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_574_1 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_574 (fst n2xc_574_0) n2gl_574 (StartupHSMach.HSM.win (s_know n2fs_574) 1 16 (length (s_know n2fs_574))) (StartupHSMach.HSM.win (fst (fst n2sc_574)) 1 16 (length (s_know n2fs_574))).
Local Strategy expand [n2en_574_1].
Lemma n2we574_1 : StartupHSMach.HSM.warm_list n2en_574_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_574_2 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_574 (fst n2xc_574_0) n2gl_574 (StartupHSMach.HSM.win (s_know n2fs_574) 2 16 (length (s_know n2fs_574))) (StartupHSMach.HSM.win (fst (fst n2sc_574)) 2 16 (length (s_know n2fs_574))).
Local Strategy expand [n2en_574_2].
Lemma n2we574_2 : StartupHSMach.HSM.warm_list n2en_574_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_574_3 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_574 (fst n2xc_574_0) n2gl_574 (StartupHSMach.HSM.win (s_know n2fs_574) 3 16 (length (s_know n2fs_574))) (StartupHSMach.HSM.win (fst (fst n2sc_574)) 3 16 (length (s_know n2fs_574))).
Local Strategy expand [n2en_574_3].
Lemma n2we574_3 : StartupHSMach.HSM.warm_list n2en_574_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_574_4 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_574 (fst n2xc_574_0) n2gl_574 (StartupHSMach.HSM.win (s_know n2fs_574) 4 16 (length (s_know n2fs_574))) (StartupHSMach.HSM.win (fst (fst n2sc_574)) 4 16 (length (s_know n2fs_574))).
Local Strategy expand [n2en_574_4].
Lemma n2we574_4 : StartupHSMach.HSM.warm_list n2en_574_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_574_5 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_574 (fst n2xc_574_0) n2gl_574 (StartupHSMach.HSM.win (s_know n2fs_574) 5 16 (length (s_know n2fs_574))) (StartupHSMach.HSM.win (fst (fst n2sc_574)) 5 16 (length (s_know n2fs_574))).
Local Strategy expand [n2en_574_5].
Lemma n2we574_5 : StartupHSMach.HSM.warm_list n2en_574_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_574_6 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_574 (fst n2xc_574_0) n2gl_574 (StartupHSMach.HSM.win (s_know n2fs_574) 6 16 (length (s_know n2fs_574))) (StartupHSMach.HSM.win (fst (fst n2sc_574)) 6 16 (length (s_know n2fs_574))).
Local Strategy expand [n2en_574_6].
Lemma n2we574_6 : StartupHSMach.HSM.warm_list n2en_574_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_574_7 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_574 (fst n2xc_574_0) n2gl_574 (StartupHSMach.HSM.win (s_know n2fs_574) 7 16 (length (s_know n2fs_574))) (StartupHSMach.HSM.win (fst (fst n2sc_574)) 7 16 (length (s_know n2fs_574))).
Local Strategy expand [n2en_574_7].
Lemma n2we574_7 : StartupHSMach.HSM.warm_list n2en_574_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_574_8 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_574 (fst n2xc_574_0) n2gl_574 (StartupHSMach.HSM.win (s_know n2fs_574) 8 16 (length (s_know n2fs_574))) (StartupHSMach.HSM.win (fst (fst n2sc_574)) 8 16 (length (s_know n2fs_574))).
Local Strategy expand [n2en_574_8].
Lemma n2we574_8 : StartupHSMach.HSM.warm_list n2en_574_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_574_9 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_574 (fst n2xc_574_0) n2gl_574 (StartupHSMach.HSM.win (s_know n2fs_574) 9 16 (length (s_know n2fs_574))) (StartupHSMach.HSM.win (fst (fst n2sc_574)) 9 16 (length (s_know n2fs_574))).
Local Strategy expand [n2en_574_9].
Lemma n2we574_9 : StartupHSMach.HSM.warm_list n2en_574_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_574_10 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_574 (fst n2xc_574_0) n2gl_574 (StartupHSMach.HSM.win (s_know n2fs_574) 10 16 (length (s_know n2fs_574))) (StartupHSMach.HSM.win (fst (fst n2sc_574)) 10 16 (length (s_know n2fs_574))).
Local Strategy expand [n2en_574_10].
Lemma n2we574_10 : StartupHSMach.HSM.warm_list n2en_574_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_574_11 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_574 (fst n2xc_574_0) n2gl_574 (StartupHSMach.HSM.win (s_know n2fs_574) 11 16 (length (s_know n2fs_574))) (StartupHSMach.HSM.win (fst (fst n2sc_574)) 11 16 (length (s_know n2fs_574))).
Local Strategy expand [n2en_574_11].
Lemma n2we574_11 : StartupHSMach.HSM.warm_list n2en_574_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_574_12 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_574 (fst n2xc_574_0) n2gl_574 (StartupHSMach.HSM.win (s_know n2fs_574) 12 16 (length (s_know n2fs_574))) (StartupHSMach.HSM.win (fst (fst n2sc_574)) 12 16 (length (s_know n2fs_574))).
Local Strategy expand [n2en_574_12].
Lemma n2we574_12 : StartupHSMach.HSM.warm_list n2en_574_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_574_13 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_574 (fst n2xc_574_0) n2gl_574 (StartupHSMach.HSM.win (s_know n2fs_574) 13 16 (length (s_know n2fs_574))) (StartupHSMach.HSM.win (fst (fst n2sc_574)) 13 16 (length (s_know n2fs_574))).
Local Strategy expand [n2en_574_13].
Lemma n2we574_13 : StartupHSMach.HSM.warm_list n2en_574_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_574_14 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_574 (fst n2xc_574_0) n2gl_574 (StartupHSMach.HSM.win (s_know n2fs_574) 14 16 (length (s_know n2fs_574))) (StartupHSMach.HSM.win (fst (fst n2sc_574)) 14 16 (length (s_know n2fs_574))).
Local Strategy expand [n2en_574_14].
Lemma n2we574_14 : StartupHSMach.HSM.warm_list n2en_574_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_574_15 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_574 (fst n2xc_574_0) n2gl_574 (StartupHSMach.HSM.win (s_know n2fs_574) 15 16 (length (s_know n2fs_574))) (StartupHSMach.HSM.win (fst (fst n2sc_574)) 15 16 (length (s_know n2fs_574))).
Local Strategy expand [n2en_574_15].
Lemma n2we574_15 : StartupHSMach.HSM.warm_list n2en_574_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_574 : list kentry := concat [n2en_574_0; n2en_574_1; n2en_574_2; n2en_574_3; n2en_574_4; n2en_574_5; n2en_574_6; n2en_574_7; n2en_574_8; n2en_574_9; n2en_574_10; n2en_574_11; n2en_574_12; n2en_574_13; n2en_574_14; n2en_574_15].
Local Strategy expand [n2en_574].
Lemma n2eE574 : AxSymExec3B.AX2B.entriesG n2bc_574 (fst n2xc_574_0) n2gl_574 (s_know n2fs_574) (fst (fst n2sc_574)) = n2en_574.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win n2bc_574 (fst n2xc_574_0) n2gl_574 (s_know n2fs_574) (fst (fst n2sc_574)) 16 eq_refl). reflexivity. Qed.
Definition n2st_574 : acs := StartupHSMach.HSM.cl_mk 453 n2st_573 n2fs_574 (StartupHSMach.HSM.cl_kn n2fs_574 n2lg_574 (StartupHSMach.HSM.cl_sp n2bc_574 n2xc_574_0) n2en_574).
Local Strategy expand [n2st_574].
Lemma n2wt574 : StartupHSMach.HSM.warm_acs n2st_574 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2q_574 : plan := StartupHSMach.HSM.rest 1 n2q_573.
Local Strategy expand [n2q_574].
Lemma n2gE574 : StartupHSMach.HSM.cl_log n2fs_574 = n2lg_574.
Proof. exact eq_refl. Qed.
Lemma n2xF574 : StartupHSMach.HSM.cl_stx n2bc_574 n2lg_574 = n2xc_574_0.
Proof. exact n2xE574. Qed.
Lemma n2sE574 : StartupHSMach.HSM.cl_scan n2bc_574 n2fs_574 n2xc_574_0 = n2sc_574.
Proof. exact eq_refl. Qed.
Lemma n2lE574 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_574)) (fst n2xc_574_0) = n2gl_574.
Proof. exact eq_refl. Qed.
Lemma n2eF574 : StartupHSMach.HSM.cl_en n2bc_574 n2fs_574 n2xc_574_0 (StartupHSMach.HSM.cl_scan n2bc_574 n2fs_574 n2xc_574_0) = n2en_574.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite n2sE574. rewrite n2lE574. exact n2eE574. Qed.
Lemma n2cc574 : StartupHSRunCut.RCUT.rcut_close 453 n2bc_574 n2st_573 n2fs_574 = Some n2st_574.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts 453 n2bc_574 n2st_573 n2fs_574). rewrite n2gE574. rewrite n2xF574. rewrite n2eF574. exact eq_refl. Qed.
Lemma n2ra574 : StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_574 n2kx_574 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_573 ++ STOPS ASAN) (120 + (120 + (120)))%nat (StartupHSRunCut.RCUT.rcut_start n2st_573) = n2l_574_3.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_574_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_574_2; reflexivity|]. unfold n2l_574_3; reflexivity. Qed.
Lemma n2bk574 : StartupHSRunCut.RCUT.rcut_bc n2st_573 = n2bc_574.
Proof. unfold n2bc_574. reflexivity. Qed.
Lemma n2kk574 : StartupHSRunCut.RCUT.rcut_kx n2st_573 = n2kx_574.
Proof. unfold n2kx_574. reflexivity. Qed.
Lemma n2qr574 : n2q_573 = PRun (AsanStartupCertNCm.NCM.pr_stops n2q_573) (AsanStartupCertNCm.NCM.pr_k n2q_573).
Proof. vm_cast_no_check (@eq_refl plan n2q_573). Qed.
Lemma n2fk574 : fresh_ok 453 n2st_573 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2lq574 : Nat.leb (120 + (120 + (120)))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e574 : CK 2426 n2st_573 n2q_573 = CK 2425 n2st_574 n2q_574.
Proof. pose proof n2cc574 as H0. unfold n2fs_574 in H0. refine (eq_trans (f_equal (fun p => CK 2426 n2st_573 p) n2qr574) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF 2425 n2st_573 (AsanStartupCertNCm.NCM.pr_stops n2q_573) (AsanStartupCertNCm.NCM.pr_k n2q_573) (120 + (120 + (120)))%nat n2bc_574 n2kx_574 n2l_574_3 n2st_574 n2bk574 n2kk574 n2fk574 n2lq574 n2ra574 H0) as H. change (AsanStartupCertNCm.NCM.pr_k n2q_573) with n2q_574 in H. exact H. Qed.
Definition n2r_575 : cres := CK 2425 n2st_574 (StartupHSMach.HSM.cutl HZ 1 n2q_574).
Local Strategy expand [n2r_575].
Definition n2st_575 : acs := StartupHSMach.HSM.hole_st n2r_575 n2st_574.
Local Strategy expand [n2st_575].
Definition n2q_575 : plan := StartupHSMach.HSM.rest 1 n2q_574.
Local Strategy expand [n2q_575].
Lemma n2pc575 : n2r_575 = CErr 4 (PHandoff HZ) n2st_575.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_575)). Qed.
Lemma n2ln575 : StartupHSMach.HSM.lin 1 n2q_574 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e575 : CK 2425 n2st_574 n2q_574 = CK 2424 n2st_575 n2q_575.
Proof. pose proof n2pc575 as H0. unfold n2r_575 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2424 2425 None n2st_574 n2q_574 n2st_575 hz2 n2ln575 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_574) with n2q_575 in H. exact H. Qed.
Definition n2bc_576 := StartupHSRunCut.RCUT.rcut_bc n2st_575.
Local Strategy expand [n2bc_576].
Definition n2kx_576 := StartupHSRunCut.RCUT.rcut_kx n2st_575.
Local Strategy expand [n2kx_576].
Definition n2l_576_1 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_576 n2kx_576 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_575 ++ STOPS ASAN) 120 (StartupHSRunCut.RCUT.rcut_start n2st_575).
Local Strategy expand [n2l_576_1].
Lemma n2w576_1 : AsanStartupCertNCm.NCM.warm_rcl n2l_576_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_576_2 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_576 n2kx_576 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_575 ++ STOPS ASAN) 120 n2l_576_1.
Local Strategy expand [n2l_576_2].
Lemma n2w576_2 : AsanStartupCertNCm.NCM.warm_rcl n2l_576_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_576_3 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_576 n2kx_576 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_575 ++ STOPS ASAN) 120 n2l_576_2.
Local Strategy expand [n2l_576_3].
Lemma n2w576_3 : AsanStartupCertNCm.NCM.warm_rcl n2l_576_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2fs_576 : sym_state := StartupHSRunCut.RCUT.rcut_fin SEGS n2bc_576 n2kx_576 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_575 ++ STOPS ASAN) (BF - (120 + (120 + (120)))%nat) n2l_576_3.
Local Strategy expand [n2fs_576].
Lemma n2wf576 : StartupHSMach.HSM.warm_ss n2fs_576 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2lg_576 : list sentry := StartupHSMach.HSM.cl_log n2fs_576.
Local Strategy expand [n2lg_576].
Lemma n2wg576 : StartupHSMach.HSM.warm_list n2lg_576 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_576_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [n2xc_576_8].
Definition n2xc_576_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_576 (StartupHSMach.HSM.win n2lg_576 7 8 (length n2lg_576)) n2xc_576_8.
Local Strategy expand [n2xc_576_7].
Lemma n2wx576_7 : StartupHSMach.HSM.warm_pair n2xc_576_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_576_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_576 (StartupHSMach.HSM.win n2lg_576 6 8 (length n2lg_576)) n2xc_576_7.
Local Strategy expand [n2xc_576_6].
Lemma n2wx576_6 : StartupHSMach.HSM.warm_pair n2xc_576_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_576_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_576 (StartupHSMach.HSM.win n2lg_576 5 8 (length n2lg_576)) n2xc_576_6.
Local Strategy expand [n2xc_576_5].
Lemma n2wx576_5 : StartupHSMach.HSM.warm_pair n2xc_576_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_576_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_576 (StartupHSMach.HSM.win n2lg_576 4 8 (length n2lg_576)) n2xc_576_5.
Local Strategy expand [n2xc_576_4].
Lemma n2wx576_4 : StartupHSMach.HSM.warm_pair n2xc_576_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_576_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_576 (StartupHSMach.HSM.win n2lg_576 3 8 (length n2lg_576)) n2xc_576_4.
Local Strategy expand [n2xc_576_3].
Lemma n2wx576_3 : StartupHSMach.HSM.warm_pair n2xc_576_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_576_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_576 (StartupHSMach.HSM.win n2lg_576 2 8 (length n2lg_576)) n2xc_576_3.
Local Strategy expand [n2xc_576_2].
Lemma n2wx576_2 : StartupHSMach.HSM.warm_pair n2xc_576_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_576_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_576 (StartupHSMach.HSM.win n2lg_576 1 8 (length n2lg_576)) n2xc_576_2.
Local Strategy expand [n2xc_576_1].
Lemma n2wx576_1 : StartupHSMach.HSM.warm_pair n2xc_576_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_576_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_576 (StartupHSMach.HSM.win n2lg_576 0 8 (length n2lg_576)) n2xc_576_1.
Local Strategy expand [n2xc_576_0].
Lemma n2wx576_0 : StartupHSMach.HSM.warm_pair n2xc_576_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2xE576 : AxSymExec3B.AX2B.mk_stxs n2bc_576 n2lg_576 AxSymExec3B.AX2B.nt_empty = n2xc_576_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win n2bc_576 n2lg_576 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition n2sc_576 := StartupHSMach.HSM.cl_scan n2bc_576 n2fs_576 n2xc_576_0.
Local Strategy expand [n2sc_576].
Lemma n2ws576 : StartupHSMach.HSM.warm_pair n2sc_576 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2gl_576 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_576)) (fst n2xc_576_0).
Local Strategy expand [n2gl_576].
Lemma n2wl576 : AsanStartupCertN2k.N2K.warm_pt n2gl_576 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_576_0 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_576 (fst n2xc_576_0) n2gl_576 (StartupHSMach.HSM.win (s_know n2fs_576) 0 16 (length (s_know n2fs_576))) (StartupHSMach.HSM.win (fst (fst n2sc_576)) 0 16 (length (s_know n2fs_576))).
Local Strategy expand [n2en_576_0].
Lemma n2we576_0 : StartupHSMach.HSM.warm_list n2en_576_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_576_1 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_576 (fst n2xc_576_0) n2gl_576 (StartupHSMach.HSM.win (s_know n2fs_576) 1 16 (length (s_know n2fs_576))) (StartupHSMach.HSM.win (fst (fst n2sc_576)) 1 16 (length (s_know n2fs_576))).
Local Strategy expand [n2en_576_1].
Lemma n2we576_1 : StartupHSMach.HSM.warm_list n2en_576_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_576_2 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_576 (fst n2xc_576_0) n2gl_576 (StartupHSMach.HSM.win (s_know n2fs_576) 2 16 (length (s_know n2fs_576))) (StartupHSMach.HSM.win (fst (fst n2sc_576)) 2 16 (length (s_know n2fs_576))).
Local Strategy expand [n2en_576_2].
Lemma n2we576_2 : StartupHSMach.HSM.warm_list n2en_576_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_576_3 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_576 (fst n2xc_576_0) n2gl_576 (StartupHSMach.HSM.win (s_know n2fs_576) 3 16 (length (s_know n2fs_576))) (StartupHSMach.HSM.win (fst (fst n2sc_576)) 3 16 (length (s_know n2fs_576))).
Local Strategy expand [n2en_576_3].
Lemma n2we576_3 : StartupHSMach.HSM.warm_list n2en_576_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_576_4 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_576 (fst n2xc_576_0) n2gl_576 (StartupHSMach.HSM.win (s_know n2fs_576) 4 16 (length (s_know n2fs_576))) (StartupHSMach.HSM.win (fst (fst n2sc_576)) 4 16 (length (s_know n2fs_576))).
Local Strategy expand [n2en_576_4].
Lemma n2we576_4 : StartupHSMach.HSM.warm_list n2en_576_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_576_5 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_576 (fst n2xc_576_0) n2gl_576 (StartupHSMach.HSM.win (s_know n2fs_576) 5 16 (length (s_know n2fs_576))) (StartupHSMach.HSM.win (fst (fst n2sc_576)) 5 16 (length (s_know n2fs_576))).
Local Strategy expand [n2en_576_5].
Lemma n2we576_5 : StartupHSMach.HSM.warm_list n2en_576_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_576_6 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_576 (fst n2xc_576_0) n2gl_576 (StartupHSMach.HSM.win (s_know n2fs_576) 6 16 (length (s_know n2fs_576))) (StartupHSMach.HSM.win (fst (fst n2sc_576)) 6 16 (length (s_know n2fs_576))).
Local Strategy expand [n2en_576_6].
Lemma n2we576_6 : StartupHSMach.HSM.warm_list n2en_576_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_576_7 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_576 (fst n2xc_576_0) n2gl_576 (StartupHSMach.HSM.win (s_know n2fs_576) 7 16 (length (s_know n2fs_576))) (StartupHSMach.HSM.win (fst (fst n2sc_576)) 7 16 (length (s_know n2fs_576))).
Local Strategy expand [n2en_576_7].
Lemma n2we576_7 : StartupHSMach.HSM.warm_list n2en_576_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_576_8 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_576 (fst n2xc_576_0) n2gl_576 (StartupHSMach.HSM.win (s_know n2fs_576) 8 16 (length (s_know n2fs_576))) (StartupHSMach.HSM.win (fst (fst n2sc_576)) 8 16 (length (s_know n2fs_576))).
Local Strategy expand [n2en_576_8].
Lemma n2we576_8 : StartupHSMach.HSM.warm_list n2en_576_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_576_9 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_576 (fst n2xc_576_0) n2gl_576 (StartupHSMach.HSM.win (s_know n2fs_576) 9 16 (length (s_know n2fs_576))) (StartupHSMach.HSM.win (fst (fst n2sc_576)) 9 16 (length (s_know n2fs_576))).
Local Strategy expand [n2en_576_9].
Lemma n2we576_9 : StartupHSMach.HSM.warm_list n2en_576_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_576_10 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_576 (fst n2xc_576_0) n2gl_576 (StartupHSMach.HSM.win (s_know n2fs_576) 10 16 (length (s_know n2fs_576))) (StartupHSMach.HSM.win (fst (fst n2sc_576)) 10 16 (length (s_know n2fs_576))).
Local Strategy expand [n2en_576_10].
Lemma n2we576_10 : StartupHSMach.HSM.warm_list n2en_576_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_576_11 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_576 (fst n2xc_576_0) n2gl_576 (StartupHSMach.HSM.win (s_know n2fs_576) 11 16 (length (s_know n2fs_576))) (StartupHSMach.HSM.win (fst (fst n2sc_576)) 11 16 (length (s_know n2fs_576))).
Local Strategy expand [n2en_576_11].
Lemma n2we576_11 : StartupHSMach.HSM.warm_list n2en_576_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_576_12 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_576 (fst n2xc_576_0) n2gl_576 (StartupHSMach.HSM.win (s_know n2fs_576) 12 16 (length (s_know n2fs_576))) (StartupHSMach.HSM.win (fst (fst n2sc_576)) 12 16 (length (s_know n2fs_576))).
Local Strategy expand [n2en_576_12].
Lemma n2we576_12 : StartupHSMach.HSM.warm_list n2en_576_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_576_13 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_576 (fst n2xc_576_0) n2gl_576 (StartupHSMach.HSM.win (s_know n2fs_576) 13 16 (length (s_know n2fs_576))) (StartupHSMach.HSM.win (fst (fst n2sc_576)) 13 16 (length (s_know n2fs_576))).
Local Strategy expand [n2en_576_13].
Lemma n2we576_13 : StartupHSMach.HSM.warm_list n2en_576_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_576_14 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_576 (fst n2xc_576_0) n2gl_576 (StartupHSMach.HSM.win (s_know n2fs_576) 14 16 (length (s_know n2fs_576))) (StartupHSMach.HSM.win (fst (fst n2sc_576)) 14 16 (length (s_know n2fs_576))).
Local Strategy expand [n2en_576_14].
Lemma n2we576_14 : StartupHSMach.HSM.warm_list n2en_576_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_576_15 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_576 (fst n2xc_576_0) n2gl_576 (StartupHSMach.HSM.win (s_know n2fs_576) 15 16 (length (s_know n2fs_576))) (StartupHSMach.HSM.win (fst (fst n2sc_576)) 15 16 (length (s_know n2fs_576))).
Local Strategy expand [n2en_576_15].
Lemma n2we576_15 : StartupHSMach.HSM.warm_list n2en_576_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_576 : list kentry := concat [n2en_576_0; n2en_576_1; n2en_576_2; n2en_576_3; n2en_576_4; n2en_576_5; n2en_576_6; n2en_576_7; n2en_576_8; n2en_576_9; n2en_576_10; n2en_576_11; n2en_576_12; n2en_576_13; n2en_576_14; n2en_576_15].
Local Strategy expand [n2en_576].
Lemma n2eE576 : AxSymExec3B.AX2B.entriesG n2bc_576 (fst n2xc_576_0) n2gl_576 (s_know n2fs_576) (fst (fst n2sc_576)) = n2en_576.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win n2bc_576 (fst n2xc_576_0) n2gl_576 (s_know n2fs_576) (fst (fst n2sc_576)) 16 eq_refl). reflexivity. Qed.
Definition n2st_576 : acs := StartupHSMach.HSM.cl_mk 453 n2st_575 n2fs_576 (StartupHSMach.HSM.cl_kn n2fs_576 n2lg_576 (StartupHSMach.HSM.cl_sp n2bc_576 n2xc_576_0) n2en_576).
Local Strategy expand [n2st_576].
Lemma n2wt576 : StartupHSMach.HSM.warm_acs n2st_576 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2q_576 : plan := StartupHSMach.HSM.rest 1 n2q_575.
Local Strategy expand [n2q_576].
Lemma n2gE576 : StartupHSMach.HSM.cl_log n2fs_576 = n2lg_576.
Proof. exact eq_refl. Qed.
Lemma n2xF576 : StartupHSMach.HSM.cl_stx n2bc_576 n2lg_576 = n2xc_576_0.
Proof. exact n2xE576. Qed.
Lemma n2sE576 : StartupHSMach.HSM.cl_scan n2bc_576 n2fs_576 n2xc_576_0 = n2sc_576.
Proof. exact eq_refl. Qed.
Lemma n2lE576 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_576)) (fst n2xc_576_0) = n2gl_576.
Proof. exact eq_refl. Qed.
Lemma n2eF576 : StartupHSMach.HSM.cl_en n2bc_576 n2fs_576 n2xc_576_0 (StartupHSMach.HSM.cl_scan n2bc_576 n2fs_576 n2xc_576_0) = n2en_576.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite n2sE576. rewrite n2lE576. exact n2eE576. Qed.
Lemma n2cc576 : StartupHSRunCut.RCUT.rcut_close 453 n2bc_576 n2st_575 n2fs_576 = Some n2st_576.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts 453 n2bc_576 n2st_575 n2fs_576). rewrite n2gE576. rewrite n2xF576. rewrite n2eF576. exact eq_refl. Qed.
Lemma n2ra576 : StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_576 n2kx_576 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_575 ++ STOPS ASAN) (120 + (120 + (120)))%nat (StartupHSRunCut.RCUT.rcut_start n2st_575) = n2l_576_3.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_576_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_576_2; reflexivity|]. unfold n2l_576_3; reflexivity. Qed.
Lemma n2bk576 : StartupHSRunCut.RCUT.rcut_bc n2st_575 = n2bc_576.
Proof. unfold n2bc_576. reflexivity. Qed.
Lemma n2kk576 : StartupHSRunCut.RCUT.rcut_kx n2st_575 = n2kx_576.
Proof. unfold n2kx_576. reflexivity. Qed.
Lemma n2qr576 : n2q_575 = PRun (AsanStartupCertNCm.NCM.pr_stops n2q_575) (AsanStartupCertNCm.NCM.pr_k n2q_575).
Proof. vm_cast_no_check (@eq_refl plan n2q_575). Qed.
Lemma n2fk576 : fresh_ok 453 n2st_575 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2lq576 : Nat.leb (120 + (120 + (120)))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e576 : CK 2424 n2st_575 n2q_575 = CK 2423 n2st_576 n2q_576.
Proof. pose proof n2cc576 as H0. unfold n2fs_576 in H0. refine (eq_trans (f_equal (fun p => CK 2424 n2st_575 p) n2qr576) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF 2423 n2st_575 (AsanStartupCertNCm.NCM.pr_stops n2q_575) (AsanStartupCertNCm.NCM.pr_k n2q_575) (120 + (120 + (120)))%nat n2bc_576 n2kx_576 n2l_576_3 n2st_576 n2bk576 n2kk576 n2fk576 n2lq576 n2ra576 H0) as H. change (AsanStartupCertNCm.NCM.pr_k n2q_575) with n2q_576 in H. exact H. Qed.
Definition n2r_577 : cres := CK 2423 n2st_576 (StartupHSMach.HSM.cutl HZ 1 n2q_576).
Local Strategy expand [n2r_577].
Definition n2st_577 : acs := StartupHSMach.HSM.hole_st n2r_577 n2st_576.
Local Strategy expand [n2st_577].
Definition n2q_577 : plan := StartupHSMach.HSM.rest 1 n2q_576.
Local Strategy expand [n2q_577].
Lemma n2pc577 : n2r_577 = CErr 4 (PHandoff HZ) n2st_577.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_577)). Qed.
Lemma n2ln577 : StartupHSMach.HSM.lin 1 n2q_576 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e577 : CK 2423 n2st_576 n2q_576 = CK 2422 n2st_577 n2q_577.
Proof. pose proof n2pc577 as H0. unfold n2r_577 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2422 2423 None n2st_576 n2q_576 n2st_577 hz2 n2ln577 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_576) with n2q_577 in H. exact H. Qed.
Definition n2r_578 : cres := CK 2422 n2st_577 (StartupHSMach.HSM.cutl HZ 1 n2q_577).
Local Strategy expand [n2r_578].
Definition n2st_578 : acs := StartupHSMach.HSM.hole_st n2r_578 n2st_577.
Local Strategy expand [n2st_578].
Definition n2q_578 : plan := StartupHSMach.HSM.rest 1 n2q_577.
Local Strategy expand [n2q_578].
Lemma n2pc578 : n2r_578 = CErr 4 (PHandoff HZ) n2st_578.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_578)). Qed.
Lemma n2ln578 : StartupHSMach.HSM.lin 1 n2q_577 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e578 : CK 2422 n2st_577 n2q_577 = CK 2421 n2st_578 n2q_578.
Proof. pose proof n2pc578 as H0. unfold n2r_578 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2421 2422 None n2st_577 n2q_577 n2st_578 hz2 n2ln578 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_577) with n2q_578 in H. exact H. Qed.
Definition n2r_579 : cres := CK 2421 n2st_578 (StartupHSMach.HSM.cutl HZ 1 n2q_578).
Local Strategy expand [n2r_579].
Definition n2st_579 : acs := StartupHSMach.HSM.hole_st n2r_579 n2st_578.
Local Strategy expand [n2st_579].
Definition n2q_579 : plan := StartupHSMach.HSM.rest 1 n2q_578.
Local Strategy expand [n2q_579].
Lemma n2pc579 : n2r_579 = CErr 4 (PHandoff HZ) n2st_579.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_579)). Qed.
Lemma n2ln579 : StartupHSMach.HSM.lin 1 n2q_578 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e579 : CK 2421 n2st_578 n2q_578 = CK 2420 n2st_579 n2q_579.
Proof. pose proof n2pc579 as H0. unfold n2r_579 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2420 2421 None n2st_578 n2q_578 n2st_579 hz2 n2ln579 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_578) with n2q_579 in H. exact H. Qed.
Definition n2r_580 : cres := CK 2420 n2st_579 (StartupHSMach.HSM.cutl HZ 1 n2q_579).
Local Strategy expand [n2r_580].
Definition n2st_580 : acs := StartupHSMach.HSM.hole_st n2r_580 n2st_579.
Local Strategy expand [n2st_580].
Definition n2q_580 : plan := StartupHSMach.HSM.rest 1 n2q_579.
Local Strategy expand [n2q_580].
Lemma n2pc580 : n2r_580 = CErr 4 (PHandoff HZ) n2st_580.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_580)). Qed.
Lemma n2ln580 : StartupHSMach.HSM.lin 1 n2q_579 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e580 : CK 2420 n2st_579 n2q_579 = CK 2419 n2st_580 n2q_580.
Proof. pose proof n2pc580 as H0. unfold n2r_580 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2419 2420 None n2st_579 n2q_579 n2st_580 hz2 n2ln580 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_579) with n2q_580 in H. exact H. Qed.
Definition n2r_581 : cres := CK 2419 n2st_580 (StartupHSMach.HSM.cutl HZ 1 n2q_580).
Local Strategy expand [n2r_581].
Definition n2st_581 : acs := StartupHSMach.HSM.hole_st n2r_581 n2st_580.
Local Strategy expand [n2st_581].
Definition n2q_581 : plan := StartupHSMach.HSM.rest 1 n2q_580.
Local Strategy expand [n2q_581].
Lemma n2pc581 : n2r_581 = CErr 4 (PHandoff HZ) n2st_581.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_581)). Qed.
Lemma n2ln581 : StartupHSMach.HSM.lin 1 n2q_580 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e581 : CK 2419 n2st_580 n2q_580 = CK 2418 n2st_581 n2q_581.
Proof. pose proof n2pc581 as H0. unfold n2r_581 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2418 2419 None n2st_580 n2q_580 n2st_581 hz2 n2ln581 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_580) with n2q_581 in H. exact H. Qed.
Definition n2r_582 : cres := CK 2418 n2st_581 (StartupHSMach.HSM.cutl HZ 1 n2q_581).
Local Strategy expand [n2r_582].
Definition n2st_582 : acs := StartupHSMach.HSM.hole_st n2r_582 n2st_581.
Local Strategy expand [n2st_582].
Definition n2q_582 : plan := StartupHSMach.HSM.rest 1 n2q_581.
Local Strategy expand [n2q_582].
Lemma n2pc582 : n2r_582 = CErr 4 (PHandoff HZ) n2st_582.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_582)). Qed.
Lemma n2ln582 : StartupHSMach.HSM.lin 1 n2q_581 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e582 : CK 2418 n2st_581 n2q_581 = CK 2417 n2st_582 n2q_582.
Proof. pose proof n2pc582 as H0. unfold n2r_582 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2417 2418 None n2st_581 n2q_581 n2st_582 hz2 n2ln582 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_581) with n2q_582 in H. exact H. Qed.
Definition n2r_583 : cres := CK 2417 n2st_582 (StartupHSMach.HSM.cutl HZ 1 n2q_582).
Local Strategy expand [n2r_583].
Definition n2st_583 : acs := StartupHSMach.HSM.hole_st n2r_583 n2st_582.
Local Strategy expand [n2st_583].
Definition n2q_583 : plan := StartupHSMach.HSM.rest 1 n2q_582.
Local Strategy expand [n2q_583].
Lemma n2pc583 : n2r_583 = CErr 4 (PHandoff HZ) n2st_583.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_583)). Qed.
Lemma n2ln583 : StartupHSMach.HSM.lin 1 n2q_582 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e583 : CK 2417 n2st_582 n2q_582 = CK 2416 n2st_583 n2q_583.
Proof. pose proof n2pc583 as H0. unfold n2r_583 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2416 2417 None n2st_582 n2q_582 n2st_583 hz2 n2ln583 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_582) with n2q_583 in H. exact H. Qed.
Definition n2r_584 : cres := CK 2416 n2st_583 (StartupHSMach.HSM.cutl HZ 1 n2q_583).
Local Strategy expand [n2r_584].
Definition n2st_584 : acs := StartupHSMach.HSM.hole_st n2r_584 n2st_583.
Local Strategy expand [n2st_584].
Definition n2q_584 : plan := StartupHSMach.HSM.rest 1 n2q_583.
Local Strategy expand [n2q_584].
Lemma n2pc584 : n2r_584 = CErr 4 (PHandoff HZ) n2st_584.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_584)). Qed.
Lemma n2ln584 : StartupHSMach.HSM.lin 1 n2q_583 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e584 : CK 2416 n2st_583 n2q_583 = CK 2415 n2st_584 n2q_584.
Proof. pose proof n2pc584 as H0. unfold n2r_584 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2415 2416 None n2st_583 n2q_583 n2st_584 hz2 n2ln584 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_583) with n2q_584 in H. exact H. Qed.
Definition n2r_585 : cres := CK 2415 n2st_584 (StartupHSMach.HSM.cutl HZ 1 n2q_584).
Local Strategy expand [n2r_585].
Definition n2st_585 : acs := StartupHSMach.HSM.hole_st n2r_585 n2st_584.
Local Strategy expand [n2st_585].
Definition n2q_585 : plan := StartupHSMach.HSM.rest 1 n2q_584.
Local Strategy expand [n2q_585].
Lemma n2pc585 : n2r_585 = CErr 4 (PHandoff HZ) n2st_585.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_585)). Qed.
Lemma n2ln585 : StartupHSMach.HSM.lin 1 n2q_584 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e585 : CK 2415 n2st_584 n2q_584 = CK 2414 n2st_585 n2q_585.
Proof. pose proof n2pc585 as H0. unfold n2r_585 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2414 2415 None n2st_584 n2q_584 n2st_585 hz2 n2ln585 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_584) with n2q_585 in H. exact H. Qed.
Definition n2r_586 : cres := CK 2414 n2st_585 (StartupHSMach.HSM.cutl HZ 1 n2q_585).
Local Strategy expand [n2r_586].
Definition n2st_586 : acs := StartupHSMach.HSM.hole_st n2r_586 n2st_585.
Local Strategy expand [n2st_586].
Definition n2q_586 : plan := StartupHSMach.HSM.rest 1 n2q_585.
Local Strategy expand [n2q_586].
Lemma n2pc586 : n2r_586 = CErr 4 (PHandoff HZ) n2st_586.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_586)). Qed.
Lemma n2ln586 : StartupHSMach.HSM.lin 1 n2q_585 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e586 : CK 2414 n2st_585 n2q_585 = CK 2413 n2st_586 n2q_586.
Proof. pose proof n2pc586 as H0. unfold n2r_586 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2413 2414 None n2st_585 n2q_585 n2st_586 hz2 n2ln586 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_585) with n2q_586 in H. exact H. Qed.
Definition n2r_587 : cres := CK 2413 n2st_586 (StartupHSMach.HSM.cutl HZ 1 n2q_586).
Local Strategy expand [n2r_587].
Definition n2st_587 : acs := StartupHSMach.HSM.hole_st n2r_587 n2st_586.
Local Strategy expand [n2st_587].
Definition n2q_587 : plan := StartupHSMach.HSM.rest 1 n2q_586.
Local Strategy expand [n2q_587].
Lemma n2pc587 : n2r_587 = CErr 4 (PHandoff HZ) n2st_587.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_587)). Qed.
Lemma n2ln587 : StartupHSMach.HSM.lin 1 n2q_586 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e587 : CK 2413 n2st_586 n2q_586 = CK 2412 n2st_587 n2q_587.
Proof. pose proof n2pc587 as H0. unfold n2r_587 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2412 2413 None n2st_586 n2q_586 n2st_587 hz2 n2ln587 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_586) with n2q_587 in H. exact H. Qed.
Definition n2r_588 : cres := CK 2412 n2st_587 (StartupHSMach.HSM.cutl HZ 1 n2q_587).
Local Strategy expand [n2r_588].
Definition n2st_588 : acs := StartupHSMach.HSM.hole_st n2r_588 n2st_587.
Local Strategy expand [n2st_588].
Definition n2q_588 : plan := StartupHSMach.HSM.rest 1 n2q_587.
Local Strategy expand [n2q_588].
Lemma n2pc588 : n2r_588 = CErr 4 (PHandoff HZ) n2st_588.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_588)). Qed.
Lemma n2ln588 : StartupHSMach.HSM.lin 1 n2q_587 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e588 : CK 2412 n2st_587 n2q_587 = CK 2411 n2st_588 n2q_588.
Proof. pose proof n2pc588 as H0. unfold n2r_588 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2411 2412 None n2st_587 n2q_587 n2st_588 hz2 n2ln588 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_587) with n2q_588 in H. exact H. Qed.
Definition n2r_589 : cres := CK 2411 n2st_588 (StartupHSMach.HSM.cutl HZ 1 n2q_588).
Local Strategy expand [n2r_589].
Definition n2st_589 : acs := StartupHSMach.HSM.hole_st n2r_589 n2st_588.
Local Strategy expand [n2st_589].
Definition n2q_589 : plan := StartupHSMach.HSM.rest 1 n2q_588.
Local Strategy expand [n2q_589].
Lemma n2pc589 : n2r_589 = CErr 4 (PHandoff HZ) n2st_589.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_589)). Qed.
Lemma n2ln589 : StartupHSMach.HSM.lin 1 n2q_588 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e589 : CK 2411 n2st_588 n2q_588 = CK 2410 n2st_589 n2q_589.
Proof. pose proof n2pc589 as H0. unfold n2r_589 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2410 2411 None n2st_588 n2q_588 n2st_589 hz2 n2ln589 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_588) with n2q_589 in H. exact H. Qed.
Definition n2r_590 : cres := CK 2410 n2st_589 (StartupHSMach.HSM.cutl HZ 1 n2q_589).
Local Strategy expand [n2r_590].
Definition n2st_590 : acs := StartupHSMach.HSM.hole_st n2r_590 n2st_589.
Local Strategy expand [n2st_590].
Definition n2q_590 : plan := StartupHSMach.HSM.rest 1 n2q_589.
Local Strategy expand [n2q_590].
Lemma n2pc590 : n2r_590 = CErr 4 (PHandoff HZ) n2st_590.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_590)). Qed.
Lemma n2ln590 : StartupHSMach.HSM.lin 1 n2q_589 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e590 : CK 2410 n2st_589 n2q_589 = CK 2409 n2st_590 n2q_590.
Proof. pose proof n2pc590 as H0. unfold n2r_590 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2409 2410 None n2st_589 n2q_589 n2st_590 hz2 n2ln590 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_589) with n2q_590 in H. exact H. Qed.
Definition n2r_591 : cres := CK 2409 n2st_590 (StartupHSMach.HSM.cutl HZ 1 n2q_590).
Local Strategy expand [n2r_591].
Definition n2st_591 : acs := StartupHSMach.HSM.hole_st n2r_591 n2st_590.
Local Strategy expand [n2st_591].
Definition n2q_591 : plan := StartupHSMach.HSM.rest 1 n2q_590.
Local Strategy expand [n2q_591].
Lemma n2pc591 : n2r_591 = CErr 4 (PHandoff HZ) n2st_591.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_591)). Qed.
Lemma n2ln591 : StartupHSMach.HSM.lin 1 n2q_590 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e591 : CK 2409 n2st_590 n2q_590 = CK 2408 n2st_591 n2q_591.
Proof. pose proof n2pc591 as H0. unfold n2r_591 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2408 2409 None n2st_590 n2q_590 n2st_591 hz2 n2ln591 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_590) with n2q_591 in H. exact H. Qed.
Definition n2r_592 : cres := CK 2408 n2st_591 (StartupHSMach.HSM.cutl HZ 1 n2q_591).
Local Strategy expand [n2r_592].
Definition n2st_592 : acs := StartupHSMach.HSM.hole_st n2r_592 n2st_591.
Local Strategy expand [n2st_592].
Definition n2q_592 : plan := StartupHSMach.HSM.rest 1 n2q_591.
Local Strategy expand [n2q_592].
Lemma n2pc592 : n2r_592 = CErr 4 (PHandoff HZ) n2st_592.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_592)). Qed.
Lemma n2ln592 : StartupHSMach.HSM.lin 1 n2q_591 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e592 : CK 2408 n2st_591 n2q_591 = CK 2407 n2st_592 n2q_592.
Proof. pose proof n2pc592 as H0. unfold n2r_592 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2407 2408 None n2st_591 n2q_591 n2st_592 hz2 n2ln592 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_591) with n2q_592 in H. exact H. Qed.
Definition n2r_593 : cres := CK 2407 n2st_592 (StartupHSMach.HSM.cutl HZ 1 n2q_592).
Local Strategy expand [n2r_593].
Definition n2st_593 : acs := StartupHSMach.HSM.hole_st n2r_593 n2st_592.
Local Strategy expand [n2st_593].
Definition n2q_593 : plan := StartupHSMach.HSM.rest 1 n2q_592.
Local Strategy expand [n2q_593].
Lemma n2pc593 : n2r_593 = CErr 4 (PHandoff HZ) n2st_593.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_593)). Qed.
Lemma n2ln593 : StartupHSMach.HSM.lin 1 n2q_592 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e593 : CK 2407 n2st_592 n2q_592 = CK 2406 n2st_593 n2q_593.
Proof. pose proof n2pc593 as H0. unfold n2r_593 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2406 2407 None n2st_592 n2q_592 n2st_593 hz2 n2ln593 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_592) with n2q_593 in H. exact H. Qed.
Definition n2r_594 : cres := CK 2406 n2st_593 (StartupHSMach.HSM.cutl HZ 1 n2q_593).
Local Strategy expand [n2r_594].
Definition n2st_594 : acs := StartupHSMach.HSM.hole_st n2r_594 n2st_593.
Local Strategy expand [n2st_594].
Definition n2q_594 : plan := StartupHSMach.HSM.rest 1 n2q_593.
Local Strategy expand [n2q_594].
Lemma n2pc594 : n2r_594 = CErr 4 (PHandoff HZ) n2st_594.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_594)). Qed.
Lemma n2ln594 : StartupHSMach.HSM.lin 1 n2q_593 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e594 : CK 2406 n2st_593 n2q_593 = CK 2405 n2st_594 n2q_594.
Proof. pose proof n2pc594 as H0. unfold n2r_594 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2405 2406 None n2st_593 n2q_593 n2st_594 hz2 n2ln594 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_593) with n2q_594 in H. exact H. Qed.
Definition n2r_595 : cres := CK 2405 n2st_594 (StartupHSMach.HSM.cutl HZ 1 n2q_594).
Local Strategy expand [n2r_595].
Definition n2st_595 : acs := StartupHSMach.HSM.hole_st n2r_595 n2st_594.
Local Strategy expand [n2st_595].
Definition n2q_595 : plan := StartupHSMach.HSM.rest 1 n2q_594.
Local Strategy expand [n2q_595].
Lemma n2pc595 : n2r_595 = CErr 4 (PHandoff HZ) n2st_595.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_595)). Qed.
Lemma n2ln595 : StartupHSMach.HSM.lin 1 n2q_594 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e595 : CK 2405 n2st_594 n2q_594 = CK 2404 n2st_595 n2q_595.
Proof. pose proof n2pc595 as H0. unfold n2r_595 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2404 2405 None n2st_594 n2q_594 n2st_595 hz2 n2ln595 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_594) with n2q_595 in H. exact H. Qed.
Definition n2r_596 : cres := CK 2404 n2st_595 (StartupHSMach.HSM.cutl HZ 1 n2q_595).
Local Strategy expand [n2r_596].
Definition n2st_596 : acs := StartupHSMach.HSM.hole_st n2r_596 n2st_595.
Local Strategy expand [n2st_596].
Definition n2q_596 : plan := StartupHSMach.HSM.rest 1 n2q_595.
Local Strategy expand [n2q_596].
Lemma n2pc596 : n2r_596 = CErr 4 (PHandoff HZ) n2st_596.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_596)). Qed.
Lemma n2ln596 : StartupHSMach.HSM.lin 1 n2q_595 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e596 : CK 2404 n2st_595 n2q_595 = CK 2403 n2st_596 n2q_596.
Proof. pose proof n2pc596 as H0. unfold n2r_596 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2403 2404 None n2st_595 n2q_595 n2st_596 hz2 n2ln596 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_595) with n2q_596 in H. exact H. Qed.
Definition n2r_597 : cres := CK 2403 n2st_596 (StartupHSMach.HSM.cutl HZ 1 n2q_596).
Local Strategy expand [n2r_597].
Definition n2st_597 : acs := StartupHSMach.HSM.hole_st n2r_597 n2st_596.
Local Strategy expand [n2st_597].
Definition n2q_597 : plan := StartupHSMach.HSM.rest 1 n2q_596.
Local Strategy expand [n2q_597].
Lemma n2pc597 : n2r_597 = CErr 4 (PHandoff HZ) n2st_597.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_597)). Qed.
Lemma n2ln597 : StartupHSMach.HSM.lin 1 n2q_596 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e597 : CK 2403 n2st_596 n2q_596 = CK 2402 n2st_597 n2q_597.
Proof. pose proof n2pc597 as H0. unfold n2r_597 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2402 2403 None n2st_596 n2q_596 n2st_597 hz2 n2ln597 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_596) with n2q_597 in H. exact H. Qed.
Definition n2r_598 : cres := CK 2402 n2st_597 (StartupHSMach.HSM.cutl HZ 1 n2q_597).
Local Strategy expand [n2r_598].
Definition n2st_598 : acs := StartupHSMach.HSM.hole_st n2r_598 n2st_597.
Local Strategy expand [n2st_598].
Definition n2q_598 : plan := StartupHSMach.HSM.rest 1 n2q_597.
Local Strategy expand [n2q_598].
Lemma n2pc598 : n2r_598 = CErr 4 (PHandoff HZ) n2st_598.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_598)). Qed.
Lemma n2ln598 : StartupHSMach.HSM.lin 1 n2q_597 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e598 : CK 2402 n2st_597 n2q_597 = CK 2401 n2st_598 n2q_598.
Proof. pose proof n2pc598 as H0. unfold n2r_598 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2401 2402 None n2st_597 n2q_597 n2st_598 hz2 n2ln598 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_597) with n2q_598 in H. exact H. Qed.
Definition n2r_599 : cres := CK 2401 n2st_598 (StartupHSMach.HSM.cutl HZ 1 n2q_598).
Local Strategy expand [n2r_599].
Definition n2st_599 : acs := StartupHSMach.HSM.hole_st n2r_599 n2st_598.
Local Strategy expand [n2st_599].
Definition n2q_599 : plan := StartupHSMach.HSM.rest 1 n2q_598.
Local Strategy expand [n2q_599].
Lemma n2pc599 : n2r_599 = CErr 4 (PHandoff HZ) n2st_599.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_599)). Qed.
Lemma n2ln599 : StartupHSMach.HSM.lin 1 n2q_598 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e599 : CK 2401 n2st_598 n2q_598 = CK 2400 n2st_599 n2q_599.
Proof. pose proof n2pc599 as H0. unfold n2r_599 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2400 2401 None n2st_598 n2q_598 n2st_599 hz2 n2ln599 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_598) with n2q_599 in H. exact H. Qed.
Definition n2bc_600 := StartupHSRunCut.RCUT.rcut_bc n2st_599.
Local Strategy expand [n2bc_600].
Definition n2kx_600 := StartupHSRunCut.RCUT.rcut_kx n2st_599.
Local Strategy expand [n2kx_600].
Definition n2l_600_1 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_600 n2kx_600 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_599 ++ STOPS ASAN) 120 (StartupHSRunCut.RCUT.rcut_start n2st_599).
Local Strategy expand [n2l_600_1].
Lemma n2w600_1 : AsanStartupCertNCm.NCM.warm_rcl n2l_600_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_600_2 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_600 n2kx_600 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_599 ++ STOPS ASAN) 120 n2l_600_1.
Local Strategy expand [n2l_600_2].
Lemma n2w600_2 : AsanStartupCertNCm.NCM.warm_rcl n2l_600_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_600_3 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_600 n2kx_600 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_599 ++ STOPS ASAN) 120 n2l_600_2.
Local Strategy expand [n2l_600_3].
Lemma n2w600_3 : AsanStartupCertNCm.NCM.warm_rcl n2l_600_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2fs_600 : sym_state := StartupHSRunCut.RCUT.rcut_fin SEGS n2bc_600 n2kx_600 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_599 ++ STOPS ASAN) (BF - (120 + (120 + (120)))%nat) n2l_600_3.
Local Strategy expand [n2fs_600].
Lemma n2wf600 : StartupHSMach.HSM.warm_ss n2fs_600 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2lg_600 : list sentry := StartupHSMach.HSM.cl_log n2fs_600.
Local Strategy expand [n2lg_600].
Lemma n2wg600 : StartupHSMach.HSM.warm_list n2lg_600 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_600_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [n2xc_600_8].
Definition n2xc_600_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_600 (StartupHSMach.HSM.win n2lg_600 7 8 (length n2lg_600)) n2xc_600_8.
Local Strategy expand [n2xc_600_7].
Lemma n2wx600_7 : StartupHSMach.HSM.warm_pair n2xc_600_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_600_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_600 (StartupHSMach.HSM.win n2lg_600 6 8 (length n2lg_600)) n2xc_600_7.
Local Strategy expand [n2xc_600_6].
Lemma n2wx600_6 : StartupHSMach.HSM.warm_pair n2xc_600_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_600_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_600 (StartupHSMach.HSM.win n2lg_600 5 8 (length n2lg_600)) n2xc_600_6.
Local Strategy expand [n2xc_600_5].
Lemma n2wx600_5 : StartupHSMach.HSM.warm_pair n2xc_600_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_600_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_600 (StartupHSMach.HSM.win n2lg_600 4 8 (length n2lg_600)) n2xc_600_5.
Local Strategy expand [n2xc_600_4].
Lemma n2wx600_4 : StartupHSMach.HSM.warm_pair n2xc_600_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_600_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_600 (StartupHSMach.HSM.win n2lg_600 3 8 (length n2lg_600)) n2xc_600_4.
Local Strategy expand [n2xc_600_3].
Lemma n2wx600_3 : StartupHSMach.HSM.warm_pair n2xc_600_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_600_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_600 (StartupHSMach.HSM.win n2lg_600 2 8 (length n2lg_600)) n2xc_600_3.
Local Strategy expand [n2xc_600_2].
Lemma n2wx600_2 : StartupHSMach.HSM.warm_pair n2xc_600_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_600_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_600 (StartupHSMach.HSM.win n2lg_600 1 8 (length n2lg_600)) n2xc_600_2.
Local Strategy expand [n2xc_600_1].
Lemma n2wx600_1 : StartupHSMach.HSM.warm_pair n2xc_600_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_600_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_600 (StartupHSMach.HSM.win n2lg_600 0 8 (length n2lg_600)) n2xc_600_1.
Local Strategy expand [n2xc_600_0].
Lemma n2wx600_0 : StartupHSMach.HSM.warm_pair n2xc_600_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2xE600 : AxSymExec3B.AX2B.mk_stxs n2bc_600 n2lg_600 AxSymExec3B.AX2B.nt_empty = n2xc_600_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win n2bc_600 n2lg_600 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition n2sc_600 := StartupHSMach.HSM.cl_scan n2bc_600 n2fs_600 n2xc_600_0.
Local Strategy expand [n2sc_600].
Lemma n2ws600 : StartupHSMach.HSM.warm_pair n2sc_600 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2gl_600 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_600)) (fst n2xc_600_0).
Local Strategy expand [n2gl_600].
Lemma n2wl600 : AsanStartupCertN2k.N2K.warm_pt n2gl_600 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_600_0 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_600 (fst n2xc_600_0) n2gl_600 (StartupHSMach.HSM.win (s_know n2fs_600) 0 16 (length (s_know n2fs_600))) (StartupHSMach.HSM.win (fst (fst n2sc_600)) 0 16 (length (s_know n2fs_600))).
Local Strategy expand [n2en_600_0].
Lemma n2we600_0 : StartupHSMach.HSM.warm_list n2en_600_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_600_1 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_600 (fst n2xc_600_0) n2gl_600 (StartupHSMach.HSM.win (s_know n2fs_600) 1 16 (length (s_know n2fs_600))) (StartupHSMach.HSM.win (fst (fst n2sc_600)) 1 16 (length (s_know n2fs_600))).
Local Strategy expand [n2en_600_1].
Lemma n2we600_1 : StartupHSMach.HSM.warm_list n2en_600_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_600_2 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_600 (fst n2xc_600_0) n2gl_600 (StartupHSMach.HSM.win (s_know n2fs_600) 2 16 (length (s_know n2fs_600))) (StartupHSMach.HSM.win (fst (fst n2sc_600)) 2 16 (length (s_know n2fs_600))).
Local Strategy expand [n2en_600_2].
Lemma n2we600_2 : StartupHSMach.HSM.warm_list n2en_600_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_600_3 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_600 (fst n2xc_600_0) n2gl_600 (StartupHSMach.HSM.win (s_know n2fs_600) 3 16 (length (s_know n2fs_600))) (StartupHSMach.HSM.win (fst (fst n2sc_600)) 3 16 (length (s_know n2fs_600))).
Local Strategy expand [n2en_600_3].
Lemma n2we600_3 : StartupHSMach.HSM.warm_list n2en_600_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_600_4 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_600 (fst n2xc_600_0) n2gl_600 (StartupHSMach.HSM.win (s_know n2fs_600) 4 16 (length (s_know n2fs_600))) (StartupHSMach.HSM.win (fst (fst n2sc_600)) 4 16 (length (s_know n2fs_600))).
Local Strategy expand [n2en_600_4].
Lemma n2we600_4 : StartupHSMach.HSM.warm_list n2en_600_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_600_5 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_600 (fst n2xc_600_0) n2gl_600 (StartupHSMach.HSM.win (s_know n2fs_600) 5 16 (length (s_know n2fs_600))) (StartupHSMach.HSM.win (fst (fst n2sc_600)) 5 16 (length (s_know n2fs_600))).
Local Strategy expand [n2en_600_5].
Lemma n2we600_5 : StartupHSMach.HSM.warm_list n2en_600_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_600_6 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_600 (fst n2xc_600_0) n2gl_600 (StartupHSMach.HSM.win (s_know n2fs_600) 6 16 (length (s_know n2fs_600))) (StartupHSMach.HSM.win (fst (fst n2sc_600)) 6 16 (length (s_know n2fs_600))).
Local Strategy expand [n2en_600_6].
Lemma n2we600_6 : StartupHSMach.HSM.warm_list n2en_600_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_600_7 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_600 (fst n2xc_600_0) n2gl_600 (StartupHSMach.HSM.win (s_know n2fs_600) 7 16 (length (s_know n2fs_600))) (StartupHSMach.HSM.win (fst (fst n2sc_600)) 7 16 (length (s_know n2fs_600))).
Local Strategy expand [n2en_600_7].
Lemma n2we600_7 : StartupHSMach.HSM.warm_list n2en_600_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_600_8 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_600 (fst n2xc_600_0) n2gl_600 (StartupHSMach.HSM.win (s_know n2fs_600) 8 16 (length (s_know n2fs_600))) (StartupHSMach.HSM.win (fst (fst n2sc_600)) 8 16 (length (s_know n2fs_600))).
Local Strategy expand [n2en_600_8].
Lemma n2we600_8 : StartupHSMach.HSM.warm_list n2en_600_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_600_9 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_600 (fst n2xc_600_0) n2gl_600 (StartupHSMach.HSM.win (s_know n2fs_600) 9 16 (length (s_know n2fs_600))) (StartupHSMach.HSM.win (fst (fst n2sc_600)) 9 16 (length (s_know n2fs_600))).
Local Strategy expand [n2en_600_9].
Lemma n2we600_9 : StartupHSMach.HSM.warm_list n2en_600_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_600_10 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_600 (fst n2xc_600_0) n2gl_600 (StartupHSMach.HSM.win (s_know n2fs_600) 10 16 (length (s_know n2fs_600))) (StartupHSMach.HSM.win (fst (fst n2sc_600)) 10 16 (length (s_know n2fs_600))).
Local Strategy expand [n2en_600_10].
Lemma n2we600_10 : StartupHSMach.HSM.warm_list n2en_600_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_600_11 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_600 (fst n2xc_600_0) n2gl_600 (StartupHSMach.HSM.win (s_know n2fs_600) 11 16 (length (s_know n2fs_600))) (StartupHSMach.HSM.win (fst (fst n2sc_600)) 11 16 (length (s_know n2fs_600))).
Local Strategy expand [n2en_600_11].
Lemma n2we600_11 : StartupHSMach.HSM.warm_list n2en_600_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_600_12 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_600 (fst n2xc_600_0) n2gl_600 (StartupHSMach.HSM.win (s_know n2fs_600) 12 16 (length (s_know n2fs_600))) (StartupHSMach.HSM.win (fst (fst n2sc_600)) 12 16 (length (s_know n2fs_600))).
Local Strategy expand [n2en_600_12].
Lemma n2we600_12 : StartupHSMach.HSM.warm_list n2en_600_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_600_13 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_600 (fst n2xc_600_0) n2gl_600 (StartupHSMach.HSM.win (s_know n2fs_600) 13 16 (length (s_know n2fs_600))) (StartupHSMach.HSM.win (fst (fst n2sc_600)) 13 16 (length (s_know n2fs_600))).
Local Strategy expand [n2en_600_13].
Lemma n2we600_13 : StartupHSMach.HSM.warm_list n2en_600_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_600_14 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_600 (fst n2xc_600_0) n2gl_600 (StartupHSMach.HSM.win (s_know n2fs_600) 14 16 (length (s_know n2fs_600))) (StartupHSMach.HSM.win (fst (fst n2sc_600)) 14 16 (length (s_know n2fs_600))).
Local Strategy expand [n2en_600_14].
Lemma n2we600_14 : StartupHSMach.HSM.warm_list n2en_600_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_600_15 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_600 (fst n2xc_600_0) n2gl_600 (StartupHSMach.HSM.win (s_know n2fs_600) 15 16 (length (s_know n2fs_600))) (StartupHSMach.HSM.win (fst (fst n2sc_600)) 15 16 (length (s_know n2fs_600))).
Local Strategy expand [n2en_600_15].
Lemma n2we600_15 : StartupHSMach.HSM.warm_list n2en_600_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_600 : list kentry := concat [n2en_600_0; n2en_600_1; n2en_600_2; n2en_600_3; n2en_600_4; n2en_600_5; n2en_600_6; n2en_600_7; n2en_600_8; n2en_600_9; n2en_600_10; n2en_600_11; n2en_600_12; n2en_600_13; n2en_600_14; n2en_600_15].
Local Strategy expand [n2en_600].
Lemma n2eE600 : AxSymExec3B.AX2B.entriesG n2bc_600 (fst n2xc_600_0) n2gl_600 (s_know n2fs_600) (fst (fst n2sc_600)) = n2en_600.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win n2bc_600 (fst n2xc_600_0) n2gl_600 (s_know n2fs_600) (fst (fst n2sc_600)) 16 eq_refl). reflexivity. Qed.
Definition n2st_600 : acs := StartupHSMach.HSM.cl_mk 453 n2st_599 n2fs_600 (StartupHSMach.HSM.cl_kn n2fs_600 n2lg_600 (StartupHSMach.HSM.cl_sp n2bc_600 n2xc_600_0) n2en_600).
Local Strategy expand [n2st_600].
Lemma n2wt600 : StartupHSMach.HSM.warm_acs n2st_600 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2q_600 : plan := StartupHSMach.HSM.rest 1 n2q_599.
Local Strategy expand [n2q_600].
Lemma n2gE600 : StartupHSMach.HSM.cl_log n2fs_600 = n2lg_600.
Proof. exact eq_refl. Qed.
Lemma n2xF600 : StartupHSMach.HSM.cl_stx n2bc_600 n2lg_600 = n2xc_600_0.
Proof. exact n2xE600. Qed.
Lemma n2sE600 : StartupHSMach.HSM.cl_scan n2bc_600 n2fs_600 n2xc_600_0 = n2sc_600.
Proof. exact eq_refl. Qed.
Lemma n2lE600 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_600)) (fst n2xc_600_0) = n2gl_600.
Proof. exact eq_refl. Qed.
Lemma n2eF600 : StartupHSMach.HSM.cl_en n2bc_600 n2fs_600 n2xc_600_0 (StartupHSMach.HSM.cl_scan n2bc_600 n2fs_600 n2xc_600_0) = n2en_600.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite n2sE600. rewrite n2lE600. exact n2eE600. Qed.
Lemma n2cc600 : StartupHSRunCut.RCUT.rcut_close 453 n2bc_600 n2st_599 n2fs_600 = Some n2st_600.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts 453 n2bc_600 n2st_599 n2fs_600). rewrite n2gE600. rewrite n2xF600. rewrite n2eF600. exact eq_refl. Qed.
Lemma n2ra600 : StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_600 n2kx_600 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_599 ++ STOPS ASAN) (120 + (120 + (120)))%nat (StartupHSRunCut.RCUT.rcut_start n2st_599) = n2l_600_3.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_600_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_600_2; reflexivity|]. unfold n2l_600_3; reflexivity. Qed.
Lemma n2bk600 : StartupHSRunCut.RCUT.rcut_bc n2st_599 = n2bc_600.
Proof. unfold n2bc_600. reflexivity. Qed.
Lemma n2kk600 : StartupHSRunCut.RCUT.rcut_kx n2st_599 = n2kx_600.
Proof. unfold n2kx_600. reflexivity. Qed.
Lemma n2qr600 : n2q_599 = PRun (AsanStartupCertNCm.NCM.pr_stops n2q_599) (AsanStartupCertNCm.NCM.pr_k n2q_599).
Proof. vm_cast_no_check (@eq_refl plan n2q_599). Qed.
Lemma n2fk600 : fresh_ok 453 n2st_599 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2lq600 : Nat.leb (120 + (120 + (120)))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e600 : CK 2400 n2st_599 n2q_599 = CK 2399 n2st_600 n2q_600.
Proof. pose proof n2cc600 as H0. unfold n2fs_600 in H0. refine (eq_trans (f_equal (fun p => CK 2400 n2st_599 p) n2qr600) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF 2399 n2st_599 (AsanStartupCertNCm.NCM.pr_stops n2q_599) (AsanStartupCertNCm.NCM.pr_k n2q_599) (120 + (120 + (120)))%nat n2bc_600 n2kx_600 n2l_600_3 n2st_600 n2bk600 n2kk600 n2fk600 n2lq600 n2ra600 H0) as H. change (AsanStartupCertNCm.NCM.pr_k n2q_599) with n2q_600 in H. exact H. Qed.
Definition n2r_601 : cres := CK 2399 n2st_600 (StartupHSMach.HSM.cutl HZ 1 n2q_600).
Local Strategy expand [n2r_601].
Definition n2st_601 : acs := StartupHSMach.HSM.hole_st n2r_601 n2st_600.
Local Strategy expand [n2st_601].
Definition n2q_601 : plan := StartupHSMach.HSM.rest 1 n2q_600.
Local Strategy expand [n2q_601].
Lemma n2pc601 : n2r_601 = CErr 4 (PHandoff HZ) n2st_601.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_601)). Qed.
Lemma n2ln601 : StartupHSMach.HSM.lin 1 n2q_600 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e601 : CK 2399 n2st_600 n2q_600 = CK 2398 n2st_601 n2q_601.
Proof. pose proof n2pc601 as H0. unfold n2r_601 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2398 2399 None n2st_600 n2q_600 n2st_601 hz2 n2ln601 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_600) with n2q_601 in H. exact H. Qed.
Definition n2bc_602 := StartupHSRunCut.RCUT.rcut_bc n2st_601.
Local Strategy expand [n2bc_602].
Definition n2kx_602 := StartupHSRunCut.RCUT.rcut_kx n2st_601.
Local Strategy expand [n2kx_602].
Definition n2l_602_1 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_602 n2kx_602 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_601 ++ STOPS ASAN) 300 (StartupHSRunCut.RCUT.rcut_start n2st_601).
Local Strategy expand [n2l_602_1].
Lemma n2w602_1 : AsanStartupCertNCm.NCM.warm_rcl n2l_602_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_602_2 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_602 n2kx_602 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_601 ++ STOPS ASAN) 300 n2l_602_1.
Local Strategy expand [n2l_602_2].
Lemma n2w602_2 : AsanStartupCertNCm.NCM.warm_rcl n2l_602_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_602_3 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_602 n2kx_602 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_601 ++ STOPS ASAN) 300 n2l_602_2.
Local Strategy expand [n2l_602_3].
Lemma n2w602_3 : AsanStartupCertNCm.NCM.warm_rcl n2l_602_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_602_4 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_602 n2kx_602 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_601 ++ STOPS ASAN) 300 n2l_602_3.
Local Strategy expand [n2l_602_4].
Lemma n2w602_4 : AsanStartupCertNCm.NCM.warm_rcl n2l_602_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2fs_602 : sym_state := StartupHSRunCut.RCUT.rcut_fin SEGS n2bc_602 n2kx_602 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_601 ++ STOPS ASAN) (BF - (300 + (300 + (300 + (300))))%nat) n2l_602_4.
Local Strategy expand [n2fs_602].
Lemma n2wf602 : StartupHSMach.HSM.warm_ss n2fs_602 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2lg_602 : list sentry := StartupHSMach.HSM.cl_log n2fs_602.
Local Strategy expand [n2lg_602].
Lemma n2wg602 : StartupHSMach.HSM.warm_list n2lg_602 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_602_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [n2xc_602_8].
Definition n2xc_602_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_602 (StartupHSMach.HSM.win n2lg_602 7 8 (length n2lg_602)) n2xc_602_8.
Local Strategy expand [n2xc_602_7].
Lemma n2wx602_7 : StartupHSMach.HSM.warm_pair n2xc_602_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_602_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_602 (StartupHSMach.HSM.win n2lg_602 6 8 (length n2lg_602)) n2xc_602_7.
Local Strategy expand [n2xc_602_6].
Lemma n2wx602_6 : StartupHSMach.HSM.warm_pair n2xc_602_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_602_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_602 (StartupHSMach.HSM.win n2lg_602 5 8 (length n2lg_602)) n2xc_602_6.
Local Strategy expand [n2xc_602_5].
Lemma n2wx602_5 : StartupHSMach.HSM.warm_pair n2xc_602_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_602_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_602 (StartupHSMach.HSM.win n2lg_602 4 8 (length n2lg_602)) n2xc_602_5.
Local Strategy expand [n2xc_602_4].
Lemma n2wx602_4 : StartupHSMach.HSM.warm_pair n2xc_602_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_602_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_602 (StartupHSMach.HSM.win n2lg_602 3 8 (length n2lg_602)) n2xc_602_4.
Local Strategy expand [n2xc_602_3].
Lemma n2wx602_3 : StartupHSMach.HSM.warm_pair n2xc_602_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_602_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_602 (StartupHSMach.HSM.win n2lg_602 2 8 (length n2lg_602)) n2xc_602_3.
Local Strategy expand [n2xc_602_2].
Lemma n2wx602_2 : StartupHSMach.HSM.warm_pair n2xc_602_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_602_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_602 (StartupHSMach.HSM.win n2lg_602 1 8 (length n2lg_602)) n2xc_602_2.
Local Strategy expand [n2xc_602_1].
Lemma n2wx602_1 : StartupHSMach.HSM.warm_pair n2xc_602_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_602_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_602 (StartupHSMach.HSM.win n2lg_602 0 8 (length n2lg_602)) n2xc_602_1.
Local Strategy expand [n2xc_602_0].
Lemma n2wx602_0 : StartupHSMach.HSM.warm_pair n2xc_602_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2xE602 : AxSymExec3B.AX2B.mk_stxs n2bc_602 n2lg_602 AxSymExec3B.AX2B.nt_empty = n2xc_602_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win n2bc_602 n2lg_602 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition n2sc_602 := StartupHSMach.HSM.cl_scan n2bc_602 n2fs_602 n2xc_602_0.
Local Strategy expand [n2sc_602].
Lemma n2ws602 : StartupHSMach.HSM.warm_pair n2sc_602 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2gl_602 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_602)) (fst n2xc_602_0).
Local Strategy expand [n2gl_602].
Lemma n2wl602 : AsanStartupCertN2k.N2K.warm_pt n2gl_602 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_602_0 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_602 (fst n2xc_602_0) n2gl_602 (StartupHSMach.HSM.win (s_know n2fs_602) 0 16 (length (s_know n2fs_602))) (StartupHSMach.HSM.win (fst (fst n2sc_602)) 0 16 (length (s_know n2fs_602))).
Local Strategy expand [n2en_602_0].
Lemma n2we602_0 : StartupHSMach.HSM.warm_list n2en_602_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_602_1 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_602 (fst n2xc_602_0) n2gl_602 (StartupHSMach.HSM.win (s_know n2fs_602) 1 16 (length (s_know n2fs_602))) (StartupHSMach.HSM.win (fst (fst n2sc_602)) 1 16 (length (s_know n2fs_602))).
Local Strategy expand [n2en_602_1].
Lemma n2we602_1 : StartupHSMach.HSM.warm_list n2en_602_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_602_2 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_602 (fst n2xc_602_0) n2gl_602 (StartupHSMach.HSM.win (s_know n2fs_602) 2 16 (length (s_know n2fs_602))) (StartupHSMach.HSM.win (fst (fst n2sc_602)) 2 16 (length (s_know n2fs_602))).
Local Strategy expand [n2en_602_2].
Lemma n2we602_2 : StartupHSMach.HSM.warm_list n2en_602_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_602_3 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_602 (fst n2xc_602_0) n2gl_602 (StartupHSMach.HSM.win (s_know n2fs_602) 3 16 (length (s_know n2fs_602))) (StartupHSMach.HSM.win (fst (fst n2sc_602)) 3 16 (length (s_know n2fs_602))).
Local Strategy expand [n2en_602_3].
Lemma n2we602_3 : StartupHSMach.HSM.warm_list n2en_602_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_602_4 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_602 (fst n2xc_602_0) n2gl_602 (StartupHSMach.HSM.win (s_know n2fs_602) 4 16 (length (s_know n2fs_602))) (StartupHSMach.HSM.win (fst (fst n2sc_602)) 4 16 (length (s_know n2fs_602))).
Local Strategy expand [n2en_602_4].
Lemma n2we602_4 : StartupHSMach.HSM.warm_list n2en_602_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_602_5 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_602 (fst n2xc_602_0) n2gl_602 (StartupHSMach.HSM.win (s_know n2fs_602) 5 16 (length (s_know n2fs_602))) (StartupHSMach.HSM.win (fst (fst n2sc_602)) 5 16 (length (s_know n2fs_602))).
Local Strategy expand [n2en_602_5].
Lemma n2we602_5 : StartupHSMach.HSM.warm_list n2en_602_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_602_6 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_602 (fst n2xc_602_0) n2gl_602 (StartupHSMach.HSM.win (s_know n2fs_602) 6 16 (length (s_know n2fs_602))) (StartupHSMach.HSM.win (fst (fst n2sc_602)) 6 16 (length (s_know n2fs_602))).
Local Strategy expand [n2en_602_6].
Lemma n2we602_6 : StartupHSMach.HSM.warm_list n2en_602_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_602_7 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_602 (fst n2xc_602_0) n2gl_602 (StartupHSMach.HSM.win (s_know n2fs_602) 7 16 (length (s_know n2fs_602))) (StartupHSMach.HSM.win (fst (fst n2sc_602)) 7 16 (length (s_know n2fs_602))).
Local Strategy expand [n2en_602_7].
Lemma n2we602_7 : StartupHSMach.HSM.warm_list n2en_602_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_602_8 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_602 (fst n2xc_602_0) n2gl_602 (StartupHSMach.HSM.win (s_know n2fs_602) 8 16 (length (s_know n2fs_602))) (StartupHSMach.HSM.win (fst (fst n2sc_602)) 8 16 (length (s_know n2fs_602))).
Local Strategy expand [n2en_602_8].
Lemma n2we602_8 : StartupHSMach.HSM.warm_list n2en_602_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_602_9 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_602 (fst n2xc_602_0) n2gl_602 (StartupHSMach.HSM.win (s_know n2fs_602) 9 16 (length (s_know n2fs_602))) (StartupHSMach.HSM.win (fst (fst n2sc_602)) 9 16 (length (s_know n2fs_602))).
Local Strategy expand [n2en_602_9].
Lemma n2we602_9 : StartupHSMach.HSM.warm_list n2en_602_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_602_10 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_602 (fst n2xc_602_0) n2gl_602 (StartupHSMach.HSM.win (s_know n2fs_602) 10 16 (length (s_know n2fs_602))) (StartupHSMach.HSM.win (fst (fst n2sc_602)) 10 16 (length (s_know n2fs_602))).
Local Strategy expand [n2en_602_10].
Lemma n2we602_10 : StartupHSMach.HSM.warm_list n2en_602_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_602_11 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_602 (fst n2xc_602_0) n2gl_602 (StartupHSMach.HSM.win (s_know n2fs_602) 11 16 (length (s_know n2fs_602))) (StartupHSMach.HSM.win (fst (fst n2sc_602)) 11 16 (length (s_know n2fs_602))).
Local Strategy expand [n2en_602_11].
Lemma n2we602_11 : StartupHSMach.HSM.warm_list n2en_602_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_602_12 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_602 (fst n2xc_602_0) n2gl_602 (StartupHSMach.HSM.win (s_know n2fs_602) 12 16 (length (s_know n2fs_602))) (StartupHSMach.HSM.win (fst (fst n2sc_602)) 12 16 (length (s_know n2fs_602))).
Local Strategy expand [n2en_602_12].
Lemma n2we602_12 : StartupHSMach.HSM.warm_list n2en_602_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_602_13 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_602 (fst n2xc_602_0) n2gl_602 (StartupHSMach.HSM.win (s_know n2fs_602) 13 16 (length (s_know n2fs_602))) (StartupHSMach.HSM.win (fst (fst n2sc_602)) 13 16 (length (s_know n2fs_602))).
Local Strategy expand [n2en_602_13].
Lemma n2we602_13 : StartupHSMach.HSM.warm_list n2en_602_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_602_14 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_602 (fst n2xc_602_0) n2gl_602 (StartupHSMach.HSM.win (s_know n2fs_602) 14 16 (length (s_know n2fs_602))) (StartupHSMach.HSM.win (fst (fst n2sc_602)) 14 16 (length (s_know n2fs_602))).
Local Strategy expand [n2en_602_14].
Lemma n2we602_14 : StartupHSMach.HSM.warm_list n2en_602_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_602_15 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_602 (fst n2xc_602_0) n2gl_602 (StartupHSMach.HSM.win (s_know n2fs_602) 15 16 (length (s_know n2fs_602))) (StartupHSMach.HSM.win (fst (fst n2sc_602)) 15 16 (length (s_know n2fs_602))).
Local Strategy expand [n2en_602_15].
Lemma n2we602_15 : StartupHSMach.HSM.warm_list n2en_602_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_602 : list kentry := concat [n2en_602_0; n2en_602_1; n2en_602_2; n2en_602_3; n2en_602_4; n2en_602_5; n2en_602_6; n2en_602_7; n2en_602_8; n2en_602_9; n2en_602_10; n2en_602_11; n2en_602_12; n2en_602_13; n2en_602_14; n2en_602_15].
Local Strategy expand [n2en_602].
Lemma n2eE602 : AxSymExec3B.AX2B.entriesG n2bc_602 (fst n2xc_602_0) n2gl_602 (s_know n2fs_602) (fst (fst n2sc_602)) = n2en_602.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win n2bc_602 (fst n2xc_602_0) n2gl_602 (s_know n2fs_602) (fst (fst n2sc_602)) 16 eq_refl). reflexivity. Qed.
Definition n2st_602 : acs := StartupHSMach.HSM.cl_mk 453 n2st_601 n2fs_602 (StartupHSMach.HSM.cl_kn n2fs_602 n2lg_602 (StartupHSMach.HSM.cl_sp n2bc_602 n2xc_602_0) n2en_602).
Local Strategy expand [n2st_602].
Lemma n2wt602 : StartupHSMach.HSM.warm_acs n2st_602 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2q_602 : plan := StartupHSMach.HSM.rest 1 n2q_601.
Local Strategy expand [n2q_602].
Lemma n2gE602 : StartupHSMach.HSM.cl_log n2fs_602 = n2lg_602.
Proof. exact eq_refl. Qed.
Lemma n2xF602 : StartupHSMach.HSM.cl_stx n2bc_602 n2lg_602 = n2xc_602_0.
Proof. exact n2xE602. Qed.
Lemma n2sE602 : StartupHSMach.HSM.cl_scan n2bc_602 n2fs_602 n2xc_602_0 = n2sc_602.
Proof. exact eq_refl. Qed.
Lemma n2lE602 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_602)) (fst n2xc_602_0) = n2gl_602.
Proof. exact eq_refl. Qed.
Lemma n2eF602 : StartupHSMach.HSM.cl_en n2bc_602 n2fs_602 n2xc_602_0 (StartupHSMach.HSM.cl_scan n2bc_602 n2fs_602 n2xc_602_0) = n2en_602.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite n2sE602. rewrite n2lE602. exact n2eE602. Qed.
Lemma n2cc602 : StartupHSRunCut.RCUT.rcut_close 453 n2bc_602 n2st_601 n2fs_602 = Some n2st_602.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts 453 n2bc_602 n2st_601 n2fs_602). rewrite n2gE602. rewrite n2xF602. rewrite n2eF602. exact eq_refl. Qed.
Lemma n2ra602 : StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_602 n2kx_602 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_601 ++ STOPS ASAN) (300 + (300 + (300 + (300))))%nat (StartupHSRunCut.RCUT.rcut_start n2st_601) = n2l_602_4.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_602_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_602_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_602_3; reflexivity|]. unfold n2l_602_4; reflexivity. Qed.
Lemma n2bk602 : StartupHSRunCut.RCUT.rcut_bc n2st_601 = n2bc_602.
Proof. unfold n2bc_602. reflexivity. Qed.
Lemma n2kk602 : StartupHSRunCut.RCUT.rcut_kx n2st_601 = n2kx_602.
Proof. unfold n2kx_602. reflexivity. Qed.
Lemma n2qr602 : n2q_601 = PRun (AsanStartupCertNCm.NCM.pr_stops n2q_601) (AsanStartupCertNCm.NCM.pr_k n2q_601).
Proof. vm_cast_no_check (@eq_refl plan n2q_601). Qed.
Lemma n2fk602 : fresh_ok 453 n2st_601 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2lq602 : Nat.leb (300 + (300 + (300 + (300))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e602 : CK 2398 n2st_601 n2q_601 = CK 2397 n2st_602 n2q_602.
Proof. pose proof n2cc602 as H0. unfold n2fs_602 in H0. refine (eq_trans (f_equal (fun p => CK 2398 n2st_601 p) n2qr602) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF 2397 n2st_601 (AsanStartupCertNCm.NCM.pr_stops n2q_601) (AsanStartupCertNCm.NCM.pr_k n2q_601) (300 + (300 + (300 + (300))))%nat n2bc_602 n2kx_602 n2l_602_4 n2st_602 n2bk602 n2kk602 n2fk602 n2lq602 n2ra602 H0) as H. change (AsanStartupCertNCm.NCM.pr_k n2q_601) with n2q_602 in H. exact H. Qed.
Definition n2r_603 : cres := CK 2397 n2st_602 (StartupHSMach.HSM.cutl HZ 1 n2q_602).
Local Strategy expand [n2r_603].
Definition n2st_603 : acs := StartupHSMach.HSM.hole_st n2r_603 n2st_602.
Local Strategy expand [n2st_603].
Definition n2q_603 : plan := StartupHSMach.HSM.rest 1 n2q_602.
Local Strategy expand [n2q_603].
Lemma n2pc603 : n2r_603 = CErr 4 (PHandoff HZ) n2st_603.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_603)). Qed.
Lemma n2ln603 : StartupHSMach.HSM.lin 1 n2q_602 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e603 : CK 2397 n2st_602 n2q_602 = CK 2396 n2st_603 n2q_603.
Proof. pose proof n2pc603 as H0. unfold n2r_603 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2396 2397 None n2st_602 n2q_602 n2st_603 hz2 n2ln603 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_602) with n2q_603 in H. exact H. Qed.
Lemma n2hq1 : n2q_603 = PHandoff (StartupHSMach.HSM.leaf_h n2q_603).
Proof. vm_cast_no_check (@eq_refl plan n2q_603). Qed.
Definition n2ch_1 : acs := StartupHSMach.HSM.opt_st (HSr (StartupHSMach.HSM.leaf_h n2q_603)) n2st_603.
Local Strategy expand [n2ch_1].
Lemma n2hh1 : HSr (StartupHSMach.HSM.leaf_h n2q_603) = Some n2ch_1.
Proof. vm_cast_no_check (@eq_refl (option acs) (Some n2ch_1)). Qed.
Lemma n2hp1 : StartupHSMach.HSM.ent_pre n2st_603 (Some n2ch_1) = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw1_0 : StartupHSMach.HSM.ent_win n2st_603 (Some n2ch_1) 0 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw1_1 : StartupHSMach.HSM.ent_win n2st_603 (Some n2ch_1) 1 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw1_2 : StartupHSMach.HSM.ent_win n2st_603 (Some n2ch_1) 2 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw1_3 : StartupHSMach.HSM.ent_win n2st_603 (Some n2ch_1) 3 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw1_4 : StartupHSMach.HSM.ent_win n2st_603 (Some n2ch_1) 4 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw1_5 : StartupHSMach.HSM.ent_win n2st_603 (Some n2ch_1) 5 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw1_6 : StartupHSMach.HSM.ent_win n2st_603 (Some n2ch_1) 6 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw1_7 : StartupHSMach.HSM.ent_win n2st_603 (Some n2ch_1) 7 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw1_8 : StartupHSMach.HSM.ent_win n2st_603 (Some n2ch_1) 8 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw1_9 : StartupHSMach.HSM.ent_win n2st_603 (Some n2ch_1) 9 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw1_10 : StartupHSMach.HSM.ent_win n2st_603 (Some n2ch_1) 10 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw1_11 : StartupHSMach.HSM.ent_win n2st_603 (Some n2ch_1) 11 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw1_12 : StartupHSMach.HSM.ent_win n2st_603 (Some n2ch_1) 12 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw1_13 : StartupHSMach.HSM.ent_win n2st_603 (Some n2ch_1) 13 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw1_14 : StartupHSMach.HSM.ent_win n2st_603 (Some n2ch_1) 14 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw1_15 : StartupHSMach.HSM.ent_win n2st_603 (Some n2ch_1) 15 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2ha1 : forallb (fun b => b) (map (fun i => StartupHSMach.HSM.ent_win n2st_603 (Some n2ch_1) i 16) (seq 0 16)) = true.
Proof. cbn [seq map forallb]. rewrite n2hw1_0, n2hw1_1, n2hw1_2, n2hw1_3, n2hw1_4, n2hw1_5, n2hw1_6, n2hw1_7, n2hw1_8, n2hw1_9, n2hw1_10, n2hw1_11, n2hw1_12, n2hw1_13, n2hw1_14, n2hw1_15. reflexivity. Qed.
Lemma n2lf1 : CK 2396 n2st_603 n2q_603 = COk (AsanStartupCertNCm.NCM.lf_sh n2q_603).
Proof. refine (eq_trans (f_equal (fun p => CK 2396 n2st_603 p) n2hq1) _). refine (eq_trans (AsanStartupCertN2k.N2K.leaf_ok SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF 2395 n2st_603 (StartupHSMach.HSM.leaf_h n2q_603) n2ch_1 16 eq_refl n2hh1 n2hp1 n2ha1) _). vm_cast_no_check (@eq_refl cres (COk (AsanStartupCertNCm.NCM.lf_sh n2q_603))). Qed.
