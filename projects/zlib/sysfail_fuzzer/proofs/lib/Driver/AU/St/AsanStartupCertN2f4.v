(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require AxSymExec3B.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import AsanPlanCore AsanPlan StartupPlan2Asan AsanHoleStates AsanHSChains.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require StartupHSMach StartupHSTab2_4 StartupHSRunCut AsanStartupCertNCm AsanStartupCertN2k.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require StartupHSMmap AsanStartupCertN2mm.
Import APC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require AsanStartupCertN2f1 AsanStartupCertN2f2 AsanStartupCertN2f3.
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

Definition n2r_467 : cres := CK 2533 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanStartupCertN2f3.n2xs_3 (StartupHSMach.HSM.cutl HZ 1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanStartupCertN2f3.n2xq_3).
Local Strategy expand [n2r_467].
Definition n2st_467 : acs := StartupHSMach.HSM.hole_st n2r_467 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanStartupCertN2f3.n2xs_3.
Local Strategy expand [n2st_467].
Definition n2q_467 : plan := StartupHSMach.HSM.rest 1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanStartupCertN2f3.n2xq_3.
Local Strategy expand [n2q_467].
Lemma n2pc467 : n2r_467 = CErr 4 (PHandoff HZ) n2st_467.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_467)). Qed.
Lemma n2ln467 : StartupHSMach.HSM.lin 1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanStartupCertN2f3.n2xq_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e467 : CK 2533 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanStartupCertN2f3.n2xs_3 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanStartupCertN2f3.n2xq_3 = CK 2532 n2st_467 n2q_467.
Proof. pose proof n2pc467 as H0. unfold n2r_467 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2532 2533 None OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanStartupCertN2f3.n2xs_3 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanStartupCertN2f3.n2xq_3 n2st_467 hz2 n2ln467 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanStartupCertN2f3.n2xq_3) with n2q_467 in H. exact H. Qed.
Definition n2r_468 : cres := CK 2532 n2st_467 (StartupHSMach.HSM.cutl HZ 1 n2q_467).
Local Strategy expand [n2r_468].
Definition n2st_468 : acs := StartupHSMach.HSM.hole_st n2r_468 n2st_467.
Local Strategy expand [n2st_468].
Definition n2q_468 : plan := StartupHSMach.HSM.rest 1 n2q_467.
Local Strategy expand [n2q_468].
Lemma n2pc468 : n2r_468 = CErr 4 (PHandoff HZ) n2st_468.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_468)). Qed.
Lemma n2ln468 : StartupHSMach.HSM.lin 1 n2q_467 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e468 : CK 2532 n2st_467 n2q_467 = CK 2531 n2st_468 n2q_468.
Proof. pose proof n2pc468 as H0. unfold n2r_468 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2531 2532 None n2st_467 n2q_467 n2st_468 hz2 n2ln468 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_467) with n2q_468 in H. exact H. Qed.
Definition n2r_469 : cres := CK 2531 n2st_468 (StartupHSMach.HSM.cutl HZ 1 n2q_468).
Local Strategy expand [n2r_469].
Definition n2st_469 : acs := StartupHSMach.HSM.hole_st n2r_469 n2st_468.
Local Strategy expand [n2st_469].
Definition n2q_469 : plan := StartupHSMach.HSM.rest 1 n2q_468.
Local Strategy expand [n2q_469].
Lemma n2pc469 : n2r_469 = CErr 4 (PHandoff HZ) n2st_469.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_469)). Qed.
Lemma n2ln469 : StartupHSMach.HSM.lin 1 n2q_468 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e469 : CK 2531 n2st_468 n2q_468 = CK 2530 n2st_469 n2q_469.
Proof. pose proof n2pc469 as H0. unfold n2r_469 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2530 2531 None n2st_468 n2q_468 n2st_469 hz2 n2ln469 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_468) with n2q_469 in H. exact H. Qed.
Definition n2r_470 : cres := CK 2530 n2st_469 (StartupHSMach.HSM.cutl HZ 1 n2q_469).
Local Strategy expand [n2r_470].
Definition n2st_470 : acs := StartupHSMach.HSM.hole_st n2r_470 n2st_469.
Local Strategy expand [n2st_470].
Definition n2q_470 : plan := StartupHSMach.HSM.rest 1 n2q_469.
Local Strategy expand [n2q_470].
Lemma n2pc470 : n2r_470 = CErr 4 (PHandoff HZ) n2st_470.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_470)). Qed.
Lemma n2ln470 : StartupHSMach.HSM.lin 1 n2q_469 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e470 : CK 2530 n2st_469 n2q_469 = CK 2529 n2st_470 n2q_470.
Proof. pose proof n2pc470 as H0. unfold n2r_470 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2529 2530 None n2st_469 n2q_469 n2st_470 hz2 n2ln470 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_469) with n2q_470 in H. exact H. Qed.
Definition n2r_471 : cres := CK 2529 n2st_470 (StartupHSMach.HSM.cutl HZ 1 n2q_470).
Local Strategy expand [n2r_471].
Definition n2st_471 : acs := StartupHSMach.HSM.hole_st n2r_471 n2st_470.
Local Strategy expand [n2st_471].
Definition n2q_471 : plan := StartupHSMach.HSM.rest 1 n2q_470.
Local Strategy expand [n2q_471].
Lemma n2pc471 : n2r_471 = CErr 4 (PHandoff HZ) n2st_471.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_471)). Qed.
Lemma n2ln471 : StartupHSMach.HSM.lin 1 n2q_470 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e471 : CK 2529 n2st_470 n2q_470 = CK 2528 n2st_471 n2q_471.
Proof. pose proof n2pc471 as H0. unfold n2r_471 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2528 2529 None n2st_470 n2q_470 n2st_471 hz2 n2ln471 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_470) with n2q_471 in H. exact H. Qed.
Definition n2r_472 : cres := CK 2528 n2st_471 (StartupHSMach.HSM.cutl HZ 1 n2q_471).
Local Strategy expand [n2r_472].
Definition n2st_472 : acs := StartupHSMach.HSM.hole_st n2r_472 n2st_471.
Local Strategy expand [n2st_472].
Definition n2q_472 : plan := StartupHSMach.HSM.rest 1 n2q_471.
Local Strategy expand [n2q_472].
Lemma n2pc472 : n2r_472 = CErr 4 (PHandoff HZ) n2st_472.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_472)). Qed.
Lemma n2ln472 : StartupHSMach.HSM.lin 1 n2q_471 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e472 : CK 2528 n2st_471 n2q_471 = CK 2527 n2st_472 n2q_472.
Proof. pose proof n2pc472 as H0. unfold n2r_472 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2527 2528 None n2st_471 n2q_471 n2st_472 hz2 n2ln472 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_471) with n2q_472 in H. exact H. Qed.
Definition n2r_473 : cres := CK 2527 n2st_472 (StartupHSMach.HSM.cutl HZ 1 n2q_472).
Local Strategy expand [n2r_473].
Definition n2st_473 : acs := StartupHSMach.HSM.hole_st n2r_473 n2st_472.
Local Strategy expand [n2st_473].
Definition n2q_473 : plan := StartupHSMach.HSM.rest 1 n2q_472.
Local Strategy expand [n2q_473].
Lemma n2pc473 : n2r_473 = CErr 4 (PHandoff HZ) n2st_473.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_473)). Qed.
Lemma n2ln473 : StartupHSMach.HSM.lin 1 n2q_472 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e473 : CK 2527 n2st_472 n2q_472 = CK 2526 n2st_473 n2q_473.
Proof. pose proof n2pc473 as H0. unfold n2r_473 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2526 2527 None n2st_472 n2q_472 n2st_473 hz2 n2ln473 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_472) with n2q_473 in H. exact H. Qed.
Definition n2r_474 : cres := CK 2526 n2st_473 (StartupHSMach.HSM.cutl HZ 1 n2q_473).
Local Strategy expand [n2r_474].
Definition n2st_474 : acs := StartupHSMach.HSM.hole_st n2r_474 n2st_473.
Local Strategy expand [n2st_474].
Definition n2q_474 : plan := StartupHSMach.HSM.rest 1 n2q_473.
Local Strategy expand [n2q_474].
Lemma n2pc474 : n2r_474 = CErr 4 (PHandoff HZ) n2st_474.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_474)). Qed.
Lemma n2ln474 : StartupHSMach.HSM.lin 1 n2q_473 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e474 : CK 2526 n2st_473 n2q_473 = CK 2525 n2st_474 n2q_474.
Proof. pose proof n2pc474 as H0. unfold n2r_474 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2525 2526 None n2st_473 n2q_473 n2st_474 hz2 n2ln474 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_473) with n2q_474 in H. exact H. Qed.
Definition n2r_475 : cres := CK 2525 n2st_474 (StartupHSMach.HSM.cutl HZ 1 n2q_474).
Local Strategy expand [n2r_475].
Definition n2st_475 : acs := StartupHSMach.HSM.hole_st n2r_475 n2st_474.
Local Strategy expand [n2st_475].
Definition n2q_475 : plan := StartupHSMach.HSM.rest 1 n2q_474.
Local Strategy expand [n2q_475].
Lemma n2pc475 : n2r_475 = CErr 4 (PHandoff HZ) n2st_475.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_475)). Qed.
Lemma n2ln475 : StartupHSMach.HSM.lin 1 n2q_474 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e475 : CK 2525 n2st_474 n2q_474 = CK 2524 n2st_475 n2q_475.
Proof. pose proof n2pc475 as H0. unfold n2r_475 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2524 2525 None n2st_474 n2q_474 n2st_475 hz2 n2ln475 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_474) with n2q_475 in H. exact H. Qed.
Definition n2r_476 : cres := CK 2524 n2st_475 (StartupHSMach.HSM.cutl HZ 1 n2q_475).
Local Strategy expand [n2r_476].
Definition n2st_476 : acs := StartupHSMach.HSM.hole_st n2r_476 n2st_475.
Local Strategy expand [n2st_476].
Definition n2q_476 : plan := StartupHSMach.HSM.rest 1 n2q_475.
Local Strategy expand [n2q_476].
Lemma n2pc476 : n2r_476 = CErr 4 (PHandoff HZ) n2st_476.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_476)). Qed.
Lemma n2ln476 : StartupHSMach.HSM.lin 1 n2q_475 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e476 : CK 2524 n2st_475 n2q_475 = CK 2523 n2st_476 n2q_476.
Proof. pose proof n2pc476 as H0. unfold n2r_476 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2523 2524 None n2st_475 n2q_475 n2st_476 hz2 n2ln476 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_475) with n2q_476 in H. exact H. Qed.
Definition n2r_477 : cres := CK 2523 n2st_476 (StartupHSMach.HSM.cutl HZ 1 n2q_476).
Local Strategy expand [n2r_477].
Definition n2st_477 : acs := StartupHSMach.HSM.hole_st n2r_477 n2st_476.
Local Strategy expand [n2st_477].
Definition n2q_477 : plan := StartupHSMach.HSM.rest 1 n2q_476.
Local Strategy expand [n2q_477].
Lemma n2pc477 : n2r_477 = CErr 4 (PHandoff HZ) n2st_477.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_477)). Qed.
Lemma n2ln477 : StartupHSMach.HSM.lin 1 n2q_476 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e477 : CK 2523 n2st_476 n2q_476 = CK 2522 n2st_477 n2q_477.
Proof. pose proof n2pc477 as H0. unfold n2r_477 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2522 2523 None n2st_476 n2q_476 n2st_477 hz2 n2ln477 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_476) with n2q_477 in H. exact H. Qed.
Definition n2r_478 : cres := CK 2522 n2st_477 (StartupHSMach.HSM.cutl HZ 1 n2q_477).
Local Strategy expand [n2r_478].
Definition n2st_478 : acs := StartupHSMach.HSM.hole_st n2r_478 n2st_477.
Local Strategy expand [n2st_478].
Definition n2q_478 : plan := StartupHSMach.HSM.rest 1 n2q_477.
Local Strategy expand [n2q_478].
Lemma n2pc478 : n2r_478 = CErr 4 (PHandoff HZ) n2st_478.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_478)). Qed.
Lemma n2ln478 : StartupHSMach.HSM.lin 1 n2q_477 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e478 : CK 2522 n2st_477 n2q_477 = CK 2521 n2st_478 n2q_478.
Proof. pose proof n2pc478 as H0. unfold n2r_478 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2521 2522 None n2st_477 n2q_477 n2st_478 hz2 n2ln478 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_477) with n2q_478 in H. exact H. Qed.
Definition n2r_479 : cres := CK 2521 n2st_478 (StartupHSMach.HSM.cutl HZ 1 n2q_478).
Local Strategy expand [n2r_479].
Definition n2st_479 : acs := StartupHSMach.HSM.hole_st n2r_479 n2st_478.
Local Strategy expand [n2st_479].
Definition n2q_479 : plan := StartupHSMach.HSM.rest 1 n2q_478.
Local Strategy expand [n2q_479].
Lemma n2pc479 : n2r_479 = CErr 4 (PHandoff HZ) n2st_479.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_479)). Qed.
Lemma n2ln479 : StartupHSMach.HSM.lin 1 n2q_478 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e479 : CK 2521 n2st_478 n2q_478 = CK 2520 n2st_479 n2q_479.
Proof. pose proof n2pc479 as H0. unfold n2r_479 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2520 2521 None n2st_478 n2q_478 n2st_479 hz2 n2ln479 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_478) with n2q_479 in H. exact H. Qed.
Definition n2r_480 : cres := CK 2520 n2st_479 (StartupHSMach.HSM.cutl HZ 1 n2q_479).
Local Strategy expand [n2r_480].
Definition n2st_480 : acs := StartupHSMach.HSM.hole_st n2r_480 n2st_479.
Local Strategy expand [n2st_480].
Definition n2q_480 : plan := StartupHSMach.HSM.rest 1 n2q_479.
Local Strategy expand [n2q_480].
Lemma n2pc480 : n2r_480 = CErr 4 (PHandoff HZ) n2st_480.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_480)). Qed.
Lemma n2ln480 : StartupHSMach.HSM.lin 1 n2q_479 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e480 : CK 2520 n2st_479 n2q_479 = CK 2519 n2st_480 n2q_480.
Proof. pose proof n2pc480 as H0. unfold n2r_480 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2519 2520 None n2st_479 n2q_479 n2st_480 hz2 n2ln480 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_479) with n2q_480 in H. exact H. Qed.
Definition n2r_481 : cres := CK 2519 n2st_480 (StartupHSMach.HSM.cutl HZ 1 n2q_480).
Local Strategy expand [n2r_481].
Definition n2st_481 : acs := StartupHSMach.HSM.hole_st n2r_481 n2st_480.
Local Strategy expand [n2st_481].
Definition n2q_481 : plan := StartupHSMach.HSM.rest 1 n2q_480.
Local Strategy expand [n2q_481].
Lemma n2pc481 : n2r_481 = CErr 4 (PHandoff HZ) n2st_481.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_481)). Qed.
Lemma n2ln481 : StartupHSMach.HSM.lin 1 n2q_480 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e481 : CK 2519 n2st_480 n2q_480 = CK 2518 n2st_481 n2q_481.
Proof. pose proof n2pc481 as H0. unfold n2r_481 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2518 2519 None n2st_480 n2q_480 n2st_481 hz2 n2ln481 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_480) with n2q_481 in H. exact H. Qed.
Definition n2r_482 : cres := CK 2518 n2st_481 (StartupHSMach.HSM.cutl HZ 1 n2q_481).
Local Strategy expand [n2r_482].
Definition n2st_482 : acs := StartupHSMach.HSM.hole_st n2r_482 n2st_481.
Local Strategy expand [n2st_482].
Definition n2q_482 : plan := StartupHSMach.HSM.rest 1 n2q_481.
Local Strategy expand [n2q_482].
Lemma n2pc482 : n2r_482 = CErr 4 (PHandoff HZ) n2st_482.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_482)). Qed.
Lemma n2ln482 : StartupHSMach.HSM.lin 1 n2q_481 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e482 : CK 2518 n2st_481 n2q_481 = CK 2517 n2st_482 n2q_482.
Proof. pose proof n2pc482 as H0. unfold n2r_482 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2517 2518 None n2st_481 n2q_481 n2st_482 hz2 n2ln482 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_481) with n2q_482 in H. exact H. Qed.
Definition n2r_483 : cres := CK 2517 n2st_482 (StartupHSMach.HSM.cutl HZ 1 n2q_482).
Local Strategy expand [n2r_483].
Definition n2st_483 : acs := StartupHSMach.HSM.hole_st n2r_483 n2st_482.
Local Strategy expand [n2st_483].
Definition n2q_483 : plan := StartupHSMach.HSM.rest 1 n2q_482.
Local Strategy expand [n2q_483].
Lemma n2pc483 : n2r_483 = CErr 4 (PHandoff HZ) n2st_483.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_483)). Qed.
Lemma n2ln483 : StartupHSMach.HSM.lin 1 n2q_482 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e483 : CK 2517 n2st_482 n2q_482 = CK 2516 n2st_483 n2q_483.
Proof. pose proof n2pc483 as H0. unfold n2r_483 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2516 2517 None n2st_482 n2q_482 n2st_483 hz2 n2ln483 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_482) with n2q_483 in H. exact H. Qed.
Definition n2r_484 : cres := CK 2516 n2st_483 (StartupHSMach.HSM.cutl HZ 1 n2q_483).
Local Strategy expand [n2r_484].
Definition n2st_484 : acs := StartupHSMach.HSM.hole_st n2r_484 n2st_483.
Local Strategy expand [n2st_484].
Definition n2q_484 : plan := StartupHSMach.HSM.rest 1 n2q_483.
Local Strategy expand [n2q_484].
Lemma n2pc484 : n2r_484 = CErr 4 (PHandoff HZ) n2st_484.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_484)). Qed.
Lemma n2ln484 : StartupHSMach.HSM.lin 1 n2q_483 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e484 : CK 2516 n2st_483 n2q_483 = CK 2515 n2st_484 n2q_484.
Proof. pose proof n2pc484 as H0. unfold n2r_484 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2515 2516 None n2st_483 n2q_483 n2st_484 hz2 n2ln484 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_483) with n2q_484 in H. exact H. Qed.
Definition n2r_485 : cres := CK 2515 n2st_484 (StartupHSMach.HSM.cutl HZ 1 n2q_484).
Local Strategy expand [n2r_485].
Definition n2st_485 : acs := StartupHSMach.HSM.hole_st n2r_485 n2st_484.
Local Strategy expand [n2st_485].
Definition n2q_485 : plan := StartupHSMach.HSM.rest 1 n2q_484.
Local Strategy expand [n2q_485].
Lemma n2pc485 : n2r_485 = CErr 4 (PHandoff HZ) n2st_485.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_485)). Qed.
Lemma n2ln485 : StartupHSMach.HSM.lin 1 n2q_484 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e485 : CK 2515 n2st_484 n2q_484 = CK 2514 n2st_485 n2q_485.
Proof. pose proof n2pc485 as H0. unfold n2r_485 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2514 2515 None n2st_484 n2q_484 n2st_485 hz2 n2ln485 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_484) with n2q_485 in H. exact H. Qed.
Definition n2r_486 : cres := CK 2514 n2st_485 (StartupHSMach.HSM.cutl HZ 1 n2q_485).
Local Strategy expand [n2r_486].
Definition n2st_486 : acs := StartupHSMach.HSM.hole_st n2r_486 n2st_485.
Local Strategy expand [n2st_486].
Definition n2q_486 : plan := StartupHSMach.HSM.rest 1 n2q_485.
Local Strategy expand [n2q_486].
Lemma n2pc486 : n2r_486 = CErr 4 (PHandoff HZ) n2st_486.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_486)). Qed.
Lemma n2ln486 : StartupHSMach.HSM.lin 1 n2q_485 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e486 : CK 2514 n2st_485 n2q_485 = CK 2513 n2st_486 n2q_486.
Proof. pose proof n2pc486 as H0. unfold n2r_486 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2513 2514 None n2st_485 n2q_485 n2st_486 hz2 n2ln486 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_485) with n2q_486 in H. exact H. Qed.
Definition n2r_487 : cres := CK 2513 n2st_486 (StartupHSMach.HSM.cutl HZ 1 n2q_486).
Local Strategy expand [n2r_487].
Definition n2st_487 : acs := StartupHSMach.HSM.hole_st n2r_487 n2st_486.
Local Strategy expand [n2st_487].
Definition n2q_487 : plan := StartupHSMach.HSM.rest 1 n2q_486.
Local Strategy expand [n2q_487].
Lemma n2pc487 : n2r_487 = CErr 4 (PHandoff HZ) n2st_487.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_487)). Qed.
Lemma n2ln487 : StartupHSMach.HSM.lin 1 n2q_486 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e487 : CK 2513 n2st_486 n2q_486 = CK 2512 n2st_487 n2q_487.
Proof. pose proof n2pc487 as H0. unfold n2r_487 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2512 2513 None n2st_486 n2q_486 n2st_487 hz2 n2ln487 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_486) with n2q_487 in H. exact H. Qed.
Definition n2r_488 : cres := CK 2512 n2st_487 (StartupHSMach.HSM.cutl HZ 1 n2q_487).
Local Strategy expand [n2r_488].
Definition n2st_488 : acs := StartupHSMach.HSM.hole_st n2r_488 n2st_487.
Local Strategy expand [n2st_488].
Definition n2q_488 : plan := StartupHSMach.HSM.rest 1 n2q_487.
Local Strategy expand [n2q_488].
Lemma n2pc488 : n2r_488 = CErr 4 (PHandoff HZ) n2st_488.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_488)). Qed.
Lemma n2ln488 : StartupHSMach.HSM.lin 1 n2q_487 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e488 : CK 2512 n2st_487 n2q_487 = CK 2511 n2st_488 n2q_488.
Proof. pose proof n2pc488 as H0. unfold n2r_488 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2511 2512 None n2st_487 n2q_487 n2st_488 hz2 n2ln488 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_487) with n2q_488 in H. exact H. Qed.
Definition n2r_489 : cres := CK 2511 n2st_488 (StartupHSMach.HSM.cutl HZ 1 n2q_488).
Local Strategy expand [n2r_489].
Definition n2st_489 : acs := StartupHSMach.HSM.hole_st n2r_489 n2st_488.
Local Strategy expand [n2st_489].
Definition n2q_489 : plan := StartupHSMach.HSM.rest 1 n2q_488.
Local Strategy expand [n2q_489].
Lemma n2pc489 : n2r_489 = CErr 4 (PHandoff HZ) n2st_489.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_489)). Qed.
Lemma n2ln489 : StartupHSMach.HSM.lin 1 n2q_488 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e489 : CK 2511 n2st_488 n2q_488 = CK 2510 n2st_489 n2q_489.
Proof. pose proof n2pc489 as H0. unfold n2r_489 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2510 2511 None n2st_488 n2q_488 n2st_489 hz2 n2ln489 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_488) with n2q_489 in H. exact H. Qed.
Definition n2r_490 : cres := CK 2510 n2st_489 (StartupHSMach.HSM.cutl HZ 1 n2q_489).
Local Strategy expand [n2r_490].
Definition n2st_490 : acs := StartupHSMach.HSM.hole_st n2r_490 n2st_489.
Local Strategy expand [n2st_490].
Definition n2q_490 : plan := StartupHSMach.HSM.rest 1 n2q_489.
Local Strategy expand [n2q_490].
Lemma n2pc490 : n2r_490 = CErr 4 (PHandoff HZ) n2st_490.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_490)). Qed.
Lemma n2ln490 : StartupHSMach.HSM.lin 1 n2q_489 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e490 : CK 2510 n2st_489 n2q_489 = CK 2509 n2st_490 n2q_490.
Proof. pose proof n2pc490 as H0. unfold n2r_490 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2509 2510 None n2st_489 n2q_489 n2st_490 hz2 n2ln490 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_489) with n2q_490 in H. exact H. Qed.
Definition n2r_491 : cres := CK 2509 n2st_490 (StartupHSMach.HSM.cutl HZ 1 n2q_490).
Local Strategy expand [n2r_491].
Definition n2st_491 : acs := StartupHSMach.HSM.hole_st n2r_491 n2st_490.
Local Strategy expand [n2st_491].
Definition n2q_491 : plan := StartupHSMach.HSM.rest 1 n2q_490.
Local Strategy expand [n2q_491].
Lemma n2pc491 : n2r_491 = CErr 4 (PHandoff HZ) n2st_491.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_491)). Qed.
Lemma n2ln491 : StartupHSMach.HSM.lin 1 n2q_490 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e491 : CK 2509 n2st_490 n2q_490 = CK 2508 n2st_491 n2q_491.
Proof. pose proof n2pc491 as H0. unfold n2r_491 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2508 2509 None n2st_490 n2q_490 n2st_491 hz2 n2ln491 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_490) with n2q_491 in H. exact H. Qed.
Definition n2r_492 : cres := CK 2508 n2st_491 (StartupHSMach.HSM.cutl HZ 1 n2q_491).
Local Strategy expand [n2r_492].
Definition n2st_492 : acs := StartupHSMach.HSM.hole_st n2r_492 n2st_491.
Local Strategy expand [n2st_492].
Definition n2q_492 : plan := StartupHSMach.HSM.rest 1 n2q_491.
Local Strategy expand [n2q_492].
Lemma n2pc492 : n2r_492 = CErr 4 (PHandoff HZ) n2st_492.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_492)). Qed.
Lemma n2ln492 : StartupHSMach.HSM.lin 1 n2q_491 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e492 : CK 2508 n2st_491 n2q_491 = CK 2507 n2st_492 n2q_492.
Proof. pose proof n2pc492 as H0. unfold n2r_492 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2507 2508 None n2st_491 n2q_491 n2st_492 hz2 n2ln492 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_491) with n2q_492 in H. exact H. Qed.
Definition n2r_493 : cres := CK 2507 n2st_492 (StartupHSMach.HSM.cutl HZ 1 n2q_492).
Local Strategy expand [n2r_493].
Definition n2st_493 : acs := StartupHSMach.HSM.hole_st n2r_493 n2st_492.
Local Strategy expand [n2st_493].
Definition n2q_493 : plan := StartupHSMach.HSM.rest 1 n2q_492.
Local Strategy expand [n2q_493].
Lemma n2pc493 : n2r_493 = CErr 4 (PHandoff HZ) n2st_493.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_493)). Qed.
Lemma n2ln493 : StartupHSMach.HSM.lin 1 n2q_492 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e493 : CK 2507 n2st_492 n2q_492 = CK 2506 n2st_493 n2q_493.
Proof. pose proof n2pc493 as H0. unfold n2r_493 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2506 2507 None n2st_492 n2q_492 n2st_493 hz2 n2ln493 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_492) with n2q_493 in H. exact H. Qed.
Definition n2r_494 : cres := CK 2506 n2st_493 (StartupHSMach.HSM.cutl HZ 1 n2q_493).
Local Strategy expand [n2r_494].
Definition n2st_494 : acs := StartupHSMach.HSM.hole_st n2r_494 n2st_493.
Local Strategy expand [n2st_494].
Definition n2q_494 : plan := StartupHSMach.HSM.rest 1 n2q_493.
Local Strategy expand [n2q_494].
Lemma n2pc494 : n2r_494 = CErr 4 (PHandoff HZ) n2st_494.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_494)). Qed.
Lemma n2ln494 : StartupHSMach.HSM.lin 1 n2q_493 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e494 : CK 2506 n2st_493 n2q_493 = CK 2505 n2st_494 n2q_494.
Proof. pose proof n2pc494 as H0. unfold n2r_494 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2505 2506 None n2st_493 n2q_493 n2st_494 hz2 n2ln494 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_493) with n2q_494 in H. exact H. Qed.
Definition n2r_495 : cres := CK 2505 n2st_494 (StartupHSMach.HSM.cutl HZ 1 n2q_494).
Local Strategy expand [n2r_495].
Definition n2st_495 : acs := StartupHSMach.HSM.hole_st n2r_495 n2st_494.
Local Strategy expand [n2st_495].
Definition n2q_495 : plan := StartupHSMach.HSM.rest 1 n2q_494.
Local Strategy expand [n2q_495].
Lemma n2pc495 : n2r_495 = CErr 4 (PHandoff HZ) n2st_495.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_495)). Qed.
Lemma n2ln495 : StartupHSMach.HSM.lin 1 n2q_494 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e495 : CK 2505 n2st_494 n2q_494 = CK 2504 n2st_495 n2q_495.
Proof. pose proof n2pc495 as H0. unfold n2r_495 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2504 2505 None n2st_494 n2q_494 n2st_495 hz2 n2ln495 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_494) with n2q_495 in H. exact H. Qed.
Definition n2r_496 : cres := CK 2504 n2st_495 (StartupHSMach.HSM.cutl HZ 1 n2q_495).
Local Strategy expand [n2r_496].
Definition n2st_496 : acs := StartupHSMach.HSM.hole_st n2r_496 n2st_495.
Local Strategy expand [n2st_496].
Definition n2q_496 : plan := StartupHSMach.HSM.rest 1 n2q_495.
Local Strategy expand [n2q_496].
Lemma n2pc496 : n2r_496 = CErr 4 (PHandoff HZ) n2st_496.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_496)). Qed.
Lemma n2ln496 : StartupHSMach.HSM.lin 1 n2q_495 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e496 : CK 2504 n2st_495 n2q_495 = CK 2503 n2st_496 n2q_496.
Proof. pose proof n2pc496 as H0. unfold n2r_496 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2503 2504 None n2st_495 n2q_495 n2st_496 hz2 n2ln496 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_495) with n2q_496 in H. exact H. Qed.
Definition n2r_497 : cres := CK 2503 n2st_496 (StartupHSMach.HSM.cutl HZ 1 n2q_496).
Local Strategy expand [n2r_497].
Definition n2st_497 : acs := StartupHSMach.HSM.hole_st n2r_497 n2st_496.
Local Strategy expand [n2st_497].
Definition n2q_497 : plan := StartupHSMach.HSM.rest 1 n2q_496.
Local Strategy expand [n2q_497].
Lemma n2pc497 : n2r_497 = CErr 4 (PHandoff HZ) n2st_497.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_497)). Qed.
Lemma n2ln497 : StartupHSMach.HSM.lin 1 n2q_496 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e497 : CK 2503 n2st_496 n2q_496 = CK 2502 n2st_497 n2q_497.
Proof. pose proof n2pc497 as H0. unfold n2r_497 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2502 2503 None n2st_496 n2q_496 n2st_497 hz2 n2ln497 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_496) with n2q_497 in H. exact H. Qed.
Definition n2r_498 : cres := CK 2502 n2st_497 (StartupHSMach.HSM.cutl HZ 1 n2q_497).
Local Strategy expand [n2r_498].
Definition n2st_498 : acs := StartupHSMach.HSM.hole_st n2r_498 n2st_497.
Local Strategy expand [n2st_498].
Definition n2q_498 : plan := StartupHSMach.HSM.rest 1 n2q_497.
Local Strategy expand [n2q_498].
Lemma n2pc498 : n2r_498 = CErr 4 (PHandoff HZ) n2st_498.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_498)). Qed.
Lemma n2ln498 : StartupHSMach.HSM.lin 1 n2q_497 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e498 : CK 2502 n2st_497 n2q_497 = CK 2501 n2st_498 n2q_498.
Proof. pose proof n2pc498 as H0. unfold n2r_498 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2501 2502 None n2st_497 n2q_497 n2st_498 hz2 n2ln498 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_497) with n2q_498 in H. exact H. Qed.
Definition n2r_499 : cres := CK 2501 n2st_498 (StartupHSMach.HSM.cutl HZ 1 n2q_498).
Local Strategy expand [n2r_499].
Definition n2st_499 : acs := StartupHSMach.HSM.hole_st n2r_499 n2st_498.
Local Strategy expand [n2st_499].
Definition n2q_499 : plan := StartupHSMach.HSM.rest 1 n2q_498.
Local Strategy expand [n2q_499].
Lemma n2pc499 : n2r_499 = CErr 4 (PHandoff HZ) n2st_499.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_499)). Qed.
Lemma n2ln499 : StartupHSMach.HSM.lin 1 n2q_498 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e499 : CK 2501 n2st_498 n2q_498 = CK 2500 n2st_499 n2q_499.
Proof. pose proof n2pc499 as H0. unfold n2r_499 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2500 2501 None n2st_498 n2q_498 n2st_499 hz2 n2ln499 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_498) with n2q_499 in H. exact H. Qed.
Definition n2r_500 : cres := CK 2500 n2st_499 (StartupHSMach.HSM.cutl HZ 1 n2q_499).
Local Strategy expand [n2r_500].
Definition n2st_500 : acs := StartupHSMach.HSM.hole_st n2r_500 n2st_499.
Local Strategy expand [n2st_500].
Definition n2q_500 : plan := StartupHSMach.HSM.rest 1 n2q_499.
Local Strategy expand [n2q_500].
Lemma n2pc500 : n2r_500 = CErr 4 (PHandoff HZ) n2st_500.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_500)). Qed.
Lemma n2ln500 : StartupHSMach.HSM.lin 1 n2q_499 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e500 : CK 2500 n2st_499 n2q_499 = CK 2499 n2st_500 n2q_500.
Proof. pose proof n2pc500 as H0. unfold n2r_500 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2499 2500 None n2st_499 n2q_499 n2st_500 hz2 n2ln500 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_499) with n2q_500 in H. exact H. Qed.
Definition n2r_501 : cres := CK 2499 n2st_500 (StartupHSMach.HSM.cutl HZ 1 n2q_500).
Local Strategy expand [n2r_501].
Definition n2st_501 : acs := StartupHSMach.HSM.hole_st n2r_501 n2st_500.
Local Strategy expand [n2st_501].
Definition n2q_501 : plan := StartupHSMach.HSM.rest 1 n2q_500.
Local Strategy expand [n2q_501].
Lemma n2pc501 : n2r_501 = CErr 4 (PHandoff HZ) n2st_501.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_501)). Qed.
Lemma n2ln501 : StartupHSMach.HSM.lin 1 n2q_500 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e501 : CK 2499 n2st_500 n2q_500 = CK 2498 n2st_501 n2q_501.
Proof. pose proof n2pc501 as H0. unfold n2r_501 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2498 2499 None n2st_500 n2q_500 n2st_501 hz2 n2ln501 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_500) with n2q_501 in H. exact H. Qed.
Definition n2r_502 : cres := CK 2498 n2st_501 (StartupHSMach.HSM.cutl HZ 1 n2q_501).
Local Strategy expand [n2r_502].
Definition n2st_502 : acs := StartupHSMach.HSM.hole_st n2r_502 n2st_501.
Local Strategy expand [n2st_502].
Definition n2q_502 : plan := StartupHSMach.HSM.rest 1 n2q_501.
Local Strategy expand [n2q_502].
Lemma n2pc502 : n2r_502 = CErr 4 (PHandoff HZ) n2st_502.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_502)). Qed.
Lemma n2ln502 : StartupHSMach.HSM.lin 1 n2q_501 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e502 : CK 2498 n2st_501 n2q_501 = CK 2497 n2st_502 n2q_502.
Proof. pose proof n2pc502 as H0. unfold n2r_502 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2497 2498 None n2st_501 n2q_501 n2st_502 hz2 n2ln502 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_501) with n2q_502 in H. exact H. Qed.
Definition n2r_503 : cres := CK 2497 n2st_502 (StartupHSMach.HSM.cutl HZ 1 n2q_502).
Local Strategy expand [n2r_503].
Definition n2st_503 : acs := StartupHSMach.HSM.hole_st n2r_503 n2st_502.
Local Strategy expand [n2st_503].
Definition n2q_503 : plan := StartupHSMach.HSM.rest 1 n2q_502.
Local Strategy expand [n2q_503].
Lemma n2pc503 : n2r_503 = CErr 4 (PHandoff HZ) n2st_503.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_503)). Qed.
Lemma n2ln503 : StartupHSMach.HSM.lin 1 n2q_502 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e503 : CK 2497 n2st_502 n2q_502 = CK 2496 n2st_503 n2q_503.
Proof. pose proof n2pc503 as H0. unfold n2r_503 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2496 2497 None n2st_502 n2q_502 n2st_503 hz2 n2ln503 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_502) with n2q_503 in H. exact H. Qed.
Definition n2r_504 : cres := CK 2496 n2st_503 (StartupHSMach.HSM.cutl HZ 1 n2q_503).
Local Strategy expand [n2r_504].
Definition n2st_504 : acs := StartupHSMach.HSM.hole_st n2r_504 n2st_503.
Local Strategy expand [n2st_504].
Definition n2q_504 : plan := StartupHSMach.HSM.rest 1 n2q_503.
Local Strategy expand [n2q_504].
Lemma n2pc504 : n2r_504 = CErr 4 (PHandoff HZ) n2st_504.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_504)). Qed.
Lemma n2ln504 : StartupHSMach.HSM.lin 1 n2q_503 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e504 : CK 2496 n2st_503 n2q_503 = CK 2495 n2st_504 n2q_504.
Proof. pose proof n2pc504 as H0. unfold n2r_504 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2495 2496 None n2st_503 n2q_503 n2st_504 hz2 n2ln504 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_503) with n2q_504 in H. exact H. Qed.
Definition n2r_505 : cres := CK 2495 n2st_504 (StartupHSMach.HSM.cutl HZ 1 n2q_504).
Local Strategy expand [n2r_505].
Definition n2st_505 : acs := StartupHSMach.HSM.hole_st n2r_505 n2st_504.
Local Strategy expand [n2st_505].
Definition n2q_505 : plan := StartupHSMach.HSM.rest 1 n2q_504.
Local Strategy expand [n2q_505].
Lemma n2pc505 : n2r_505 = CErr 4 (PHandoff HZ) n2st_505.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_505)). Qed.
Lemma n2ln505 : StartupHSMach.HSM.lin 1 n2q_504 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e505 : CK 2495 n2st_504 n2q_504 = CK 2494 n2st_505 n2q_505.
Proof. pose proof n2pc505 as H0. unfold n2r_505 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2494 2495 None n2st_504 n2q_504 n2st_505 hz2 n2ln505 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_504) with n2q_505 in H. exact H. Qed.
Definition n2r_506 : cres := CK 2494 n2st_505 (StartupHSMach.HSM.cutl HZ 1 n2q_505).
Local Strategy expand [n2r_506].
Definition n2st_506 : acs := StartupHSMach.HSM.hole_st n2r_506 n2st_505.
Local Strategy expand [n2st_506].
Definition n2q_506 : plan := StartupHSMach.HSM.rest 1 n2q_505.
Local Strategy expand [n2q_506].
Lemma n2pc506 : n2r_506 = CErr 4 (PHandoff HZ) n2st_506.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_506)). Qed.
Lemma n2ln506 : StartupHSMach.HSM.lin 1 n2q_505 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e506 : CK 2494 n2st_505 n2q_505 = CK 2493 n2st_506 n2q_506.
Proof. pose proof n2pc506 as H0. unfold n2r_506 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2493 2494 None n2st_505 n2q_505 n2st_506 hz2 n2ln506 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_505) with n2q_506 in H. exact H. Qed.
Definition n2r_507 : cres := CK 2493 n2st_506 (StartupHSMach.HSM.cutl HZ 1 n2q_506).
Local Strategy expand [n2r_507].
Definition n2st_507 : acs := StartupHSMach.HSM.hole_st n2r_507 n2st_506.
Local Strategy expand [n2st_507].
Definition n2q_507 : plan := StartupHSMach.HSM.rest 1 n2q_506.
Local Strategy expand [n2q_507].
Lemma n2pc507 : n2r_507 = CErr 4 (PHandoff HZ) n2st_507.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_507)). Qed.
Lemma n2ln507 : StartupHSMach.HSM.lin 1 n2q_506 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e507 : CK 2493 n2st_506 n2q_506 = CK 2492 n2st_507 n2q_507.
Proof. pose proof n2pc507 as H0. unfold n2r_507 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2492 2493 None n2st_506 n2q_506 n2st_507 hz2 n2ln507 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_506) with n2q_507 in H. exact H. Qed.
Definition n2r_508 : cres := CK 2492 n2st_507 (StartupHSMach.HSM.cutl HZ 1 n2q_507).
Local Strategy expand [n2r_508].
Definition n2st_508 : acs := StartupHSMach.HSM.hole_st n2r_508 n2st_507.
Local Strategy expand [n2st_508].
Definition n2q_508 : plan := StartupHSMach.HSM.rest 1 n2q_507.
Local Strategy expand [n2q_508].
Lemma n2pc508 : n2r_508 = CErr 4 (PHandoff HZ) n2st_508.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_508)). Qed.
Lemma n2ln508 : StartupHSMach.HSM.lin 1 n2q_507 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e508 : CK 2492 n2st_507 n2q_507 = CK 2491 n2st_508 n2q_508.
Proof. pose proof n2pc508 as H0. unfold n2r_508 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2491 2492 None n2st_507 n2q_507 n2st_508 hz2 n2ln508 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_507) with n2q_508 in H. exact H. Qed.
Definition n2r_509 : cres := CK 2491 n2st_508 (StartupHSMach.HSM.cutl HZ 1 n2q_508).
Local Strategy expand [n2r_509].
Definition n2st_509 : acs := StartupHSMach.HSM.hole_st n2r_509 n2st_508.
Local Strategy expand [n2st_509].
Definition n2q_509 : plan := StartupHSMach.HSM.rest 1 n2q_508.
Local Strategy expand [n2q_509].
Lemma n2pc509 : n2r_509 = CErr 4 (PHandoff HZ) n2st_509.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_509)). Qed.
Lemma n2ln509 : StartupHSMach.HSM.lin 1 n2q_508 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e509 : CK 2491 n2st_508 n2q_508 = CK 2490 n2st_509 n2q_509.
Proof. pose proof n2pc509 as H0. unfold n2r_509 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2490 2491 None n2st_508 n2q_508 n2st_509 hz2 n2ln509 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_508) with n2q_509 in H. exact H. Qed.
Definition n2r_510 : cres := CK 2490 n2st_509 (StartupHSMach.HSM.cutl HZ 1 n2q_509).
Local Strategy expand [n2r_510].
Definition n2st_510 : acs := StartupHSMach.HSM.hole_st n2r_510 n2st_509.
Local Strategy expand [n2st_510].
Definition n2q_510 : plan := StartupHSMach.HSM.rest 1 n2q_509.
Local Strategy expand [n2q_510].
Lemma n2pc510 : n2r_510 = CErr 4 (PHandoff HZ) n2st_510.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_510)). Qed.
Lemma n2ln510 : StartupHSMach.HSM.lin 1 n2q_509 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e510 : CK 2490 n2st_509 n2q_509 = CK 2489 n2st_510 n2q_510.
Proof. pose proof n2pc510 as H0. unfold n2r_510 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2489 2490 None n2st_509 n2q_509 n2st_510 hz2 n2ln510 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_509) with n2q_510 in H. exact H. Qed.
Definition n2r_511 : cres := CK 2489 n2st_510 (StartupHSMach.HSM.cutl HZ 1 n2q_510).
Local Strategy expand [n2r_511].
Definition n2st_511 : acs := StartupHSMach.HSM.hole_st n2r_511 n2st_510.
Local Strategy expand [n2st_511].
Definition n2q_511 : plan := StartupHSMach.HSM.rest 1 n2q_510.
Local Strategy expand [n2q_511].
Lemma n2pc511 : n2r_511 = CErr 4 (PHandoff HZ) n2st_511.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_511)). Qed.
Lemma n2ln511 : StartupHSMach.HSM.lin 1 n2q_510 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e511 : CK 2489 n2st_510 n2q_510 = CK 2488 n2st_511 n2q_511.
Proof. pose proof n2pc511 as H0. unfold n2r_511 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2488 2489 None n2st_510 n2q_510 n2st_511 hz2 n2ln511 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_510) with n2q_511 in H. exact H. Qed.
Definition n2r_512 : cres := CK 2488 n2st_511 (StartupHSMach.HSM.cutl HZ 1 n2q_511).
Local Strategy expand [n2r_512].
Definition n2st_512 : acs := StartupHSMach.HSM.hole_st n2r_512 n2st_511.
Local Strategy expand [n2st_512].
Definition n2q_512 : plan := StartupHSMach.HSM.rest 1 n2q_511.
Local Strategy expand [n2q_512].
Lemma n2pc512 : n2r_512 = CErr 4 (PHandoff HZ) n2st_512.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_512)). Qed.
Lemma n2ln512 : StartupHSMach.HSM.lin 1 n2q_511 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e512 : CK 2488 n2st_511 n2q_511 = CK 2487 n2st_512 n2q_512.
Proof. pose proof n2pc512 as H0. unfold n2r_512 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2487 2488 None n2st_511 n2q_511 n2st_512 hz2 n2ln512 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_511) with n2q_512 in H. exact H. Qed.
Definition n2r_513 : cres := CK 2487 n2st_512 (StartupHSMach.HSM.cutl HZ 1 n2q_512).
Local Strategy expand [n2r_513].
Definition n2st_513 : acs := StartupHSMach.HSM.hole_st n2r_513 n2st_512.
Local Strategy expand [n2st_513].
Definition n2q_513 : plan := StartupHSMach.HSM.rest 1 n2q_512.
Local Strategy expand [n2q_513].
Lemma n2pc513 : n2r_513 = CErr 4 (PHandoff HZ) n2st_513.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_513)). Qed.
Lemma n2ln513 : StartupHSMach.HSM.lin 1 n2q_512 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e513 : CK 2487 n2st_512 n2q_512 = CK 2486 n2st_513 n2q_513.
Proof. pose proof n2pc513 as H0. unfold n2r_513 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2486 2487 None n2st_512 n2q_512 n2st_513 hz2 n2ln513 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_512) with n2q_513 in H. exact H. Qed.
Definition n2r_514 : cres := CK 2486 n2st_513 (StartupHSMach.HSM.cutl HZ 1 n2q_513).
Local Strategy expand [n2r_514].
Definition n2st_514 : acs := StartupHSMach.HSM.hole_st n2r_514 n2st_513.
Local Strategy expand [n2st_514].
Definition n2q_514 : plan := StartupHSMach.HSM.rest 1 n2q_513.
Local Strategy expand [n2q_514].
Lemma n2pc514 : n2r_514 = CErr 4 (PHandoff HZ) n2st_514.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_514)). Qed.
Lemma n2ln514 : StartupHSMach.HSM.lin 1 n2q_513 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e514 : CK 2486 n2st_513 n2q_513 = CK 2485 n2st_514 n2q_514.
Proof. pose proof n2pc514 as H0. unfold n2r_514 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2485 2486 None n2st_513 n2q_513 n2st_514 hz2 n2ln514 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_513) with n2q_514 in H. exact H. Qed.
Definition n2r_515 : cres := CK 2485 n2st_514 (StartupHSMach.HSM.cutl HZ 1 n2q_514).
Local Strategy expand [n2r_515].
Definition n2st_515 : acs := StartupHSMach.HSM.hole_st n2r_515 n2st_514.
Local Strategy expand [n2st_515].
Definition n2q_515 : plan := StartupHSMach.HSM.rest 1 n2q_514.
Local Strategy expand [n2q_515].
Lemma n2pc515 : n2r_515 = CErr 4 (PHandoff HZ) n2st_515.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_515)). Qed.
Lemma n2ln515 : StartupHSMach.HSM.lin 1 n2q_514 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e515 : CK 2485 n2st_514 n2q_514 = CK 2484 n2st_515 n2q_515.
Proof. pose proof n2pc515 as H0. unfold n2r_515 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2484 2485 None n2st_514 n2q_514 n2st_515 hz2 n2ln515 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_514) with n2q_515 in H. exact H. Qed.
Definition n2r_516 : cres := CK 2484 n2st_515 (StartupHSMach.HSM.cutl HZ 1 n2q_515).
Local Strategy expand [n2r_516].
Definition n2st_516 : acs := StartupHSMach.HSM.hole_st n2r_516 n2st_515.
Local Strategy expand [n2st_516].
Definition n2q_516 : plan := StartupHSMach.HSM.rest 1 n2q_515.
Local Strategy expand [n2q_516].
Lemma n2pc516 : n2r_516 = CErr 4 (PHandoff HZ) n2st_516.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_516)). Qed.
Lemma n2ln516 : StartupHSMach.HSM.lin 1 n2q_515 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e516 : CK 2484 n2st_515 n2q_515 = CK 2483 n2st_516 n2q_516.
Proof. pose proof n2pc516 as H0. unfold n2r_516 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2483 2484 None n2st_515 n2q_515 n2st_516 hz2 n2ln516 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_515) with n2q_516 in H. exact H. Qed.
Definition n2r_517 : cres := CK 2483 n2st_516 (StartupHSMach.HSM.cutl HZ 1 n2q_516).
Local Strategy expand [n2r_517].
Definition n2st_517 : acs := StartupHSMach.HSM.hole_st n2r_517 n2st_516.
Local Strategy expand [n2st_517].
Definition n2q_517 : plan := StartupHSMach.HSM.rest 1 n2q_516.
Local Strategy expand [n2q_517].
Lemma n2pc517 : n2r_517 = CErr 4 (PHandoff HZ) n2st_517.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_517)). Qed.
Lemma n2ln517 : StartupHSMach.HSM.lin 1 n2q_516 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e517 : CK 2483 n2st_516 n2q_516 = CK 2482 n2st_517 n2q_517.
Proof. pose proof n2pc517 as H0. unfold n2r_517 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2482 2483 None n2st_516 n2q_516 n2st_517 hz2 n2ln517 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_516) with n2q_517 in H. exact H. Qed.
Definition n2r_518 : cres := CK 2482 n2st_517 (StartupHSMach.HSM.cutl HZ 1 n2q_517).
Local Strategy expand [n2r_518].
Definition n2st_518 : acs := StartupHSMach.HSM.hole_st n2r_518 n2st_517.
Local Strategy expand [n2st_518].
Definition n2q_518 : plan := StartupHSMach.HSM.rest 1 n2q_517.
Local Strategy expand [n2q_518].
Lemma n2pc518 : n2r_518 = CErr 4 (PHandoff HZ) n2st_518.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_518)). Qed.
Lemma n2ln518 : StartupHSMach.HSM.lin 1 n2q_517 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e518 : CK 2482 n2st_517 n2q_517 = CK 2481 n2st_518 n2q_518.
Proof. pose proof n2pc518 as H0. unfold n2r_518 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2481 2482 None n2st_517 n2q_517 n2st_518 hz2 n2ln518 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_517) with n2q_518 in H. exact H. Qed.
Definition n2r_519 : cres := CK 2481 n2st_518 (StartupHSMach.HSM.cutl HZ 1 n2q_518).
Local Strategy expand [n2r_519].
Definition n2st_519 : acs := StartupHSMach.HSM.hole_st n2r_519 n2st_518.
Local Strategy expand [n2st_519].
Definition n2q_519 : plan := StartupHSMach.HSM.rest 1 n2q_518.
Local Strategy expand [n2q_519].
Lemma n2pc519 : n2r_519 = CErr 4 (PHandoff HZ) n2st_519.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_519)). Qed.
Lemma n2ln519 : StartupHSMach.HSM.lin 1 n2q_518 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e519 : CK 2481 n2st_518 n2q_518 = CK 2480 n2st_519 n2q_519.
Proof. pose proof n2pc519 as H0. unfold n2r_519 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2480 2481 None n2st_518 n2q_518 n2st_519 hz2 n2ln519 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_518) with n2q_519 in H. exact H. Qed.
Definition n2bc_520 := StartupHSRunCut.RCUT.rcut_bc n2st_519.
Local Strategy expand [n2bc_520].
Definition n2kx_520 := StartupHSRunCut.RCUT.rcut_kx n2st_519.
Local Strategy expand [n2kx_520].
Definition n2l_520_1 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_520 n2kx_520 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_519 ++ STOPS ASAN) 102 (StartupHSRunCut.RCUT.rcut_start n2st_519).
Local Strategy expand [n2l_520_1].
Lemma n2w520_1 : AsanStartupCertNCm.NCM.warm_rcl n2l_520_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_520_2 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_520 n2kx_520 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_519 ++ STOPS ASAN) 102 n2l_520_1.
Local Strategy expand [n2l_520_2].
Lemma n2w520_2 : AsanStartupCertNCm.NCM.warm_rcl n2l_520_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_520_3 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_520 n2kx_520 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_519 ++ STOPS ASAN) 102 n2l_520_2.
Local Strategy expand [n2l_520_3].
Lemma n2w520_3 : AsanStartupCertNCm.NCM.warm_rcl n2l_520_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_520_4 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_520 n2kx_520 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_519 ++ STOPS ASAN) 102 n2l_520_3.
Local Strategy expand [n2l_520_4].
Lemma n2w520_4 : AsanStartupCertNCm.NCM.warm_rcl n2l_520_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2fs_520 : sym_state := StartupHSRunCut.RCUT.rcut_fin SEGS n2bc_520 n2kx_520 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_519 ++ STOPS ASAN) (BF - (102 + (102 + (102 + (102))))%nat) n2l_520_4.
Local Strategy expand [n2fs_520].
Lemma n2wf520 : StartupHSMach.HSM.warm_ss n2fs_520 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2lg_520 : list sentry := StartupHSMach.HSM.cl_log n2fs_520.
Local Strategy expand [n2lg_520].
Lemma n2wg520 : StartupHSMach.HSM.warm_list n2lg_520 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_520_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [n2xc_520_8].
Definition n2xc_520_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_520 (StartupHSMach.HSM.win n2lg_520 7 8 (length n2lg_520)) n2xc_520_8.
Local Strategy expand [n2xc_520_7].
Lemma n2wx520_7 : StartupHSMach.HSM.warm_pair n2xc_520_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_520_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_520 (StartupHSMach.HSM.win n2lg_520 6 8 (length n2lg_520)) n2xc_520_7.
Local Strategy expand [n2xc_520_6].
Lemma n2wx520_6 : StartupHSMach.HSM.warm_pair n2xc_520_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_520_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_520 (StartupHSMach.HSM.win n2lg_520 5 8 (length n2lg_520)) n2xc_520_6.
Local Strategy expand [n2xc_520_5].
Lemma n2wx520_5 : StartupHSMach.HSM.warm_pair n2xc_520_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_520_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_520 (StartupHSMach.HSM.win n2lg_520 4 8 (length n2lg_520)) n2xc_520_5.
Local Strategy expand [n2xc_520_4].
Lemma n2wx520_4 : StartupHSMach.HSM.warm_pair n2xc_520_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_520_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_520 (StartupHSMach.HSM.win n2lg_520 3 8 (length n2lg_520)) n2xc_520_4.
Local Strategy expand [n2xc_520_3].
Lemma n2wx520_3 : StartupHSMach.HSM.warm_pair n2xc_520_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_520_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_520 (StartupHSMach.HSM.win n2lg_520 2 8 (length n2lg_520)) n2xc_520_3.
Local Strategy expand [n2xc_520_2].
Lemma n2wx520_2 : StartupHSMach.HSM.warm_pair n2xc_520_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_520_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_520 (StartupHSMach.HSM.win n2lg_520 1 8 (length n2lg_520)) n2xc_520_2.
Local Strategy expand [n2xc_520_1].
Lemma n2wx520_1 : StartupHSMach.HSM.warm_pair n2xc_520_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_520_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_520 (StartupHSMach.HSM.win n2lg_520 0 8 (length n2lg_520)) n2xc_520_1.
Local Strategy expand [n2xc_520_0].
Lemma n2wx520_0 : StartupHSMach.HSM.warm_pair n2xc_520_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2xE520 : AxSymExec3B.AX2B.mk_stxs n2bc_520 n2lg_520 AxSymExec3B.AX2B.nt_empty = n2xc_520_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win n2bc_520 n2lg_520 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition n2sc_520 := StartupHSMach.HSM.cl_scan n2bc_520 n2fs_520 n2xc_520_0.
Local Strategy expand [n2sc_520].
Lemma n2ws520 : StartupHSMach.HSM.warm_pair n2sc_520 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2gl_520 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_520)) (fst n2xc_520_0).
Local Strategy expand [n2gl_520].
Lemma n2wl520 : AsanStartupCertN2k.N2K.warm_pt n2gl_520 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_520_0 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_520 (fst n2xc_520_0) n2gl_520 (StartupHSMach.HSM.win (s_know n2fs_520) 0 16 (length (s_know n2fs_520))) (StartupHSMach.HSM.win (fst (fst n2sc_520)) 0 16 (length (s_know n2fs_520))).
Local Strategy expand [n2en_520_0].
Lemma n2we520_0 : StartupHSMach.HSM.warm_list n2en_520_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_520_1 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_520 (fst n2xc_520_0) n2gl_520 (StartupHSMach.HSM.win (s_know n2fs_520) 1 16 (length (s_know n2fs_520))) (StartupHSMach.HSM.win (fst (fst n2sc_520)) 1 16 (length (s_know n2fs_520))).
Local Strategy expand [n2en_520_1].
Lemma n2we520_1 : StartupHSMach.HSM.warm_list n2en_520_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_520_2 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_520 (fst n2xc_520_0) n2gl_520 (StartupHSMach.HSM.win (s_know n2fs_520) 2 16 (length (s_know n2fs_520))) (StartupHSMach.HSM.win (fst (fst n2sc_520)) 2 16 (length (s_know n2fs_520))).
Local Strategy expand [n2en_520_2].
Lemma n2we520_2 : StartupHSMach.HSM.warm_list n2en_520_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_520_3 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_520 (fst n2xc_520_0) n2gl_520 (StartupHSMach.HSM.win (s_know n2fs_520) 3 16 (length (s_know n2fs_520))) (StartupHSMach.HSM.win (fst (fst n2sc_520)) 3 16 (length (s_know n2fs_520))).
Local Strategy expand [n2en_520_3].
Lemma n2we520_3 : StartupHSMach.HSM.warm_list n2en_520_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_520_4 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_520 (fst n2xc_520_0) n2gl_520 (StartupHSMach.HSM.win (s_know n2fs_520) 4 16 (length (s_know n2fs_520))) (StartupHSMach.HSM.win (fst (fst n2sc_520)) 4 16 (length (s_know n2fs_520))).
Local Strategy expand [n2en_520_4].
Lemma n2we520_4 : StartupHSMach.HSM.warm_list n2en_520_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_520_5 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_520 (fst n2xc_520_0) n2gl_520 (StartupHSMach.HSM.win (s_know n2fs_520) 5 16 (length (s_know n2fs_520))) (StartupHSMach.HSM.win (fst (fst n2sc_520)) 5 16 (length (s_know n2fs_520))).
Local Strategy expand [n2en_520_5].
Lemma n2we520_5 : StartupHSMach.HSM.warm_list n2en_520_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_520_6 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_520 (fst n2xc_520_0) n2gl_520 (StartupHSMach.HSM.win (s_know n2fs_520) 6 16 (length (s_know n2fs_520))) (StartupHSMach.HSM.win (fst (fst n2sc_520)) 6 16 (length (s_know n2fs_520))).
Local Strategy expand [n2en_520_6].
Lemma n2we520_6 : StartupHSMach.HSM.warm_list n2en_520_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_520_7 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_520 (fst n2xc_520_0) n2gl_520 (StartupHSMach.HSM.win (s_know n2fs_520) 7 16 (length (s_know n2fs_520))) (StartupHSMach.HSM.win (fst (fst n2sc_520)) 7 16 (length (s_know n2fs_520))).
Local Strategy expand [n2en_520_7].
Lemma n2we520_7 : StartupHSMach.HSM.warm_list n2en_520_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_520_8 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_520 (fst n2xc_520_0) n2gl_520 (StartupHSMach.HSM.win (s_know n2fs_520) 8 16 (length (s_know n2fs_520))) (StartupHSMach.HSM.win (fst (fst n2sc_520)) 8 16 (length (s_know n2fs_520))).
Local Strategy expand [n2en_520_8].
Lemma n2we520_8 : StartupHSMach.HSM.warm_list n2en_520_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_520_9 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_520 (fst n2xc_520_0) n2gl_520 (StartupHSMach.HSM.win (s_know n2fs_520) 9 16 (length (s_know n2fs_520))) (StartupHSMach.HSM.win (fst (fst n2sc_520)) 9 16 (length (s_know n2fs_520))).
Local Strategy expand [n2en_520_9].
Lemma n2we520_9 : StartupHSMach.HSM.warm_list n2en_520_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_520_10 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_520 (fst n2xc_520_0) n2gl_520 (StartupHSMach.HSM.win (s_know n2fs_520) 10 16 (length (s_know n2fs_520))) (StartupHSMach.HSM.win (fst (fst n2sc_520)) 10 16 (length (s_know n2fs_520))).
Local Strategy expand [n2en_520_10].
Lemma n2we520_10 : StartupHSMach.HSM.warm_list n2en_520_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_520_11 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_520 (fst n2xc_520_0) n2gl_520 (StartupHSMach.HSM.win (s_know n2fs_520) 11 16 (length (s_know n2fs_520))) (StartupHSMach.HSM.win (fst (fst n2sc_520)) 11 16 (length (s_know n2fs_520))).
Local Strategy expand [n2en_520_11].
Lemma n2we520_11 : StartupHSMach.HSM.warm_list n2en_520_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_520_12 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_520 (fst n2xc_520_0) n2gl_520 (StartupHSMach.HSM.win (s_know n2fs_520) 12 16 (length (s_know n2fs_520))) (StartupHSMach.HSM.win (fst (fst n2sc_520)) 12 16 (length (s_know n2fs_520))).
Local Strategy expand [n2en_520_12].
Lemma n2we520_12 : StartupHSMach.HSM.warm_list n2en_520_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_520_13 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_520 (fst n2xc_520_0) n2gl_520 (StartupHSMach.HSM.win (s_know n2fs_520) 13 16 (length (s_know n2fs_520))) (StartupHSMach.HSM.win (fst (fst n2sc_520)) 13 16 (length (s_know n2fs_520))).
Local Strategy expand [n2en_520_13].
Lemma n2we520_13 : StartupHSMach.HSM.warm_list n2en_520_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_520_14 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_520 (fst n2xc_520_0) n2gl_520 (StartupHSMach.HSM.win (s_know n2fs_520) 14 16 (length (s_know n2fs_520))) (StartupHSMach.HSM.win (fst (fst n2sc_520)) 14 16 (length (s_know n2fs_520))).
Local Strategy expand [n2en_520_14].
Lemma n2we520_14 : StartupHSMach.HSM.warm_list n2en_520_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_520_15 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_520 (fst n2xc_520_0) n2gl_520 (StartupHSMach.HSM.win (s_know n2fs_520) 15 16 (length (s_know n2fs_520))) (StartupHSMach.HSM.win (fst (fst n2sc_520)) 15 16 (length (s_know n2fs_520))).
Local Strategy expand [n2en_520_15].
Lemma n2we520_15 : StartupHSMach.HSM.warm_list n2en_520_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_520 : list kentry := concat [n2en_520_0; n2en_520_1; n2en_520_2; n2en_520_3; n2en_520_4; n2en_520_5; n2en_520_6; n2en_520_7; n2en_520_8; n2en_520_9; n2en_520_10; n2en_520_11; n2en_520_12; n2en_520_13; n2en_520_14; n2en_520_15].
Local Strategy expand [n2en_520].
Lemma n2eE520 : AxSymExec3B.AX2B.entriesG n2bc_520 (fst n2xc_520_0) n2gl_520 (s_know n2fs_520) (fst (fst n2sc_520)) = n2en_520.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win n2bc_520 (fst n2xc_520_0) n2gl_520 (s_know n2fs_520) (fst (fst n2sc_520)) 16 eq_refl). reflexivity. Qed.
Definition n2st_520 : acs := StartupHSMach.HSM.cl_mk 453 n2st_519 n2fs_520 (StartupHSMach.HSM.cl_kn n2fs_520 n2lg_520 (StartupHSMach.HSM.cl_sp n2bc_520 n2xc_520_0) n2en_520).
Local Strategy expand [n2st_520].
Lemma n2wt520 : StartupHSMach.HSM.warm_acs n2st_520 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2q_520 : plan := StartupHSMach.HSM.rest 1 n2q_519.
Local Strategy expand [n2q_520].
Lemma n2gE520 : StartupHSMach.HSM.cl_log n2fs_520 = n2lg_520.
Proof. exact eq_refl. Qed.
Lemma n2xF520 : StartupHSMach.HSM.cl_stx n2bc_520 n2lg_520 = n2xc_520_0.
Proof. exact n2xE520. Qed.
Lemma n2sE520 : StartupHSMach.HSM.cl_scan n2bc_520 n2fs_520 n2xc_520_0 = n2sc_520.
Proof. exact eq_refl. Qed.
Lemma n2lE520 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_520)) (fst n2xc_520_0) = n2gl_520.
Proof. exact eq_refl. Qed.
Lemma n2eF520 : StartupHSMach.HSM.cl_en n2bc_520 n2fs_520 n2xc_520_0 (StartupHSMach.HSM.cl_scan n2bc_520 n2fs_520 n2xc_520_0) = n2en_520.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite n2sE520. rewrite n2lE520. exact n2eE520. Qed.
Lemma n2cc520 : StartupHSRunCut.RCUT.rcut_close 453 n2bc_520 n2st_519 n2fs_520 = Some n2st_520.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts 453 n2bc_520 n2st_519 n2fs_520). rewrite n2gE520. rewrite n2xF520. rewrite n2eF520. exact eq_refl. Qed.
Lemma n2ra520 : StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_520 n2kx_520 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_519 ++ STOPS ASAN) (102 + (102 + (102 + (102))))%nat (StartupHSRunCut.RCUT.rcut_start n2st_519) = n2l_520_4.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_520_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_520_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_520_3; reflexivity|]. unfold n2l_520_4; reflexivity. Qed.
Lemma n2bk520 : StartupHSRunCut.RCUT.rcut_bc n2st_519 = n2bc_520.
Proof. unfold n2bc_520. reflexivity. Qed.
Lemma n2kk520 : StartupHSRunCut.RCUT.rcut_kx n2st_519 = n2kx_520.
Proof. unfold n2kx_520. reflexivity. Qed.
Lemma n2qr520 : n2q_519 = PRun (AsanStartupCertNCm.NCM.pr_stops n2q_519) (AsanStartupCertNCm.NCM.pr_k n2q_519).
Proof. vm_cast_no_check (@eq_refl plan n2q_519). Qed.
Lemma n2fk520 : fresh_ok 453 n2st_519 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2lq520 : Nat.leb (102 + (102 + (102 + (102))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e520 : CK 2480 n2st_519 n2q_519 = CK 2479 n2st_520 n2q_520.
Proof. pose proof n2cc520 as H0. unfold n2fs_520 in H0. refine (eq_trans (f_equal (fun p => CK 2480 n2st_519 p) n2qr520) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF 2479 n2st_519 (AsanStartupCertNCm.NCM.pr_stops n2q_519) (AsanStartupCertNCm.NCM.pr_k n2q_519) (102 + (102 + (102 + (102))))%nat n2bc_520 n2kx_520 n2l_520_4 n2st_520 n2bk520 n2kk520 n2fk520 n2lq520 n2ra520 H0) as H. change (AsanStartupCertNCm.NCM.pr_k n2q_519) with n2q_520 in H. exact H. Qed.
Definition n2ma_521 := StartupHSMmap.HMM.mn_args ASAN 453 LIM n2st_520 true.
Local Strategy expand [n2ma_521].
Lemma n2wma521 : StartupHSMach.HSM.warm_opt n2ma_521 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2mf_521 := StartupHSMmap.HMM.mo_kf ASAN n2st_520 n2ma_521.
Local Strategy expand [n2mf_521].
Lemma n2wmf521 : StartupHSMach.HSM.warm_list n2mf_521 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2mgq_521_0 := StartupHSMmap.HMM.gk_part ASAN (kn n2st_520) (a_maps n2st_520) (StartupHSMmap.HMM.hq 0 (kn n2st_520)).
Local Strategy expand [n2mgq_521_0].
Lemma n2wmq521_0 : StartupHSMach.HSM.warm_list n2mgq_521_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2mgq_521_1 := StartupHSMmap.HMM.gk_part ASAN (kn n2st_520) (a_maps n2st_520) (StartupHSMmap.HMM.hq 1 (kn n2st_520)).
Local Strategy expand [n2mgq_521_1].
Lemma n2wmq521_1 : StartupHSMach.HSM.warm_list n2mgq_521_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2mgq_521_2 := StartupHSMmap.HMM.gk_part ASAN (kn n2st_520) (a_maps n2st_520) (StartupHSMmap.HMM.hq 2 (kn n2st_520)).
Local Strategy expand [n2mgq_521_2].
Lemma n2wmq521_2 : StartupHSMach.HSM.warm_list n2mgq_521_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2mgq_521_3 := StartupHSMmap.HMM.gk_part ASAN (kn n2st_520) (a_maps n2st_520) (StartupHSMmap.HMM.hq 3 (kn n2st_520)).
Local Strategy expand [n2mgq_521_3].
Lemma n2wmq521_3 : StartupHSMach.HSM.warm_list n2mgq_521_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2mg_521 := StartupHSMmap.HMM.gk_join ASAN [n2mgq_521_0; n2mgq_521_1; n2mgq_521_2; n2mgq_521_3].
Local Strategy expand [n2mg_521].
Lemma n2wmg521 : StartupHSMach.HSM.warm_list n2mg_521 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2mc_521 : acs := StartupHSMmap.HMM.mo_c1 n2st_520 KRW true n2ma_521 n2mf_521 n2mg_521.
Local Strategy expand [n2mc_521].
Lemma n2wmc521 : StartupHSMach.HSM.warm_acs n2mc_521 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2mo_521 := StartupHSMmap.HMM.mo_fin ASAN LIM n2st_520 true n2ma_521 n2mc_521.
Local Strategy expand [n2mo_521].
Lemma n2wmo521 : StartupHSMach.HSM.warm_opt n2mo_521 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2st_521 : acs := StartupHSMmap.HMM.optd n2mo_521 n2st_520.
Local Strategy expand [n2st_521].
Lemma n2wt521 : StartupHSMach.HSM.warm_acs n2st_521 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2q_521 : plan := StartupHSMach.HSM.rest 1 n2q_520.
Local Strategy expand [n2q_521].
Definition n2ka_521 : plan := AsanStartupCertN2mm.N2MM.pm_ka n2q_520.
Local Strategy expand [n2ka_521].
Lemma n2cq521 : StartupHSMach.HSM.cutl HZ 1 n2q_520 = PMmap n2ka_521 (PHandoff HZ).
Proof. vm_cast_no_check (@eq_refl plan (PMmap n2ka_521 (PHandoff HZ))). Qed.
Lemma n2gt521 : mmap_gate n2st_520 = Some (3%Z, 34%Z, true).
Proof. vm_cast_no_check (@eq_refl (option (Z * Z * bool)) (Some (3%Z, 34%Z, true))). Qed.
Lemma n2ec521 : is_ecall_at SEGS n2st_520 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2moe521 : n2mo_521 = Some n2st_521.
Proof. vm_cast_no_check (@eq_refl (option acs) (Some n2st_521)). Qed.
Lemma n2mn521 : mmap_null ASAN 453 LIM n2st_520 KRW true true = Some n2st_521.
Proof. rewrite (StartupHSMmap.HMM.mmap_null_staged_o ASAN 453 LIM n2st_520 KRW true true). rewrite (StartupHSMmap.HMM.mn_kg_windows ASAN n2st_520). exact n2moe521. Qed.
Lemma n2pc521 : CK 2479 n2st_520 (StartupHSMach.HSM.cutl HZ 1 n2q_520) = CErr 4 (PHandoff HZ) n2st_521.
Proof. rewrite n2cq521. refine (AsanStartupCertN2mm.N2MM.pmmap_handoff SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF 2477 n2st_520 n2ka_521 HZ n2st_521 n2ec521 _ hz2). rewrite (AsanStartupCertN2mm.N2MM.node_mmap2_null ASAN 453 LIM n2st_520 n2gt521). rewrite n2mn521. reflexivity. Qed.
Lemma n2ln521 : StartupHSMach.HSM.lin 1 n2q_520 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e521 : CK 2479 n2st_520 n2q_520 = CK 2478 n2st_521 n2q_521.
Proof. pose proof n2pc521 as H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2478 2479 None n2st_520 n2q_520 n2st_521 hz2 n2ln521 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_520) with n2q_521 in H. exact H. Qed.
Definition n2bc_522 := StartupHSRunCut.RCUT.rcut_bc n2st_521.
Local Strategy expand [n2bc_522].
Definition n2kx_522 := StartupHSRunCut.RCUT.rcut_kx n2st_521.
Local Strategy expand [n2kx_522].
Definition n2l_522_1 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_522 n2kx_522 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_521 ++ STOPS ASAN) 40 (StartupHSRunCut.RCUT.rcut_start n2st_521).
Local Strategy expand [n2l_522_1].
Lemma n2w522_1 : AsanStartupCertNCm.NCM.warm_rcl n2l_522_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_522_2 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_522 n2kx_522 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_521 ++ STOPS ASAN) 40 n2l_522_1.
Local Strategy expand [n2l_522_2].
Lemma n2w522_2 : AsanStartupCertNCm.NCM.warm_rcl n2l_522_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_522_3 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_522 n2kx_522 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_521 ++ STOPS ASAN) 40 n2l_522_2.
Local Strategy expand [n2l_522_3].
Lemma n2w522_3 : AsanStartupCertNCm.NCM.warm_rcl n2l_522_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_522_4 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_522 n2kx_522 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_521 ++ STOPS ASAN) 40 n2l_522_3.
Local Strategy expand [n2l_522_4].
Lemma n2w522_4 : AsanStartupCertNCm.NCM.warm_rcl n2l_522_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_522_5 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_522 n2kx_522 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_521 ++ STOPS ASAN) 40 n2l_522_4.
Local Strategy expand [n2l_522_5].
Lemma n2w522_5 : AsanStartupCertNCm.NCM.warm_rcl n2l_522_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_522_6 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_522 n2kx_522 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_521 ++ STOPS ASAN) 40 n2l_522_5.
Local Strategy expand [n2l_522_6].
Lemma n2w522_6 : AsanStartupCertNCm.NCM.warm_rcl n2l_522_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_522_7 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_522 n2kx_522 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_521 ++ STOPS ASAN) 40 n2l_522_6.
Local Strategy expand [n2l_522_7].
Lemma n2w522_7 : AsanStartupCertNCm.NCM.warm_rcl n2l_522_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_522_8 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_522 n2kx_522 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_521 ++ STOPS ASAN) 40 n2l_522_7.
Local Strategy expand [n2l_522_8].
Lemma n2w522_8 : AsanStartupCertNCm.NCM.warm_rcl n2l_522_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_522_9 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_522 n2kx_522 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_521 ++ STOPS ASAN) 40 n2l_522_8.
Local Strategy expand [n2l_522_9].
Lemma n2w522_9 : AsanStartupCertNCm.NCM.warm_rcl n2l_522_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_522_10 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_522 n2kx_522 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_521 ++ STOPS ASAN) 40 n2l_522_9.
Local Strategy expand [n2l_522_10].
Lemma n2w522_10 : AsanStartupCertNCm.NCM.warm_rcl n2l_522_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_522_11 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_522 n2kx_522 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_521 ++ STOPS ASAN) 40 n2l_522_10.
Local Strategy expand [n2l_522_11].
Lemma n2w522_11 : AsanStartupCertNCm.NCM.warm_rcl n2l_522_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_522_12 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_522 n2kx_522 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_521 ++ STOPS ASAN) 40 n2l_522_11.
Local Strategy expand [n2l_522_12].
Lemma n2w522_12 : AsanStartupCertNCm.NCM.warm_rcl n2l_522_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_522_13 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_522 n2kx_522 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_521 ++ STOPS ASAN) 40 n2l_522_12.
Local Strategy expand [n2l_522_13].
Lemma n2w522_13 : AsanStartupCertNCm.NCM.warm_rcl n2l_522_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_522_14 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_522 n2kx_522 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_521 ++ STOPS ASAN) 40 n2l_522_13.
Local Strategy expand [n2l_522_14].
Lemma n2w522_14 : AsanStartupCertNCm.NCM.warm_rcl n2l_522_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_522_15 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_522 n2kx_522 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_521 ++ STOPS ASAN) 40 n2l_522_14.
Local Strategy expand [n2l_522_15].
Lemma n2w522_15 : AsanStartupCertNCm.NCM.warm_rcl n2l_522_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_522_16 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_522 n2kx_522 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_521 ++ STOPS ASAN) 40 n2l_522_15.
Local Strategy expand [n2l_522_16].
Lemma n2w522_16 : AsanStartupCertNCm.NCM.warm_rcl n2l_522_16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_522_17 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_522 n2kx_522 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_521 ++ STOPS ASAN) 40 n2l_522_16.
Local Strategy expand [n2l_522_17].
Lemma n2w522_17 : AsanStartupCertNCm.NCM.warm_rcl n2l_522_17 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_522_18 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_522 n2kx_522 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_521 ++ STOPS ASAN) 40 n2l_522_17.
Local Strategy expand [n2l_522_18].
Lemma n2w522_18 : AsanStartupCertNCm.NCM.warm_rcl n2l_522_18 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_522_19 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_522 n2kx_522 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_521 ++ STOPS ASAN) 40 n2l_522_18.
Local Strategy expand [n2l_522_19].
Lemma n2w522_19 : AsanStartupCertNCm.NCM.warm_rcl n2l_522_19 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_522_20 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_522 n2kx_522 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_521 ++ STOPS ASAN) 40 n2l_522_19.
Local Strategy expand [n2l_522_20].
Lemma n2w522_20 : AsanStartupCertNCm.NCM.warm_rcl n2l_522_20 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2fs_522 : sym_state := StartupHSRunCut.RCUT.rcut_fin SEGS n2bc_522 n2kx_522 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_521 ++ STOPS ASAN) (BF - (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40))))))))))))))))))))%nat) n2l_522_20.
Local Strategy expand [n2fs_522].
Lemma n2wf522 : StartupHSMach.HSM.warm_ss n2fs_522 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2lg_522 : list sentry := StartupHSMach.HSM.cl_log n2fs_522.
Local Strategy expand [n2lg_522].
Lemma n2wg522 : StartupHSMach.HSM.warm_list n2lg_522 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_522_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [n2xc_522_8].
Definition n2xc_522_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_522 (StartupHSMach.HSM.win n2lg_522 7 8 (length n2lg_522)) n2xc_522_8.
Local Strategy expand [n2xc_522_7].
Lemma n2wx522_7 : StartupHSMach.HSM.warm_pair n2xc_522_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_522_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_522 (StartupHSMach.HSM.win n2lg_522 6 8 (length n2lg_522)) n2xc_522_7.
Local Strategy expand [n2xc_522_6].
Lemma n2wx522_6 : StartupHSMach.HSM.warm_pair n2xc_522_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_522_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_522 (StartupHSMach.HSM.win n2lg_522 5 8 (length n2lg_522)) n2xc_522_6.
Local Strategy expand [n2xc_522_5].
Lemma n2wx522_5 : StartupHSMach.HSM.warm_pair n2xc_522_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_522_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_522 (StartupHSMach.HSM.win n2lg_522 4 8 (length n2lg_522)) n2xc_522_5.
Local Strategy expand [n2xc_522_4].
Lemma n2wx522_4 : StartupHSMach.HSM.warm_pair n2xc_522_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_522_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_522 (StartupHSMach.HSM.win n2lg_522 3 8 (length n2lg_522)) n2xc_522_4.
Local Strategy expand [n2xc_522_3].
Lemma n2wx522_3 : StartupHSMach.HSM.warm_pair n2xc_522_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_522_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_522 (StartupHSMach.HSM.win n2lg_522 2 8 (length n2lg_522)) n2xc_522_3.
Local Strategy expand [n2xc_522_2].
Lemma n2wx522_2 : StartupHSMach.HSM.warm_pair n2xc_522_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_522_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_522 (StartupHSMach.HSM.win n2lg_522 1 8 (length n2lg_522)) n2xc_522_2.
Local Strategy expand [n2xc_522_1].
Lemma n2wx522_1 : StartupHSMach.HSM.warm_pair n2xc_522_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_522_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_522 (StartupHSMach.HSM.win n2lg_522 0 8 (length n2lg_522)) n2xc_522_1.
Local Strategy expand [n2xc_522_0].
Lemma n2wx522_0 : StartupHSMach.HSM.warm_pair n2xc_522_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2xE522 : AxSymExec3B.AX2B.mk_stxs n2bc_522 n2lg_522 AxSymExec3B.AX2B.nt_empty = n2xc_522_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win n2bc_522 n2lg_522 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition n2sc_522 := StartupHSMach.HSM.cl_scan n2bc_522 n2fs_522 n2xc_522_0.
Local Strategy expand [n2sc_522].
Lemma n2ws522 : StartupHSMach.HSM.warm_pair n2sc_522 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2gl_522 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_522)) (fst n2xc_522_0).
Local Strategy expand [n2gl_522].
Lemma n2wl522 : AsanStartupCertN2k.N2K.warm_pt n2gl_522 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_522_0 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_522 (fst n2xc_522_0) n2gl_522 (StartupHSMach.HSM.win (s_know n2fs_522) 0 16 (length (s_know n2fs_522))) (StartupHSMach.HSM.win (fst (fst n2sc_522)) 0 16 (length (s_know n2fs_522))).
Local Strategy expand [n2en_522_0].
Lemma n2we522_0 : StartupHSMach.HSM.warm_list n2en_522_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_522_1 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_522 (fst n2xc_522_0) n2gl_522 (StartupHSMach.HSM.win (s_know n2fs_522) 1 16 (length (s_know n2fs_522))) (StartupHSMach.HSM.win (fst (fst n2sc_522)) 1 16 (length (s_know n2fs_522))).
Local Strategy expand [n2en_522_1].
Lemma n2we522_1 : StartupHSMach.HSM.warm_list n2en_522_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_522_2 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_522 (fst n2xc_522_0) n2gl_522 (StartupHSMach.HSM.win (s_know n2fs_522) 2 16 (length (s_know n2fs_522))) (StartupHSMach.HSM.win (fst (fst n2sc_522)) 2 16 (length (s_know n2fs_522))).
Local Strategy expand [n2en_522_2].
Lemma n2we522_2 : StartupHSMach.HSM.warm_list n2en_522_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_522_3 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_522 (fst n2xc_522_0) n2gl_522 (StartupHSMach.HSM.win (s_know n2fs_522) 3 16 (length (s_know n2fs_522))) (StartupHSMach.HSM.win (fst (fst n2sc_522)) 3 16 (length (s_know n2fs_522))).
Local Strategy expand [n2en_522_3].
Lemma n2we522_3 : StartupHSMach.HSM.warm_list n2en_522_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_522_4 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_522 (fst n2xc_522_0) n2gl_522 (StartupHSMach.HSM.win (s_know n2fs_522) 4 16 (length (s_know n2fs_522))) (StartupHSMach.HSM.win (fst (fst n2sc_522)) 4 16 (length (s_know n2fs_522))).
Local Strategy expand [n2en_522_4].
Lemma n2we522_4 : StartupHSMach.HSM.warm_list n2en_522_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_522_5 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_522 (fst n2xc_522_0) n2gl_522 (StartupHSMach.HSM.win (s_know n2fs_522) 5 16 (length (s_know n2fs_522))) (StartupHSMach.HSM.win (fst (fst n2sc_522)) 5 16 (length (s_know n2fs_522))).
Local Strategy expand [n2en_522_5].
Lemma n2we522_5 : StartupHSMach.HSM.warm_list n2en_522_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_522_6 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_522 (fst n2xc_522_0) n2gl_522 (StartupHSMach.HSM.win (s_know n2fs_522) 6 16 (length (s_know n2fs_522))) (StartupHSMach.HSM.win (fst (fst n2sc_522)) 6 16 (length (s_know n2fs_522))).
Local Strategy expand [n2en_522_6].
Lemma n2we522_6 : StartupHSMach.HSM.warm_list n2en_522_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_522_7 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_522 (fst n2xc_522_0) n2gl_522 (StartupHSMach.HSM.win (s_know n2fs_522) 7 16 (length (s_know n2fs_522))) (StartupHSMach.HSM.win (fst (fst n2sc_522)) 7 16 (length (s_know n2fs_522))).
Local Strategy expand [n2en_522_7].
Lemma n2we522_7 : StartupHSMach.HSM.warm_list n2en_522_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_522_8 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_522 (fst n2xc_522_0) n2gl_522 (StartupHSMach.HSM.win (s_know n2fs_522) 8 16 (length (s_know n2fs_522))) (StartupHSMach.HSM.win (fst (fst n2sc_522)) 8 16 (length (s_know n2fs_522))).
Local Strategy expand [n2en_522_8].
Lemma n2we522_8 : StartupHSMach.HSM.warm_list n2en_522_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_522_9 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_522 (fst n2xc_522_0) n2gl_522 (StartupHSMach.HSM.win (s_know n2fs_522) 9 16 (length (s_know n2fs_522))) (StartupHSMach.HSM.win (fst (fst n2sc_522)) 9 16 (length (s_know n2fs_522))).
Local Strategy expand [n2en_522_9].
Lemma n2we522_9 : StartupHSMach.HSM.warm_list n2en_522_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_522_10 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_522 (fst n2xc_522_0) n2gl_522 (StartupHSMach.HSM.win (s_know n2fs_522) 10 16 (length (s_know n2fs_522))) (StartupHSMach.HSM.win (fst (fst n2sc_522)) 10 16 (length (s_know n2fs_522))).
Local Strategy expand [n2en_522_10].
Lemma n2we522_10 : StartupHSMach.HSM.warm_list n2en_522_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_522_11 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_522 (fst n2xc_522_0) n2gl_522 (StartupHSMach.HSM.win (s_know n2fs_522) 11 16 (length (s_know n2fs_522))) (StartupHSMach.HSM.win (fst (fst n2sc_522)) 11 16 (length (s_know n2fs_522))).
Local Strategy expand [n2en_522_11].
Lemma n2we522_11 : StartupHSMach.HSM.warm_list n2en_522_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_522_12 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_522 (fst n2xc_522_0) n2gl_522 (StartupHSMach.HSM.win (s_know n2fs_522) 12 16 (length (s_know n2fs_522))) (StartupHSMach.HSM.win (fst (fst n2sc_522)) 12 16 (length (s_know n2fs_522))).
Local Strategy expand [n2en_522_12].
Lemma n2we522_12 : StartupHSMach.HSM.warm_list n2en_522_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_522_13 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_522 (fst n2xc_522_0) n2gl_522 (StartupHSMach.HSM.win (s_know n2fs_522) 13 16 (length (s_know n2fs_522))) (StartupHSMach.HSM.win (fst (fst n2sc_522)) 13 16 (length (s_know n2fs_522))).
Local Strategy expand [n2en_522_13].
Lemma n2we522_13 : StartupHSMach.HSM.warm_list n2en_522_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_522_14 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_522 (fst n2xc_522_0) n2gl_522 (StartupHSMach.HSM.win (s_know n2fs_522) 14 16 (length (s_know n2fs_522))) (StartupHSMach.HSM.win (fst (fst n2sc_522)) 14 16 (length (s_know n2fs_522))).
Local Strategy expand [n2en_522_14].
Lemma n2we522_14 : StartupHSMach.HSM.warm_list n2en_522_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_522_15 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_522 (fst n2xc_522_0) n2gl_522 (StartupHSMach.HSM.win (s_know n2fs_522) 15 16 (length (s_know n2fs_522))) (StartupHSMach.HSM.win (fst (fst n2sc_522)) 15 16 (length (s_know n2fs_522))).
Local Strategy expand [n2en_522_15].
Lemma n2we522_15 : StartupHSMach.HSM.warm_list n2en_522_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_522 : list kentry := concat [n2en_522_0; n2en_522_1; n2en_522_2; n2en_522_3; n2en_522_4; n2en_522_5; n2en_522_6; n2en_522_7; n2en_522_8; n2en_522_9; n2en_522_10; n2en_522_11; n2en_522_12; n2en_522_13; n2en_522_14; n2en_522_15].
Local Strategy expand [n2en_522].
Lemma n2eE522 : AxSymExec3B.AX2B.entriesG n2bc_522 (fst n2xc_522_0) n2gl_522 (s_know n2fs_522) (fst (fst n2sc_522)) = n2en_522.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win n2bc_522 (fst n2xc_522_0) n2gl_522 (s_know n2fs_522) (fst (fst n2sc_522)) 16 eq_refl). reflexivity. Qed.
Definition n2st_522 : acs := StartupHSMach.HSM.cl_mk 453 n2st_521 n2fs_522 (StartupHSMach.HSM.cl_kn n2fs_522 n2lg_522 (StartupHSMach.HSM.cl_sp n2bc_522 n2xc_522_0) n2en_522).
Local Strategy expand [n2st_522].
Lemma n2wt522 : StartupHSMach.HSM.warm_acs n2st_522 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2q_522 : plan := StartupHSMach.HSM.rest 1 n2q_521.
Local Strategy expand [n2q_522].
Lemma n2gE522 : StartupHSMach.HSM.cl_log n2fs_522 = n2lg_522.
Proof. exact eq_refl. Qed.
Lemma n2xF522 : StartupHSMach.HSM.cl_stx n2bc_522 n2lg_522 = n2xc_522_0.
Proof. exact n2xE522. Qed.
Lemma n2sE522 : StartupHSMach.HSM.cl_scan n2bc_522 n2fs_522 n2xc_522_0 = n2sc_522.
Proof. exact eq_refl. Qed.
Lemma n2lE522 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_522)) (fst n2xc_522_0) = n2gl_522.
Proof. exact eq_refl. Qed.
Lemma n2eF522 : StartupHSMach.HSM.cl_en n2bc_522 n2fs_522 n2xc_522_0 (StartupHSMach.HSM.cl_scan n2bc_522 n2fs_522 n2xc_522_0) = n2en_522.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite n2sE522. rewrite n2lE522. exact n2eE522. Qed.
Lemma n2cc522 : StartupHSRunCut.RCUT.rcut_close 453 n2bc_522 n2st_521 n2fs_522 = Some n2st_522.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts 453 n2bc_522 n2st_521 n2fs_522). rewrite n2gE522. rewrite n2xF522. rewrite n2eF522. exact eq_refl. Qed.
Lemma n2ra522 : StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_522 n2kx_522 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_521 ++ STOPS ASAN) (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40))))))))))))))))))))%nat (StartupHSRunCut.RCUT.rcut_start n2st_521) = n2l_522_20.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_522_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_522_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_522_3; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_522_4; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_522_5; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_522_6; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_522_7; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_522_8; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_522_9; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_522_10; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_522_11; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_522_12; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_522_13; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_522_14; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_522_15; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_522_16; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_522_17; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_522_18; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_522_19; reflexivity|]. unfold n2l_522_20; reflexivity. Qed.
Lemma n2bk522 : StartupHSRunCut.RCUT.rcut_bc n2st_521 = n2bc_522.
Proof. unfold n2bc_522. reflexivity. Qed.
Lemma n2kk522 : StartupHSRunCut.RCUT.rcut_kx n2st_521 = n2kx_522.
Proof. unfold n2kx_522. reflexivity. Qed.
Lemma n2qr522 : n2q_521 = PRun (AsanStartupCertNCm.NCM.pr_stops n2q_521) (AsanStartupCertNCm.NCM.pr_k n2q_521).
Proof. vm_cast_no_check (@eq_refl plan n2q_521). Qed.
Lemma n2fk522 : fresh_ok 453 n2st_521 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2lq522 : Nat.leb (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40))))))))))))))))))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e522 : CK 2478 n2st_521 n2q_521 = CK 2477 n2st_522 n2q_522.
Proof. pose proof n2cc522 as H0. unfold n2fs_522 in H0. refine (eq_trans (f_equal (fun p => CK 2478 n2st_521 p) n2qr522) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF 2477 n2st_521 (AsanStartupCertNCm.NCM.pr_stops n2q_521) (AsanStartupCertNCm.NCM.pr_k n2q_521) (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40))))))))))))))))))))%nat n2bc_522 n2kx_522 n2l_522_20 n2st_522 n2bk522 n2kk522 n2fk522 n2lq522 n2ra522 H0) as H. change (AsanStartupCertNCm.NCM.pr_k n2q_521) with n2q_522 in H. exact H. Qed.
Definition n2r_523 : cres := CK 2477 n2st_522 (StartupHSMach.HSM.cutl HZ 1 n2q_522).
Local Strategy expand [n2r_523].
Definition n2st_523 : acs := StartupHSMach.HSM.hole_st n2r_523 n2st_522.
Local Strategy expand [n2st_523].
Definition n2q_523 : plan := StartupHSMach.HSM.rest 1 n2q_522.
Local Strategy expand [n2q_523].
Lemma n2pc523 : n2r_523 = CErr 4 (PHandoff HZ) n2st_523.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_523)). Qed.
Lemma n2ln523 : StartupHSMach.HSM.lin 1 n2q_522 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e523 : CK 2477 n2st_522 n2q_522 = CK 2476 n2st_523 n2q_523.
Proof. pose proof n2pc523 as H0. unfold n2r_523 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2476 2477 None n2st_522 n2q_522 n2st_523 hz2 n2ln523 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_522) with n2q_523 in H. exact H. Qed.
Definition n2bc_524 := StartupHSRunCut.RCUT.rcut_bc n2st_523.
Local Strategy expand [n2bc_524].
Definition n2kx_524 := StartupHSRunCut.RCUT.rcut_kx n2st_523.
Local Strategy expand [n2kx_524].
Definition n2l_524_1 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_524 n2kx_524 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_523 ++ STOPS ASAN) 120 (StartupHSRunCut.RCUT.rcut_start n2st_523).
Local Strategy expand [n2l_524_1].
Lemma n2w524_1 : AsanStartupCertNCm.NCM.warm_rcl n2l_524_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_524_2 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_524 n2kx_524 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_523 ++ STOPS ASAN) 120 n2l_524_1.
Local Strategy expand [n2l_524_2].
Lemma n2w524_2 : AsanStartupCertNCm.NCM.warm_rcl n2l_524_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_524_3 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_524 n2kx_524 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_523 ++ STOPS ASAN) 120 n2l_524_2.
Local Strategy expand [n2l_524_3].
Lemma n2w524_3 : AsanStartupCertNCm.NCM.warm_rcl n2l_524_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2fs_524 : sym_state := StartupHSRunCut.RCUT.rcut_fin SEGS n2bc_524 n2kx_524 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_523 ++ STOPS ASAN) (BF - (120 + (120 + (120)))%nat) n2l_524_3.
Local Strategy expand [n2fs_524].
Lemma n2wf524 : StartupHSMach.HSM.warm_ss n2fs_524 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2lg_524 : list sentry := StartupHSMach.HSM.cl_log n2fs_524.
Local Strategy expand [n2lg_524].
Lemma n2wg524 : StartupHSMach.HSM.warm_list n2lg_524 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_524_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [n2xc_524_8].
Definition n2xc_524_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_524 (StartupHSMach.HSM.win n2lg_524 7 8 (length n2lg_524)) n2xc_524_8.
Local Strategy expand [n2xc_524_7].
Lemma n2wx524_7 : StartupHSMach.HSM.warm_pair n2xc_524_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_524_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_524 (StartupHSMach.HSM.win n2lg_524 6 8 (length n2lg_524)) n2xc_524_7.
Local Strategy expand [n2xc_524_6].
Lemma n2wx524_6 : StartupHSMach.HSM.warm_pair n2xc_524_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_524_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_524 (StartupHSMach.HSM.win n2lg_524 5 8 (length n2lg_524)) n2xc_524_6.
Local Strategy expand [n2xc_524_5].
Lemma n2wx524_5 : StartupHSMach.HSM.warm_pair n2xc_524_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_524_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_524 (StartupHSMach.HSM.win n2lg_524 4 8 (length n2lg_524)) n2xc_524_5.
Local Strategy expand [n2xc_524_4].
Lemma n2wx524_4 : StartupHSMach.HSM.warm_pair n2xc_524_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_524_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_524 (StartupHSMach.HSM.win n2lg_524 3 8 (length n2lg_524)) n2xc_524_4.
Local Strategy expand [n2xc_524_3].
Lemma n2wx524_3 : StartupHSMach.HSM.warm_pair n2xc_524_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_524_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_524 (StartupHSMach.HSM.win n2lg_524 2 8 (length n2lg_524)) n2xc_524_3.
Local Strategy expand [n2xc_524_2].
Lemma n2wx524_2 : StartupHSMach.HSM.warm_pair n2xc_524_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_524_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_524 (StartupHSMach.HSM.win n2lg_524 1 8 (length n2lg_524)) n2xc_524_2.
Local Strategy expand [n2xc_524_1].
Lemma n2wx524_1 : StartupHSMach.HSM.warm_pair n2xc_524_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_524_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_524 (StartupHSMach.HSM.win n2lg_524 0 8 (length n2lg_524)) n2xc_524_1.
Local Strategy expand [n2xc_524_0].
Lemma n2wx524_0 : StartupHSMach.HSM.warm_pair n2xc_524_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2xE524 : AxSymExec3B.AX2B.mk_stxs n2bc_524 n2lg_524 AxSymExec3B.AX2B.nt_empty = n2xc_524_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win n2bc_524 n2lg_524 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition n2sc_524 := StartupHSMach.HSM.cl_scan n2bc_524 n2fs_524 n2xc_524_0.
Local Strategy expand [n2sc_524].
Lemma n2ws524 : StartupHSMach.HSM.warm_pair n2sc_524 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2gl_524 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_524)) (fst n2xc_524_0).
Local Strategy expand [n2gl_524].
Lemma n2wl524 : AsanStartupCertN2k.N2K.warm_pt n2gl_524 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_524_0 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_524 (fst n2xc_524_0) n2gl_524 (StartupHSMach.HSM.win (s_know n2fs_524) 0 16 (length (s_know n2fs_524))) (StartupHSMach.HSM.win (fst (fst n2sc_524)) 0 16 (length (s_know n2fs_524))).
Local Strategy expand [n2en_524_0].
Lemma n2we524_0 : StartupHSMach.HSM.warm_list n2en_524_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_524_1 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_524 (fst n2xc_524_0) n2gl_524 (StartupHSMach.HSM.win (s_know n2fs_524) 1 16 (length (s_know n2fs_524))) (StartupHSMach.HSM.win (fst (fst n2sc_524)) 1 16 (length (s_know n2fs_524))).
Local Strategy expand [n2en_524_1].
Lemma n2we524_1 : StartupHSMach.HSM.warm_list n2en_524_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_524_2 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_524 (fst n2xc_524_0) n2gl_524 (StartupHSMach.HSM.win (s_know n2fs_524) 2 16 (length (s_know n2fs_524))) (StartupHSMach.HSM.win (fst (fst n2sc_524)) 2 16 (length (s_know n2fs_524))).
Local Strategy expand [n2en_524_2].
Lemma n2we524_2 : StartupHSMach.HSM.warm_list n2en_524_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_524_3 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_524 (fst n2xc_524_0) n2gl_524 (StartupHSMach.HSM.win (s_know n2fs_524) 3 16 (length (s_know n2fs_524))) (StartupHSMach.HSM.win (fst (fst n2sc_524)) 3 16 (length (s_know n2fs_524))).
Local Strategy expand [n2en_524_3].
Lemma n2we524_3 : StartupHSMach.HSM.warm_list n2en_524_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_524_4 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_524 (fst n2xc_524_0) n2gl_524 (StartupHSMach.HSM.win (s_know n2fs_524) 4 16 (length (s_know n2fs_524))) (StartupHSMach.HSM.win (fst (fst n2sc_524)) 4 16 (length (s_know n2fs_524))).
Local Strategy expand [n2en_524_4].
Lemma n2we524_4 : StartupHSMach.HSM.warm_list n2en_524_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_524_5 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_524 (fst n2xc_524_0) n2gl_524 (StartupHSMach.HSM.win (s_know n2fs_524) 5 16 (length (s_know n2fs_524))) (StartupHSMach.HSM.win (fst (fst n2sc_524)) 5 16 (length (s_know n2fs_524))).
Local Strategy expand [n2en_524_5].
Lemma n2we524_5 : StartupHSMach.HSM.warm_list n2en_524_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_524_6 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_524 (fst n2xc_524_0) n2gl_524 (StartupHSMach.HSM.win (s_know n2fs_524) 6 16 (length (s_know n2fs_524))) (StartupHSMach.HSM.win (fst (fst n2sc_524)) 6 16 (length (s_know n2fs_524))).
Local Strategy expand [n2en_524_6].
Lemma n2we524_6 : StartupHSMach.HSM.warm_list n2en_524_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_524_7 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_524 (fst n2xc_524_0) n2gl_524 (StartupHSMach.HSM.win (s_know n2fs_524) 7 16 (length (s_know n2fs_524))) (StartupHSMach.HSM.win (fst (fst n2sc_524)) 7 16 (length (s_know n2fs_524))).
Local Strategy expand [n2en_524_7].
Lemma n2we524_7 : StartupHSMach.HSM.warm_list n2en_524_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_524_8 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_524 (fst n2xc_524_0) n2gl_524 (StartupHSMach.HSM.win (s_know n2fs_524) 8 16 (length (s_know n2fs_524))) (StartupHSMach.HSM.win (fst (fst n2sc_524)) 8 16 (length (s_know n2fs_524))).
Local Strategy expand [n2en_524_8].
Lemma n2we524_8 : StartupHSMach.HSM.warm_list n2en_524_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_524_9 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_524 (fst n2xc_524_0) n2gl_524 (StartupHSMach.HSM.win (s_know n2fs_524) 9 16 (length (s_know n2fs_524))) (StartupHSMach.HSM.win (fst (fst n2sc_524)) 9 16 (length (s_know n2fs_524))).
Local Strategy expand [n2en_524_9].
Lemma n2we524_9 : StartupHSMach.HSM.warm_list n2en_524_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_524_10 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_524 (fst n2xc_524_0) n2gl_524 (StartupHSMach.HSM.win (s_know n2fs_524) 10 16 (length (s_know n2fs_524))) (StartupHSMach.HSM.win (fst (fst n2sc_524)) 10 16 (length (s_know n2fs_524))).
Local Strategy expand [n2en_524_10].
Lemma n2we524_10 : StartupHSMach.HSM.warm_list n2en_524_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_524_11 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_524 (fst n2xc_524_0) n2gl_524 (StartupHSMach.HSM.win (s_know n2fs_524) 11 16 (length (s_know n2fs_524))) (StartupHSMach.HSM.win (fst (fst n2sc_524)) 11 16 (length (s_know n2fs_524))).
Local Strategy expand [n2en_524_11].
Lemma n2we524_11 : StartupHSMach.HSM.warm_list n2en_524_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_524_12 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_524 (fst n2xc_524_0) n2gl_524 (StartupHSMach.HSM.win (s_know n2fs_524) 12 16 (length (s_know n2fs_524))) (StartupHSMach.HSM.win (fst (fst n2sc_524)) 12 16 (length (s_know n2fs_524))).
Local Strategy expand [n2en_524_12].
Lemma n2we524_12 : StartupHSMach.HSM.warm_list n2en_524_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_524_13 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_524 (fst n2xc_524_0) n2gl_524 (StartupHSMach.HSM.win (s_know n2fs_524) 13 16 (length (s_know n2fs_524))) (StartupHSMach.HSM.win (fst (fst n2sc_524)) 13 16 (length (s_know n2fs_524))).
Local Strategy expand [n2en_524_13].
Lemma n2we524_13 : StartupHSMach.HSM.warm_list n2en_524_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_524_14 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_524 (fst n2xc_524_0) n2gl_524 (StartupHSMach.HSM.win (s_know n2fs_524) 14 16 (length (s_know n2fs_524))) (StartupHSMach.HSM.win (fst (fst n2sc_524)) 14 16 (length (s_know n2fs_524))).
Local Strategy expand [n2en_524_14].
Lemma n2we524_14 : StartupHSMach.HSM.warm_list n2en_524_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_524_15 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_524 (fst n2xc_524_0) n2gl_524 (StartupHSMach.HSM.win (s_know n2fs_524) 15 16 (length (s_know n2fs_524))) (StartupHSMach.HSM.win (fst (fst n2sc_524)) 15 16 (length (s_know n2fs_524))).
Local Strategy expand [n2en_524_15].
Lemma n2we524_15 : StartupHSMach.HSM.warm_list n2en_524_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_524 : list kentry := concat [n2en_524_0; n2en_524_1; n2en_524_2; n2en_524_3; n2en_524_4; n2en_524_5; n2en_524_6; n2en_524_7; n2en_524_8; n2en_524_9; n2en_524_10; n2en_524_11; n2en_524_12; n2en_524_13; n2en_524_14; n2en_524_15].
Local Strategy expand [n2en_524].
Lemma n2eE524 : AxSymExec3B.AX2B.entriesG n2bc_524 (fst n2xc_524_0) n2gl_524 (s_know n2fs_524) (fst (fst n2sc_524)) = n2en_524.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win n2bc_524 (fst n2xc_524_0) n2gl_524 (s_know n2fs_524) (fst (fst n2sc_524)) 16 eq_refl). reflexivity. Qed.
Definition n2st_524 : acs := StartupHSMach.HSM.cl_mk 453 n2st_523 n2fs_524 (StartupHSMach.HSM.cl_kn n2fs_524 n2lg_524 (StartupHSMach.HSM.cl_sp n2bc_524 n2xc_524_0) n2en_524).
Local Strategy expand [n2st_524].
Lemma n2wt524 : StartupHSMach.HSM.warm_acs n2st_524 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2q_524 : plan := StartupHSMach.HSM.rest 1 n2q_523.
Local Strategy expand [n2q_524].
Lemma n2gE524 : StartupHSMach.HSM.cl_log n2fs_524 = n2lg_524.
Proof. exact eq_refl. Qed.
Lemma n2xF524 : StartupHSMach.HSM.cl_stx n2bc_524 n2lg_524 = n2xc_524_0.
Proof. exact n2xE524. Qed.
Lemma n2sE524 : StartupHSMach.HSM.cl_scan n2bc_524 n2fs_524 n2xc_524_0 = n2sc_524.
Proof. exact eq_refl. Qed.
Lemma n2lE524 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_524)) (fst n2xc_524_0) = n2gl_524.
Proof. exact eq_refl. Qed.
Lemma n2eF524 : StartupHSMach.HSM.cl_en n2bc_524 n2fs_524 n2xc_524_0 (StartupHSMach.HSM.cl_scan n2bc_524 n2fs_524 n2xc_524_0) = n2en_524.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite n2sE524. rewrite n2lE524. exact n2eE524. Qed.
Lemma n2cc524 : StartupHSRunCut.RCUT.rcut_close 453 n2bc_524 n2st_523 n2fs_524 = Some n2st_524.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts 453 n2bc_524 n2st_523 n2fs_524). rewrite n2gE524. rewrite n2xF524. rewrite n2eF524. exact eq_refl. Qed.
Lemma n2ra524 : StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_524 n2kx_524 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_523 ++ STOPS ASAN) (120 + (120 + (120)))%nat (StartupHSRunCut.RCUT.rcut_start n2st_523) = n2l_524_3.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_524_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_524_2; reflexivity|]. unfold n2l_524_3; reflexivity. Qed.
Lemma n2bk524 : StartupHSRunCut.RCUT.rcut_bc n2st_523 = n2bc_524.
Proof. unfold n2bc_524. reflexivity. Qed.
Lemma n2kk524 : StartupHSRunCut.RCUT.rcut_kx n2st_523 = n2kx_524.
Proof. unfold n2kx_524. reflexivity. Qed.
Lemma n2qr524 : n2q_523 = PRun (AsanStartupCertNCm.NCM.pr_stops n2q_523) (AsanStartupCertNCm.NCM.pr_k n2q_523).
Proof. vm_cast_no_check (@eq_refl plan n2q_523). Qed.
Lemma n2fk524 : fresh_ok 453 n2st_523 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2lq524 : Nat.leb (120 + (120 + (120)))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e524 : CK 2476 n2st_523 n2q_523 = CK 2475 n2st_524 n2q_524.
Proof. pose proof n2cc524 as H0. unfold n2fs_524 in H0. refine (eq_trans (f_equal (fun p => CK 2476 n2st_523 p) n2qr524) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF 2475 n2st_523 (AsanStartupCertNCm.NCM.pr_stops n2q_523) (AsanStartupCertNCm.NCM.pr_k n2q_523) (120 + (120 + (120)))%nat n2bc_524 n2kx_524 n2l_524_3 n2st_524 n2bk524 n2kk524 n2fk524 n2lq524 n2ra524 H0) as H. change (AsanStartupCertNCm.NCM.pr_k n2q_523) with n2q_524 in H. exact H. Qed.
Definition n2r_525 : cres := CK 2475 n2st_524 (StartupHSMach.HSM.cutl HZ 1 n2q_524).
Local Strategy expand [n2r_525].
Definition n2st_525 : acs := StartupHSMach.HSM.hole_st n2r_525 n2st_524.
Local Strategy expand [n2st_525].
Definition n2q_525 : plan := StartupHSMach.HSM.rest 1 n2q_524.
Local Strategy expand [n2q_525].
Lemma n2pc525 : n2r_525 = CErr 4 (PHandoff HZ) n2st_525.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_525)). Qed.
Lemma n2ln525 : StartupHSMach.HSM.lin 1 n2q_524 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e525 : CK 2475 n2st_524 n2q_524 = CK 2474 n2st_525 n2q_525.
Proof. pose proof n2pc525 as H0. unfold n2r_525 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2474 2475 None n2st_524 n2q_524 n2st_525 hz2 n2ln525 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_524) with n2q_525 in H. exact H. Qed.
Definition n2r_526 : cres := CK 2474 n2st_525 (StartupHSMach.HSM.cutl HZ 1 n2q_525).
Local Strategy expand [n2r_526].
Definition n2st_526 : acs := StartupHSMach.HSM.hole_st n2r_526 n2st_525.
Local Strategy expand [n2st_526].
Definition n2q_526 : plan := StartupHSMach.HSM.rest 1 n2q_525.
Local Strategy expand [n2q_526].
Lemma n2pc526 : n2r_526 = CErr 4 (PHandoff HZ) n2st_526.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_526)). Qed.
Lemma n2ln526 : StartupHSMach.HSM.lin 1 n2q_525 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e526 : CK 2474 n2st_525 n2q_525 = CK 2473 n2st_526 n2q_526.
Proof. pose proof n2pc526 as H0. unfold n2r_526 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2473 2474 None n2st_525 n2q_525 n2st_526 hz2 n2ln526 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_525) with n2q_526 in H. exact H. Qed.
Definition n2r_527 : cres := CK 2473 n2st_526 (StartupHSMach.HSM.cutl HZ 1 n2q_526).
Local Strategy expand [n2r_527].
Definition n2st_527 : acs := StartupHSMach.HSM.hole_st n2r_527 n2st_526.
Local Strategy expand [n2st_527].
Definition n2q_527 : plan := StartupHSMach.HSM.rest 1 n2q_526.
Local Strategy expand [n2q_527].
Lemma n2pc527 : n2r_527 = CErr 4 (PHandoff HZ) n2st_527.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_527)). Qed.
Lemma n2ln527 : StartupHSMach.HSM.lin 1 n2q_526 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e527 : CK 2473 n2st_526 n2q_526 = CK 2472 n2st_527 n2q_527.
Proof. pose proof n2pc527 as H0. unfold n2r_527 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2472 2473 None n2st_526 n2q_526 n2st_527 hz2 n2ln527 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_526) with n2q_527 in H. exact H. Qed.
Definition n2r_528 : cres := CK 2472 n2st_527 (StartupHSMach.HSM.cutl HZ 1 n2q_527).
Local Strategy expand [n2r_528].
Definition n2st_528 : acs := StartupHSMach.HSM.hole_st n2r_528 n2st_527.
Local Strategy expand [n2st_528].
Definition n2q_528 : plan := StartupHSMach.HSM.rest 1 n2q_527.
Local Strategy expand [n2q_528].
Lemma n2pc528 : n2r_528 = CErr 4 (PHandoff HZ) n2st_528.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_528)). Qed.
Lemma n2ln528 : StartupHSMach.HSM.lin 1 n2q_527 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e528 : CK 2472 n2st_527 n2q_527 = CK 2471 n2st_528 n2q_528.
Proof. pose proof n2pc528 as H0. unfold n2r_528 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2471 2472 None n2st_527 n2q_527 n2st_528 hz2 n2ln528 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_527) with n2q_528 in H. exact H. Qed.
Definition n2r_529 : cres := CK 2471 n2st_528 (StartupHSMach.HSM.cutl HZ 1 n2q_528).
Local Strategy expand [n2r_529].
Definition n2st_529 : acs := StartupHSMach.HSM.hole_st n2r_529 n2st_528.
Local Strategy expand [n2st_529].
Definition n2q_529 : plan := StartupHSMach.HSM.rest 1 n2q_528.
Local Strategy expand [n2q_529].
Lemma n2pc529 : n2r_529 = CErr 4 (PHandoff HZ) n2st_529.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_529)). Qed.
Lemma n2ln529 : StartupHSMach.HSM.lin 1 n2q_528 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e529 : CK 2471 n2st_528 n2q_528 = CK 2470 n2st_529 n2q_529.
Proof. pose proof n2pc529 as H0. unfold n2r_529 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2470 2471 None n2st_528 n2q_528 n2st_529 hz2 n2ln529 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_528) with n2q_529 in H. exact H. Qed.
Definition n2r_530 : cres := CK 2470 n2st_529 (StartupHSMach.HSM.cutl HZ 1 n2q_529).
Local Strategy expand [n2r_530].
Definition n2st_530 : acs := StartupHSMach.HSM.hole_st n2r_530 n2st_529.
Local Strategy expand [n2st_530].
Definition n2q_530 : plan := StartupHSMach.HSM.rest 1 n2q_529.
Local Strategy expand [n2q_530].
Lemma n2pc530 : n2r_530 = CErr 4 (PHandoff HZ) n2st_530.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_530)). Qed.
Lemma n2ln530 : StartupHSMach.HSM.lin 1 n2q_529 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e530 : CK 2470 n2st_529 n2q_529 = CK 2469 n2st_530 n2q_530.
Proof. pose proof n2pc530 as H0. unfold n2r_530 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2469 2470 None n2st_529 n2q_529 n2st_530 hz2 n2ln530 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_529) with n2q_530 in H. exact H. Qed.
Definition n2r_531 : cres := CK 2469 n2st_530 (StartupHSMach.HSM.cutl HZ 1 n2q_530).
Local Strategy expand [n2r_531].
Definition n2st_531 : acs := StartupHSMach.HSM.hole_st n2r_531 n2st_530.
Local Strategy expand [n2st_531].
Definition n2q_531 : plan := StartupHSMach.HSM.rest 1 n2q_530.
Local Strategy expand [n2q_531].
Lemma n2pc531 : n2r_531 = CErr 4 (PHandoff HZ) n2st_531.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_531)). Qed.
Lemma n2ln531 : StartupHSMach.HSM.lin 1 n2q_530 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e531 : CK 2469 n2st_530 n2q_530 = CK 2468 n2st_531 n2q_531.
Proof. pose proof n2pc531 as H0. unfold n2r_531 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2468 2469 None n2st_530 n2q_530 n2st_531 hz2 n2ln531 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_530) with n2q_531 in H. exact H. Qed.
Definition n2r_532 : cres := CK 2468 n2st_531 (StartupHSMach.HSM.cutl HZ 1 n2q_531).
Local Strategy expand [n2r_532].
Definition n2st_532 : acs := StartupHSMach.HSM.hole_st n2r_532 n2st_531.
Local Strategy expand [n2st_532].
Definition n2q_532 : plan := StartupHSMach.HSM.rest 1 n2q_531.
Local Strategy expand [n2q_532].
Lemma n2pc532 : n2r_532 = CErr 4 (PHandoff HZ) n2st_532.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_532)). Qed.
Lemma n2ln532 : StartupHSMach.HSM.lin 1 n2q_531 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e532 : CK 2468 n2st_531 n2q_531 = CK 2467 n2st_532 n2q_532.
Proof. pose proof n2pc532 as H0. unfold n2r_532 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2467 2468 None n2st_531 n2q_531 n2st_532 hz2 n2ln532 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_531) with n2q_532 in H. exact H. Qed.
Definition n2xz_4 : acs := Eval vm_compute in StartupHSMach.HSM.kn_set_exact n2st_532 [].
Definition n2xk_4_0 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_532) 0 8 (length (kn n2st_532)).
Definition n2xk_4_1 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_532) 1 8 (length (kn n2st_532)).
Definition n2xk_4_2 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_532) 2 8 (length (kn n2st_532)).
Definition n2xk_4_3 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_532) 3 8 (length (kn n2st_532)).
Definition n2xk_4_4 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_532) 4 8 (length (kn n2st_532)).
Definition n2xk_4_5 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_532) 5 8 (length (kn n2st_532)).
Definition n2xk_4_6 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_532) 6 8 (length (kn n2st_532)).
Definition n2xk_4_7 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_532) 7 8 (length (kn n2st_532)).
Definition n2xs_4 : acs := StartupHSMach.HSM.kn_set_exact n2xz_4 (concat [n2xk_4_0; n2xk_4_1; n2xk_4_2; n2xk_4_3; n2xk_4_4; n2xk_4_5; n2xk_4_6; n2xk_4_7]).
Definition n2xq_4 : plan := Eval vm_compute in n2q_532.
Lemma n2xsE_4 : n2st_532 = n2xs_4.
Proof. vm_cast_no_check (@eq_refl acs n2xs_4). Qed.
Lemma n2xqE_4 : n2q_532 = n2xq_4.
Proof. vm_cast_no_check (@eq_refl plan n2xq_4). Qed.
Lemma n2xe_4 : CK 2467 n2st_532 n2q_532 = CK 2467 n2xs_4 n2xq_4.
Proof. exact (f_equal2 (fun s q => CK 2467 s q) n2xsE_4 n2xqE_4). Qed.
