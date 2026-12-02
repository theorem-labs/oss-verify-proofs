(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require AxSymExec3B.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import AsanPlanCore AsanPlan StartupPlan2Asan AsanHoleStates AsanHSChains.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require StartupHSMach StartupHSTab2_4 StartupHSRunCut AsanStartupCertNCm AsanStartupCertN2k.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require StartupHSMmap AsanStartupCertN2mm.
Import APC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require AsanStartupCertN2f1 AsanStartupCertN2f2 AsanStartupCertN2f3 AsanStartupCertN2f4 AsanStartupCertN2f5 AsanStartupCertN2f6 AsanStartupCertN2f7 AsanStartupCertN2f8.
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

Definition n2r_1075 : cres := CK 2527 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanStartupCertN2f8.n2xs_8 (StartupHSMach.HSM.cutl HZ 1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanStartupCertN2f8.n2xq_8).
Local Strategy expand [n2r_1075].
Definition n2st_1075 : acs := StartupHSMach.HSM.hole_st n2r_1075 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanStartupCertN2f8.n2xs_8.
Local Strategy expand [n2st_1075].
Definition n2q_1075 : plan := StartupHSMach.HSM.rest 1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanStartupCertN2f8.n2xq_8.
Local Strategy expand [n2q_1075].
Lemma n2pc1075 : n2r_1075 = CErr 4 (PHandoff HZ) n2st_1075.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1075)). Qed.
Lemma n2ln1075 : StartupHSMach.HSM.lin 1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanStartupCertN2f8.n2xq_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1075 : CK 2527 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanStartupCertN2f8.n2xs_8 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanStartupCertN2f8.n2xq_8 = CK 2526 n2st_1075 n2q_1075.
Proof. pose proof n2pc1075 as H0. unfold n2r_1075 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2526 2527 None OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanStartupCertN2f8.n2xs_8 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanStartupCertN2f8.n2xq_8 n2st_1075 hz2 n2ln1075 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanStartupCertN2f8.n2xq_8) with n2q_1075 in H. exact H. Qed.
Definition n2r_1076 : cres := CK 2526 n2st_1075 (StartupHSMach.HSM.cutl HZ 1 n2q_1075).
Local Strategy expand [n2r_1076].
Definition n2st_1076 : acs := StartupHSMach.HSM.hole_st n2r_1076 n2st_1075.
Local Strategy expand [n2st_1076].
Definition n2q_1076 : plan := StartupHSMach.HSM.rest 1 n2q_1075.
Local Strategy expand [n2q_1076].
Lemma n2pc1076 : n2r_1076 = CErr 4 (PHandoff HZ) n2st_1076.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1076)). Qed.
Lemma n2ln1076 : StartupHSMach.HSM.lin 1 n2q_1075 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1076 : CK 2526 n2st_1075 n2q_1075 = CK 2525 n2st_1076 n2q_1076.
Proof. pose proof n2pc1076 as H0. unfold n2r_1076 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2525 2526 None n2st_1075 n2q_1075 n2st_1076 hz2 n2ln1076 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1075) with n2q_1076 in H. exact H. Qed.
Definition n2r_1077 : cres := CK 2525 n2st_1076 (StartupHSMach.HSM.cutl HZ 1 n2q_1076).
Local Strategy expand [n2r_1077].
Definition n2st_1077 : acs := StartupHSMach.HSM.hole_st n2r_1077 n2st_1076.
Local Strategy expand [n2st_1077].
Definition n2q_1077 : plan := StartupHSMach.HSM.rest 1 n2q_1076.
Local Strategy expand [n2q_1077].
Lemma n2pc1077 : n2r_1077 = CErr 4 (PHandoff HZ) n2st_1077.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1077)). Qed.
Lemma n2ln1077 : StartupHSMach.HSM.lin 1 n2q_1076 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1077 : CK 2525 n2st_1076 n2q_1076 = CK 2524 n2st_1077 n2q_1077.
Proof. pose proof n2pc1077 as H0. unfold n2r_1077 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2524 2525 None n2st_1076 n2q_1076 n2st_1077 hz2 n2ln1077 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1076) with n2q_1077 in H. exact H. Qed.
Definition n2r_1078 : cres := CK 2524 n2st_1077 (StartupHSMach.HSM.cutl HZ 1 n2q_1077).
Local Strategy expand [n2r_1078].
Definition n2st_1078 : acs := StartupHSMach.HSM.hole_st n2r_1078 n2st_1077.
Local Strategy expand [n2st_1078].
Definition n2q_1078 : plan := StartupHSMach.HSM.rest 1 n2q_1077.
Local Strategy expand [n2q_1078].
Lemma n2pc1078 : n2r_1078 = CErr 4 (PHandoff HZ) n2st_1078.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1078)). Qed.
Lemma n2ln1078 : StartupHSMach.HSM.lin 1 n2q_1077 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1078 : CK 2524 n2st_1077 n2q_1077 = CK 2523 n2st_1078 n2q_1078.
Proof. pose proof n2pc1078 as H0. unfold n2r_1078 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2523 2524 None n2st_1077 n2q_1077 n2st_1078 hz2 n2ln1078 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1077) with n2q_1078 in H. exact H. Qed.
Definition n2r_1079 : cres := CK 2523 n2st_1078 (StartupHSMach.HSM.cutl HZ 1 n2q_1078).
Local Strategy expand [n2r_1079].
Definition n2st_1079 : acs := StartupHSMach.HSM.hole_st n2r_1079 n2st_1078.
Local Strategy expand [n2st_1079].
Definition n2q_1079 : plan := StartupHSMach.HSM.rest 1 n2q_1078.
Local Strategy expand [n2q_1079].
Lemma n2pc1079 : n2r_1079 = CErr 4 (PHandoff HZ) n2st_1079.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1079)). Qed.
Lemma n2ln1079 : StartupHSMach.HSM.lin 1 n2q_1078 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1079 : CK 2523 n2st_1078 n2q_1078 = CK 2522 n2st_1079 n2q_1079.
Proof. pose proof n2pc1079 as H0. unfold n2r_1079 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2522 2523 None n2st_1078 n2q_1078 n2st_1079 hz2 n2ln1079 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1078) with n2q_1079 in H. exact H. Qed.
Definition n2r_1080 : cres := CK 2522 n2st_1079 (StartupHSMach.HSM.cutl HZ 1 n2q_1079).
Local Strategy expand [n2r_1080].
Definition n2st_1080 : acs := StartupHSMach.HSM.hole_st n2r_1080 n2st_1079.
Local Strategy expand [n2st_1080].
Definition n2q_1080 : plan := StartupHSMach.HSM.rest 1 n2q_1079.
Local Strategy expand [n2q_1080].
Lemma n2pc1080 : n2r_1080 = CErr 4 (PHandoff HZ) n2st_1080.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1080)). Qed.
Lemma n2ln1080 : StartupHSMach.HSM.lin 1 n2q_1079 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1080 : CK 2522 n2st_1079 n2q_1079 = CK 2521 n2st_1080 n2q_1080.
Proof. pose proof n2pc1080 as H0. unfold n2r_1080 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2521 2522 None n2st_1079 n2q_1079 n2st_1080 hz2 n2ln1080 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1079) with n2q_1080 in H. exact H. Qed.
Definition n2r_1081 : cres := CK 2521 n2st_1080 (StartupHSMach.HSM.cutl HZ 1 n2q_1080).
Local Strategy expand [n2r_1081].
Definition n2st_1081 : acs := StartupHSMach.HSM.hole_st n2r_1081 n2st_1080.
Local Strategy expand [n2st_1081].
Definition n2q_1081 : plan := StartupHSMach.HSM.rest 1 n2q_1080.
Local Strategy expand [n2q_1081].
Lemma n2pc1081 : n2r_1081 = CErr 4 (PHandoff HZ) n2st_1081.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1081)). Qed.
Lemma n2ln1081 : StartupHSMach.HSM.lin 1 n2q_1080 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1081 : CK 2521 n2st_1080 n2q_1080 = CK 2520 n2st_1081 n2q_1081.
Proof. pose proof n2pc1081 as H0. unfold n2r_1081 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2520 2521 None n2st_1080 n2q_1080 n2st_1081 hz2 n2ln1081 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1080) with n2q_1081 in H. exact H. Qed.
Definition n2r_1082 : cres := CK 2520 n2st_1081 (StartupHSMach.HSM.cutl HZ 1 n2q_1081).
Local Strategy expand [n2r_1082].
Definition n2st_1082 : acs := StartupHSMach.HSM.hole_st n2r_1082 n2st_1081.
Local Strategy expand [n2st_1082].
Definition n2q_1082 : plan := StartupHSMach.HSM.rest 1 n2q_1081.
Local Strategy expand [n2q_1082].
Lemma n2pc1082 : n2r_1082 = CErr 4 (PHandoff HZ) n2st_1082.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1082)). Qed.
Lemma n2ln1082 : StartupHSMach.HSM.lin 1 n2q_1081 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1082 : CK 2520 n2st_1081 n2q_1081 = CK 2519 n2st_1082 n2q_1082.
Proof. pose proof n2pc1082 as H0. unfold n2r_1082 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2519 2520 None n2st_1081 n2q_1081 n2st_1082 hz2 n2ln1082 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1081) with n2q_1082 in H. exact H. Qed.
Definition n2r_1083 : cres := CK 2519 n2st_1082 (StartupHSMach.HSM.cutl HZ 1 n2q_1082).
Local Strategy expand [n2r_1083].
Definition n2st_1083 : acs := StartupHSMach.HSM.hole_st n2r_1083 n2st_1082.
Local Strategy expand [n2st_1083].
Definition n2q_1083 : plan := StartupHSMach.HSM.rest 1 n2q_1082.
Local Strategy expand [n2q_1083].
Lemma n2pc1083 : n2r_1083 = CErr 4 (PHandoff HZ) n2st_1083.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1083)). Qed.
Lemma n2ln1083 : StartupHSMach.HSM.lin 1 n2q_1082 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1083 : CK 2519 n2st_1082 n2q_1082 = CK 2518 n2st_1083 n2q_1083.
Proof. pose proof n2pc1083 as H0. unfold n2r_1083 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2518 2519 None n2st_1082 n2q_1082 n2st_1083 hz2 n2ln1083 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1082) with n2q_1083 in H. exact H. Qed.
Definition n2r_1084 : cres := CK 2518 n2st_1083 (StartupHSMach.HSM.cutl HZ 1 n2q_1083).
Local Strategy expand [n2r_1084].
Definition n2st_1084 : acs := StartupHSMach.HSM.hole_st n2r_1084 n2st_1083.
Local Strategy expand [n2st_1084].
Definition n2q_1084 : plan := StartupHSMach.HSM.rest 1 n2q_1083.
Local Strategy expand [n2q_1084].
Lemma n2pc1084 : n2r_1084 = CErr 4 (PHandoff HZ) n2st_1084.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1084)). Qed.
Lemma n2ln1084 : StartupHSMach.HSM.lin 1 n2q_1083 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1084 : CK 2518 n2st_1083 n2q_1083 = CK 2517 n2st_1084 n2q_1084.
Proof. pose proof n2pc1084 as H0. unfold n2r_1084 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2517 2518 None n2st_1083 n2q_1083 n2st_1084 hz2 n2ln1084 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1083) with n2q_1084 in H. exact H. Qed.
Definition n2r_1085 : cres := CK 2517 n2st_1084 (StartupHSMach.HSM.cutl HZ 1 n2q_1084).
Local Strategy expand [n2r_1085].
Definition n2st_1085 : acs := StartupHSMach.HSM.hole_st n2r_1085 n2st_1084.
Local Strategy expand [n2st_1085].
Definition n2q_1085 : plan := StartupHSMach.HSM.rest 1 n2q_1084.
Local Strategy expand [n2q_1085].
Lemma n2pc1085 : n2r_1085 = CErr 4 (PHandoff HZ) n2st_1085.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1085)). Qed.
Lemma n2ln1085 : StartupHSMach.HSM.lin 1 n2q_1084 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1085 : CK 2517 n2st_1084 n2q_1084 = CK 2516 n2st_1085 n2q_1085.
Proof. pose proof n2pc1085 as H0. unfold n2r_1085 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2516 2517 None n2st_1084 n2q_1084 n2st_1085 hz2 n2ln1085 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1084) with n2q_1085 in H. exact H. Qed.
Definition n2r_1086 : cres := CK 2516 n2st_1085 (StartupHSMach.HSM.cutl HZ 1 n2q_1085).
Local Strategy expand [n2r_1086].
Definition n2st_1086 : acs := StartupHSMach.HSM.hole_st n2r_1086 n2st_1085.
Local Strategy expand [n2st_1086].
Definition n2q_1086 : plan := StartupHSMach.HSM.rest 1 n2q_1085.
Local Strategy expand [n2q_1086].
Lemma n2pc1086 : n2r_1086 = CErr 4 (PHandoff HZ) n2st_1086.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1086)). Qed.
Lemma n2ln1086 : StartupHSMach.HSM.lin 1 n2q_1085 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1086 : CK 2516 n2st_1085 n2q_1085 = CK 2515 n2st_1086 n2q_1086.
Proof. pose proof n2pc1086 as H0. unfold n2r_1086 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2515 2516 None n2st_1085 n2q_1085 n2st_1086 hz2 n2ln1086 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1085) with n2q_1086 in H. exact H. Qed.
Definition n2r_1087 : cres := CK 2515 n2st_1086 (StartupHSMach.HSM.cutl HZ 1 n2q_1086).
Local Strategy expand [n2r_1087].
Definition n2st_1087 : acs := StartupHSMach.HSM.hole_st n2r_1087 n2st_1086.
Local Strategy expand [n2st_1087].
Definition n2q_1087 : plan := StartupHSMach.HSM.rest 1 n2q_1086.
Local Strategy expand [n2q_1087].
Lemma n2pc1087 : n2r_1087 = CErr 4 (PHandoff HZ) n2st_1087.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1087)). Qed.
Lemma n2ln1087 : StartupHSMach.HSM.lin 1 n2q_1086 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1087 : CK 2515 n2st_1086 n2q_1086 = CK 2514 n2st_1087 n2q_1087.
Proof. pose proof n2pc1087 as H0. unfold n2r_1087 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2514 2515 None n2st_1086 n2q_1086 n2st_1087 hz2 n2ln1087 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1086) with n2q_1087 in H. exact H. Qed.
Definition n2r_1088 : cres := CK 2514 n2st_1087 (StartupHSMach.HSM.cutl HZ 1 n2q_1087).
Local Strategy expand [n2r_1088].
Definition n2st_1088 : acs := StartupHSMach.HSM.hole_st n2r_1088 n2st_1087.
Local Strategy expand [n2st_1088].
Definition n2q_1088 : plan := StartupHSMach.HSM.rest 1 n2q_1087.
Local Strategy expand [n2q_1088].
Lemma n2pc1088 : n2r_1088 = CErr 4 (PHandoff HZ) n2st_1088.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1088)). Qed.
Lemma n2ln1088 : StartupHSMach.HSM.lin 1 n2q_1087 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1088 : CK 2514 n2st_1087 n2q_1087 = CK 2513 n2st_1088 n2q_1088.
Proof. pose proof n2pc1088 as H0. unfold n2r_1088 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2513 2514 None n2st_1087 n2q_1087 n2st_1088 hz2 n2ln1088 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1087) with n2q_1088 in H. exact H. Qed.
Definition n2r_1089 : cres := CK 2513 n2st_1088 (StartupHSMach.HSM.cutl HZ 1 n2q_1088).
Local Strategy expand [n2r_1089].
Definition n2st_1089 : acs := StartupHSMach.HSM.hole_st n2r_1089 n2st_1088.
Local Strategy expand [n2st_1089].
Definition n2q_1089 : plan := StartupHSMach.HSM.rest 1 n2q_1088.
Local Strategy expand [n2q_1089].
Lemma n2pc1089 : n2r_1089 = CErr 4 (PHandoff HZ) n2st_1089.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1089)). Qed.
Lemma n2ln1089 : StartupHSMach.HSM.lin 1 n2q_1088 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1089 : CK 2513 n2st_1088 n2q_1088 = CK 2512 n2st_1089 n2q_1089.
Proof. pose proof n2pc1089 as H0. unfold n2r_1089 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2512 2513 None n2st_1088 n2q_1088 n2st_1089 hz2 n2ln1089 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1088) with n2q_1089 in H. exact H. Qed.
Definition n2r_1090 : cres := CK 2512 n2st_1089 (StartupHSMach.HSM.cutl HZ 1 n2q_1089).
Local Strategy expand [n2r_1090].
Definition n2st_1090 : acs := StartupHSMach.HSM.hole_st n2r_1090 n2st_1089.
Local Strategy expand [n2st_1090].
Definition n2q_1090 : plan := StartupHSMach.HSM.rest 1 n2q_1089.
Local Strategy expand [n2q_1090].
Lemma n2pc1090 : n2r_1090 = CErr 4 (PHandoff HZ) n2st_1090.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1090)). Qed.
Lemma n2ln1090 : StartupHSMach.HSM.lin 1 n2q_1089 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1090 : CK 2512 n2st_1089 n2q_1089 = CK 2511 n2st_1090 n2q_1090.
Proof. pose proof n2pc1090 as H0. unfold n2r_1090 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2511 2512 None n2st_1089 n2q_1089 n2st_1090 hz2 n2ln1090 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1089) with n2q_1090 in H. exact H. Qed.
Definition n2r_1091 : cres := CK 2511 n2st_1090 (StartupHSMach.HSM.cutl HZ 1 n2q_1090).
Local Strategy expand [n2r_1091].
Definition n2st_1091 : acs := StartupHSMach.HSM.hole_st n2r_1091 n2st_1090.
Local Strategy expand [n2st_1091].
Definition n2q_1091 : plan := StartupHSMach.HSM.rest 1 n2q_1090.
Local Strategy expand [n2q_1091].
Lemma n2pc1091 : n2r_1091 = CErr 4 (PHandoff HZ) n2st_1091.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1091)). Qed.
Lemma n2ln1091 : StartupHSMach.HSM.lin 1 n2q_1090 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1091 : CK 2511 n2st_1090 n2q_1090 = CK 2510 n2st_1091 n2q_1091.
Proof. pose proof n2pc1091 as H0. unfold n2r_1091 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2510 2511 None n2st_1090 n2q_1090 n2st_1091 hz2 n2ln1091 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1090) with n2q_1091 in H. exact H. Qed.
Definition n2r_1092 : cres := CK 2510 n2st_1091 (StartupHSMach.HSM.cutl HZ 1 n2q_1091).
Local Strategy expand [n2r_1092].
Definition n2st_1092 : acs := StartupHSMach.HSM.hole_st n2r_1092 n2st_1091.
Local Strategy expand [n2st_1092].
Definition n2q_1092 : plan := StartupHSMach.HSM.rest 1 n2q_1091.
Local Strategy expand [n2q_1092].
Lemma n2pc1092 : n2r_1092 = CErr 4 (PHandoff HZ) n2st_1092.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1092)). Qed.
Lemma n2ln1092 : StartupHSMach.HSM.lin 1 n2q_1091 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1092 : CK 2510 n2st_1091 n2q_1091 = CK 2509 n2st_1092 n2q_1092.
Proof. pose proof n2pc1092 as H0. unfold n2r_1092 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2509 2510 None n2st_1091 n2q_1091 n2st_1092 hz2 n2ln1092 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1091) with n2q_1092 in H. exact H. Qed.
Definition n2r_1093 : cres := CK 2509 n2st_1092 (StartupHSMach.HSM.cutl HZ 1 n2q_1092).
Local Strategy expand [n2r_1093].
Definition n2st_1093 : acs := StartupHSMach.HSM.hole_st n2r_1093 n2st_1092.
Local Strategy expand [n2st_1093].
Definition n2q_1093 : plan := StartupHSMach.HSM.rest 1 n2q_1092.
Local Strategy expand [n2q_1093].
Lemma n2pc1093 : n2r_1093 = CErr 4 (PHandoff HZ) n2st_1093.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1093)). Qed.
Lemma n2ln1093 : StartupHSMach.HSM.lin 1 n2q_1092 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1093 : CK 2509 n2st_1092 n2q_1092 = CK 2508 n2st_1093 n2q_1093.
Proof. pose proof n2pc1093 as H0. unfold n2r_1093 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2508 2509 None n2st_1092 n2q_1092 n2st_1093 hz2 n2ln1093 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1092) with n2q_1093 in H. exact H. Qed.
Definition n2r_1094 : cres := CK 2508 n2st_1093 (StartupHSMach.HSM.cutl HZ 1 n2q_1093).
Local Strategy expand [n2r_1094].
Definition n2st_1094 : acs := StartupHSMach.HSM.hole_st n2r_1094 n2st_1093.
Local Strategy expand [n2st_1094].
Definition n2q_1094 : plan := StartupHSMach.HSM.rest 1 n2q_1093.
Local Strategy expand [n2q_1094].
Lemma n2pc1094 : n2r_1094 = CErr 4 (PHandoff HZ) n2st_1094.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1094)). Qed.
Lemma n2ln1094 : StartupHSMach.HSM.lin 1 n2q_1093 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1094 : CK 2508 n2st_1093 n2q_1093 = CK 2507 n2st_1094 n2q_1094.
Proof. pose proof n2pc1094 as H0. unfold n2r_1094 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2507 2508 None n2st_1093 n2q_1093 n2st_1094 hz2 n2ln1094 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1093) with n2q_1094 in H. exact H. Qed.
Definition n2r_1095 : cres := CK 2507 n2st_1094 (StartupHSMach.HSM.cutl HZ 1 n2q_1094).
Local Strategy expand [n2r_1095].
Definition n2st_1095 : acs := StartupHSMach.HSM.hole_st n2r_1095 n2st_1094.
Local Strategy expand [n2st_1095].
Definition n2q_1095 : plan := StartupHSMach.HSM.rest 1 n2q_1094.
Local Strategy expand [n2q_1095].
Lemma n2pc1095 : n2r_1095 = CErr 4 (PHandoff HZ) n2st_1095.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1095)). Qed.
Lemma n2ln1095 : StartupHSMach.HSM.lin 1 n2q_1094 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1095 : CK 2507 n2st_1094 n2q_1094 = CK 2506 n2st_1095 n2q_1095.
Proof. pose proof n2pc1095 as H0. unfold n2r_1095 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2506 2507 None n2st_1094 n2q_1094 n2st_1095 hz2 n2ln1095 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1094) with n2q_1095 in H. exact H. Qed.
Definition n2r_1096 : cres := CK 2506 n2st_1095 (StartupHSMach.HSM.cutl HZ 1 n2q_1095).
Local Strategy expand [n2r_1096].
Definition n2st_1096 : acs := StartupHSMach.HSM.hole_st n2r_1096 n2st_1095.
Local Strategy expand [n2st_1096].
Definition n2q_1096 : plan := StartupHSMach.HSM.rest 1 n2q_1095.
Local Strategy expand [n2q_1096].
Lemma n2pc1096 : n2r_1096 = CErr 4 (PHandoff HZ) n2st_1096.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1096)). Qed.
Lemma n2ln1096 : StartupHSMach.HSM.lin 1 n2q_1095 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1096 : CK 2506 n2st_1095 n2q_1095 = CK 2505 n2st_1096 n2q_1096.
Proof. pose proof n2pc1096 as H0. unfold n2r_1096 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2505 2506 None n2st_1095 n2q_1095 n2st_1096 hz2 n2ln1096 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1095) with n2q_1096 in H. exact H. Qed.
Definition n2r_1097 : cres := CK 2505 n2st_1096 (StartupHSMach.HSM.cutl HZ 1 n2q_1096).
Local Strategy expand [n2r_1097].
Definition n2st_1097 : acs := StartupHSMach.HSM.hole_st n2r_1097 n2st_1096.
Local Strategy expand [n2st_1097].
Definition n2q_1097 : plan := StartupHSMach.HSM.rest 1 n2q_1096.
Local Strategy expand [n2q_1097].
Lemma n2pc1097 : n2r_1097 = CErr 4 (PHandoff HZ) n2st_1097.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1097)). Qed.
Lemma n2ln1097 : StartupHSMach.HSM.lin 1 n2q_1096 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1097 : CK 2505 n2st_1096 n2q_1096 = CK 2504 n2st_1097 n2q_1097.
Proof. pose proof n2pc1097 as H0. unfold n2r_1097 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2504 2505 None n2st_1096 n2q_1096 n2st_1097 hz2 n2ln1097 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1096) with n2q_1097 in H. exact H. Qed.
Definition n2r_1098 : cres := CK 2504 n2st_1097 (StartupHSMach.HSM.cutl HZ 1 n2q_1097).
Local Strategy expand [n2r_1098].
Definition n2st_1098 : acs := StartupHSMach.HSM.hole_st n2r_1098 n2st_1097.
Local Strategy expand [n2st_1098].
Definition n2q_1098 : plan := StartupHSMach.HSM.rest 1 n2q_1097.
Local Strategy expand [n2q_1098].
Lemma n2pc1098 : n2r_1098 = CErr 4 (PHandoff HZ) n2st_1098.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1098)). Qed.
Lemma n2ln1098 : StartupHSMach.HSM.lin 1 n2q_1097 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1098 : CK 2504 n2st_1097 n2q_1097 = CK 2503 n2st_1098 n2q_1098.
Proof. pose proof n2pc1098 as H0. unfold n2r_1098 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2503 2504 None n2st_1097 n2q_1097 n2st_1098 hz2 n2ln1098 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1097) with n2q_1098 in H. exact H. Qed.
Definition n2r_1099 : cres := CK 2503 n2st_1098 (StartupHSMach.HSM.cutl HZ 1 n2q_1098).
Local Strategy expand [n2r_1099].
Definition n2st_1099 : acs := StartupHSMach.HSM.hole_st n2r_1099 n2st_1098.
Local Strategy expand [n2st_1099].
Definition n2q_1099 : plan := StartupHSMach.HSM.rest 1 n2q_1098.
Local Strategy expand [n2q_1099].
Lemma n2pc1099 : n2r_1099 = CErr 4 (PHandoff HZ) n2st_1099.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1099)). Qed.
Lemma n2ln1099 : StartupHSMach.HSM.lin 1 n2q_1098 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1099 : CK 2503 n2st_1098 n2q_1098 = CK 2502 n2st_1099 n2q_1099.
Proof. pose proof n2pc1099 as H0. unfold n2r_1099 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2502 2503 None n2st_1098 n2q_1098 n2st_1099 hz2 n2ln1099 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1098) with n2q_1099 in H. exact H. Qed.
Definition n2r_1100 : cres := CK 2502 n2st_1099 (StartupHSMach.HSM.cutl HZ 1 n2q_1099).
Local Strategy expand [n2r_1100].
Definition n2st_1100 : acs := StartupHSMach.HSM.hole_st n2r_1100 n2st_1099.
Local Strategy expand [n2st_1100].
Definition n2q_1100 : plan := StartupHSMach.HSM.rest 1 n2q_1099.
Local Strategy expand [n2q_1100].
Lemma n2pc1100 : n2r_1100 = CErr 4 (PHandoff HZ) n2st_1100.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1100)). Qed.
Lemma n2ln1100 : StartupHSMach.HSM.lin 1 n2q_1099 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1100 : CK 2502 n2st_1099 n2q_1099 = CK 2501 n2st_1100 n2q_1100.
Proof. pose proof n2pc1100 as H0. unfold n2r_1100 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2501 2502 None n2st_1099 n2q_1099 n2st_1100 hz2 n2ln1100 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1099) with n2q_1100 in H. exact H. Qed.
Definition n2r_1101 : cres := CK 2501 n2st_1100 (StartupHSMach.HSM.cutl HZ 1 n2q_1100).
Local Strategy expand [n2r_1101].
Definition n2st_1101 : acs := StartupHSMach.HSM.hole_st n2r_1101 n2st_1100.
Local Strategy expand [n2st_1101].
Definition n2q_1101 : plan := StartupHSMach.HSM.rest 1 n2q_1100.
Local Strategy expand [n2q_1101].
Lemma n2pc1101 : n2r_1101 = CErr 4 (PHandoff HZ) n2st_1101.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1101)). Qed.
Lemma n2ln1101 : StartupHSMach.HSM.lin 1 n2q_1100 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1101 : CK 2501 n2st_1100 n2q_1100 = CK 2500 n2st_1101 n2q_1101.
Proof. pose proof n2pc1101 as H0. unfold n2r_1101 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2500 2501 None n2st_1100 n2q_1100 n2st_1101 hz2 n2ln1101 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1100) with n2q_1101 in H. exact H. Qed.
Definition n2r_1102 : cres := CK 2500 n2st_1101 (StartupHSMach.HSM.cutl HZ 1 n2q_1101).
Local Strategy expand [n2r_1102].
Definition n2st_1102 : acs := StartupHSMach.HSM.hole_st n2r_1102 n2st_1101.
Local Strategy expand [n2st_1102].
Definition n2q_1102 : plan := StartupHSMach.HSM.rest 1 n2q_1101.
Local Strategy expand [n2q_1102].
Lemma n2pc1102 : n2r_1102 = CErr 4 (PHandoff HZ) n2st_1102.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1102)). Qed.
Lemma n2ln1102 : StartupHSMach.HSM.lin 1 n2q_1101 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1102 : CK 2500 n2st_1101 n2q_1101 = CK 2499 n2st_1102 n2q_1102.
Proof. pose proof n2pc1102 as H0. unfold n2r_1102 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2499 2500 None n2st_1101 n2q_1101 n2st_1102 hz2 n2ln1102 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1101) with n2q_1102 in H. exact H. Qed.
Definition n2r_1103 : cres := CK 2499 n2st_1102 (StartupHSMach.HSM.cutl HZ 1 n2q_1102).
Local Strategy expand [n2r_1103].
Definition n2st_1103 : acs := StartupHSMach.HSM.hole_st n2r_1103 n2st_1102.
Local Strategy expand [n2st_1103].
Definition n2q_1103 : plan := StartupHSMach.HSM.rest 1 n2q_1102.
Local Strategy expand [n2q_1103].
Lemma n2pc1103 : n2r_1103 = CErr 4 (PHandoff HZ) n2st_1103.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1103)). Qed.
Lemma n2ln1103 : StartupHSMach.HSM.lin 1 n2q_1102 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1103 : CK 2499 n2st_1102 n2q_1102 = CK 2498 n2st_1103 n2q_1103.
Proof. pose proof n2pc1103 as H0. unfold n2r_1103 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2498 2499 None n2st_1102 n2q_1102 n2st_1103 hz2 n2ln1103 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1102) with n2q_1103 in H. exact H. Qed.
Definition n2r_1104 : cres := CK 2498 n2st_1103 (StartupHSMach.HSM.cutl HZ 1 n2q_1103).
Local Strategy expand [n2r_1104].
Definition n2st_1104 : acs := StartupHSMach.HSM.hole_st n2r_1104 n2st_1103.
Local Strategy expand [n2st_1104].
Definition n2q_1104 : plan := StartupHSMach.HSM.rest 1 n2q_1103.
Local Strategy expand [n2q_1104].
Lemma n2pc1104 : n2r_1104 = CErr 4 (PHandoff HZ) n2st_1104.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1104)). Qed.
Lemma n2ln1104 : StartupHSMach.HSM.lin 1 n2q_1103 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1104 : CK 2498 n2st_1103 n2q_1103 = CK 2497 n2st_1104 n2q_1104.
Proof. pose proof n2pc1104 as H0. unfold n2r_1104 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2497 2498 None n2st_1103 n2q_1103 n2st_1104 hz2 n2ln1104 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1103) with n2q_1104 in H. exact H. Qed.
Definition n2r_1105 : cres := CK 2497 n2st_1104 (StartupHSMach.HSM.cutl HZ 1 n2q_1104).
Local Strategy expand [n2r_1105].
Definition n2st_1105 : acs := StartupHSMach.HSM.hole_st n2r_1105 n2st_1104.
Local Strategy expand [n2st_1105].
Definition n2q_1105 : plan := StartupHSMach.HSM.rest 1 n2q_1104.
Local Strategy expand [n2q_1105].
Lemma n2pc1105 : n2r_1105 = CErr 4 (PHandoff HZ) n2st_1105.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1105)). Qed.
Lemma n2ln1105 : StartupHSMach.HSM.lin 1 n2q_1104 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1105 : CK 2497 n2st_1104 n2q_1104 = CK 2496 n2st_1105 n2q_1105.
Proof. pose proof n2pc1105 as H0. unfold n2r_1105 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2496 2497 None n2st_1104 n2q_1104 n2st_1105 hz2 n2ln1105 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1104) with n2q_1105 in H. exact H. Qed.
Definition n2r_1106 : cres := CK 2496 n2st_1105 (StartupHSMach.HSM.cutl HZ 1 n2q_1105).
Local Strategy expand [n2r_1106].
Definition n2st_1106 : acs := StartupHSMach.HSM.hole_st n2r_1106 n2st_1105.
Local Strategy expand [n2st_1106].
Definition n2q_1106 : plan := StartupHSMach.HSM.rest 1 n2q_1105.
Local Strategy expand [n2q_1106].
Lemma n2pc1106 : n2r_1106 = CErr 4 (PHandoff HZ) n2st_1106.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1106)). Qed.
Lemma n2ln1106 : StartupHSMach.HSM.lin 1 n2q_1105 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1106 : CK 2496 n2st_1105 n2q_1105 = CK 2495 n2st_1106 n2q_1106.
Proof. pose proof n2pc1106 as H0. unfold n2r_1106 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2495 2496 None n2st_1105 n2q_1105 n2st_1106 hz2 n2ln1106 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1105) with n2q_1106 in H. exact H. Qed.
Definition n2r_1107 : cres := CK 2495 n2st_1106 (StartupHSMach.HSM.cutl HZ 1 n2q_1106).
Local Strategy expand [n2r_1107].
Definition n2st_1107 : acs := StartupHSMach.HSM.hole_st n2r_1107 n2st_1106.
Local Strategy expand [n2st_1107].
Definition n2q_1107 : plan := StartupHSMach.HSM.rest 1 n2q_1106.
Local Strategy expand [n2q_1107].
Lemma n2pc1107 : n2r_1107 = CErr 4 (PHandoff HZ) n2st_1107.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1107)). Qed.
Lemma n2ln1107 : StartupHSMach.HSM.lin 1 n2q_1106 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1107 : CK 2495 n2st_1106 n2q_1106 = CK 2494 n2st_1107 n2q_1107.
Proof. pose proof n2pc1107 as H0. unfold n2r_1107 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2494 2495 None n2st_1106 n2q_1106 n2st_1107 hz2 n2ln1107 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1106) with n2q_1107 in H. exact H. Qed.
Definition n2r_1108 : cres := CK 2494 n2st_1107 (StartupHSMach.HSM.cutl HZ 1 n2q_1107).
Local Strategy expand [n2r_1108].
Definition n2st_1108 : acs := StartupHSMach.HSM.hole_st n2r_1108 n2st_1107.
Local Strategy expand [n2st_1108].
Definition n2q_1108 : plan := StartupHSMach.HSM.rest 1 n2q_1107.
Local Strategy expand [n2q_1108].
Lemma n2pc1108 : n2r_1108 = CErr 4 (PHandoff HZ) n2st_1108.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1108)). Qed.
Lemma n2ln1108 : StartupHSMach.HSM.lin 1 n2q_1107 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1108 : CK 2494 n2st_1107 n2q_1107 = CK 2493 n2st_1108 n2q_1108.
Proof. pose proof n2pc1108 as H0. unfold n2r_1108 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2493 2494 None n2st_1107 n2q_1107 n2st_1108 hz2 n2ln1108 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1107) with n2q_1108 in H. exact H. Qed.
Definition n2r_1109 : cres := CK 2493 n2st_1108 (StartupHSMach.HSM.cutl HZ 1 n2q_1108).
Local Strategy expand [n2r_1109].
Definition n2st_1109 : acs := StartupHSMach.HSM.hole_st n2r_1109 n2st_1108.
Local Strategy expand [n2st_1109].
Definition n2q_1109 : plan := StartupHSMach.HSM.rest 1 n2q_1108.
Local Strategy expand [n2q_1109].
Lemma n2pc1109 : n2r_1109 = CErr 4 (PHandoff HZ) n2st_1109.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1109)). Qed.
Lemma n2ln1109 : StartupHSMach.HSM.lin 1 n2q_1108 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1109 : CK 2493 n2st_1108 n2q_1108 = CK 2492 n2st_1109 n2q_1109.
Proof. pose proof n2pc1109 as H0. unfold n2r_1109 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2492 2493 None n2st_1108 n2q_1108 n2st_1109 hz2 n2ln1109 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1108) with n2q_1109 in H. exact H. Qed.
Definition n2r_1110 : cres := CK 2492 n2st_1109 (StartupHSMach.HSM.cutl HZ 1 n2q_1109).
Local Strategy expand [n2r_1110].
Definition n2st_1110 : acs := StartupHSMach.HSM.hole_st n2r_1110 n2st_1109.
Local Strategy expand [n2st_1110].
Definition n2q_1110 : plan := StartupHSMach.HSM.rest 1 n2q_1109.
Local Strategy expand [n2q_1110].
Lemma n2pc1110 : n2r_1110 = CErr 4 (PHandoff HZ) n2st_1110.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1110)). Qed.
Lemma n2ln1110 : StartupHSMach.HSM.lin 1 n2q_1109 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1110 : CK 2492 n2st_1109 n2q_1109 = CK 2491 n2st_1110 n2q_1110.
Proof. pose proof n2pc1110 as H0. unfold n2r_1110 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2491 2492 None n2st_1109 n2q_1109 n2st_1110 hz2 n2ln1110 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1109) with n2q_1110 in H. exact H. Qed.
Definition n2r_1111 : cres := CK 2491 n2st_1110 (StartupHSMach.HSM.cutl HZ 1 n2q_1110).
Local Strategy expand [n2r_1111].
Definition n2st_1111 : acs := StartupHSMach.HSM.hole_st n2r_1111 n2st_1110.
Local Strategy expand [n2st_1111].
Definition n2q_1111 : plan := StartupHSMach.HSM.rest 1 n2q_1110.
Local Strategy expand [n2q_1111].
Lemma n2pc1111 : n2r_1111 = CErr 4 (PHandoff HZ) n2st_1111.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1111)). Qed.
Lemma n2ln1111 : StartupHSMach.HSM.lin 1 n2q_1110 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1111 : CK 2491 n2st_1110 n2q_1110 = CK 2490 n2st_1111 n2q_1111.
Proof. pose proof n2pc1111 as H0. unfold n2r_1111 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2490 2491 None n2st_1110 n2q_1110 n2st_1111 hz2 n2ln1111 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1110) with n2q_1111 in H. exact H. Qed.
Definition n2r_1112 : cres := CK 2490 n2st_1111 (StartupHSMach.HSM.cutl HZ 1 n2q_1111).
Local Strategy expand [n2r_1112].
Definition n2st_1112 : acs := StartupHSMach.HSM.hole_st n2r_1112 n2st_1111.
Local Strategy expand [n2st_1112].
Definition n2q_1112 : plan := StartupHSMach.HSM.rest 1 n2q_1111.
Local Strategy expand [n2q_1112].
Lemma n2pc1112 : n2r_1112 = CErr 4 (PHandoff HZ) n2st_1112.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1112)). Qed.
Lemma n2ln1112 : StartupHSMach.HSM.lin 1 n2q_1111 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1112 : CK 2490 n2st_1111 n2q_1111 = CK 2489 n2st_1112 n2q_1112.
Proof. pose proof n2pc1112 as H0. unfold n2r_1112 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2489 2490 None n2st_1111 n2q_1111 n2st_1112 hz2 n2ln1112 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1111) with n2q_1112 in H. exact H. Qed.
Definition n2r_1113 : cres := CK 2489 n2st_1112 (StartupHSMach.HSM.cutl HZ 1 n2q_1112).
Local Strategy expand [n2r_1113].
Definition n2st_1113 : acs := StartupHSMach.HSM.hole_st n2r_1113 n2st_1112.
Local Strategy expand [n2st_1113].
Definition n2q_1113 : plan := StartupHSMach.HSM.rest 1 n2q_1112.
Local Strategy expand [n2q_1113].
Lemma n2pc1113 : n2r_1113 = CErr 4 (PHandoff HZ) n2st_1113.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1113)). Qed.
Lemma n2ln1113 : StartupHSMach.HSM.lin 1 n2q_1112 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1113 : CK 2489 n2st_1112 n2q_1112 = CK 2488 n2st_1113 n2q_1113.
Proof. pose proof n2pc1113 as H0. unfold n2r_1113 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2488 2489 None n2st_1112 n2q_1112 n2st_1113 hz2 n2ln1113 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1112) with n2q_1113 in H. exact H. Qed.
Definition n2r_1114 : cres := CK 2488 n2st_1113 (StartupHSMach.HSM.cutl HZ 1 n2q_1113).
Local Strategy expand [n2r_1114].
Definition n2st_1114 : acs := StartupHSMach.HSM.hole_st n2r_1114 n2st_1113.
Local Strategy expand [n2st_1114].
Definition n2q_1114 : plan := StartupHSMach.HSM.rest 1 n2q_1113.
Local Strategy expand [n2q_1114].
Lemma n2pc1114 : n2r_1114 = CErr 4 (PHandoff HZ) n2st_1114.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1114)). Qed.
Lemma n2ln1114 : StartupHSMach.HSM.lin 1 n2q_1113 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1114 : CK 2488 n2st_1113 n2q_1113 = CK 2487 n2st_1114 n2q_1114.
Proof. pose proof n2pc1114 as H0. unfold n2r_1114 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2487 2488 None n2st_1113 n2q_1113 n2st_1114 hz2 n2ln1114 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1113) with n2q_1114 in H. exact H. Qed.
Definition n2r_1115 : cres := CK 2487 n2st_1114 (StartupHSMach.HSM.cutl HZ 1 n2q_1114).
Local Strategy expand [n2r_1115].
Definition n2st_1115 : acs := StartupHSMach.HSM.hole_st n2r_1115 n2st_1114.
Local Strategy expand [n2st_1115].
Definition n2q_1115 : plan := StartupHSMach.HSM.rest 1 n2q_1114.
Local Strategy expand [n2q_1115].
Lemma n2pc1115 : n2r_1115 = CErr 4 (PHandoff HZ) n2st_1115.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1115)). Qed.
Lemma n2ln1115 : StartupHSMach.HSM.lin 1 n2q_1114 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1115 : CK 2487 n2st_1114 n2q_1114 = CK 2486 n2st_1115 n2q_1115.
Proof. pose proof n2pc1115 as H0. unfold n2r_1115 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2486 2487 None n2st_1114 n2q_1114 n2st_1115 hz2 n2ln1115 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1114) with n2q_1115 in H. exact H. Qed.
Definition n2r_1116 : cres := CK 2486 n2st_1115 (StartupHSMach.HSM.cutl HZ 1 n2q_1115).
Local Strategy expand [n2r_1116].
Definition n2st_1116 : acs := StartupHSMach.HSM.hole_st n2r_1116 n2st_1115.
Local Strategy expand [n2st_1116].
Definition n2q_1116 : plan := StartupHSMach.HSM.rest 1 n2q_1115.
Local Strategy expand [n2q_1116].
Lemma n2pc1116 : n2r_1116 = CErr 4 (PHandoff HZ) n2st_1116.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1116)). Qed.
Lemma n2ln1116 : StartupHSMach.HSM.lin 1 n2q_1115 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1116 : CK 2486 n2st_1115 n2q_1115 = CK 2485 n2st_1116 n2q_1116.
Proof. pose proof n2pc1116 as H0. unfold n2r_1116 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2485 2486 None n2st_1115 n2q_1115 n2st_1116 hz2 n2ln1116 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1115) with n2q_1116 in H. exact H. Qed.
Definition n2r_1117 : cres := CK 2485 n2st_1116 (StartupHSMach.HSM.cutl HZ 1 n2q_1116).
Local Strategy expand [n2r_1117].
Definition n2st_1117 : acs := StartupHSMach.HSM.hole_st n2r_1117 n2st_1116.
Local Strategy expand [n2st_1117].
Definition n2q_1117 : plan := StartupHSMach.HSM.rest 1 n2q_1116.
Local Strategy expand [n2q_1117].
Lemma n2pc1117 : n2r_1117 = CErr 4 (PHandoff HZ) n2st_1117.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1117)). Qed.
Lemma n2ln1117 : StartupHSMach.HSM.lin 1 n2q_1116 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1117 : CK 2485 n2st_1116 n2q_1116 = CK 2484 n2st_1117 n2q_1117.
Proof. pose proof n2pc1117 as H0. unfold n2r_1117 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2484 2485 None n2st_1116 n2q_1116 n2st_1117 hz2 n2ln1117 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1116) with n2q_1117 in H. exact H. Qed.
Definition n2r_1118 : cres := CK 2484 n2st_1117 (StartupHSMach.HSM.cutl HZ 1 n2q_1117).
Local Strategy expand [n2r_1118].
Definition n2st_1118 : acs := StartupHSMach.HSM.hole_st n2r_1118 n2st_1117.
Local Strategy expand [n2st_1118].
Definition n2q_1118 : plan := StartupHSMach.HSM.rest 1 n2q_1117.
Local Strategy expand [n2q_1118].
Lemma n2pc1118 : n2r_1118 = CErr 4 (PHandoff HZ) n2st_1118.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1118)). Qed.
Lemma n2ln1118 : StartupHSMach.HSM.lin 1 n2q_1117 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1118 : CK 2484 n2st_1117 n2q_1117 = CK 2483 n2st_1118 n2q_1118.
Proof. pose proof n2pc1118 as H0. unfold n2r_1118 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2483 2484 None n2st_1117 n2q_1117 n2st_1118 hz2 n2ln1118 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1117) with n2q_1118 in H. exact H. Qed.
Definition n2r_1119 : cres := CK 2483 n2st_1118 (StartupHSMach.HSM.cutl HZ 1 n2q_1118).
Local Strategy expand [n2r_1119].
Definition n2st_1119 : acs := StartupHSMach.HSM.hole_st n2r_1119 n2st_1118.
Local Strategy expand [n2st_1119].
Definition n2q_1119 : plan := StartupHSMach.HSM.rest 1 n2q_1118.
Local Strategy expand [n2q_1119].
Lemma n2pc1119 : n2r_1119 = CErr 4 (PHandoff HZ) n2st_1119.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1119)). Qed.
Lemma n2ln1119 : StartupHSMach.HSM.lin 1 n2q_1118 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1119 : CK 2483 n2st_1118 n2q_1118 = CK 2482 n2st_1119 n2q_1119.
Proof. pose proof n2pc1119 as H0. unfold n2r_1119 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2482 2483 None n2st_1118 n2q_1118 n2st_1119 hz2 n2ln1119 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1118) with n2q_1119 in H. exact H. Qed.
Definition n2r_1120 : cres := CK 2482 n2st_1119 (StartupHSMach.HSM.cutl HZ 1 n2q_1119).
Local Strategy expand [n2r_1120].
Definition n2st_1120 : acs := StartupHSMach.HSM.hole_st n2r_1120 n2st_1119.
Local Strategy expand [n2st_1120].
Definition n2q_1120 : plan := StartupHSMach.HSM.rest 1 n2q_1119.
Local Strategy expand [n2q_1120].
Lemma n2pc1120 : n2r_1120 = CErr 4 (PHandoff HZ) n2st_1120.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1120)). Qed.
Lemma n2ln1120 : StartupHSMach.HSM.lin 1 n2q_1119 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1120 : CK 2482 n2st_1119 n2q_1119 = CK 2481 n2st_1120 n2q_1120.
Proof. pose proof n2pc1120 as H0. unfold n2r_1120 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2481 2482 None n2st_1119 n2q_1119 n2st_1120 hz2 n2ln1120 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1119) with n2q_1120 in H. exact H. Qed.
Definition n2r_1121 : cres := CK 2481 n2st_1120 (StartupHSMach.HSM.cutl HZ 1 n2q_1120).
Local Strategy expand [n2r_1121].
Definition n2st_1121 : acs := StartupHSMach.HSM.hole_st n2r_1121 n2st_1120.
Local Strategy expand [n2st_1121].
Definition n2q_1121 : plan := StartupHSMach.HSM.rest 1 n2q_1120.
Local Strategy expand [n2q_1121].
Lemma n2pc1121 : n2r_1121 = CErr 4 (PHandoff HZ) n2st_1121.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1121)). Qed.
Lemma n2ln1121 : StartupHSMach.HSM.lin 1 n2q_1120 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1121 : CK 2481 n2st_1120 n2q_1120 = CK 2480 n2st_1121 n2q_1121.
Proof. pose proof n2pc1121 as H0. unfold n2r_1121 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2480 2481 None n2st_1120 n2q_1120 n2st_1121 hz2 n2ln1121 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1120) with n2q_1121 in H. exact H. Qed.
Definition n2bc_1122 := StartupHSRunCut.RCUT.rcut_bc n2st_1121.
Local Strategy expand [n2bc_1122].
Definition n2kx_1122 := StartupHSRunCut.RCUT.rcut_kx n2st_1121.
Local Strategy expand [n2kx_1122].
Definition n2l_1122_1 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_1122 n2kx_1122 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_1121 ++ STOPS ASAN) 102 (StartupHSRunCut.RCUT.rcut_start n2st_1121).
Local Strategy expand [n2l_1122_1].
Lemma n2w1122_1 : AsanStartupCertNCm.NCM.warm_rcl n2l_1122_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_1122_2 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_1122 n2kx_1122 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_1121 ++ STOPS ASAN) 102 n2l_1122_1.
Local Strategy expand [n2l_1122_2].
Lemma n2w1122_2 : AsanStartupCertNCm.NCM.warm_rcl n2l_1122_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_1122_3 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_1122 n2kx_1122 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_1121 ++ STOPS ASAN) 102 n2l_1122_2.
Local Strategy expand [n2l_1122_3].
Lemma n2w1122_3 : AsanStartupCertNCm.NCM.warm_rcl n2l_1122_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_1122_4 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_1122 n2kx_1122 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_1121 ++ STOPS ASAN) 102 n2l_1122_3.
Local Strategy expand [n2l_1122_4].
Lemma n2w1122_4 : AsanStartupCertNCm.NCM.warm_rcl n2l_1122_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2fs_1122 : sym_state := StartupHSRunCut.RCUT.rcut_fin SEGS n2bc_1122 n2kx_1122 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_1121 ++ STOPS ASAN) (BF - (102 + (102 + (102 + (102))))%nat) n2l_1122_4.
Local Strategy expand [n2fs_1122].
Lemma n2wf1122 : StartupHSMach.HSM.warm_ss n2fs_1122 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2lg_1122 : list sentry := StartupHSMach.HSM.cl_log n2fs_1122.
Local Strategy expand [n2lg_1122].
Lemma n2wg1122 : StartupHSMach.HSM.warm_list n2lg_1122 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_1122_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [n2xc_1122_8].
Definition n2xc_1122_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_1122 (StartupHSMach.HSM.win n2lg_1122 7 8 (length n2lg_1122)) n2xc_1122_8.
Local Strategy expand [n2xc_1122_7].
Lemma n2wx1122_7 : StartupHSMach.HSM.warm_pair n2xc_1122_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_1122_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_1122 (StartupHSMach.HSM.win n2lg_1122 6 8 (length n2lg_1122)) n2xc_1122_7.
Local Strategy expand [n2xc_1122_6].
Lemma n2wx1122_6 : StartupHSMach.HSM.warm_pair n2xc_1122_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_1122_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_1122 (StartupHSMach.HSM.win n2lg_1122 5 8 (length n2lg_1122)) n2xc_1122_6.
Local Strategy expand [n2xc_1122_5].
Lemma n2wx1122_5 : StartupHSMach.HSM.warm_pair n2xc_1122_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_1122_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_1122 (StartupHSMach.HSM.win n2lg_1122 4 8 (length n2lg_1122)) n2xc_1122_5.
Local Strategy expand [n2xc_1122_4].
Lemma n2wx1122_4 : StartupHSMach.HSM.warm_pair n2xc_1122_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_1122_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_1122 (StartupHSMach.HSM.win n2lg_1122 3 8 (length n2lg_1122)) n2xc_1122_4.
Local Strategy expand [n2xc_1122_3].
Lemma n2wx1122_3 : StartupHSMach.HSM.warm_pair n2xc_1122_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_1122_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_1122 (StartupHSMach.HSM.win n2lg_1122 2 8 (length n2lg_1122)) n2xc_1122_3.
Local Strategy expand [n2xc_1122_2].
Lemma n2wx1122_2 : StartupHSMach.HSM.warm_pair n2xc_1122_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_1122_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_1122 (StartupHSMach.HSM.win n2lg_1122 1 8 (length n2lg_1122)) n2xc_1122_2.
Local Strategy expand [n2xc_1122_1].
Lemma n2wx1122_1 : StartupHSMach.HSM.warm_pair n2xc_1122_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_1122_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_1122 (StartupHSMach.HSM.win n2lg_1122 0 8 (length n2lg_1122)) n2xc_1122_1.
Local Strategy expand [n2xc_1122_0].
Lemma n2wx1122_0 : StartupHSMach.HSM.warm_pair n2xc_1122_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2xE1122 : AxSymExec3B.AX2B.mk_stxs n2bc_1122 n2lg_1122 AxSymExec3B.AX2B.nt_empty = n2xc_1122_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win n2bc_1122 n2lg_1122 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition n2sc_1122 := StartupHSMach.HSM.cl_scan n2bc_1122 n2fs_1122 n2xc_1122_0.
Local Strategy expand [n2sc_1122].
Lemma n2ws1122 : StartupHSMach.HSM.warm_pair n2sc_1122 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2gl_1122 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_1122)) (fst n2xc_1122_0).
Local Strategy expand [n2gl_1122].
Lemma n2wl1122 : AsanStartupCertN2k.N2K.warm_pt n2gl_1122 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_1122_0 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_1122 (fst n2xc_1122_0) n2gl_1122 (StartupHSMach.HSM.win (s_know n2fs_1122) 0 16 (length (s_know n2fs_1122))) (StartupHSMach.HSM.win (fst (fst n2sc_1122)) 0 16 (length (s_know n2fs_1122))).
Local Strategy expand [n2en_1122_0].
Lemma n2we1122_0 : StartupHSMach.HSM.warm_list n2en_1122_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_1122_1 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_1122 (fst n2xc_1122_0) n2gl_1122 (StartupHSMach.HSM.win (s_know n2fs_1122) 1 16 (length (s_know n2fs_1122))) (StartupHSMach.HSM.win (fst (fst n2sc_1122)) 1 16 (length (s_know n2fs_1122))).
Local Strategy expand [n2en_1122_1].
Lemma n2we1122_1 : StartupHSMach.HSM.warm_list n2en_1122_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_1122_2 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_1122 (fst n2xc_1122_0) n2gl_1122 (StartupHSMach.HSM.win (s_know n2fs_1122) 2 16 (length (s_know n2fs_1122))) (StartupHSMach.HSM.win (fst (fst n2sc_1122)) 2 16 (length (s_know n2fs_1122))).
Local Strategy expand [n2en_1122_2].
Lemma n2we1122_2 : StartupHSMach.HSM.warm_list n2en_1122_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_1122_3 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_1122 (fst n2xc_1122_0) n2gl_1122 (StartupHSMach.HSM.win (s_know n2fs_1122) 3 16 (length (s_know n2fs_1122))) (StartupHSMach.HSM.win (fst (fst n2sc_1122)) 3 16 (length (s_know n2fs_1122))).
Local Strategy expand [n2en_1122_3].
Lemma n2we1122_3 : StartupHSMach.HSM.warm_list n2en_1122_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_1122_4 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_1122 (fst n2xc_1122_0) n2gl_1122 (StartupHSMach.HSM.win (s_know n2fs_1122) 4 16 (length (s_know n2fs_1122))) (StartupHSMach.HSM.win (fst (fst n2sc_1122)) 4 16 (length (s_know n2fs_1122))).
Local Strategy expand [n2en_1122_4].
Lemma n2we1122_4 : StartupHSMach.HSM.warm_list n2en_1122_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_1122_5 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_1122 (fst n2xc_1122_0) n2gl_1122 (StartupHSMach.HSM.win (s_know n2fs_1122) 5 16 (length (s_know n2fs_1122))) (StartupHSMach.HSM.win (fst (fst n2sc_1122)) 5 16 (length (s_know n2fs_1122))).
Local Strategy expand [n2en_1122_5].
Lemma n2we1122_5 : StartupHSMach.HSM.warm_list n2en_1122_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_1122_6 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_1122 (fst n2xc_1122_0) n2gl_1122 (StartupHSMach.HSM.win (s_know n2fs_1122) 6 16 (length (s_know n2fs_1122))) (StartupHSMach.HSM.win (fst (fst n2sc_1122)) 6 16 (length (s_know n2fs_1122))).
Local Strategy expand [n2en_1122_6].
Lemma n2we1122_6 : StartupHSMach.HSM.warm_list n2en_1122_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_1122_7 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_1122 (fst n2xc_1122_0) n2gl_1122 (StartupHSMach.HSM.win (s_know n2fs_1122) 7 16 (length (s_know n2fs_1122))) (StartupHSMach.HSM.win (fst (fst n2sc_1122)) 7 16 (length (s_know n2fs_1122))).
Local Strategy expand [n2en_1122_7].
Lemma n2we1122_7 : StartupHSMach.HSM.warm_list n2en_1122_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_1122_8 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_1122 (fst n2xc_1122_0) n2gl_1122 (StartupHSMach.HSM.win (s_know n2fs_1122) 8 16 (length (s_know n2fs_1122))) (StartupHSMach.HSM.win (fst (fst n2sc_1122)) 8 16 (length (s_know n2fs_1122))).
Local Strategy expand [n2en_1122_8].
Lemma n2we1122_8 : StartupHSMach.HSM.warm_list n2en_1122_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_1122_9 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_1122 (fst n2xc_1122_0) n2gl_1122 (StartupHSMach.HSM.win (s_know n2fs_1122) 9 16 (length (s_know n2fs_1122))) (StartupHSMach.HSM.win (fst (fst n2sc_1122)) 9 16 (length (s_know n2fs_1122))).
Local Strategy expand [n2en_1122_9].
Lemma n2we1122_9 : StartupHSMach.HSM.warm_list n2en_1122_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_1122_10 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_1122 (fst n2xc_1122_0) n2gl_1122 (StartupHSMach.HSM.win (s_know n2fs_1122) 10 16 (length (s_know n2fs_1122))) (StartupHSMach.HSM.win (fst (fst n2sc_1122)) 10 16 (length (s_know n2fs_1122))).
Local Strategy expand [n2en_1122_10].
Lemma n2we1122_10 : StartupHSMach.HSM.warm_list n2en_1122_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_1122_11 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_1122 (fst n2xc_1122_0) n2gl_1122 (StartupHSMach.HSM.win (s_know n2fs_1122) 11 16 (length (s_know n2fs_1122))) (StartupHSMach.HSM.win (fst (fst n2sc_1122)) 11 16 (length (s_know n2fs_1122))).
Local Strategy expand [n2en_1122_11].
Lemma n2we1122_11 : StartupHSMach.HSM.warm_list n2en_1122_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_1122_12 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_1122 (fst n2xc_1122_0) n2gl_1122 (StartupHSMach.HSM.win (s_know n2fs_1122) 12 16 (length (s_know n2fs_1122))) (StartupHSMach.HSM.win (fst (fst n2sc_1122)) 12 16 (length (s_know n2fs_1122))).
Local Strategy expand [n2en_1122_12].
Lemma n2we1122_12 : StartupHSMach.HSM.warm_list n2en_1122_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_1122_13 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_1122 (fst n2xc_1122_0) n2gl_1122 (StartupHSMach.HSM.win (s_know n2fs_1122) 13 16 (length (s_know n2fs_1122))) (StartupHSMach.HSM.win (fst (fst n2sc_1122)) 13 16 (length (s_know n2fs_1122))).
Local Strategy expand [n2en_1122_13].
Lemma n2we1122_13 : StartupHSMach.HSM.warm_list n2en_1122_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_1122_14 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_1122 (fst n2xc_1122_0) n2gl_1122 (StartupHSMach.HSM.win (s_know n2fs_1122) 14 16 (length (s_know n2fs_1122))) (StartupHSMach.HSM.win (fst (fst n2sc_1122)) 14 16 (length (s_know n2fs_1122))).
Local Strategy expand [n2en_1122_14].
Lemma n2we1122_14 : StartupHSMach.HSM.warm_list n2en_1122_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_1122_15 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_1122 (fst n2xc_1122_0) n2gl_1122 (StartupHSMach.HSM.win (s_know n2fs_1122) 15 16 (length (s_know n2fs_1122))) (StartupHSMach.HSM.win (fst (fst n2sc_1122)) 15 16 (length (s_know n2fs_1122))).
Local Strategy expand [n2en_1122_15].
Lemma n2we1122_15 : StartupHSMach.HSM.warm_list n2en_1122_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_1122 : list kentry := concat [n2en_1122_0; n2en_1122_1; n2en_1122_2; n2en_1122_3; n2en_1122_4; n2en_1122_5; n2en_1122_6; n2en_1122_7; n2en_1122_8; n2en_1122_9; n2en_1122_10; n2en_1122_11; n2en_1122_12; n2en_1122_13; n2en_1122_14; n2en_1122_15].
Local Strategy expand [n2en_1122].
Lemma n2eE1122 : AxSymExec3B.AX2B.entriesG n2bc_1122 (fst n2xc_1122_0) n2gl_1122 (s_know n2fs_1122) (fst (fst n2sc_1122)) = n2en_1122.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win n2bc_1122 (fst n2xc_1122_0) n2gl_1122 (s_know n2fs_1122) (fst (fst n2sc_1122)) 16 eq_refl). reflexivity. Qed.
Definition n2st_1122 : acs := StartupHSMach.HSM.cl_mk 453 n2st_1121 n2fs_1122 (StartupHSMach.HSM.cl_kn n2fs_1122 n2lg_1122 (StartupHSMach.HSM.cl_sp n2bc_1122 n2xc_1122_0) n2en_1122).
Local Strategy expand [n2st_1122].
Lemma n2wt1122 : StartupHSMach.HSM.warm_acs n2st_1122 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2q_1122 : plan := StartupHSMach.HSM.rest 1 n2q_1121.
Local Strategy expand [n2q_1122].
Lemma n2gE1122 : StartupHSMach.HSM.cl_log n2fs_1122 = n2lg_1122.
Proof. exact eq_refl. Qed.
Lemma n2xF1122 : StartupHSMach.HSM.cl_stx n2bc_1122 n2lg_1122 = n2xc_1122_0.
Proof. exact n2xE1122. Qed.
Lemma n2sE1122 : StartupHSMach.HSM.cl_scan n2bc_1122 n2fs_1122 n2xc_1122_0 = n2sc_1122.
Proof. exact eq_refl. Qed.
Lemma n2lE1122 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_1122)) (fst n2xc_1122_0) = n2gl_1122.
Proof. exact eq_refl. Qed.
Lemma n2eF1122 : StartupHSMach.HSM.cl_en n2bc_1122 n2fs_1122 n2xc_1122_0 (StartupHSMach.HSM.cl_scan n2bc_1122 n2fs_1122 n2xc_1122_0) = n2en_1122.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite n2sE1122. rewrite n2lE1122. exact n2eE1122. Qed.
Lemma n2cc1122 : StartupHSRunCut.RCUT.rcut_close 453 n2bc_1122 n2st_1121 n2fs_1122 = Some n2st_1122.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts 453 n2bc_1122 n2st_1121 n2fs_1122). rewrite n2gE1122. rewrite n2xF1122. rewrite n2eF1122. exact eq_refl. Qed.
Lemma n2ra1122 : StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_1122 n2kx_1122 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_1121 ++ STOPS ASAN) (102 + (102 + (102 + (102))))%nat (StartupHSRunCut.RCUT.rcut_start n2st_1121) = n2l_1122_4.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_1122_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_1122_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_1122_3; reflexivity|]. unfold n2l_1122_4; reflexivity. Qed.
Lemma n2bk1122 : StartupHSRunCut.RCUT.rcut_bc n2st_1121 = n2bc_1122.
Proof. unfold n2bc_1122. reflexivity. Qed.
Lemma n2kk1122 : StartupHSRunCut.RCUT.rcut_kx n2st_1121 = n2kx_1122.
Proof. unfold n2kx_1122. reflexivity. Qed.
Lemma n2qr1122 : n2q_1121 = PRun (AsanStartupCertNCm.NCM.pr_stops n2q_1121) (AsanStartupCertNCm.NCM.pr_k n2q_1121).
Proof. vm_cast_no_check (@eq_refl plan n2q_1121). Qed.
Lemma n2fk1122 : fresh_ok 453 n2st_1121 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2lq1122 : Nat.leb (102 + (102 + (102 + (102))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1122 : CK 2480 n2st_1121 n2q_1121 = CK 2479 n2st_1122 n2q_1122.
Proof. pose proof n2cc1122 as H0. unfold n2fs_1122 in H0. refine (eq_trans (f_equal (fun p => CK 2480 n2st_1121 p) n2qr1122) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF 2479 n2st_1121 (AsanStartupCertNCm.NCM.pr_stops n2q_1121) (AsanStartupCertNCm.NCM.pr_k n2q_1121) (102 + (102 + (102 + (102))))%nat n2bc_1122 n2kx_1122 n2l_1122_4 n2st_1122 n2bk1122 n2kk1122 n2fk1122 n2lq1122 n2ra1122 H0) as H. change (AsanStartupCertNCm.NCM.pr_k n2q_1121) with n2q_1122 in H. exact H. Qed.
Definition n2ma_1123 := StartupHSMmap.HMM.mn_args ASAN 453 LIM n2st_1122 true.
Local Strategy expand [n2ma_1123].
Lemma n2wma1123 : StartupHSMach.HSM.warm_opt n2ma_1123 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2mf_1123 := StartupHSMmap.HMM.mo_kf ASAN n2st_1122 n2ma_1123.
Local Strategy expand [n2mf_1123].
Lemma n2wmf1123 : StartupHSMach.HSM.warm_list n2mf_1123 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2mgq_1123_0 := StartupHSMmap.HMM.gk_part ASAN (kn n2st_1122) (a_maps n2st_1122) (StartupHSMmap.HMM.hq 0 (kn n2st_1122)).
Local Strategy expand [n2mgq_1123_0].
Lemma n2wmq1123_0 : StartupHSMach.HSM.warm_list n2mgq_1123_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2mgq_1123_1 := StartupHSMmap.HMM.gk_part ASAN (kn n2st_1122) (a_maps n2st_1122) (StartupHSMmap.HMM.hq 1 (kn n2st_1122)).
Local Strategy expand [n2mgq_1123_1].
Lemma n2wmq1123_1 : StartupHSMach.HSM.warm_list n2mgq_1123_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2mgq_1123_2 := StartupHSMmap.HMM.gk_part ASAN (kn n2st_1122) (a_maps n2st_1122) (StartupHSMmap.HMM.hq 2 (kn n2st_1122)).
Local Strategy expand [n2mgq_1123_2].
Lemma n2wmq1123_2 : StartupHSMach.HSM.warm_list n2mgq_1123_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2mgq_1123_3 := StartupHSMmap.HMM.gk_part ASAN (kn n2st_1122) (a_maps n2st_1122) (StartupHSMmap.HMM.hq 3 (kn n2st_1122)).
Local Strategy expand [n2mgq_1123_3].
Lemma n2wmq1123_3 : StartupHSMach.HSM.warm_list n2mgq_1123_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2mg_1123 := StartupHSMmap.HMM.gk_join ASAN [n2mgq_1123_0; n2mgq_1123_1; n2mgq_1123_2; n2mgq_1123_3].
Local Strategy expand [n2mg_1123].
Lemma n2wmg1123 : StartupHSMach.HSM.warm_list n2mg_1123 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2mc_1123 : acs := StartupHSMmap.HMM.mo_c1 n2st_1122 KRW true n2ma_1123 n2mf_1123 n2mg_1123.
Local Strategy expand [n2mc_1123].
Lemma n2wmc1123 : StartupHSMach.HSM.warm_acs n2mc_1123 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2mo_1123 := StartupHSMmap.HMM.mo_fin ASAN LIM n2st_1122 true n2ma_1123 n2mc_1123.
Local Strategy expand [n2mo_1123].
Lemma n2wmo1123 : StartupHSMach.HSM.warm_opt n2mo_1123 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2st_1123 : acs := StartupHSMmap.HMM.optd n2mo_1123 n2st_1122.
Local Strategy expand [n2st_1123].
Lemma n2wt1123 : StartupHSMach.HSM.warm_acs n2st_1123 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2q_1123 : plan := StartupHSMach.HSM.rest 1 n2q_1122.
Local Strategy expand [n2q_1123].
Definition n2ka_1123 : plan := AsanStartupCertN2mm.N2MM.pm_ka n2q_1122.
Local Strategy expand [n2ka_1123].
Lemma n2cq1123 : StartupHSMach.HSM.cutl HZ 1 n2q_1122 = PMmap n2ka_1123 (PHandoff HZ).
Proof. vm_cast_no_check (@eq_refl plan (PMmap n2ka_1123 (PHandoff HZ))). Qed.
Lemma n2gt1123 : mmap_gate n2st_1122 = Some (3%Z, 34%Z, true).
Proof. vm_cast_no_check (@eq_refl (option (Z * Z * bool)) (Some (3%Z, 34%Z, true))). Qed.
Lemma n2ec1123 : is_ecall_at SEGS n2st_1122 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2moe1123 : n2mo_1123 = Some n2st_1123.
Proof. vm_cast_no_check (@eq_refl (option acs) (Some n2st_1123)). Qed.
Lemma n2mn1123 : mmap_null ASAN 453 LIM n2st_1122 KRW true true = Some n2st_1123.
Proof. rewrite (StartupHSMmap.HMM.mmap_null_staged_o ASAN 453 LIM n2st_1122 KRW true true). rewrite (StartupHSMmap.HMM.mn_kg_windows ASAN n2st_1122). exact n2moe1123. Qed.
Lemma n2pc1123 : CK 2479 n2st_1122 (StartupHSMach.HSM.cutl HZ 1 n2q_1122) = CErr 4 (PHandoff HZ) n2st_1123.
Proof. rewrite n2cq1123. refine (AsanStartupCertN2mm.N2MM.pmmap_handoff SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF 2477 n2st_1122 n2ka_1123 HZ n2st_1123 n2ec1123 _ hz2). rewrite (AsanStartupCertN2mm.N2MM.node_mmap2_null ASAN 453 LIM n2st_1122 n2gt1123). rewrite n2mn1123. reflexivity. Qed.
Lemma n2ln1123 : StartupHSMach.HSM.lin 1 n2q_1122 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1123 : CK 2479 n2st_1122 n2q_1122 = CK 2478 n2st_1123 n2q_1123.
Proof. pose proof n2pc1123 as H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2478 2479 None n2st_1122 n2q_1122 n2st_1123 hz2 n2ln1123 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1122) with n2q_1123 in H. exact H. Qed.
Definition n2bc_1124 := StartupHSRunCut.RCUT.rcut_bc n2st_1123.
Local Strategy expand [n2bc_1124].
Definition n2kx_1124 := StartupHSRunCut.RCUT.rcut_kx n2st_1123.
Local Strategy expand [n2kx_1124].
Definition n2l_1124_1 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_1124 n2kx_1124 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_1123 ++ STOPS ASAN) 40 (StartupHSRunCut.RCUT.rcut_start n2st_1123).
Local Strategy expand [n2l_1124_1].
Lemma n2w1124_1 : AsanStartupCertNCm.NCM.warm_rcl n2l_1124_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_1124_2 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_1124 n2kx_1124 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_1123 ++ STOPS ASAN) 40 n2l_1124_1.
Local Strategy expand [n2l_1124_2].
Lemma n2w1124_2 : AsanStartupCertNCm.NCM.warm_rcl n2l_1124_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_1124_3 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_1124 n2kx_1124 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_1123 ++ STOPS ASAN) 40 n2l_1124_2.
Local Strategy expand [n2l_1124_3].
Lemma n2w1124_3 : AsanStartupCertNCm.NCM.warm_rcl n2l_1124_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_1124_4 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_1124 n2kx_1124 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_1123 ++ STOPS ASAN) 40 n2l_1124_3.
Local Strategy expand [n2l_1124_4].
Lemma n2w1124_4 : AsanStartupCertNCm.NCM.warm_rcl n2l_1124_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_1124_5 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_1124 n2kx_1124 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_1123 ++ STOPS ASAN) 40 n2l_1124_4.
Local Strategy expand [n2l_1124_5].
Lemma n2w1124_5 : AsanStartupCertNCm.NCM.warm_rcl n2l_1124_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_1124_6 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_1124 n2kx_1124 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_1123 ++ STOPS ASAN) 40 n2l_1124_5.
Local Strategy expand [n2l_1124_6].
Lemma n2w1124_6 : AsanStartupCertNCm.NCM.warm_rcl n2l_1124_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_1124_7 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_1124 n2kx_1124 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_1123 ++ STOPS ASAN) 40 n2l_1124_6.
Local Strategy expand [n2l_1124_7].
Lemma n2w1124_7 : AsanStartupCertNCm.NCM.warm_rcl n2l_1124_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_1124_8 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_1124 n2kx_1124 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_1123 ++ STOPS ASAN) 40 n2l_1124_7.
Local Strategy expand [n2l_1124_8].
Lemma n2w1124_8 : AsanStartupCertNCm.NCM.warm_rcl n2l_1124_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_1124_9 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_1124 n2kx_1124 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_1123 ++ STOPS ASAN) 40 n2l_1124_8.
Local Strategy expand [n2l_1124_9].
Lemma n2w1124_9 : AsanStartupCertNCm.NCM.warm_rcl n2l_1124_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_1124_10 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_1124 n2kx_1124 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_1123 ++ STOPS ASAN) 40 n2l_1124_9.
Local Strategy expand [n2l_1124_10].
Lemma n2w1124_10 : AsanStartupCertNCm.NCM.warm_rcl n2l_1124_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_1124_11 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_1124 n2kx_1124 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_1123 ++ STOPS ASAN) 40 n2l_1124_10.
Local Strategy expand [n2l_1124_11].
Lemma n2w1124_11 : AsanStartupCertNCm.NCM.warm_rcl n2l_1124_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_1124_12 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_1124 n2kx_1124 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_1123 ++ STOPS ASAN) 40 n2l_1124_11.
Local Strategy expand [n2l_1124_12].
Lemma n2w1124_12 : AsanStartupCertNCm.NCM.warm_rcl n2l_1124_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_1124_13 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_1124 n2kx_1124 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_1123 ++ STOPS ASAN) 40 n2l_1124_12.
Local Strategy expand [n2l_1124_13].
Lemma n2w1124_13 : AsanStartupCertNCm.NCM.warm_rcl n2l_1124_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_1124_14 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_1124 n2kx_1124 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_1123 ++ STOPS ASAN) 40 n2l_1124_13.
Local Strategy expand [n2l_1124_14].
Lemma n2w1124_14 : AsanStartupCertNCm.NCM.warm_rcl n2l_1124_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_1124_15 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_1124 n2kx_1124 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_1123 ++ STOPS ASAN) 40 n2l_1124_14.
Local Strategy expand [n2l_1124_15].
Lemma n2w1124_15 : AsanStartupCertNCm.NCM.warm_rcl n2l_1124_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_1124_16 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_1124 n2kx_1124 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_1123 ++ STOPS ASAN) 40 n2l_1124_15.
Local Strategy expand [n2l_1124_16].
Lemma n2w1124_16 : AsanStartupCertNCm.NCM.warm_rcl n2l_1124_16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_1124_17 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_1124 n2kx_1124 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_1123 ++ STOPS ASAN) 40 n2l_1124_16.
Local Strategy expand [n2l_1124_17].
Lemma n2w1124_17 : AsanStartupCertNCm.NCM.warm_rcl n2l_1124_17 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_1124_18 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_1124 n2kx_1124 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_1123 ++ STOPS ASAN) 40 n2l_1124_17.
Local Strategy expand [n2l_1124_18].
Lemma n2w1124_18 : AsanStartupCertNCm.NCM.warm_rcl n2l_1124_18 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_1124_19 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_1124 n2kx_1124 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_1123 ++ STOPS ASAN) 40 n2l_1124_18.
Local Strategy expand [n2l_1124_19].
Lemma n2w1124_19 : AsanStartupCertNCm.NCM.warm_rcl n2l_1124_19 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_1124_20 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_1124 n2kx_1124 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_1123 ++ STOPS ASAN) 40 n2l_1124_19.
Local Strategy expand [n2l_1124_20].
Lemma n2w1124_20 : AsanStartupCertNCm.NCM.warm_rcl n2l_1124_20 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2fs_1124 : sym_state := StartupHSRunCut.RCUT.rcut_fin SEGS n2bc_1124 n2kx_1124 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_1123 ++ STOPS ASAN) (BF - (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40))))))))))))))))))))%nat) n2l_1124_20.
Local Strategy expand [n2fs_1124].
Lemma n2wf1124 : StartupHSMach.HSM.warm_ss n2fs_1124 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2lg_1124 : list sentry := StartupHSMach.HSM.cl_log n2fs_1124.
Local Strategy expand [n2lg_1124].
Lemma n2wg1124 : StartupHSMach.HSM.warm_list n2lg_1124 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_1124_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [n2xc_1124_8].
Definition n2xc_1124_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_1124 (StartupHSMach.HSM.win n2lg_1124 7 8 (length n2lg_1124)) n2xc_1124_8.
Local Strategy expand [n2xc_1124_7].
Lemma n2wx1124_7 : StartupHSMach.HSM.warm_pair n2xc_1124_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_1124_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_1124 (StartupHSMach.HSM.win n2lg_1124 6 8 (length n2lg_1124)) n2xc_1124_7.
Local Strategy expand [n2xc_1124_6].
Lemma n2wx1124_6 : StartupHSMach.HSM.warm_pair n2xc_1124_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_1124_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_1124 (StartupHSMach.HSM.win n2lg_1124 5 8 (length n2lg_1124)) n2xc_1124_6.
Local Strategy expand [n2xc_1124_5].
Lemma n2wx1124_5 : StartupHSMach.HSM.warm_pair n2xc_1124_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_1124_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_1124 (StartupHSMach.HSM.win n2lg_1124 4 8 (length n2lg_1124)) n2xc_1124_5.
Local Strategy expand [n2xc_1124_4].
Lemma n2wx1124_4 : StartupHSMach.HSM.warm_pair n2xc_1124_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_1124_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_1124 (StartupHSMach.HSM.win n2lg_1124 3 8 (length n2lg_1124)) n2xc_1124_4.
Local Strategy expand [n2xc_1124_3].
Lemma n2wx1124_3 : StartupHSMach.HSM.warm_pair n2xc_1124_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_1124_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_1124 (StartupHSMach.HSM.win n2lg_1124 2 8 (length n2lg_1124)) n2xc_1124_3.
Local Strategy expand [n2xc_1124_2].
Lemma n2wx1124_2 : StartupHSMach.HSM.warm_pair n2xc_1124_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_1124_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_1124 (StartupHSMach.HSM.win n2lg_1124 1 8 (length n2lg_1124)) n2xc_1124_2.
Local Strategy expand [n2xc_1124_1].
Lemma n2wx1124_1 : StartupHSMach.HSM.warm_pair n2xc_1124_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_1124_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_1124 (StartupHSMach.HSM.win n2lg_1124 0 8 (length n2lg_1124)) n2xc_1124_1.
Local Strategy expand [n2xc_1124_0].
Lemma n2wx1124_0 : StartupHSMach.HSM.warm_pair n2xc_1124_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2xE1124 : AxSymExec3B.AX2B.mk_stxs n2bc_1124 n2lg_1124 AxSymExec3B.AX2B.nt_empty = n2xc_1124_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win n2bc_1124 n2lg_1124 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition n2sc_1124 := StartupHSMach.HSM.cl_scan n2bc_1124 n2fs_1124 n2xc_1124_0.
Local Strategy expand [n2sc_1124].
Lemma n2ws1124 : StartupHSMach.HSM.warm_pair n2sc_1124 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2gl_1124 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_1124)) (fst n2xc_1124_0).
Local Strategy expand [n2gl_1124].
Lemma n2wl1124 : AsanStartupCertN2k.N2K.warm_pt n2gl_1124 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_1124_0 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_1124 (fst n2xc_1124_0) n2gl_1124 (StartupHSMach.HSM.win (s_know n2fs_1124) 0 16 (length (s_know n2fs_1124))) (StartupHSMach.HSM.win (fst (fst n2sc_1124)) 0 16 (length (s_know n2fs_1124))).
Local Strategy expand [n2en_1124_0].
Lemma n2we1124_0 : StartupHSMach.HSM.warm_list n2en_1124_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_1124_1 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_1124 (fst n2xc_1124_0) n2gl_1124 (StartupHSMach.HSM.win (s_know n2fs_1124) 1 16 (length (s_know n2fs_1124))) (StartupHSMach.HSM.win (fst (fst n2sc_1124)) 1 16 (length (s_know n2fs_1124))).
Local Strategy expand [n2en_1124_1].
Lemma n2we1124_1 : StartupHSMach.HSM.warm_list n2en_1124_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_1124_2 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_1124 (fst n2xc_1124_0) n2gl_1124 (StartupHSMach.HSM.win (s_know n2fs_1124) 2 16 (length (s_know n2fs_1124))) (StartupHSMach.HSM.win (fst (fst n2sc_1124)) 2 16 (length (s_know n2fs_1124))).
Local Strategy expand [n2en_1124_2].
Lemma n2we1124_2 : StartupHSMach.HSM.warm_list n2en_1124_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_1124_3 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_1124 (fst n2xc_1124_0) n2gl_1124 (StartupHSMach.HSM.win (s_know n2fs_1124) 3 16 (length (s_know n2fs_1124))) (StartupHSMach.HSM.win (fst (fst n2sc_1124)) 3 16 (length (s_know n2fs_1124))).
Local Strategy expand [n2en_1124_3].
Lemma n2we1124_3 : StartupHSMach.HSM.warm_list n2en_1124_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_1124_4 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_1124 (fst n2xc_1124_0) n2gl_1124 (StartupHSMach.HSM.win (s_know n2fs_1124) 4 16 (length (s_know n2fs_1124))) (StartupHSMach.HSM.win (fst (fst n2sc_1124)) 4 16 (length (s_know n2fs_1124))).
Local Strategy expand [n2en_1124_4].
Lemma n2we1124_4 : StartupHSMach.HSM.warm_list n2en_1124_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_1124_5 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_1124 (fst n2xc_1124_0) n2gl_1124 (StartupHSMach.HSM.win (s_know n2fs_1124) 5 16 (length (s_know n2fs_1124))) (StartupHSMach.HSM.win (fst (fst n2sc_1124)) 5 16 (length (s_know n2fs_1124))).
Local Strategy expand [n2en_1124_5].
Lemma n2we1124_5 : StartupHSMach.HSM.warm_list n2en_1124_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_1124_6 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_1124 (fst n2xc_1124_0) n2gl_1124 (StartupHSMach.HSM.win (s_know n2fs_1124) 6 16 (length (s_know n2fs_1124))) (StartupHSMach.HSM.win (fst (fst n2sc_1124)) 6 16 (length (s_know n2fs_1124))).
Local Strategy expand [n2en_1124_6].
Lemma n2we1124_6 : StartupHSMach.HSM.warm_list n2en_1124_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_1124_7 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_1124 (fst n2xc_1124_0) n2gl_1124 (StartupHSMach.HSM.win (s_know n2fs_1124) 7 16 (length (s_know n2fs_1124))) (StartupHSMach.HSM.win (fst (fst n2sc_1124)) 7 16 (length (s_know n2fs_1124))).
Local Strategy expand [n2en_1124_7].
Lemma n2we1124_7 : StartupHSMach.HSM.warm_list n2en_1124_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_1124_8 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_1124 (fst n2xc_1124_0) n2gl_1124 (StartupHSMach.HSM.win (s_know n2fs_1124) 8 16 (length (s_know n2fs_1124))) (StartupHSMach.HSM.win (fst (fst n2sc_1124)) 8 16 (length (s_know n2fs_1124))).
Local Strategy expand [n2en_1124_8].
Lemma n2we1124_8 : StartupHSMach.HSM.warm_list n2en_1124_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_1124_9 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_1124 (fst n2xc_1124_0) n2gl_1124 (StartupHSMach.HSM.win (s_know n2fs_1124) 9 16 (length (s_know n2fs_1124))) (StartupHSMach.HSM.win (fst (fst n2sc_1124)) 9 16 (length (s_know n2fs_1124))).
Local Strategy expand [n2en_1124_9].
Lemma n2we1124_9 : StartupHSMach.HSM.warm_list n2en_1124_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_1124_10 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_1124 (fst n2xc_1124_0) n2gl_1124 (StartupHSMach.HSM.win (s_know n2fs_1124) 10 16 (length (s_know n2fs_1124))) (StartupHSMach.HSM.win (fst (fst n2sc_1124)) 10 16 (length (s_know n2fs_1124))).
Local Strategy expand [n2en_1124_10].
Lemma n2we1124_10 : StartupHSMach.HSM.warm_list n2en_1124_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_1124_11 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_1124 (fst n2xc_1124_0) n2gl_1124 (StartupHSMach.HSM.win (s_know n2fs_1124) 11 16 (length (s_know n2fs_1124))) (StartupHSMach.HSM.win (fst (fst n2sc_1124)) 11 16 (length (s_know n2fs_1124))).
Local Strategy expand [n2en_1124_11].
Lemma n2we1124_11 : StartupHSMach.HSM.warm_list n2en_1124_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_1124_12 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_1124 (fst n2xc_1124_0) n2gl_1124 (StartupHSMach.HSM.win (s_know n2fs_1124) 12 16 (length (s_know n2fs_1124))) (StartupHSMach.HSM.win (fst (fst n2sc_1124)) 12 16 (length (s_know n2fs_1124))).
Local Strategy expand [n2en_1124_12].
Lemma n2we1124_12 : StartupHSMach.HSM.warm_list n2en_1124_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_1124_13 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_1124 (fst n2xc_1124_0) n2gl_1124 (StartupHSMach.HSM.win (s_know n2fs_1124) 13 16 (length (s_know n2fs_1124))) (StartupHSMach.HSM.win (fst (fst n2sc_1124)) 13 16 (length (s_know n2fs_1124))).
Local Strategy expand [n2en_1124_13].
Lemma n2we1124_13 : StartupHSMach.HSM.warm_list n2en_1124_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_1124_14 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_1124 (fst n2xc_1124_0) n2gl_1124 (StartupHSMach.HSM.win (s_know n2fs_1124) 14 16 (length (s_know n2fs_1124))) (StartupHSMach.HSM.win (fst (fst n2sc_1124)) 14 16 (length (s_know n2fs_1124))).
Local Strategy expand [n2en_1124_14].
Lemma n2we1124_14 : StartupHSMach.HSM.warm_list n2en_1124_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_1124_15 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_1124 (fst n2xc_1124_0) n2gl_1124 (StartupHSMach.HSM.win (s_know n2fs_1124) 15 16 (length (s_know n2fs_1124))) (StartupHSMach.HSM.win (fst (fst n2sc_1124)) 15 16 (length (s_know n2fs_1124))).
Local Strategy expand [n2en_1124_15].
Lemma n2we1124_15 : StartupHSMach.HSM.warm_list n2en_1124_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_1124 : list kentry := concat [n2en_1124_0; n2en_1124_1; n2en_1124_2; n2en_1124_3; n2en_1124_4; n2en_1124_5; n2en_1124_6; n2en_1124_7; n2en_1124_8; n2en_1124_9; n2en_1124_10; n2en_1124_11; n2en_1124_12; n2en_1124_13; n2en_1124_14; n2en_1124_15].
Local Strategy expand [n2en_1124].
Lemma n2eE1124 : AxSymExec3B.AX2B.entriesG n2bc_1124 (fst n2xc_1124_0) n2gl_1124 (s_know n2fs_1124) (fst (fst n2sc_1124)) = n2en_1124.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win n2bc_1124 (fst n2xc_1124_0) n2gl_1124 (s_know n2fs_1124) (fst (fst n2sc_1124)) 16 eq_refl). reflexivity. Qed.
Definition n2st_1124 : acs := StartupHSMach.HSM.cl_mk 453 n2st_1123 n2fs_1124 (StartupHSMach.HSM.cl_kn n2fs_1124 n2lg_1124 (StartupHSMach.HSM.cl_sp n2bc_1124 n2xc_1124_0) n2en_1124).
Local Strategy expand [n2st_1124].
Lemma n2wt1124 : StartupHSMach.HSM.warm_acs n2st_1124 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2q_1124 : plan := StartupHSMach.HSM.rest 1 n2q_1123.
Local Strategy expand [n2q_1124].
Lemma n2gE1124 : StartupHSMach.HSM.cl_log n2fs_1124 = n2lg_1124.
Proof. exact eq_refl. Qed.
Lemma n2xF1124 : StartupHSMach.HSM.cl_stx n2bc_1124 n2lg_1124 = n2xc_1124_0.
Proof. exact n2xE1124. Qed.
Lemma n2sE1124 : StartupHSMach.HSM.cl_scan n2bc_1124 n2fs_1124 n2xc_1124_0 = n2sc_1124.
Proof. exact eq_refl. Qed.
Lemma n2lE1124 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_1124)) (fst n2xc_1124_0) = n2gl_1124.
Proof. exact eq_refl. Qed.
Lemma n2eF1124 : StartupHSMach.HSM.cl_en n2bc_1124 n2fs_1124 n2xc_1124_0 (StartupHSMach.HSM.cl_scan n2bc_1124 n2fs_1124 n2xc_1124_0) = n2en_1124.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite n2sE1124. rewrite n2lE1124. exact n2eE1124. Qed.
Lemma n2cc1124 : StartupHSRunCut.RCUT.rcut_close 453 n2bc_1124 n2st_1123 n2fs_1124 = Some n2st_1124.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts 453 n2bc_1124 n2st_1123 n2fs_1124). rewrite n2gE1124. rewrite n2xF1124. rewrite n2eF1124. exact eq_refl. Qed.
Lemma n2ra1124 : StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_1124 n2kx_1124 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_1123 ++ STOPS ASAN) (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40))))))))))))))))))))%nat (StartupHSRunCut.RCUT.rcut_start n2st_1123) = n2l_1124_20.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_1124_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_1124_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_1124_3; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_1124_4; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_1124_5; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_1124_6; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_1124_7; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_1124_8; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_1124_9; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_1124_10; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_1124_11; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_1124_12; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_1124_13; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_1124_14; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_1124_15; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_1124_16; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_1124_17; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_1124_18; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_1124_19; reflexivity|]. unfold n2l_1124_20; reflexivity. Qed.
Lemma n2bk1124 : StartupHSRunCut.RCUT.rcut_bc n2st_1123 = n2bc_1124.
Proof. unfold n2bc_1124. reflexivity. Qed.
Lemma n2kk1124 : StartupHSRunCut.RCUT.rcut_kx n2st_1123 = n2kx_1124.
Proof. unfold n2kx_1124. reflexivity. Qed.
Lemma n2qr1124 : n2q_1123 = PRun (AsanStartupCertNCm.NCM.pr_stops n2q_1123) (AsanStartupCertNCm.NCM.pr_k n2q_1123).
Proof. vm_cast_no_check (@eq_refl plan n2q_1123). Qed.
Lemma n2fk1124 : fresh_ok 453 n2st_1123 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2lq1124 : Nat.leb (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40))))))))))))))))))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1124 : CK 2478 n2st_1123 n2q_1123 = CK 2477 n2st_1124 n2q_1124.
Proof. pose proof n2cc1124 as H0. unfold n2fs_1124 in H0. refine (eq_trans (f_equal (fun p => CK 2478 n2st_1123 p) n2qr1124) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF 2477 n2st_1123 (AsanStartupCertNCm.NCM.pr_stops n2q_1123) (AsanStartupCertNCm.NCM.pr_k n2q_1123) (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40))))))))))))))))))))%nat n2bc_1124 n2kx_1124 n2l_1124_20 n2st_1124 n2bk1124 n2kk1124 n2fk1124 n2lq1124 n2ra1124 H0) as H. change (AsanStartupCertNCm.NCM.pr_k n2q_1123) with n2q_1124 in H. exact H. Qed.
Definition n2r_1125 : cres := CK 2477 n2st_1124 (StartupHSMach.HSM.cutl HZ 1 n2q_1124).
Local Strategy expand [n2r_1125].
Definition n2st_1125 : acs := StartupHSMach.HSM.hole_st n2r_1125 n2st_1124.
Local Strategy expand [n2st_1125].
Definition n2q_1125 : plan := StartupHSMach.HSM.rest 1 n2q_1124.
Local Strategy expand [n2q_1125].
Lemma n2pc1125 : n2r_1125 = CErr 4 (PHandoff HZ) n2st_1125.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1125)). Qed.
Lemma n2ln1125 : StartupHSMach.HSM.lin 1 n2q_1124 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1125 : CK 2477 n2st_1124 n2q_1124 = CK 2476 n2st_1125 n2q_1125.
Proof. pose proof n2pc1125 as H0. unfold n2r_1125 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2476 2477 None n2st_1124 n2q_1124 n2st_1125 hz2 n2ln1125 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1124) with n2q_1125 in H. exact H. Qed.
Definition n2bc_1126 := StartupHSRunCut.RCUT.rcut_bc n2st_1125.
Local Strategy expand [n2bc_1126].
Definition n2kx_1126 := StartupHSRunCut.RCUT.rcut_kx n2st_1125.
Local Strategy expand [n2kx_1126].
Definition n2l_1126_1 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_1126 n2kx_1126 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_1125 ++ STOPS ASAN) 120 (StartupHSRunCut.RCUT.rcut_start n2st_1125).
Local Strategy expand [n2l_1126_1].
Lemma n2w1126_1 : AsanStartupCertNCm.NCM.warm_rcl n2l_1126_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_1126_2 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_1126 n2kx_1126 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_1125 ++ STOPS ASAN) 120 n2l_1126_1.
Local Strategy expand [n2l_1126_2].
Lemma n2w1126_2 : AsanStartupCertNCm.NCM.warm_rcl n2l_1126_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_1126_3 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_1126 n2kx_1126 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_1125 ++ STOPS ASAN) 120 n2l_1126_2.
Local Strategy expand [n2l_1126_3].
Lemma n2w1126_3 : AsanStartupCertNCm.NCM.warm_rcl n2l_1126_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2fs_1126 : sym_state := StartupHSRunCut.RCUT.rcut_fin SEGS n2bc_1126 n2kx_1126 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_1125 ++ STOPS ASAN) (BF - (120 + (120 + (120)))%nat) n2l_1126_3.
Local Strategy expand [n2fs_1126].
Lemma n2wf1126 : StartupHSMach.HSM.warm_ss n2fs_1126 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2lg_1126 : list sentry := StartupHSMach.HSM.cl_log n2fs_1126.
Local Strategy expand [n2lg_1126].
Lemma n2wg1126 : StartupHSMach.HSM.warm_list n2lg_1126 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_1126_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [n2xc_1126_8].
Definition n2xc_1126_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_1126 (StartupHSMach.HSM.win n2lg_1126 7 8 (length n2lg_1126)) n2xc_1126_8.
Local Strategy expand [n2xc_1126_7].
Lemma n2wx1126_7 : StartupHSMach.HSM.warm_pair n2xc_1126_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_1126_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_1126 (StartupHSMach.HSM.win n2lg_1126 6 8 (length n2lg_1126)) n2xc_1126_7.
Local Strategy expand [n2xc_1126_6].
Lemma n2wx1126_6 : StartupHSMach.HSM.warm_pair n2xc_1126_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_1126_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_1126 (StartupHSMach.HSM.win n2lg_1126 5 8 (length n2lg_1126)) n2xc_1126_6.
Local Strategy expand [n2xc_1126_5].
Lemma n2wx1126_5 : StartupHSMach.HSM.warm_pair n2xc_1126_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_1126_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_1126 (StartupHSMach.HSM.win n2lg_1126 4 8 (length n2lg_1126)) n2xc_1126_5.
Local Strategy expand [n2xc_1126_4].
Lemma n2wx1126_4 : StartupHSMach.HSM.warm_pair n2xc_1126_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_1126_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_1126 (StartupHSMach.HSM.win n2lg_1126 3 8 (length n2lg_1126)) n2xc_1126_4.
Local Strategy expand [n2xc_1126_3].
Lemma n2wx1126_3 : StartupHSMach.HSM.warm_pair n2xc_1126_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_1126_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_1126 (StartupHSMach.HSM.win n2lg_1126 2 8 (length n2lg_1126)) n2xc_1126_3.
Local Strategy expand [n2xc_1126_2].
Lemma n2wx1126_2 : StartupHSMach.HSM.warm_pair n2xc_1126_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_1126_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_1126 (StartupHSMach.HSM.win n2lg_1126 1 8 (length n2lg_1126)) n2xc_1126_2.
Local Strategy expand [n2xc_1126_1].
Lemma n2wx1126_1 : StartupHSMach.HSM.warm_pair n2xc_1126_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_1126_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_1126 (StartupHSMach.HSM.win n2lg_1126 0 8 (length n2lg_1126)) n2xc_1126_1.
Local Strategy expand [n2xc_1126_0].
Lemma n2wx1126_0 : StartupHSMach.HSM.warm_pair n2xc_1126_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2xE1126 : AxSymExec3B.AX2B.mk_stxs n2bc_1126 n2lg_1126 AxSymExec3B.AX2B.nt_empty = n2xc_1126_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win n2bc_1126 n2lg_1126 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition n2sc_1126 := StartupHSMach.HSM.cl_scan n2bc_1126 n2fs_1126 n2xc_1126_0.
Local Strategy expand [n2sc_1126].
Lemma n2ws1126 : StartupHSMach.HSM.warm_pair n2sc_1126 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2gl_1126 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_1126)) (fst n2xc_1126_0).
Local Strategy expand [n2gl_1126].
Lemma n2wl1126 : AsanStartupCertN2k.N2K.warm_pt n2gl_1126 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_1126_0 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_1126 (fst n2xc_1126_0) n2gl_1126 (StartupHSMach.HSM.win (s_know n2fs_1126) 0 16 (length (s_know n2fs_1126))) (StartupHSMach.HSM.win (fst (fst n2sc_1126)) 0 16 (length (s_know n2fs_1126))).
Local Strategy expand [n2en_1126_0].
Lemma n2we1126_0 : StartupHSMach.HSM.warm_list n2en_1126_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_1126_1 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_1126 (fst n2xc_1126_0) n2gl_1126 (StartupHSMach.HSM.win (s_know n2fs_1126) 1 16 (length (s_know n2fs_1126))) (StartupHSMach.HSM.win (fst (fst n2sc_1126)) 1 16 (length (s_know n2fs_1126))).
Local Strategy expand [n2en_1126_1].
Lemma n2we1126_1 : StartupHSMach.HSM.warm_list n2en_1126_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_1126_2 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_1126 (fst n2xc_1126_0) n2gl_1126 (StartupHSMach.HSM.win (s_know n2fs_1126) 2 16 (length (s_know n2fs_1126))) (StartupHSMach.HSM.win (fst (fst n2sc_1126)) 2 16 (length (s_know n2fs_1126))).
Local Strategy expand [n2en_1126_2].
Lemma n2we1126_2 : StartupHSMach.HSM.warm_list n2en_1126_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_1126_3 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_1126 (fst n2xc_1126_0) n2gl_1126 (StartupHSMach.HSM.win (s_know n2fs_1126) 3 16 (length (s_know n2fs_1126))) (StartupHSMach.HSM.win (fst (fst n2sc_1126)) 3 16 (length (s_know n2fs_1126))).
Local Strategy expand [n2en_1126_3].
Lemma n2we1126_3 : StartupHSMach.HSM.warm_list n2en_1126_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_1126_4 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_1126 (fst n2xc_1126_0) n2gl_1126 (StartupHSMach.HSM.win (s_know n2fs_1126) 4 16 (length (s_know n2fs_1126))) (StartupHSMach.HSM.win (fst (fst n2sc_1126)) 4 16 (length (s_know n2fs_1126))).
Local Strategy expand [n2en_1126_4].
Lemma n2we1126_4 : StartupHSMach.HSM.warm_list n2en_1126_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_1126_5 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_1126 (fst n2xc_1126_0) n2gl_1126 (StartupHSMach.HSM.win (s_know n2fs_1126) 5 16 (length (s_know n2fs_1126))) (StartupHSMach.HSM.win (fst (fst n2sc_1126)) 5 16 (length (s_know n2fs_1126))).
Local Strategy expand [n2en_1126_5].
Lemma n2we1126_5 : StartupHSMach.HSM.warm_list n2en_1126_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_1126_6 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_1126 (fst n2xc_1126_0) n2gl_1126 (StartupHSMach.HSM.win (s_know n2fs_1126) 6 16 (length (s_know n2fs_1126))) (StartupHSMach.HSM.win (fst (fst n2sc_1126)) 6 16 (length (s_know n2fs_1126))).
Local Strategy expand [n2en_1126_6].
Lemma n2we1126_6 : StartupHSMach.HSM.warm_list n2en_1126_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_1126_7 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_1126 (fst n2xc_1126_0) n2gl_1126 (StartupHSMach.HSM.win (s_know n2fs_1126) 7 16 (length (s_know n2fs_1126))) (StartupHSMach.HSM.win (fst (fst n2sc_1126)) 7 16 (length (s_know n2fs_1126))).
Local Strategy expand [n2en_1126_7].
Lemma n2we1126_7 : StartupHSMach.HSM.warm_list n2en_1126_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_1126_8 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_1126 (fst n2xc_1126_0) n2gl_1126 (StartupHSMach.HSM.win (s_know n2fs_1126) 8 16 (length (s_know n2fs_1126))) (StartupHSMach.HSM.win (fst (fst n2sc_1126)) 8 16 (length (s_know n2fs_1126))).
Local Strategy expand [n2en_1126_8].
Lemma n2we1126_8 : StartupHSMach.HSM.warm_list n2en_1126_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_1126_9 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_1126 (fst n2xc_1126_0) n2gl_1126 (StartupHSMach.HSM.win (s_know n2fs_1126) 9 16 (length (s_know n2fs_1126))) (StartupHSMach.HSM.win (fst (fst n2sc_1126)) 9 16 (length (s_know n2fs_1126))).
Local Strategy expand [n2en_1126_9].
Lemma n2we1126_9 : StartupHSMach.HSM.warm_list n2en_1126_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_1126_10 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_1126 (fst n2xc_1126_0) n2gl_1126 (StartupHSMach.HSM.win (s_know n2fs_1126) 10 16 (length (s_know n2fs_1126))) (StartupHSMach.HSM.win (fst (fst n2sc_1126)) 10 16 (length (s_know n2fs_1126))).
Local Strategy expand [n2en_1126_10].
Lemma n2we1126_10 : StartupHSMach.HSM.warm_list n2en_1126_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_1126_11 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_1126 (fst n2xc_1126_0) n2gl_1126 (StartupHSMach.HSM.win (s_know n2fs_1126) 11 16 (length (s_know n2fs_1126))) (StartupHSMach.HSM.win (fst (fst n2sc_1126)) 11 16 (length (s_know n2fs_1126))).
Local Strategy expand [n2en_1126_11].
Lemma n2we1126_11 : StartupHSMach.HSM.warm_list n2en_1126_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_1126_12 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_1126 (fst n2xc_1126_0) n2gl_1126 (StartupHSMach.HSM.win (s_know n2fs_1126) 12 16 (length (s_know n2fs_1126))) (StartupHSMach.HSM.win (fst (fst n2sc_1126)) 12 16 (length (s_know n2fs_1126))).
Local Strategy expand [n2en_1126_12].
Lemma n2we1126_12 : StartupHSMach.HSM.warm_list n2en_1126_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_1126_13 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_1126 (fst n2xc_1126_0) n2gl_1126 (StartupHSMach.HSM.win (s_know n2fs_1126) 13 16 (length (s_know n2fs_1126))) (StartupHSMach.HSM.win (fst (fst n2sc_1126)) 13 16 (length (s_know n2fs_1126))).
Local Strategy expand [n2en_1126_13].
Lemma n2we1126_13 : StartupHSMach.HSM.warm_list n2en_1126_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_1126_14 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_1126 (fst n2xc_1126_0) n2gl_1126 (StartupHSMach.HSM.win (s_know n2fs_1126) 14 16 (length (s_know n2fs_1126))) (StartupHSMach.HSM.win (fst (fst n2sc_1126)) 14 16 (length (s_know n2fs_1126))).
Local Strategy expand [n2en_1126_14].
Lemma n2we1126_14 : StartupHSMach.HSM.warm_list n2en_1126_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_1126_15 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_1126 (fst n2xc_1126_0) n2gl_1126 (StartupHSMach.HSM.win (s_know n2fs_1126) 15 16 (length (s_know n2fs_1126))) (StartupHSMach.HSM.win (fst (fst n2sc_1126)) 15 16 (length (s_know n2fs_1126))).
Local Strategy expand [n2en_1126_15].
Lemma n2we1126_15 : StartupHSMach.HSM.warm_list n2en_1126_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_1126 : list kentry := concat [n2en_1126_0; n2en_1126_1; n2en_1126_2; n2en_1126_3; n2en_1126_4; n2en_1126_5; n2en_1126_6; n2en_1126_7; n2en_1126_8; n2en_1126_9; n2en_1126_10; n2en_1126_11; n2en_1126_12; n2en_1126_13; n2en_1126_14; n2en_1126_15].
Local Strategy expand [n2en_1126].
Lemma n2eE1126 : AxSymExec3B.AX2B.entriesG n2bc_1126 (fst n2xc_1126_0) n2gl_1126 (s_know n2fs_1126) (fst (fst n2sc_1126)) = n2en_1126.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win n2bc_1126 (fst n2xc_1126_0) n2gl_1126 (s_know n2fs_1126) (fst (fst n2sc_1126)) 16 eq_refl). reflexivity. Qed.
Definition n2st_1126 : acs := StartupHSMach.HSM.cl_mk 453 n2st_1125 n2fs_1126 (StartupHSMach.HSM.cl_kn n2fs_1126 n2lg_1126 (StartupHSMach.HSM.cl_sp n2bc_1126 n2xc_1126_0) n2en_1126).
Local Strategy expand [n2st_1126].
Lemma n2wt1126 : StartupHSMach.HSM.warm_acs n2st_1126 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2q_1126 : plan := StartupHSMach.HSM.rest 1 n2q_1125.
Local Strategy expand [n2q_1126].
Lemma n2gE1126 : StartupHSMach.HSM.cl_log n2fs_1126 = n2lg_1126.
Proof. exact eq_refl. Qed.
Lemma n2xF1126 : StartupHSMach.HSM.cl_stx n2bc_1126 n2lg_1126 = n2xc_1126_0.
Proof. exact n2xE1126. Qed.
Lemma n2sE1126 : StartupHSMach.HSM.cl_scan n2bc_1126 n2fs_1126 n2xc_1126_0 = n2sc_1126.
Proof. exact eq_refl. Qed.
Lemma n2lE1126 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_1126)) (fst n2xc_1126_0) = n2gl_1126.
Proof. exact eq_refl. Qed.
Lemma n2eF1126 : StartupHSMach.HSM.cl_en n2bc_1126 n2fs_1126 n2xc_1126_0 (StartupHSMach.HSM.cl_scan n2bc_1126 n2fs_1126 n2xc_1126_0) = n2en_1126.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite n2sE1126. rewrite n2lE1126. exact n2eE1126. Qed.
Lemma n2cc1126 : StartupHSRunCut.RCUT.rcut_close 453 n2bc_1126 n2st_1125 n2fs_1126 = Some n2st_1126.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts 453 n2bc_1126 n2st_1125 n2fs_1126). rewrite n2gE1126. rewrite n2xF1126. rewrite n2eF1126. exact eq_refl. Qed.
Lemma n2ra1126 : StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_1126 n2kx_1126 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_1125 ++ STOPS ASAN) (120 + (120 + (120)))%nat (StartupHSRunCut.RCUT.rcut_start n2st_1125) = n2l_1126_3.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_1126_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_1126_2; reflexivity|]. unfold n2l_1126_3; reflexivity. Qed.
Lemma n2bk1126 : StartupHSRunCut.RCUT.rcut_bc n2st_1125 = n2bc_1126.
Proof. unfold n2bc_1126. reflexivity. Qed.
Lemma n2kk1126 : StartupHSRunCut.RCUT.rcut_kx n2st_1125 = n2kx_1126.
Proof. unfold n2kx_1126. reflexivity. Qed.
Lemma n2qr1126 : n2q_1125 = PRun (AsanStartupCertNCm.NCM.pr_stops n2q_1125) (AsanStartupCertNCm.NCM.pr_k n2q_1125).
Proof. vm_cast_no_check (@eq_refl plan n2q_1125). Qed.
Lemma n2fk1126 : fresh_ok 453 n2st_1125 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2lq1126 : Nat.leb (120 + (120 + (120)))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1126 : CK 2476 n2st_1125 n2q_1125 = CK 2475 n2st_1126 n2q_1126.
Proof. pose proof n2cc1126 as H0. unfold n2fs_1126 in H0. refine (eq_trans (f_equal (fun p => CK 2476 n2st_1125 p) n2qr1126) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF 2475 n2st_1125 (AsanStartupCertNCm.NCM.pr_stops n2q_1125) (AsanStartupCertNCm.NCM.pr_k n2q_1125) (120 + (120 + (120)))%nat n2bc_1126 n2kx_1126 n2l_1126_3 n2st_1126 n2bk1126 n2kk1126 n2fk1126 n2lq1126 n2ra1126 H0) as H. change (AsanStartupCertNCm.NCM.pr_k n2q_1125) with n2q_1126 in H. exact H. Qed.
Definition n2r_1127 : cres := CK 2475 n2st_1126 (StartupHSMach.HSM.cutl HZ 1 n2q_1126).
Local Strategy expand [n2r_1127].
Definition n2st_1127 : acs := StartupHSMach.HSM.hole_st n2r_1127 n2st_1126.
Local Strategy expand [n2st_1127].
Definition n2q_1127 : plan := StartupHSMach.HSM.rest 1 n2q_1126.
Local Strategy expand [n2q_1127].
Lemma n2pc1127 : n2r_1127 = CErr 4 (PHandoff HZ) n2st_1127.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1127)). Qed.
Lemma n2ln1127 : StartupHSMach.HSM.lin 1 n2q_1126 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1127 : CK 2475 n2st_1126 n2q_1126 = CK 2474 n2st_1127 n2q_1127.
Proof. pose proof n2pc1127 as H0. unfold n2r_1127 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2474 2475 None n2st_1126 n2q_1126 n2st_1127 hz2 n2ln1127 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1126) with n2q_1127 in H. exact H. Qed.
Definition n2r_1128 : cres := CK 2474 n2st_1127 (StartupHSMach.HSM.cutl HZ 1 n2q_1127).
Local Strategy expand [n2r_1128].
Definition n2st_1128 : acs := StartupHSMach.HSM.hole_st n2r_1128 n2st_1127.
Local Strategy expand [n2st_1128].
Definition n2q_1128 : plan := StartupHSMach.HSM.rest 1 n2q_1127.
Local Strategy expand [n2q_1128].
Lemma n2pc1128 : n2r_1128 = CErr 4 (PHandoff HZ) n2st_1128.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1128)). Qed.
Lemma n2ln1128 : StartupHSMach.HSM.lin 1 n2q_1127 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1128 : CK 2474 n2st_1127 n2q_1127 = CK 2473 n2st_1128 n2q_1128.
Proof. pose proof n2pc1128 as H0. unfold n2r_1128 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2473 2474 None n2st_1127 n2q_1127 n2st_1128 hz2 n2ln1128 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1127) with n2q_1128 in H. exact H. Qed.
Definition n2r_1129 : cres := CK 2473 n2st_1128 (StartupHSMach.HSM.cutl HZ 1 n2q_1128).
Local Strategy expand [n2r_1129].
Definition n2st_1129 : acs := StartupHSMach.HSM.hole_st n2r_1129 n2st_1128.
Local Strategy expand [n2st_1129].
Definition n2q_1129 : plan := StartupHSMach.HSM.rest 1 n2q_1128.
Local Strategy expand [n2q_1129].
Lemma n2pc1129 : n2r_1129 = CErr 4 (PHandoff HZ) n2st_1129.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1129)). Qed.
Lemma n2ln1129 : StartupHSMach.HSM.lin 1 n2q_1128 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1129 : CK 2473 n2st_1128 n2q_1128 = CK 2472 n2st_1129 n2q_1129.
Proof. pose proof n2pc1129 as H0. unfold n2r_1129 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2472 2473 None n2st_1128 n2q_1128 n2st_1129 hz2 n2ln1129 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1128) with n2q_1129 in H. exact H. Qed.
Definition n2r_1130 : cres := CK 2472 n2st_1129 (StartupHSMach.HSM.cutl HZ 1 n2q_1129).
Local Strategy expand [n2r_1130].
Definition n2st_1130 : acs := StartupHSMach.HSM.hole_st n2r_1130 n2st_1129.
Local Strategy expand [n2st_1130].
Definition n2q_1130 : plan := StartupHSMach.HSM.rest 1 n2q_1129.
Local Strategy expand [n2q_1130].
Lemma n2pc1130 : n2r_1130 = CErr 4 (PHandoff HZ) n2st_1130.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1130)). Qed.
Lemma n2ln1130 : StartupHSMach.HSM.lin 1 n2q_1129 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1130 : CK 2472 n2st_1129 n2q_1129 = CK 2471 n2st_1130 n2q_1130.
Proof. pose proof n2pc1130 as H0. unfold n2r_1130 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2471 2472 None n2st_1129 n2q_1129 n2st_1130 hz2 n2ln1130 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1129) with n2q_1130 in H. exact H. Qed.
Definition n2r_1131 : cres := CK 2471 n2st_1130 (StartupHSMach.HSM.cutl HZ 1 n2q_1130).
Local Strategy expand [n2r_1131].
Definition n2st_1131 : acs := StartupHSMach.HSM.hole_st n2r_1131 n2st_1130.
Local Strategy expand [n2st_1131].
Definition n2q_1131 : plan := StartupHSMach.HSM.rest 1 n2q_1130.
Local Strategy expand [n2q_1131].
Lemma n2pc1131 : n2r_1131 = CErr 4 (PHandoff HZ) n2st_1131.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1131)). Qed.
Lemma n2ln1131 : StartupHSMach.HSM.lin 1 n2q_1130 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1131 : CK 2471 n2st_1130 n2q_1130 = CK 2470 n2st_1131 n2q_1131.
Proof. pose proof n2pc1131 as H0. unfold n2r_1131 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2470 2471 None n2st_1130 n2q_1130 n2st_1131 hz2 n2ln1131 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1130) with n2q_1131 in H. exact H. Qed.
Definition n2r_1132 : cres := CK 2470 n2st_1131 (StartupHSMach.HSM.cutl HZ 1 n2q_1131).
Local Strategy expand [n2r_1132].
Definition n2st_1132 : acs := StartupHSMach.HSM.hole_st n2r_1132 n2st_1131.
Local Strategy expand [n2st_1132].
Definition n2q_1132 : plan := StartupHSMach.HSM.rest 1 n2q_1131.
Local Strategy expand [n2q_1132].
Lemma n2pc1132 : n2r_1132 = CErr 4 (PHandoff HZ) n2st_1132.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1132)). Qed.
Lemma n2ln1132 : StartupHSMach.HSM.lin 1 n2q_1131 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1132 : CK 2470 n2st_1131 n2q_1131 = CK 2469 n2st_1132 n2q_1132.
Proof. pose proof n2pc1132 as H0. unfold n2r_1132 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2469 2470 None n2st_1131 n2q_1131 n2st_1132 hz2 n2ln1132 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1131) with n2q_1132 in H. exact H. Qed.
Definition n2r_1133 : cres := CK 2469 n2st_1132 (StartupHSMach.HSM.cutl HZ 1 n2q_1132).
Local Strategy expand [n2r_1133].
Definition n2st_1133 : acs := StartupHSMach.HSM.hole_st n2r_1133 n2st_1132.
Local Strategy expand [n2st_1133].
Definition n2q_1133 : plan := StartupHSMach.HSM.rest 1 n2q_1132.
Local Strategy expand [n2q_1133].
Lemma n2pc1133 : n2r_1133 = CErr 4 (PHandoff HZ) n2st_1133.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1133)). Qed.
Lemma n2ln1133 : StartupHSMach.HSM.lin 1 n2q_1132 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1133 : CK 2469 n2st_1132 n2q_1132 = CK 2468 n2st_1133 n2q_1133.
Proof. pose proof n2pc1133 as H0. unfold n2r_1133 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2468 2469 None n2st_1132 n2q_1132 n2st_1133 hz2 n2ln1133 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1132) with n2q_1133 in H. exact H. Qed.
Definition n2r_1134 : cres := CK 2468 n2st_1133 (StartupHSMach.HSM.cutl HZ 1 n2q_1133).
Local Strategy expand [n2r_1134].
Definition n2st_1134 : acs := StartupHSMach.HSM.hole_st n2r_1134 n2st_1133.
Local Strategy expand [n2st_1134].
Definition n2q_1134 : plan := StartupHSMach.HSM.rest 1 n2q_1133.
Local Strategy expand [n2q_1134].
Lemma n2pc1134 : n2r_1134 = CErr 4 (PHandoff HZ) n2st_1134.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1134)). Qed.
Lemma n2ln1134 : StartupHSMach.HSM.lin 1 n2q_1133 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1134 : CK 2468 n2st_1133 n2q_1133 = CK 2467 n2st_1134 n2q_1134.
Proof. pose proof n2pc1134 as H0. unfold n2r_1134 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2467 2468 None n2st_1133 n2q_1133 n2st_1134 hz2 n2ln1134 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1133) with n2q_1134 in H. exact H. Qed.
Definition n2r_1135 : cres := CK 2467 n2st_1134 (StartupHSMach.HSM.cutl HZ 1 n2q_1134).
Local Strategy expand [n2r_1135].
Definition n2st_1135 : acs := StartupHSMach.HSM.hole_st n2r_1135 n2st_1134.
Local Strategy expand [n2st_1135].
Definition n2q_1135 : plan := StartupHSMach.HSM.rest 1 n2q_1134.
Local Strategy expand [n2q_1135].
Lemma n2pc1135 : n2r_1135 = CErr 4 (PHandoff HZ) n2st_1135.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1135)). Qed.
Lemma n2ln1135 : StartupHSMach.HSM.lin 1 n2q_1134 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1135 : CK 2467 n2st_1134 n2q_1134 = CK 2466 n2st_1135 n2q_1135.
Proof. pose proof n2pc1135 as H0. unfold n2r_1135 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2466 2467 None n2st_1134 n2q_1134 n2st_1135 hz2 n2ln1135 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1134) with n2q_1135 in H. exact H. Qed.
Definition n2r_1136 : cres := CK 2466 n2st_1135 (StartupHSMach.HSM.cutl HZ 1 n2q_1135).
Local Strategy expand [n2r_1136].
Definition n2st_1136 : acs := StartupHSMach.HSM.hole_st n2r_1136 n2st_1135.
Local Strategy expand [n2st_1136].
Definition n2q_1136 : plan := StartupHSMach.HSM.rest 1 n2q_1135.
Local Strategy expand [n2q_1136].
Lemma n2pc1136 : n2r_1136 = CErr 4 (PHandoff HZ) n2st_1136.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1136)). Qed.
Lemma n2ln1136 : StartupHSMach.HSM.lin 1 n2q_1135 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1136 : CK 2466 n2st_1135 n2q_1135 = CK 2465 n2st_1136 n2q_1136.
Proof. pose proof n2pc1136 as H0. unfold n2r_1136 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2465 2466 None n2st_1135 n2q_1135 n2st_1136 hz2 n2ln1136 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1135) with n2q_1136 in H. exact H. Qed.
Definition n2r_1137 : cres := CK 2465 n2st_1136 (StartupHSMach.HSM.cutl HZ 1 n2q_1136).
Local Strategy expand [n2r_1137].
Definition n2st_1137 : acs := StartupHSMach.HSM.hole_st n2r_1137 n2st_1136.
Local Strategy expand [n2st_1137].
Definition n2q_1137 : plan := StartupHSMach.HSM.rest 1 n2q_1136.
Local Strategy expand [n2q_1137].
Lemma n2pc1137 : n2r_1137 = CErr 4 (PHandoff HZ) n2st_1137.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1137)). Qed.
Lemma n2ln1137 : StartupHSMach.HSM.lin 1 n2q_1136 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1137 : CK 2465 n2st_1136 n2q_1136 = CK 2464 n2st_1137 n2q_1137.
Proof. pose proof n2pc1137 as H0. unfold n2r_1137 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2464 2465 None n2st_1136 n2q_1136 n2st_1137 hz2 n2ln1137 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1136) with n2q_1137 in H. exact H. Qed.
Definition n2r_1138 : cres := CK 2464 n2st_1137 (StartupHSMach.HSM.cutl HZ 1 n2q_1137).
Local Strategy expand [n2r_1138].
Definition n2st_1138 : acs := StartupHSMach.HSM.hole_st n2r_1138 n2st_1137.
Local Strategy expand [n2st_1138].
Definition n2q_1138 : plan := StartupHSMach.HSM.rest 1 n2q_1137.
Local Strategy expand [n2q_1138].
Lemma n2pc1138 : n2r_1138 = CErr 4 (PHandoff HZ) n2st_1138.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1138)). Qed.
Lemma n2ln1138 : StartupHSMach.HSM.lin 1 n2q_1137 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1138 : CK 2464 n2st_1137 n2q_1137 = CK 2463 n2st_1138 n2q_1138.
Proof. pose proof n2pc1138 as H0. unfold n2r_1138 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2463 2464 None n2st_1137 n2q_1137 n2st_1138 hz2 n2ln1138 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1137) with n2q_1138 in H. exact H. Qed.
Definition n2xz_9 : acs := Eval vm_compute in StartupHSMach.HSM.kn_set_exact n2st_1138 [].
Definition n2xk_9_0 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_1138) 0 8 (length (kn n2st_1138)).
Definition n2xk_9_1 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_1138) 1 8 (length (kn n2st_1138)).
Definition n2xk_9_2 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_1138) 2 8 (length (kn n2st_1138)).
Definition n2xk_9_3 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_1138) 3 8 (length (kn n2st_1138)).
Definition n2xk_9_4 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_1138) 4 8 (length (kn n2st_1138)).
Definition n2xk_9_5 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_1138) 5 8 (length (kn n2st_1138)).
Definition n2xk_9_6 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_1138) 6 8 (length (kn n2st_1138)).
Definition n2xk_9_7 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_1138) 7 8 (length (kn n2st_1138)).
Definition n2xs_9 : acs := StartupHSMach.HSM.kn_set_exact n2xz_9 (concat [n2xk_9_0; n2xk_9_1; n2xk_9_2; n2xk_9_3; n2xk_9_4; n2xk_9_5; n2xk_9_6; n2xk_9_7]).
Definition n2xq_9 : plan := Eval vm_compute in n2q_1138.
Lemma n2xsE_9 : n2st_1138 = n2xs_9.
Proof. vm_cast_no_check (@eq_refl acs n2xs_9). Qed.
Lemma n2xqE_9 : n2q_1138 = n2xq_9.
Proof. vm_cast_no_check (@eq_refl plan n2xq_9). Qed.
Lemma n2xe_9 : CK 2463 n2st_1138 n2q_1138 = CK 2463 n2xs_9 n2xq_9.
Proof. exact (f_equal2 (fun s q => CK 2463 s q) n2xsE_9 n2xqE_9). Qed.
