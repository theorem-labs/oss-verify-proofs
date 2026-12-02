(* SPDX-License-Identifier: MIT *)
(* Part 1 of 1 of the target-limit twin (LIMIT_T, XNS, the empty extra / block tables) of the start-up run of stage A on the ASan image for CONFIG_RSEQ = false (startup_plan), checked in the kernel piece by
   piece: every piece state is a plain Definition and every piece lemma is about the piece's own constant, so each
   piece is computed once; the pieces are joined by StartupHSMach.cut_step / check_split_*,
   AsanStartupCertNCm.split_both_c, StartupHSRunCut.rcut_prun_step, AsanStartupCertN2k.leaf_ok and the
   AsanStartupCertNAk steps (PDropRange, PCase2, PBrk2). A state that the next part needs is read back once into a
   literal, with its equation. The table StartupHSTabs.HST.IT0v is forced part by part. The last part joins the paths: n2certT_f is the target-limit check statement with the computed shape n2sh_f. *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AS Require AxSymExec3B.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require Import AsanPlanCore AsanPlan AsanPlanImages AsanNodesWJoin StartupPlanAsan AsanHoleStates AsanHSChains AsanLimitT.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require AsanStartup StartupHSMach StartupHSTabs StartupHSRunCut AsanStartupCertNCm AsanStartupCertN2k AsanStartupCertNAk.
Import ListNotations. Import AX2. Import AP. Import AHS.
Open Scope Z_scope.

Local Notation HZ := StartupHSMach.HSM.HZ.
Local Notation ITv := StartupHSTabs.HST.IT0v.
Local Notation HSr := (AHC.HSA false).
(* chk's step budget (AsanHoleStates.chk's bfuel, a nat count, not an address), StartupHSMach's named constant *)
Local Notation BF := StartupHSMach.HSM.BFUEL.
Local Notation CK F cs p := (check ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF F None cs p).

Definition n2wt_0 : bool := Eval vm_compute in StartupHSMach.HSM.warm StartupHSTabs.HST.T0_1.
Definition n2wt_1 : bool := Eval vm_compute in StartupHSMach.HSM.warm StartupHSTabs.HST.T0_2a.
Definition n2wt_2 : bool := Eval vm_compute in StartupHSMach.HSM.warm StartupHSTabs.HST.T0_2.
Definition n2wt_3 : bool := Eval vm_compute in StartupHSMach.HSM.warm StartupHSTabs.HST.IT0v.
Lemma hz2 : HSr HZ = None.
Proof. vm_cast_no_check (@eq_refl (option acs) None). Qed.

Definition n2st_0 : acs := asan_init false.
Local Strategy expand [n2st_0].
Definition n2q_0 : plan := startup_plan.
Local Strategy expand [n2q_0].
Definition n2r_1 : cres := CK 3000 n2st_0 (StartupHSMach.HSM.cutl HZ 1 n2q_0).
Local Strategy expand [n2r_1].
Definition n2st_1 : acs := StartupHSMach.HSM.hole_st n2r_1 n2st_0.
Local Strategy expand [n2st_1].
Definition n2q_1 : plan := StartupHSMach.HSM.rest 1 n2q_0.
Local Strategy expand [n2q_1].
Lemma n2pc1 : n2r_1 = CErr 4 (PHandoff HZ) n2st_1.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1)). Qed.
Lemma n2ln1 : StartupHSMach.HSM.lin 1 n2q_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1 : CK 3000 n2st_0 n2q_0 = CK 2999 n2st_1 n2q_1.
Proof. pose proof n2pc1 as H0. unfold n2r_1 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2999 3000 None n2st_0 n2q_0 n2st_1 hz2 n2ln1 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_0) with n2q_1 in H. exact H. Qed.
Definition n2r_2 : cres := CK 2999 n2st_1 (StartupHSMach.HSM.cutl HZ 1 n2q_1).
Local Strategy expand [n2r_2].
Definition n2st_2 : acs := StartupHSMach.HSM.hole_st n2r_2 n2st_1.
Local Strategy expand [n2st_2].
Definition n2q_2 : plan := StartupHSMach.HSM.rest 1 n2q_1.
Local Strategy expand [n2q_2].
Lemma n2pc2 : n2r_2 = CErr 4 (PHandoff HZ) n2st_2.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_2)). Qed.
Lemma n2ln2 : StartupHSMach.HSM.lin 1 n2q_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e2 : CK 2999 n2st_1 n2q_1 = CK 2998 n2st_2 n2q_2.
Proof. pose proof n2pc2 as H0. unfold n2r_2 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2998 2999 None n2st_1 n2q_1 n2st_2 hz2 n2ln2 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1) with n2q_2 in H. exact H. Qed.
Definition n2r_3 : cres := CK 2998 n2st_2 (StartupHSMach.HSM.cutl HZ 1 n2q_2).
Local Strategy expand [n2r_3].
Definition n2st_3 : acs := StartupHSMach.HSM.hole_st n2r_3 n2st_2.
Local Strategy expand [n2st_3].
Definition n2q_3 : plan := StartupHSMach.HSM.rest 1 n2q_2.
Local Strategy expand [n2q_3].
Lemma n2pc3 : n2r_3 = CErr 4 (PHandoff HZ) n2st_3.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_3)). Qed.
Lemma n2ln3 : StartupHSMach.HSM.lin 1 n2q_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e3 : CK 2998 n2st_2 n2q_2 = CK 2997 n2st_3 n2q_3.
Proof. pose proof n2pc3 as H0. unfold n2r_3 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2997 2998 None n2st_2 n2q_2 n2st_3 hz2 n2ln3 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_2) with n2q_3 in H. exact H. Qed.
Definition n2r_4 : cres := CK 2997 n2st_3 (StartupHSMach.HSM.cutl HZ 1 n2q_3).
Local Strategy expand [n2r_4].
Definition n2st_4 : acs := StartupHSMach.HSM.hole_st n2r_4 n2st_3.
Local Strategy expand [n2st_4].
Definition n2q_4 : plan := StartupHSMach.HSM.rest 1 n2q_3.
Local Strategy expand [n2q_4].
Lemma n2pc4 : n2r_4 = CErr 4 (PHandoff HZ) n2st_4.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_4)). Qed.
Lemma n2ln4 : StartupHSMach.HSM.lin 1 n2q_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e4 : CK 2997 n2st_3 n2q_3 = CK 2996 n2st_4 n2q_4.
Proof. pose proof n2pc4 as H0. unfold n2r_4 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2996 2997 None n2st_3 n2q_3 n2st_4 hz2 n2ln4 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_3) with n2q_4 in H. exact H. Qed.
Definition n2r_5 : cres := CK 2996 n2st_4 (StartupHSMach.HSM.cutl HZ 1 n2q_4).
Local Strategy expand [n2r_5].
Definition n2st_5 : acs := StartupHSMach.HSM.hole_st n2r_5 n2st_4.
Local Strategy expand [n2st_5].
Definition n2q_5 : plan := StartupHSMach.HSM.rest 1 n2q_4.
Local Strategy expand [n2q_5].
Lemma n2pc5 : n2r_5 = CErr 4 (PHandoff HZ) n2st_5.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_5)). Qed.
Lemma n2ln5 : StartupHSMach.HSM.lin 1 n2q_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e5 : CK 2996 n2st_4 n2q_4 = CK 2995 n2st_5 n2q_5.
Proof. pose proof n2pc5 as H0. unfold n2r_5 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2995 2996 None n2st_4 n2q_4 n2st_5 hz2 n2ln5 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_4) with n2q_5 in H. exact H. Qed.
Definition n2r_6 : cres := CK 2995 n2st_5 (StartupHSMach.HSM.cutl HZ 1 n2q_5).
Local Strategy expand [n2r_6].
Definition n2st_6 : acs := StartupHSMach.HSM.hole_st n2r_6 n2st_5.
Local Strategy expand [n2st_6].
Definition n2q_6 : plan := StartupHSMach.HSM.rest 1 n2q_5.
Local Strategy expand [n2q_6].
Lemma n2pc6 : n2r_6 = CErr 4 (PHandoff HZ) n2st_6.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_6)). Qed.
Lemma n2ln6 : StartupHSMach.HSM.lin 1 n2q_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e6 : CK 2995 n2st_5 n2q_5 = CK 2994 n2st_6 n2q_6.
Proof. pose proof n2pc6 as H0. unfold n2r_6 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2994 2995 None n2st_5 n2q_5 n2st_6 hz2 n2ln6 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_5) with n2q_6 in H. exact H. Qed.
Definition n2r_7 : cres := CK 2994 n2st_6 (StartupHSMach.HSM.cutl HZ 1 n2q_6).
Local Strategy expand [n2r_7].
Definition n2st_7 : acs := StartupHSMach.HSM.hole_st n2r_7 n2st_6.
Local Strategy expand [n2st_7].
Definition n2q_7 : plan := StartupHSMach.HSM.rest 1 n2q_6.
Local Strategy expand [n2q_7].
Lemma n2pc7 : n2r_7 = CErr 4 (PHandoff HZ) n2st_7.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_7)). Qed.
Lemma n2ln7 : StartupHSMach.HSM.lin 1 n2q_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e7 : CK 2994 n2st_6 n2q_6 = CK 2993 n2st_7 n2q_7.
Proof. pose proof n2pc7 as H0. unfold n2r_7 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2993 2994 None n2st_6 n2q_6 n2st_7 hz2 n2ln7 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_6) with n2q_7 in H. exact H. Qed.
Definition n2r_8 : cres := CK 2993 n2st_7 (StartupHSMach.HSM.cutl HZ 1 n2q_7).
Local Strategy expand [n2r_8].
Definition n2st_8 : acs := StartupHSMach.HSM.hole_st n2r_8 n2st_7.
Local Strategy expand [n2st_8].
Definition n2q_8 : plan := StartupHSMach.HSM.rest 1 n2q_7.
Local Strategy expand [n2q_8].
Lemma n2pc8 : n2r_8 = CErr 4 (PHandoff HZ) n2st_8.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_8)). Qed.
Lemma n2ln8 : StartupHSMach.HSM.lin 1 n2q_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e8 : CK 2993 n2st_7 n2q_7 = CK 2992 n2st_8 n2q_8.
Proof. pose proof n2pc8 as H0. unfold n2r_8 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2992 2993 None n2st_7 n2q_7 n2st_8 hz2 n2ln8 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_7) with n2q_8 in H. exact H. Qed.
Definition n2r_9 : cres := CK 2992 n2st_8 (StartupHSMach.HSM.cutl HZ 1 n2q_8).
Local Strategy expand [n2r_9].
Definition n2st_9 : acs := StartupHSMach.HSM.hole_st n2r_9 n2st_8.
Local Strategy expand [n2st_9].
Definition n2q_9 : plan := StartupHSMach.HSM.rest 1 n2q_8.
Local Strategy expand [n2q_9].
Lemma n2pc9 : n2r_9 = CErr 4 (PHandoff HZ) n2st_9.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_9)). Qed.
Lemma n2ln9 : StartupHSMach.HSM.lin 1 n2q_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e9 : CK 2992 n2st_8 n2q_8 = CK 2991 n2st_9 n2q_9.
Proof. pose proof n2pc9 as H0. unfold n2r_9 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2991 2992 None n2st_8 n2q_8 n2st_9 hz2 n2ln9 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_8) with n2q_9 in H. exact H. Qed.
Definition n2r_10 : cres := CK 2991 n2st_9 (StartupHSMach.HSM.cutl HZ 1 n2q_9).
Local Strategy expand [n2r_10].
Definition n2st_10 : acs := StartupHSMach.HSM.hole_st n2r_10 n2st_9.
Local Strategy expand [n2st_10].
Definition n2q_10 : plan := StartupHSMach.HSM.rest 1 n2q_9.
Local Strategy expand [n2q_10].
Lemma n2pc10 : n2r_10 = CErr 4 (PHandoff HZ) n2st_10.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_10)). Qed.
Lemma n2ln10 : StartupHSMach.HSM.lin 1 n2q_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e10 : CK 2991 n2st_9 n2q_9 = CK 2990 n2st_10 n2q_10.
Proof. pose proof n2pc10 as H0. unfold n2r_10 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2990 2991 None n2st_9 n2q_9 n2st_10 hz2 n2ln10 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_9) with n2q_10 in H. exact H. Qed.
Definition n2r_11 : cres := CK 2990 n2st_10 (StartupHSMach.HSM.cutl HZ 1 n2q_10).
Local Strategy expand [n2r_11].
Definition n2st_11 : acs := StartupHSMach.HSM.hole_st n2r_11 n2st_10.
Local Strategy expand [n2st_11].
Definition n2q_11 : plan := StartupHSMach.HSM.rest 1 n2q_10.
Local Strategy expand [n2q_11].
Lemma n2pc11 : n2r_11 = CErr 4 (PHandoff HZ) n2st_11.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_11)). Qed.
Lemma n2ln11 : StartupHSMach.HSM.lin 1 n2q_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e11 : CK 2990 n2st_10 n2q_10 = CK 2989 n2st_11 n2q_11.
Proof. pose proof n2pc11 as H0. unfold n2r_11 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2989 2990 None n2st_10 n2q_10 n2st_11 hz2 n2ln11 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_10) with n2q_11 in H. exact H. Qed.
Definition n2r_12 : cres := CK 2989 n2st_11 (StartupHSMach.HSM.cutl HZ 1 n2q_11).
Local Strategy expand [n2r_12].
Definition n2st_12 : acs := StartupHSMach.HSM.hole_st n2r_12 n2st_11.
Local Strategy expand [n2st_12].
Definition n2q_12 : plan := StartupHSMach.HSM.rest 1 n2q_11.
Local Strategy expand [n2q_12].
Lemma n2pc12 : n2r_12 = CErr 4 (PHandoff HZ) n2st_12.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_12)). Qed.
Lemma n2ln12 : StartupHSMach.HSM.lin 1 n2q_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e12 : CK 2989 n2st_11 n2q_11 = CK 2988 n2st_12 n2q_12.
Proof. pose proof n2pc12 as H0. unfold n2r_12 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2988 2989 None n2st_11 n2q_11 n2st_12 hz2 n2ln12 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_11) with n2q_12 in H. exact H. Qed.
Definition n2r_13 : cres := CK 2988 n2st_12 (StartupHSMach.HSM.cutl HZ 1 n2q_12).
Local Strategy expand [n2r_13].
Definition n2st_13 : acs := StartupHSMach.HSM.hole_st n2r_13 n2st_12.
Local Strategy expand [n2st_13].
Definition n2q_13 : plan := StartupHSMach.HSM.rest 1 n2q_12.
Local Strategy expand [n2q_13].
Lemma n2pc13 : n2r_13 = CErr 4 (PHandoff HZ) n2st_13.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_13)). Qed.
Lemma n2ln13 : StartupHSMach.HSM.lin 1 n2q_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e13 : CK 2988 n2st_12 n2q_12 = CK 2987 n2st_13 n2q_13.
Proof. pose proof n2pc13 as H0. unfold n2r_13 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2987 2988 None n2st_12 n2q_12 n2st_13 hz2 n2ln13 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_12) with n2q_13 in H. exact H. Qed.
Definition n2r_14 : cres := CK 2987 n2st_13 (StartupHSMach.HSM.cutl HZ 1 n2q_13).
Local Strategy expand [n2r_14].
Definition n2st_14 : acs := StartupHSMach.HSM.hole_st n2r_14 n2st_13.
Local Strategy expand [n2st_14].
Definition n2q_14 : plan := StartupHSMach.HSM.rest 1 n2q_13.
Local Strategy expand [n2q_14].
Lemma n2pc14 : n2r_14 = CErr 4 (PHandoff HZ) n2st_14.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_14)). Qed.
Lemma n2ln14 : StartupHSMach.HSM.lin 1 n2q_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e14 : CK 2987 n2st_13 n2q_13 = CK 2986 n2st_14 n2q_14.
Proof. pose proof n2pc14 as H0. unfold n2r_14 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2986 2987 None n2st_13 n2q_13 n2st_14 hz2 n2ln14 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_13) with n2q_14 in H. exact H. Qed.
Definition n2r_15 : cres := CK 2986 n2st_14 (StartupHSMach.HSM.cutl HZ 1 n2q_14).
Local Strategy expand [n2r_15].
Definition n2st_15 : acs := StartupHSMach.HSM.hole_st n2r_15 n2st_14.
Local Strategy expand [n2st_15].
Definition n2q_15 : plan := StartupHSMach.HSM.rest 1 n2q_14.
Local Strategy expand [n2q_15].
Lemma n2pc15 : n2r_15 = CErr 4 (PHandoff HZ) n2st_15.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_15)). Qed.
Lemma n2ln15 : StartupHSMach.HSM.lin 1 n2q_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e15 : CK 2986 n2st_14 n2q_14 = CK 2985 n2st_15 n2q_15.
Proof. pose proof n2pc15 as H0. unfold n2r_15 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2985 2986 None n2st_14 n2q_14 n2st_15 hz2 n2ln15 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_14) with n2q_15 in H. exact H. Qed.
Definition n2r_16 : cres := CK 2985 n2st_15 (StartupHSMach.HSM.cutl HZ 1 n2q_15).
Local Strategy expand [n2r_16].
Definition n2st_16 : acs := StartupHSMach.HSM.hole_st n2r_16 n2st_15.
Local Strategy expand [n2st_16].
Definition n2q_16 : plan := StartupHSMach.HSM.rest 1 n2q_15.
Local Strategy expand [n2q_16].
Lemma n2pc16 : n2r_16 = CErr 4 (PHandoff HZ) n2st_16.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_16)). Qed.
Lemma n2ln16 : StartupHSMach.HSM.lin 1 n2q_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e16 : CK 2985 n2st_15 n2q_15 = CK 2984 n2st_16 n2q_16.
Proof. pose proof n2pc16 as H0. unfold n2r_16 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2984 2985 None n2st_15 n2q_15 n2st_16 hz2 n2ln16 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_15) with n2q_16 in H. exact H. Qed.
Definition n2r_17 : cres := CK 2984 n2st_16 (StartupHSMach.HSM.cutl HZ 1 n2q_16).
Local Strategy expand [n2r_17].
Definition n2st_17 : acs := StartupHSMach.HSM.hole_st n2r_17 n2st_16.
Local Strategy expand [n2st_17].
Definition n2q_17 : plan := StartupHSMach.HSM.rest 1 n2q_16.
Local Strategy expand [n2q_17].
Lemma n2pc17 : n2r_17 = CErr 4 (PHandoff HZ) n2st_17.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_17)). Qed.
Lemma n2ln17 : StartupHSMach.HSM.lin 1 n2q_16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e17 : CK 2984 n2st_16 n2q_16 = CK 2983 n2st_17 n2q_17.
Proof. pose proof n2pc17 as H0. unfold n2r_17 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2983 2984 None n2st_16 n2q_16 n2st_17 hz2 n2ln17 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_16) with n2q_17 in H. exact H. Qed.
Definition n2r_18 : cres := CK 2983 n2st_17 (StartupHSMach.HSM.cutl HZ 1 n2q_17).
Local Strategy expand [n2r_18].
Definition n2st_18 : acs := StartupHSMach.HSM.hole_st n2r_18 n2st_17.
Local Strategy expand [n2st_18].
Definition n2q_18 : plan := StartupHSMach.HSM.rest 1 n2q_17.
Local Strategy expand [n2q_18].
Lemma n2pc18 : n2r_18 = CErr 4 (PHandoff HZ) n2st_18.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_18)). Qed.
Lemma n2ln18 : StartupHSMach.HSM.lin 1 n2q_17 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e18 : CK 2983 n2st_17 n2q_17 = CK 2982 n2st_18 n2q_18.
Proof. pose proof n2pc18 as H0. unfold n2r_18 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2982 2983 None n2st_17 n2q_17 n2st_18 hz2 n2ln18 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_17) with n2q_18 in H. exact H. Qed.
Definition n2r_19 : cres := CK 2982 n2st_18 (StartupHSMach.HSM.cutl HZ 1 n2q_18).
Local Strategy expand [n2r_19].
Definition n2st_19 : acs := StartupHSMach.HSM.hole_st n2r_19 n2st_18.
Local Strategy expand [n2st_19].
Definition n2q_19 : plan := StartupHSMach.HSM.rest 1 n2q_18.
Local Strategy expand [n2q_19].
Lemma n2pc19 : n2r_19 = CErr 4 (PHandoff HZ) n2st_19.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_19)). Qed.
Lemma n2ln19 : StartupHSMach.HSM.lin 1 n2q_18 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e19 : CK 2982 n2st_18 n2q_18 = CK 2981 n2st_19 n2q_19.
Proof. pose proof n2pc19 as H0. unfold n2r_19 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2981 2982 None n2st_18 n2q_18 n2st_19 hz2 n2ln19 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_18) with n2q_19 in H. exact H. Qed.
Definition n2r_20 : cres := CK 2981 n2st_19 (StartupHSMach.HSM.cutl HZ 1 n2q_19).
Local Strategy expand [n2r_20].
Definition n2st_20 : acs := StartupHSMach.HSM.hole_st n2r_20 n2st_19.
Local Strategy expand [n2st_20].
Definition n2q_20 : plan := StartupHSMach.HSM.rest 1 n2q_19.
Local Strategy expand [n2q_20].
Lemma n2pc20 : n2r_20 = CErr 4 (PHandoff HZ) n2st_20.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_20)). Qed.
Lemma n2ln20 : StartupHSMach.HSM.lin 1 n2q_19 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e20 : CK 2981 n2st_19 n2q_19 = CK 2980 n2st_20 n2q_20.
Proof. pose proof n2pc20 as H0. unfold n2r_20 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2980 2981 None n2st_19 n2q_19 n2st_20 hz2 n2ln20 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_19) with n2q_20 in H. exact H. Qed.
Definition n2r_21 : cres := CK 2980 n2st_20 (StartupHSMach.HSM.cutl HZ 1 n2q_20).
Local Strategy expand [n2r_21].
Definition n2st_21 : acs := StartupHSMach.HSM.hole_st n2r_21 n2st_20.
Local Strategy expand [n2st_21].
Definition n2q_21 : plan := StartupHSMach.HSM.rest 1 n2q_20.
Local Strategy expand [n2q_21].
Lemma n2pc21 : n2r_21 = CErr 4 (PHandoff HZ) n2st_21.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_21)). Qed.
Lemma n2ln21 : StartupHSMach.HSM.lin 1 n2q_20 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e21 : CK 2980 n2st_20 n2q_20 = CK 2979 n2st_21 n2q_21.
Proof. pose proof n2pc21 as H0. unfold n2r_21 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2979 2980 None n2st_20 n2q_20 n2st_21 hz2 n2ln21 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_20) with n2q_21 in H. exact H. Qed.
Definition n2r_22 : cres := CK 2979 n2st_21 (StartupHSMach.HSM.cutl HZ 1 n2q_21).
Local Strategy expand [n2r_22].
Definition n2st_22 : acs := StartupHSMach.HSM.hole_st n2r_22 n2st_21.
Local Strategy expand [n2st_22].
Definition n2q_22 : plan := StartupHSMach.HSM.rest 1 n2q_21.
Local Strategy expand [n2q_22].
Lemma n2pc22 : n2r_22 = CErr 4 (PHandoff HZ) n2st_22.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_22)). Qed.
Lemma n2ln22 : StartupHSMach.HSM.lin 1 n2q_21 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e22 : CK 2979 n2st_21 n2q_21 = CK 2978 n2st_22 n2q_22.
Proof. pose proof n2pc22 as H0. unfold n2r_22 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2978 2979 None n2st_21 n2q_21 n2st_22 hz2 n2ln22 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_21) with n2q_22 in H. exact H. Qed.
Definition n2r_23 : cres := CK 2978 n2st_22 (StartupHSMach.HSM.cutl HZ 1 n2q_22).
Local Strategy expand [n2r_23].
Definition n2st_23 : acs := StartupHSMach.HSM.hole_st n2r_23 n2st_22.
Local Strategy expand [n2st_23].
Definition n2q_23 : plan := StartupHSMach.HSM.rest 1 n2q_22.
Local Strategy expand [n2q_23].
Lemma n2pc23 : n2r_23 = CErr 4 (PHandoff HZ) n2st_23.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_23)). Qed.
Lemma n2ln23 : StartupHSMach.HSM.lin 1 n2q_22 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e23 : CK 2978 n2st_22 n2q_22 = CK 2977 n2st_23 n2q_23.
Proof. pose proof n2pc23 as H0. unfold n2r_23 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2977 2978 None n2st_22 n2q_22 n2st_23 hz2 n2ln23 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_22) with n2q_23 in H. exact H. Qed.
Definition n2r_24 : cres := CK 2977 n2st_23 (StartupHSMach.HSM.cutl HZ 1 n2q_23).
Local Strategy expand [n2r_24].
Definition n2st_24 : acs := StartupHSMach.HSM.hole_st n2r_24 n2st_23.
Local Strategy expand [n2st_24].
Definition n2q_24 : plan := StartupHSMach.HSM.rest 1 n2q_23.
Local Strategy expand [n2q_24].
Lemma n2pc24 : n2r_24 = CErr 4 (PHandoff HZ) n2st_24.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_24)). Qed.
Lemma n2ln24 : StartupHSMach.HSM.lin 1 n2q_23 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e24 : CK 2977 n2st_23 n2q_23 = CK 2976 n2st_24 n2q_24.
Proof. pose proof n2pc24 as H0. unfold n2r_24 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2976 2977 None n2st_23 n2q_23 n2st_24 hz2 n2ln24 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_23) with n2q_24 in H. exact H. Qed.
Definition n2r_25 : cres := CK 2976 n2st_24 (StartupHSMach.HSM.cutl HZ 1 n2q_24).
Local Strategy expand [n2r_25].
Definition n2st_25 : acs := StartupHSMach.HSM.hole_st n2r_25 n2st_24.
Local Strategy expand [n2st_25].
Definition n2q_25 : plan := StartupHSMach.HSM.rest 1 n2q_24.
Local Strategy expand [n2q_25].
Lemma n2pc25 : n2r_25 = CErr 4 (PHandoff HZ) n2st_25.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_25)). Qed.
Lemma n2ln25 : StartupHSMach.HSM.lin 1 n2q_24 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e25 : CK 2976 n2st_24 n2q_24 = CK 2975 n2st_25 n2q_25.
Proof. pose proof n2pc25 as H0. unfold n2r_25 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2975 2976 None n2st_24 n2q_24 n2st_25 hz2 n2ln25 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_24) with n2q_25 in H. exact H. Qed.
Definition n2r_26 : cres := CK 2975 n2st_25 (StartupHSMach.HSM.cutl HZ 1 n2q_25).
Local Strategy expand [n2r_26].
Definition n2st_26 : acs := StartupHSMach.HSM.hole_st n2r_26 n2st_25.
Local Strategy expand [n2st_26].
Definition n2q_26 : plan := StartupHSMach.HSM.rest 1 n2q_25.
Local Strategy expand [n2q_26].
Lemma n2pc26 : n2r_26 = CErr 4 (PHandoff HZ) n2st_26.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_26)). Qed.
Lemma n2ln26 : StartupHSMach.HSM.lin 1 n2q_25 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e26 : CK 2975 n2st_25 n2q_25 = CK 2974 n2st_26 n2q_26.
Proof. pose proof n2pc26 as H0. unfold n2r_26 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2974 2975 None n2st_25 n2q_25 n2st_26 hz2 n2ln26 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_25) with n2q_26 in H. exact H. Qed.
Definition n2r_27 : cres := CK 2974 n2st_26 (StartupHSMach.HSM.cutl HZ 1 n2q_26).
Local Strategy expand [n2r_27].
Definition n2st_27 : acs := StartupHSMach.HSM.hole_st n2r_27 n2st_26.
Local Strategy expand [n2st_27].
Definition n2q_27 : plan := StartupHSMach.HSM.rest 1 n2q_26.
Local Strategy expand [n2q_27].
Lemma n2pc27 : n2r_27 = CErr 4 (PHandoff HZ) n2st_27.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_27)). Qed.
Lemma n2ln27 : StartupHSMach.HSM.lin 1 n2q_26 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e27 : CK 2974 n2st_26 n2q_26 = CK 2973 n2st_27 n2q_27.
Proof. pose proof n2pc27 as H0. unfold n2r_27 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2973 2974 None n2st_26 n2q_26 n2st_27 hz2 n2ln27 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_26) with n2q_27 in H. exact H. Qed.
Definition n2r_28 : cres := CK 2973 n2st_27 (StartupHSMach.HSM.cutl HZ 1 n2q_27).
Local Strategy expand [n2r_28].
Definition n2st_28 : acs := StartupHSMach.HSM.hole_st n2r_28 n2st_27.
Local Strategy expand [n2st_28].
Definition n2q_28 : plan := StartupHSMach.HSM.rest 1 n2q_27.
Local Strategy expand [n2q_28].
Lemma n2pc28 : n2r_28 = CErr 4 (PHandoff HZ) n2st_28.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_28)). Qed.
Lemma n2ln28 : StartupHSMach.HSM.lin 1 n2q_27 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e28 : CK 2973 n2st_27 n2q_27 = CK 2972 n2st_28 n2q_28.
Proof. pose proof n2pc28 as H0. unfold n2r_28 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2972 2973 None n2st_27 n2q_27 n2st_28 hz2 n2ln28 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_27) with n2q_28 in H. exact H. Qed.
Definition n2r_29 : cres := CK 2972 n2st_28 (StartupHSMach.HSM.cutl HZ 1 n2q_28).
Local Strategy expand [n2r_29].
Definition n2st_29 : acs := StartupHSMach.HSM.hole_st n2r_29 n2st_28.
Local Strategy expand [n2st_29].
Definition n2q_29 : plan := StartupHSMach.HSM.rest 1 n2q_28.
Local Strategy expand [n2q_29].
Lemma n2pc29 : n2r_29 = CErr 4 (PHandoff HZ) n2st_29.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_29)). Qed.
Lemma n2ln29 : StartupHSMach.HSM.lin 1 n2q_28 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e29 : CK 2972 n2st_28 n2q_28 = CK 2971 n2st_29 n2q_29.
Proof. pose proof n2pc29 as H0. unfold n2r_29 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2971 2972 None n2st_28 n2q_28 n2st_29 hz2 n2ln29 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_28) with n2q_29 in H. exact H. Qed.
Definition n2r_30 : cres := CK 2971 n2st_29 (StartupHSMach.HSM.cutl HZ 1 n2q_29).
Local Strategy expand [n2r_30].
Definition n2st_30 : acs := StartupHSMach.HSM.hole_st n2r_30 n2st_29.
Local Strategy expand [n2st_30].
Definition n2q_30 : plan := StartupHSMach.HSM.rest 1 n2q_29.
Local Strategy expand [n2q_30].
Lemma n2pc30 : n2r_30 = CErr 4 (PHandoff HZ) n2st_30.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_30)). Qed.
Lemma n2ln30 : StartupHSMach.HSM.lin 1 n2q_29 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e30 : CK 2971 n2st_29 n2q_29 = CK 2970 n2st_30 n2q_30.
Proof. pose proof n2pc30 as H0. unfold n2r_30 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2970 2971 None n2st_29 n2q_29 n2st_30 hz2 n2ln30 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_29) with n2q_30 in H. exact H. Qed.
Definition n2r_31 : cres := CK 2970 n2st_30 (StartupHSMach.HSM.cutl HZ 1 n2q_30).
Local Strategy expand [n2r_31].
Definition n2st_31 : acs := StartupHSMach.HSM.hole_st n2r_31 n2st_30.
Local Strategy expand [n2st_31].
Definition n2q_31 : plan := StartupHSMach.HSM.rest 1 n2q_30.
Local Strategy expand [n2q_31].
Lemma n2pc31 : n2r_31 = CErr 4 (PHandoff HZ) n2st_31.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_31)). Qed.
Lemma n2ln31 : StartupHSMach.HSM.lin 1 n2q_30 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e31 : CK 2970 n2st_30 n2q_30 = CK 2969 n2st_31 n2q_31.
Proof. pose proof n2pc31 as H0. unfold n2r_31 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2969 2970 None n2st_30 n2q_30 n2st_31 hz2 n2ln31 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_30) with n2q_31 in H. exact H. Qed.
Definition n2r_32 : cres := CK 2969 n2st_31 (StartupHSMach.HSM.cutl HZ 1 n2q_31).
Local Strategy expand [n2r_32].
Definition n2st_32 : acs := StartupHSMach.HSM.hole_st n2r_32 n2st_31.
Local Strategy expand [n2st_32].
Definition n2q_32 : plan := StartupHSMach.HSM.rest 1 n2q_31.
Local Strategy expand [n2q_32].
Lemma n2pc32 : n2r_32 = CErr 4 (PHandoff HZ) n2st_32.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_32)). Qed.
Lemma n2ln32 : StartupHSMach.HSM.lin 1 n2q_31 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e32 : CK 2969 n2st_31 n2q_31 = CK 2968 n2st_32 n2q_32.
Proof. pose proof n2pc32 as H0. unfold n2r_32 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2968 2969 None n2st_31 n2q_31 n2st_32 hz2 n2ln32 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_31) with n2q_32 in H. exact H. Qed.
Definition n2r_33 : cres := CK 2968 n2st_32 (StartupHSMach.HSM.cutl HZ 1 n2q_32).
Local Strategy expand [n2r_33].
Definition n2st_33 : acs := StartupHSMach.HSM.hole_st n2r_33 n2st_32.
Local Strategy expand [n2st_33].
Definition n2q_33 : plan := StartupHSMach.HSM.rest 1 n2q_32.
Local Strategy expand [n2q_33].
Lemma n2pc33 : n2r_33 = CErr 4 (PHandoff HZ) n2st_33.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_33)). Qed.
Lemma n2ln33 : StartupHSMach.HSM.lin 1 n2q_32 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e33 : CK 2968 n2st_32 n2q_32 = CK 2967 n2st_33 n2q_33.
Proof. pose proof n2pc33 as H0. unfold n2r_33 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2967 2968 None n2st_32 n2q_32 n2st_33 hz2 n2ln33 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_32) with n2q_33 in H. exact H. Qed.
Definition n2r_34 : cres := CK 2967 n2st_33 (StartupHSMach.HSM.cutl HZ 1 n2q_33).
Local Strategy expand [n2r_34].
Definition n2st_34 : acs := StartupHSMach.HSM.hole_st n2r_34 n2st_33.
Local Strategy expand [n2st_34].
Definition n2q_34 : plan := StartupHSMach.HSM.rest 1 n2q_33.
Local Strategy expand [n2q_34].
Lemma n2pc34 : n2r_34 = CErr 4 (PHandoff HZ) n2st_34.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_34)). Qed.
Lemma n2ln34 : StartupHSMach.HSM.lin 1 n2q_33 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e34 : CK 2967 n2st_33 n2q_33 = CK 2966 n2st_34 n2q_34.
Proof. pose proof n2pc34 as H0. unfold n2r_34 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2966 2967 None n2st_33 n2q_33 n2st_34 hz2 n2ln34 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_33) with n2q_34 in H. exact H. Qed.
Definition n2r_35 : cres := CK 2966 n2st_34 (StartupHSMach.HSM.cutl HZ 1 n2q_34).
Local Strategy expand [n2r_35].
Definition n2st_35 : acs := StartupHSMach.HSM.hole_st n2r_35 n2st_34.
Local Strategy expand [n2st_35].
Definition n2q_35 : plan := StartupHSMach.HSM.rest 1 n2q_34.
Local Strategy expand [n2q_35].
Lemma n2pc35 : n2r_35 = CErr 4 (PHandoff HZ) n2st_35.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_35)). Qed.
Lemma n2ln35 : StartupHSMach.HSM.lin 1 n2q_34 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e35 : CK 2966 n2st_34 n2q_34 = CK 2965 n2st_35 n2q_35.
Proof. pose proof n2pc35 as H0. unfold n2r_35 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2965 2966 None n2st_34 n2q_34 n2st_35 hz2 n2ln35 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_34) with n2q_35 in H. exact H. Qed.
Definition n2r_36 : cres := CK 2965 n2st_35 (StartupHSMach.HSM.cutl HZ 1 n2q_35).
Local Strategy expand [n2r_36].
Definition n2st_36 : acs := StartupHSMach.HSM.hole_st n2r_36 n2st_35.
Local Strategy expand [n2st_36].
Definition n2q_36 : plan := StartupHSMach.HSM.rest 1 n2q_35.
Local Strategy expand [n2q_36].
Lemma n2pc36 : n2r_36 = CErr 4 (PHandoff HZ) n2st_36.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_36)). Qed.
Lemma n2ln36 : StartupHSMach.HSM.lin 1 n2q_35 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e36 : CK 2965 n2st_35 n2q_35 = CK 2964 n2st_36 n2q_36.
Proof. pose proof n2pc36 as H0. unfold n2r_36 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2964 2965 None n2st_35 n2q_35 n2st_36 hz2 n2ln36 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_35) with n2q_36 in H. exact H. Qed.
Definition n2r_37 : cres := CK 2964 n2st_36 (StartupHSMach.HSM.cutl HZ 1 n2q_36).
Local Strategy expand [n2r_37].
Definition n2st_37 : acs := StartupHSMach.HSM.hole_st n2r_37 n2st_36.
Local Strategy expand [n2st_37].
Definition n2q_37 : plan := StartupHSMach.HSM.rest 1 n2q_36.
Local Strategy expand [n2q_37].
Lemma n2pc37 : n2r_37 = CErr 4 (PHandoff HZ) n2st_37.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_37)). Qed.
Lemma n2ln37 : StartupHSMach.HSM.lin 1 n2q_36 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e37 : CK 2964 n2st_36 n2q_36 = CK 2963 n2st_37 n2q_37.
Proof. pose proof n2pc37 as H0. unfold n2r_37 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2963 2964 None n2st_36 n2q_36 n2st_37 hz2 n2ln37 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_36) with n2q_37 in H. exact H. Qed.
Definition n2r_38 : cres := CK 2963 n2st_37 (StartupHSMach.HSM.cutl HZ 1 n2q_37).
Local Strategy expand [n2r_38].
Definition n2st_38 : acs := StartupHSMach.HSM.hole_st n2r_38 n2st_37.
Local Strategy expand [n2st_38].
Definition n2q_38 : plan := StartupHSMach.HSM.rest 1 n2q_37.
Local Strategy expand [n2q_38].
Lemma n2pc38 : n2r_38 = CErr 4 (PHandoff HZ) n2st_38.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_38)). Qed.
Lemma n2ln38 : StartupHSMach.HSM.lin 1 n2q_37 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e38 : CK 2963 n2st_37 n2q_37 = CK 2962 n2st_38 n2q_38.
Proof. pose proof n2pc38 as H0. unfold n2r_38 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2962 2963 None n2st_37 n2q_37 n2st_38 hz2 n2ln38 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_37) with n2q_38 in H. exact H. Qed.
Definition n2bc_39 := StartupHSRunCut.RCUT.rcut_bc n2st_38.
Local Strategy expand [n2bc_39].
Definition n2kx_39 := StartupHSRunCut.RCUT.rcut_kx n2st_38.
Local Strategy expand [n2kx_39].
Definition n2l_39_1 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_39 n2kx_39 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_38 ++ STOPS ASAN) 400 (StartupHSRunCut.RCUT.rcut_start n2st_38).
Local Strategy expand [n2l_39_1].
Lemma n2w39_1 : AsanStartupCertNCm.NCM.warm_rcl n2l_39_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_39_2 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_39 n2kx_39 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_38 ++ STOPS ASAN) 400 n2l_39_1.
Local Strategy expand [n2l_39_2].
Lemma n2w39_2 : AsanStartupCertNCm.NCM.warm_rcl n2l_39_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_39_3 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_39 n2kx_39 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_38 ++ STOPS ASAN) 400 n2l_39_2.
Local Strategy expand [n2l_39_3].
Lemma n2w39_3 : AsanStartupCertNCm.NCM.warm_rcl n2l_39_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_39_4 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_39 n2kx_39 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_38 ++ STOPS ASAN) 400 n2l_39_3.
Local Strategy expand [n2l_39_4].
Lemma n2w39_4 : AsanStartupCertNCm.NCM.warm_rcl n2l_39_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_39_5 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_39 n2kx_39 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_38 ++ STOPS ASAN) 400 n2l_39_4.
Local Strategy expand [n2l_39_5].
Lemma n2w39_5 : AsanStartupCertNCm.NCM.warm_rcl n2l_39_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_39_6 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_39 n2kx_39 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_38 ++ STOPS ASAN) 400 n2l_39_5.
Local Strategy expand [n2l_39_6].
Lemma n2w39_6 : AsanStartupCertNCm.NCM.warm_rcl n2l_39_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_39_7 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_39 n2kx_39 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_38 ++ STOPS ASAN) 400 n2l_39_6.
Local Strategy expand [n2l_39_7].
Lemma n2w39_7 : AsanStartupCertNCm.NCM.warm_rcl n2l_39_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2fs_39 : sym_state := StartupHSRunCut.RCUT.rcut_fin ASEGS n2bc_39 n2kx_39 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_38 ++ STOPS ASAN) (BF - (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat) n2l_39_7.
Local Strategy expand [n2fs_39].
Lemma n2wf39 : StartupHSMach.HSM.warm_ss n2fs_39 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2lg_39 : list sentry := StartupHSMach.HSM.cl_log n2fs_39.
Local Strategy expand [n2lg_39].
Lemma n2wg39 : StartupHSMach.HSM.warm_list n2lg_39 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_39_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [n2xc_39_8].
Definition n2xc_39_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_39 (StartupHSMach.HSM.win n2lg_39 7 8 (length n2lg_39)) n2xc_39_8.
Local Strategy expand [n2xc_39_7].
Lemma n2wx39_7 : StartupHSMach.HSM.warm_pair n2xc_39_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_39_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_39 (StartupHSMach.HSM.win n2lg_39 6 8 (length n2lg_39)) n2xc_39_7.
Local Strategy expand [n2xc_39_6].
Lemma n2wx39_6 : StartupHSMach.HSM.warm_pair n2xc_39_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_39_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_39 (StartupHSMach.HSM.win n2lg_39 5 8 (length n2lg_39)) n2xc_39_6.
Local Strategy expand [n2xc_39_5].
Lemma n2wx39_5 : StartupHSMach.HSM.warm_pair n2xc_39_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_39_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_39 (StartupHSMach.HSM.win n2lg_39 4 8 (length n2lg_39)) n2xc_39_5.
Local Strategy expand [n2xc_39_4].
Lemma n2wx39_4 : StartupHSMach.HSM.warm_pair n2xc_39_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_39_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_39 (StartupHSMach.HSM.win n2lg_39 3 8 (length n2lg_39)) n2xc_39_4.
Local Strategy expand [n2xc_39_3].
Lemma n2wx39_3 : StartupHSMach.HSM.warm_pair n2xc_39_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_39_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_39 (StartupHSMach.HSM.win n2lg_39 2 8 (length n2lg_39)) n2xc_39_3.
Local Strategy expand [n2xc_39_2].
Lemma n2wx39_2 : StartupHSMach.HSM.warm_pair n2xc_39_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_39_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_39 (StartupHSMach.HSM.win n2lg_39 1 8 (length n2lg_39)) n2xc_39_2.
Local Strategy expand [n2xc_39_1].
Lemma n2wx39_1 : StartupHSMach.HSM.warm_pair n2xc_39_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_39_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_39 (StartupHSMach.HSM.win n2lg_39 0 8 (length n2lg_39)) n2xc_39_1.
Local Strategy expand [n2xc_39_0].
Lemma n2wx39_0 : StartupHSMach.HSM.warm_pair n2xc_39_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2xE39 : AxSymExec3B.AX2B.mk_stxs n2bc_39 n2lg_39 AxSymExec3B.AX2B.nt_empty = n2xc_39_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win n2bc_39 n2lg_39 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition n2sc_39 := StartupHSMach.HSM.cl_scan n2bc_39 n2fs_39 n2xc_39_0.
Local Strategy expand [n2sc_39].
Lemma n2ws39 : StartupHSMach.HSM.warm_pair n2sc_39 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2gl_39 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_39)) (fst n2xc_39_0).
Local Strategy expand [n2gl_39].
Lemma n2wl39 : AsanStartupCertN2k.N2K.warm_pt n2gl_39 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_39_0 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_39 (fst n2xc_39_0) n2gl_39 (StartupHSMach.HSM.win (s_know n2fs_39) 0 32 (length (s_know n2fs_39))) (StartupHSMach.HSM.win (fst (fst n2sc_39)) 0 32 (length (s_know n2fs_39))).
Local Strategy expand [n2en_39_0].
Lemma n2we39_0 : StartupHSMach.HSM.warm_list n2en_39_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_39_1 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_39 (fst n2xc_39_0) n2gl_39 (StartupHSMach.HSM.win (s_know n2fs_39) 1 32 (length (s_know n2fs_39))) (StartupHSMach.HSM.win (fst (fst n2sc_39)) 1 32 (length (s_know n2fs_39))).
Local Strategy expand [n2en_39_1].
Lemma n2we39_1 : StartupHSMach.HSM.warm_list n2en_39_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_39_2 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_39 (fst n2xc_39_0) n2gl_39 (StartupHSMach.HSM.win (s_know n2fs_39) 2 32 (length (s_know n2fs_39))) (StartupHSMach.HSM.win (fst (fst n2sc_39)) 2 32 (length (s_know n2fs_39))).
Local Strategy expand [n2en_39_2].
Lemma n2we39_2 : StartupHSMach.HSM.warm_list n2en_39_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_39_3 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_39 (fst n2xc_39_0) n2gl_39 (StartupHSMach.HSM.win (s_know n2fs_39) 3 32 (length (s_know n2fs_39))) (StartupHSMach.HSM.win (fst (fst n2sc_39)) 3 32 (length (s_know n2fs_39))).
Local Strategy expand [n2en_39_3].
Lemma n2we39_3 : StartupHSMach.HSM.warm_list n2en_39_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_39_4 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_39 (fst n2xc_39_0) n2gl_39 (StartupHSMach.HSM.win (s_know n2fs_39) 4 32 (length (s_know n2fs_39))) (StartupHSMach.HSM.win (fst (fst n2sc_39)) 4 32 (length (s_know n2fs_39))).
Local Strategy expand [n2en_39_4].
Lemma n2we39_4 : StartupHSMach.HSM.warm_list n2en_39_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_39_5 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_39 (fst n2xc_39_0) n2gl_39 (StartupHSMach.HSM.win (s_know n2fs_39) 5 32 (length (s_know n2fs_39))) (StartupHSMach.HSM.win (fst (fst n2sc_39)) 5 32 (length (s_know n2fs_39))).
Local Strategy expand [n2en_39_5].
Lemma n2we39_5 : StartupHSMach.HSM.warm_list n2en_39_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_39_6 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_39 (fst n2xc_39_0) n2gl_39 (StartupHSMach.HSM.win (s_know n2fs_39) 6 32 (length (s_know n2fs_39))) (StartupHSMach.HSM.win (fst (fst n2sc_39)) 6 32 (length (s_know n2fs_39))).
Local Strategy expand [n2en_39_6].
Lemma n2we39_6 : StartupHSMach.HSM.warm_list n2en_39_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_39_7 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_39 (fst n2xc_39_0) n2gl_39 (StartupHSMach.HSM.win (s_know n2fs_39) 7 32 (length (s_know n2fs_39))) (StartupHSMach.HSM.win (fst (fst n2sc_39)) 7 32 (length (s_know n2fs_39))).
Local Strategy expand [n2en_39_7].
Lemma n2we39_7 : StartupHSMach.HSM.warm_list n2en_39_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_39_8 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_39 (fst n2xc_39_0) n2gl_39 (StartupHSMach.HSM.win (s_know n2fs_39) 8 32 (length (s_know n2fs_39))) (StartupHSMach.HSM.win (fst (fst n2sc_39)) 8 32 (length (s_know n2fs_39))).
Local Strategy expand [n2en_39_8].
Lemma n2we39_8 : StartupHSMach.HSM.warm_list n2en_39_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_39_9 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_39 (fst n2xc_39_0) n2gl_39 (StartupHSMach.HSM.win (s_know n2fs_39) 9 32 (length (s_know n2fs_39))) (StartupHSMach.HSM.win (fst (fst n2sc_39)) 9 32 (length (s_know n2fs_39))).
Local Strategy expand [n2en_39_9].
Lemma n2we39_9 : StartupHSMach.HSM.warm_list n2en_39_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_39_10 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_39 (fst n2xc_39_0) n2gl_39 (StartupHSMach.HSM.win (s_know n2fs_39) 10 32 (length (s_know n2fs_39))) (StartupHSMach.HSM.win (fst (fst n2sc_39)) 10 32 (length (s_know n2fs_39))).
Local Strategy expand [n2en_39_10].
Lemma n2we39_10 : StartupHSMach.HSM.warm_list n2en_39_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_39_11 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_39 (fst n2xc_39_0) n2gl_39 (StartupHSMach.HSM.win (s_know n2fs_39) 11 32 (length (s_know n2fs_39))) (StartupHSMach.HSM.win (fst (fst n2sc_39)) 11 32 (length (s_know n2fs_39))).
Local Strategy expand [n2en_39_11].
Lemma n2we39_11 : StartupHSMach.HSM.warm_list n2en_39_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_39_12 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_39 (fst n2xc_39_0) n2gl_39 (StartupHSMach.HSM.win (s_know n2fs_39) 12 32 (length (s_know n2fs_39))) (StartupHSMach.HSM.win (fst (fst n2sc_39)) 12 32 (length (s_know n2fs_39))).
Local Strategy expand [n2en_39_12].
Lemma n2we39_12 : StartupHSMach.HSM.warm_list n2en_39_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_39_13 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_39 (fst n2xc_39_0) n2gl_39 (StartupHSMach.HSM.win (s_know n2fs_39) 13 32 (length (s_know n2fs_39))) (StartupHSMach.HSM.win (fst (fst n2sc_39)) 13 32 (length (s_know n2fs_39))).
Local Strategy expand [n2en_39_13].
Lemma n2we39_13 : StartupHSMach.HSM.warm_list n2en_39_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_39_14 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_39 (fst n2xc_39_0) n2gl_39 (StartupHSMach.HSM.win (s_know n2fs_39) 14 32 (length (s_know n2fs_39))) (StartupHSMach.HSM.win (fst (fst n2sc_39)) 14 32 (length (s_know n2fs_39))).
Local Strategy expand [n2en_39_14].
Lemma n2we39_14 : StartupHSMach.HSM.warm_list n2en_39_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_39_15 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_39 (fst n2xc_39_0) n2gl_39 (StartupHSMach.HSM.win (s_know n2fs_39) 15 32 (length (s_know n2fs_39))) (StartupHSMach.HSM.win (fst (fst n2sc_39)) 15 32 (length (s_know n2fs_39))).
Local Strategy expand [n2en_39_15].
Lemma n2we39_15 : StartupHSMach.HSM.warm_list n2en_39_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_39_16 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_39 (fst n2xc_39_0) n2gl_39 (StartupHSMach.HSM.win (s_know n2fs_39) 16 32 (length (s_know n2fs_39))) (StartupHSMach.HSM.win (fst (fst n2sc_39)) 16 32 (length (s_know n2fs_39))).
Local Strategy expand [n2en_39_16].
Lemma n2we39_16 : StartupHSMach.HSM.warm_list n2en_39_16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_39_17 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_39 (fst n2xc_39_0) n2gl_39 (StartupHSMach.HSM.win (s_know n2fs_39) 17 32 (length (s_know n2fs_39))) (StartupHSMach.HSM.win (fst (fst n2sc_39)) 17 32 (length (s_know n2fs_39))).
Local Strategy expand [n2en_39_17].
Lemma n2we39_17 : StartupHSMach.HSM.warm_list n2en_39_17 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_39_18 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_39 (fst n2xc_39_0) n2gl_39 (StartupHSMach.HSM.win (s_know n2fs_39) 18 32 (length (s_know n2fs_39))) (StartupHSMach.HSM.win (fst (fst n2sc_39)) 18 32 (length (s_know n2fs_39))).
Local Strategy expand [n2en_39_18].
Lemma n2we39_18 : StartupHSMach.HSM.warm_list n2en_39_18 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_39_19 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_39 (fst n2xc_39_0) n2gl_39 (StartupHSMach.HSM.win (s_know n2fs_39) 19 32 (length (s_know n2fs_39))) (StartupHSMach.HSM.win (fst (fst n2sc_39)) 19 32 (length (s_know n2fs_39))).
Local Strategy expand [n2en_39_19].
Lemma n2we39_19 : StartupHSMach.HSM.warm_list n2en_39_19 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_39_20 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_39 (fst n2xc_39_0) n2gl_39 (StartupHSMach.HSM.win (s_know n2fs_39) 20 32 (length (s_know n2fs_39))) (StartupHSMach.HSM.win (fst (fst n2sc_39)) 20 32 (length (s_know n2fs_39))).
Local Strategy expand [n2en_39_20].
Lemma n2we39_20 : StartupHSMach.HSM.warm_list n2en_39_20 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_39_21 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_39 (fst n2xc_39_0) n2gl_39 (StartupHSMach.HSM.win (s_know n2fs_39) 21 32 (length (s_know n2fs_39))) (StartupHSMach.HSM.win (fst (fst n2sc_39)) 21 32 (length (s_know n2fs_39))).
Local Strategy expand [n2en_39_21].
Lemma n2we39_21 : StartupHSMach.HSM.warm_list n2en_39_21 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_39_22 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_39 (fst n2xc_39_0) n2gl_39 (StartupHSMach.HSM.win (s_know n2fs_39) 22 32 (length (s_know n2fs_39))) (StartupHSMach.HSM.win (fst (fst n2sc_39)) 22 32 (length (s_know n2fs_39))).
Local Strategy expand [n2en_39_22].
Lemma n2we39_22 : StartupHSMach.HSM.warm_list n2en_39_22 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_39_23 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_39 (fst n2xc_39_0) n2gl_39 (StartupHSMach.HSM.win (s_know n2fs_39) 23 32 (length (s_know n2fs_39))) (StartupHSMach.HSM.win (fst (fst n2sc_39)) 23 32 (length (s_know n2fs_39))).
Local Strategy expand [n2en_39_23].
Lemma n2we39_23 : StartupHSMach.HSM.warm_list n2en_39_23 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_39_24 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_39 (fst n2xc_39_0) n2gl_39 (StartupHSMach.HSM.win (s_know n2fs_39) 24 32 (length (s_know n2fs_39))) (StartupHSMach.HSM.win (fst (fst n2sc_39)) 24 32 (length (s_know n2fs_39))).
Local Strategy expand [n2en_39_24].
Lemma n2we39_24 : StartupHSMach.HSM.warm_list n2en_39_24 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_39_25 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_39 (fst n2xc_39_0) n2gl_39 (StartupHSMach.HSM.win (s_know n2fs_39) 25 32 (length (s_know n2fs_39))) (StartupHSMach.HSM.win (fst (fst n2sc_39)) 25 32 (length (s_know n2fs_39))).
Local Strategy expand [n2en_39_25].
Lemma n2we39_25 : StartupHSMach.HSM.warm_list n2en_39_25 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_39_26 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_39 (fst n2xc_39_0) n2gl_39 (StartupHSMach.HSM.win (s_know n2fs_39) 26 32 (length (s_know n2fs_39))) (StartupHSMach.HSM.win (fst (fst n2sc_39)) 26 32 (length (s_know n2fs_39))).
Local Strategy expand [n2en_39_26].
Lemma n2we39_26 : StartupHSMach.HSM.warm_list n2en_39_26 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_39_27 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_39 (fst n2xc_39_0) n2gl_39 (StartupHSMach.HSM.win (s_know n2fs_39) 27 32 (length (s_know n2fs_39))) (StartupHSMach.HSM.win (fst (fst n2sc_39)) 27 32 (length (s_know n2fs_39))).
Local Strategy expand [n2en_39_27].
Lemma n2we39_27 : StartupHSMach.HSM.warm_list n2en_39_27 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_39_28 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_39 (fst n2xc_39_0) n2gl_39 (StartupHSMach.HSM.win (s_know n2fs_39) 28 32 (length (s_know n2fs_39))) (StartupHSMach.HSM.win (fst (fst n2sc_39)) 28 32 (length (s_know n2fs_39))).
Local Strategy expand [n2en_39_28].
Lemma n2we39_28 : StartupHSMach.HSM.warm_list n2en_39_28 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_39_29 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_39 (fst n2xc_39_0) n2gl_39 (StartupHSMach.HSM.win (s_know n2fs_39) 29 32 (length (s_know n2fs_39))) (StartupHSMach.HSM.win (fst (fst n2sc_39)) 29 32 (length (s_know n2fs_39))).
Local Strategy expand [n2en_39_29].
Lemma n2we39_29 : StartupHSMach.HSM.warm_list n2en_39_29 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_39_30 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_39 (fst n2xc_39_0) n2gl_39 (StartupHSMach.HSM.win (s_know n2fs_39) 30 32 (length (s_know n2fs_39))) (StartupHSMach.HSM.win (fst (fst n2sc_39)) 30 32 (length (s_know n2fs_39))).
Local Strategy expand [n2en_39_30].
Lemma n2we39_30 : StartupHSMach.HSM.warm_list n2en_39_30 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_39_31 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_39 (fst n2xc_39_0) n2gl_39 (StartupHSMach.HSM.win (s_know n2fs_39) 31 32 (length (s_know n2fs_39))) (StartupHSMach.HSM.win (fst (fst n2sc_39)) 31 32 (length (s_know n2fs_39))).
Local Strategy expand [n2en_39_31].
Lemma n2we39_31 : StartupHSMach.HSM.warm_list n2en_39_31 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_39 : list kentry := concat [n2en_39_0; n2en_39_1; n2en_39_2; n2en_39_3; n2en_39_4; n2en_39_5; n2en_39_6; n2en_39_7; n2en_39_8; n2en_39_9; n2en_39_10; n2en_39_11; n2en_39_12; n2en_39_13; n2en_39_14; n2en_39_15; n2en_39_16; n2en_39_17; n2en_39_18; n2en_39_19; n2en_39_20; n2en_39_21; n2en_39_22; n2en_39_23; n2en_39_24; n2en_39_25; n2en_39_26; n2en_39_27; n2en_39_28; n2en_39_29; n2en_39_30; n2en_39_31].
Local Strategy expand [n2en_39].
Lemma n2eE39 : AxSymExec3B.AX2B.entriesG n2bc_39 (fst n2xc_39_0) n2gl_39 (s_know n2fs_39) (fst (fst n2sc_39)) = n2en_39.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win n2bc_39 (fst n2xc_39_0) n2gl_39 (s_know n2fs_39) (fst (fst n2sc_39)) 32 eq_refl). reflexivity. Qed.
Definition n2st_39 : acs := StartupHSMach.HSM.cl_mk NX0 n2st_38 n2fs_39 (StartupHSMach.HSM.cl_kn n2fs_39 n2lg_39 (StartupHSMach.HSM.cl_sp n2bc_39 n2xc_39_0) n2en_39).
Local Strategy expand [n2st_39].
Lemma n2wt39 : StartupHSMach.HSM.warm_acs n2st_39 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2q_39 : plan := StartupHSMach.HSM.rest 1 n2q_38.
Local Strategy expand [n2q_39].
Lemma n2gE39 : StartupHSMach.HSM.cl_log n2fs_39 = n2lg_39.
Proof. exact eq_refl. Qed.
Lemma n2xF39 : StartupHSMach.HSM.cl_stx n2bc_39 n2lg_39 = n2xc_39_0.
Proof. exact n2xE39. Qed.
Lemma n2sE39 : StartupHSMach.HSM.cl_scan n2bc_39 n2fs_39 n2xc_39_0 = n2sc_39.
Proof. exact eq_refl. Qed.
Lemma n2lE39 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_39)) (fst n2xc_39_0) = n2gl_39.
Proof. exact eq_refl. Qed.
Lemma n2eF39 : StartupHSMach.HSM.cl_en n2bc_39 n2fs_39 n2xc_39_0 (StartupHSMach.HSM.cl_scan n2bc_39 n2fs_39 n2xc_39_0) = n2en_39.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite n2sE39. rewrite n2lE39. exact n2eE39. Qed.
Lemma n2cc39 : StartupHSRunCut.RCUT.rcut_close NX0 n2bc_39 n2st_38 n2fs_39 = Some n2st_39.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts NX0 n2bc_39 n2st_38 n2fs_39). rewrite n2gE39. rewrite n2xF39. rewrite n2eF39. exact eq_refl. Qed.
Lemma n2ra39 : StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_39 n2kx_39 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_38 ++ STOPS ASAN) (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat (StartupHSRunCut.RCUT.rcut_start n2st_38) = n2l_39_7.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_39_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_39_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_39_3; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_39_4; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_39_5; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_39_6; reflexivity|]. unfold n2l_39_7; reflexivity. Qed.
Lemma n2bk39 : StartupHSRunCut.RCUT.rcut_bc n2st_38 = n2bc_39.
Proof. unfold n2bc_39. reflexivity. Qed.
Lemma n2kk39 : StartupHSRunCut.RCUT.rcut_kx n2st_38 = n2kx_39.
Proof. unfold n2kx_39. reflexivity. Qed.
Lemma n2qr39 : n2q_38 = PRun (AsanStartupCertNCm.NCM.pr_stops n2q_38) (AsanStartupCertNCm.NCM.pr_k n2q_38).
Proof. vm_cast_no_check (@eq_refl plan n2q_38). Qed.
Lemma n2fk39 : fresh_ok NX0 n2st_38 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2lq39 : Nat.leb (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e39 : CK 2962 n2st_38 n2q_38 = CK 2961 n2st_39 n2q_39.
Proof. pose proof n2cc39 as H0. unfold n2fs_39 in H0. refine (eq_trans (f_equal (fun p => CK 2962 n2st_38 p) n2qr39) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2961 n2st_38 (AsanStartupCertNCm.NCM.pr_stops n2q_38) (AsanStartupCertNCm.NCM.pr_k n2q_38) (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat n2bc_39 n2kx_39 n2l_39_7 n2st_39 n2bk39 n2kk39 n2fk39 n2lq39 n2ra39 H0) as H. change (AsanStartupCertNCm.NCM.pr_k n2q_38) with n2q_39 in H. exact H. Qed.
Definition n2bc_40 := StartupHSRunCut.RCUT.rcut_bc n2st_39.
Local Strategy expand [n2bc_40].
Definition n2kx_40 := StartupHSRunCut.RCUT.rcut_kx n2st_39.
Local Strategy expand [n2kx_40].
Definition n2l_40_1 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_40 n2kx_40 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_39 ++ STOPS ASAN) 400 (StartupHSRunCut.RCUT.rcut_start n2st_39).
Local Strategy expand [n2l_40_1].
Lemma n2w40_1 : AsanStartupCertNCm.NCM.warm_rcl n2l_40_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_40_2 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_40 n2kx_40 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_39 ++ STOPS ASAN) 400 n2l_40_1.
Local Strategy expand [n2l_40_2].
Lemma n2w40_2 : AsanStartupCertNCm.NCM.warm_rcl n2l_40_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_40_3 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_40 n2kx_40 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_39 ++ STOPS ASAN) 400 n2l_40_2.
Local Strategy expand [n2l_40_3].
Lemma n2w40_3 : AsanStartupCertNCm.NCM.warm_rcl n2l_40_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_40_4 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_40 n2kx_40 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_39 ++ STOPS ASAN) 400 n2l_40_3.
Local Strategy expand [n2l_40_4].
Lemma n2w40_4 : AsanStartupCertNCm.NCM.warm_rcl n2l_40_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_40_5 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_40 n2kx_40 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_39 ++ STOPS ASAN) 400 n2l_40_4.
Local Strategy expand [n2l_40_5].
Lemma n2w40_5 : AsanStartupCertNCm.NCM.warm_rcl n2l_40_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_40_6 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_40 n2kx_40 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_39 ++ STOPS ASAN) 400 n2l_40_5.
Local Strategy expand [n2l_40_6].
Lemma n2w40_6 : AsanStartupCertNCm.NCM.warm_rcl n2l_40_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_40_7 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_40 n2kx_40 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_39 ++ STOPS ASAN) 400 n2l_40_6.
Local Strategy expand [n2l_40_7].
Lemma n2w40_7 : AsanStartupCertNCm.NCM.warm_rcl n2l_40_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2fs_40 : sym_state := StartupHSRunCut.RCUT.rcut_fin ASEGS n2bc_40 n2kx_40 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_39 ++ STOPS ASAN) (BF - (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat) n2l_40_7.
Local Strategy expand [n2fs_40].
Lemma n2wf40 : StartupHSMach.HSM.warm_ss n2fs_40 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2lg_40 : list sentry := StartupHSMach.HSM.cl_log n2fs_40.
Local Strategy expand [n2lg_40].
Lemma n2wg40 : StartupHSMach.HSM.warm_list n2lg_40 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_40_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [n2xc_40_8].
Definition n2xc_40_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_40 (StartupHSMach.HSM.win n2lg_40 7 8 (length n2lg_40)) n2xc_40_8.
Local Strategy expand [n2xc_40_7].
Lemma n2wx40_7 : StartupHSMach.HSM.warm_pair n2xc_40_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_40_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_40 (StartupHSMach.HSM.win n2lg_40 6 8 (length n2lg_40)) n2xc_40_7.
Local Strategy expand [n2xc_40_6].
Lemma n2wx40_6 : StartupHSMach.HSM.warm_pair n2xc_40_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_40_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_40 (StartupHSMach.HSM.win n2lg_40 5 8 (length n2lg_40)) n2xc_40_6.
Local Strategy expand [n2xc_40_5].
Lemma n2wx40_5 : StartupHSMach.HSM.warm_pair n2xc_40_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_40_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_40 (StartupHSMach.HSM.win n2lg_40 4 8 (length n2lg_40)) n2xc_40_5.
Local Strategy expand [n2xc_40_4].
Lemma n2wx40_4 : StartupHSMach.HSM.warm_pair n2xc_40_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_40_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_40 (StartupHSMach.HSM.win n2lg_40 3 8 (length n2lg_40)) n2xc_40_4.
Local Strategy expand [n2xc_40_3].
Lemma n2wx40_3 : StartupHSMach.HSM.warm_pair n2xc_40_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_40_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_40 (StartupHSMach.HSM.win n2lg_40 2 8 (length n2lg_40)) n2xc_40_3.
Local Strategy expand [n2xc_40_2].
Lemma n2wx40_2 : StartupHSMach.HSM.warm_pair n2xc_40_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_40_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_40 (StartupHSMach.HSM.win n2lg_40 1 8 (length n2lg_40)) n2xc_40_2.
Local Strategy expand [n2xc_40_1].
Lemma n2wx40_1 : StartupHSMach.HSM.warm_pair n2xc_40_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_40_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_40 (StartupHSMach.HSM.win n2lg_40 0 8 (length n2lg_40)) n2xc_40_1.
Local Strategy expand [n2xc_40_0].
Lemma n2wx40_0 : StartupHSMach.HSM.warm_pair n2xc_40_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2xE40 : AxSymExec3B.AX2B.mk_stxs n2bc_40 n2lg_40 AxSymExec3B.AX2B.nt_empty = n2xc_40_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win n2bc_40 n2lg_40 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition n2sc_40 := StartupHSMach.HSM.cl_scan n2bc_40 n2fs_40 n2xc_40_0.
Local Strategy expand [n2sc_40].
Lemma n2ws40 : StartupHSMach.HSM.warm_pair n2sc_40 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2gl_40 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_40)) (fst n2xc_40_0).
Local Strategy expand [n2gl_40].
Lemma n2wl40 : AsanStartupCertN2k.N2K.warm_pt n2gl_40 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_40_0 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_40 (fst n2xc_40_0) n2gl_40 (StartupHSMach.HSM.win (s_know n2fs_40) 0 32 (length (s_know n2fs_40))) (StartupHSMach.HSM.win (fst (fst n2sc_40)) 0 32 (length (s_know n2fs_40))).
Local Strategy expand [n2en_40_0].
Lemma n2we40_0 : StartupHSMach.HSM.warm_list n2en_40_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_40_1 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_40 (fst n2xc_40_0) n2gl_40 (StartupHSMach.HSM.win (s_know n2fs_40) 1 32 (length (s_know n2fs_40))) (StartupHSMach.HSM.win (fst (fst n2sc_40)) 1 32 (length (s_know n2fs_40))).
Local Strategy expand [n2en_40_1].
Lemma n2we40_1 : StartupHSMach.HSM.warm_list n2en_40_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_40_2 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_40 (fst n2xc_40_0) n2gl_40 (StartupHSMach.HSM.win (s_know n2fs_40) 2 32 (length (s_know n2fs_40))) (StartupHSMach.HSM.win (fst (fst n2sc_40)) 2 32 (length (s_know n2fs_40))).
Local Strategy expand [n2en_40_2].
Lemma n2we40_2 : StartupHSMach.HSM.warm_list n2en_40_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_40_3 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_40 (fst n2xc_40_0) n2gl_40 (StartupHSMach.HSM.win (s_know n2fs_40) 3 32 (length (s_know n2fs_40))) (StartupHSMach.HSM.win (fst (fst n2sc_40)) 3 32 (length (s_know n2fs_40))).
Local Strategy expand [n2en_40_3].
Lemma n2we40_3 : StartupHSMach.HSM.warm_list n2en_40_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_40_4 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_40 (fst n2xc_40_0) n2gl_40 (StartupHSMach.HSM.win (s_know n2fs_40) 4 32 (length (s_know n2fs_40))) (StartupHSMach.HSM.win (fst (fst n2sc_40)) 4 32 (length (s_know n2fs_40))).
Local Strategy expand [n2en_40_4].
Lemma n2we40_4 : StartupHSMach.HSM.warm_list n2en_40_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_40_5 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_40 (fst n2xc_40_0) n2gl_40 (StartupHSMach.HSM.win (s_know n2fs_40) 5 32 (length (s_know n2fs_40))) (StartupHSMach.HSM.win (fst (fst n2sc_40)) 5 32 (length (s_know n2fs_40))).
Local Strategy expand [n2en_40_5].
Lemma n2we40_5 : StartupHSMach.HSM.warm_list n2en_40_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_40_6 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_40 (fst n2xc_40_0) n2gl_40 (StartupHSMach.HSM.win (s_know n2fs_40) 6 32 (length (s_know n2fs_40))) (StartupHSMach.HSM.win (fst (fst n2sc_40)) 6 32 (length (s_know n2fs_40))).
Local Strategy expand [n2en_40_6].
Lemma n2we40_6 : StartupHSMach.HSM.warm_list n2en_40_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_40_7 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_40 (fst n2xc_40_0) n2gl_40 (StartupHSMach.HSM.win (s_know n2fs_40) 7 32 (length (s_know n2fs_40))) (StartupHSMach.HSM.win (fst (fst n2sc_40)) 7 32 (length (s_know n2fs_40))).
Local Strategy expand [n2en_40_7].
Lemma n2we40_7 : StartupHSMach.HSM.warm_list n2en_40_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_40_8 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_40 (fst n2xc_40_0) n2gl_40 (StartupHSMach.HSM.win (s_know n2fs_40) 8 32 (length (s_know n2fs_40))) (StartupHSMach.HSM.win (fst (fst n2sc_40)) 8 32 (length (s_know n2fs_40))).
Local Strategy expand [n2en_40_8].
Lemma n2we40_8 : StartupHSMach.HSM.warm_list n2en_40_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_40_9 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_40 (fst n2xc_40_0) n2gl_40 (StartupHSMach.HSM.win (s_know n2fs_40) 9 32 (length (s_know n2fs_40))) (StartupHSMach.HSM.win (fst (fst n2sc_40)) 9 32 (length (s_know n2fs_40))).
Local Strategy expand [n2en_40_9].
Lemma n2we40_9 : StartupHSMach.HSM.warm_list n2en_40_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_40_10 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_40 (fst n2xc_40_0) n2gl_40 (StartupHSMach.HSM.win (s_know n2fs_40) 10 32 (length (s_know n2fs_40))) (StartupHSMach.HSM.win (fst (fst n2sc_40)) 10 32 (length (s_know n2fs_40))).
Local Strategy expand [n2en_40_10].
Lemma n2we40_10 : StartupHSMach.HSM.warm_list n2en_40_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_40_11 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_40 (fst n2xc_40_0) n2gl_40 (StartupHSMach.HSM.win (s_know n2fs_40) 11 32 (length (s_know n2fs_40))) (StartupHSMach.HSM.win (fst (fst n2sc_40)) 11 32 (length (s_know n2fs_40))).
Local Strategy expand [n2en_40_11].
Lemma n2we40_11 : StartupHSMach.HSM.warm_list n2en_40_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_40_12 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_40 (fst n2xc_40_0) n2gl_40 (StartupHSMach.HSM.win (s_know n2fs_40) 12 32 (length (s_know n2fs_40))) (StartupHSMach.HSM.win (fst (fst n2sc_40)) 12 32 (length (s_know n2fs_40))).
Local Strategy expand [n2en_40_12].
Lemma n2we40_12 : StartupHSMach.HSM.warm_list n2en_40_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_40_13 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_40 (fst n2xc_40_0) n2gl_40 (StartupHSMach.HSM.win (s_know n2fs_40) 13 32 (length (s_know n2fs_40))) (StartupHSMach.HSM.win (fst (fst n2sc_40)) 13 32 (length (s_know n2fs_40))).
Local Strategy expand [n2en_40_13].
Lemma n2we40_13 : StartupHSMach.HSM.warm_list n2en_40_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_40_14 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_40 (fst n2xc_40_0) n2gl_40 (StartupHSMach.HSM.win (s_know n2fs_40) 14 32 (length (s_know n2fs_40))) (StartupHSMach.HSM.win (fst (fst n2sc_40)) 14 32 (length (s_know n2fs_40))).
Local Strategy expand [n2en_40_14].
Lemma n2we40_14 : StartupHSMach.HSM.warm_list n2en_40_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_40_15 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_40 (fst n2xc_40_0) n2gl_40 (StartupHSMach.HSM.win (s_know n2fs_40) 15 32 (length (s_know n2fs_40))) (StartupHSMach.HSM.win (fst (fst n2sc_40)) 15 32 (length (s_know n2fs_40))).
Local Strategy expand [n2en_40_15].
Lemma n2we40_15 : StartupHSMach.HSM.warm_list n2en_40_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_40_16 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_40 (fst n2xc_40_0) n2gl_40 (StartupHSMach.HSM.win (s_know n2fs_40) 16 32 (length (s_know n2fs_40))) (StartupHSMach.HSM.win (fst (fst n2sc_40)) 16 32 (length (s_know n2fs_40))).
Local Strategy expand [n2en_40_16].
Lemma n2we40_16 : StartupHSMach.HSM.warm_list n2en_40_16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_40_17 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_40 (fst n2xc_40_0) n2gl_40 (StartupHSMach.HSM.win (s_know n2fs_40) 17 32 (length (s_know n2fs_40))) (StartupHSMach.HSM.win (fst (fst n2sc_40)) 17 32 (length (s_know n2fs_40))).
Local Strategy expand [n2en_40_17].
Lemma n2we40_17 : StartupHSMach.HSM.warm_list n2en_40_17 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_40_18 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_40 (fst n2xc_40_0) n2gl_40 (StartupHSMach.HSM.win (s_know n2fs_40) 18 32 (length (s_know n2fs_40))) (StartupHSMach.HSM.win (fst (fst n2sc_40)) 18 32 (length (s_know n2fs_40))).
Local Strategy expand [n2en_40_18].
Lemma n2we40_18 : StartupHSMach.HSM.warm_list n2en_40_18 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_40_19 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_40 (fst n2xc_40_0) n2gl_40 (StartupHSMach.HSM.win (s_know n2fs_40) 19 32 (length (s_know n2fs_40))) (StartupHSMach.HSM.win (fst (fst n2sc_40)) 19 32 (length (s_know n2fs_40))).
Local Strategy expand [n2en_40_19].
Lemma n2we40_19 : StartupHSMach.HSM.warm_list n2en_40_19 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_40_20 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_40 (fst n2xc_40_0) n2gl_40 (StartupHSMach.HSM.win (s_know n2fs_40) 20 32 (length (s_know n2fs_40))) (StartupHSMach.HSM.win (fst (fst n2sc_40)) 20 32 (length (s_know n2fs_40))).
Local Strategy expand [n2en_40_20].
Lemma n2we40_20 : StartupHSMach.HSM.warm_list n2en_40_20 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_40_21 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_40 (fst n2xc_40_0) n2gl_40 (StartupHSMach.HSM.win (s_know n2fs_40) 21 32 (length (s_know n2fs_40))) (StartupHSMach.HSM.win (fst (fst n2sc_40)) 21 32 (length (s_know n2fs_40))).
Local Strategy expand [n2en_40_21].
Lemma n2we40_21 : StartupHSMach.HSM.warm_list n2en_40_21 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_40_22 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_40 (fst n2xc_40_0) n2gl_40 (StartupHSMach.HSM.win (s_know n2fs_40) 22 32 (length (s_know n2fs_40))) (StartupHSMach.HSM.win (fst (fst n2sc_40)) 22 32 (length (s_know n2fs_40))).
Local Strategy expand [n2en_40_22].
Lemma n2we40_22 : StartupHSMach.HSM.warm_list n2en_40_22 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_40_23 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_40 (fst n2xc_40_0) n2gl_40 (StartupHSMach.HSM.win (s_know n2fs_40) 23 32 (length (s_know n2fs_40))) (StartupHSMach.HSM.win (fst (fst n2sc_40)) 23 32 (length (s_know n2fs_40))).
Local Strategy expand [n2en_40_23].
Lemma n2we40_23 : StartupHSMach.HSM.warm_list n2en_40_23 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_40_24 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_40 (fst n2xc_40_0) n2gl_40 (StartupHSMach.HSM.win (s_know n2fs_40) 24 32 (length (s_know n2fs_40))) (StartupHSMach.HSM.win (fst (fst n2sc_40)) 24 32 (length (s_know n2fs_40))).
Local Strategy expand [n2en_40_24].
Lemma n2we40_24 : StartupHSMach.HSM.warm_list n2en_40_24 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_40_25 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_40 (fst n2xc_40_0) n2gl_40 (StartupHSMach.HSM.win (s_know n2fs_40) 25 32 (length (s_know n2fs_40))) (StartupHSMach.HSM.win (fst (fst n2sc_40)) 25 32 (length (s_know n2fs_40))).
Local Strategy expand [n2en_40_25].
Lemma n2we40_25 : StartupHSMach.HSM.warm_list n2en_40_25 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_40_26 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_40 (fst n2xc_40_0) n2gl_40 (StartupHSMach.HSM.win (s_know n2fs_40) 26 32 (length (s_know n2fs_40))) (StartupHSMach.HSM.win (fst (fst n2sc_40)) 26 32 (length (s_know n2fs_40))).
Local Strategy expand [n2en_40_26].
Lemma n2we40_26 : StartupHSMach.HSM.warm_list n2en_40_26 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_40_27 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_40 (fst n2xc_40_0) n2gl_40 (StartupHSMach.HSM.win (s_know n2fs_40) 27 32 (length (s_know n2fs_40))) (StartupHSMach.HSM.win (fst (fst n2sc_40)) 27 32 (length (s_know n2fs_40))).
Local Strategy expand [n2en_40_27].
Lemma n2we40_27 : StartupHSMach.HSM.warm_list n2en_40_27 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_40_28 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_40 (fst n2xc_40_0) n2gl_40 (StartupHSMach.HSM.win (s_know n2fs_40) 28 32 (length (s_know n2fs_40))) (StartupHSMach.HSM.win (fst (fst n2sc_40)) 28 32 (length (s_know n2fs_40))).
Local Strategy expand [n2en_40_28].
Lemma n2we40_28 : StartupHSMach.HSM.warm_list n2en_40_28 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_40_29 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_40 (fst n2xc_40_0) n2gl_40 (StartupHSMach.HSM.win (s_know n2fs_40) 29 32 (length (s_know n2fs_40))) (StartupHSMach.HSM.win (fst (fst n2sc_40)) 29 32 (length (s_know n2fs_40))).
Local Strategy expand [n2en_40_29].
Lemma n2we40_29 : StartupHSMach.HSM.warm_list n2en_40_29 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_40_30 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_40 (fst n2xc_40_0) n2gl_40 (StartupHSMach.HSM.win (s_know n2fs_40) 30 32 (length (s_know n2fs_40))) (StartupHSMach.HSM.win (fst (fst n2sc_40)) 30 32 (length (s_know n2fs_40))).
Local Strategy expand [n2en_40_30].
Lemma n2we40_30 : StartupHSMach.HSM.warm_list n2en_40_30 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_40_31 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_40 (fst n2xc_40_0) n2gl_40 (StartupHSMach.HSM.win (s_know n2fs_40) 31 32 (length (s_know n2fs_40))) (StartupHSMach.HSM.win (fst (fst n2sc_40)) 31 32 (length (s_know n2fs_40))).
Local Strategy expand [n2en_40_31].
Lemma n2we40_31 : StartupHSMach.HSM.warm_list n2en_40_31 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_40 : list kentry := concat [n2en_40_0; n2en_40_1; n2en_40_2; n2en_40_3; n2en_40_4; n2en_40_5; n2en_40_6; n2en_40_7; n2en_40_8; n2en_40_9; n2en_40_10; n2en_40_11; n2en_40_12; n2en_40_13; n2en_40_14; n2en_40_15; n2en_40_16; n2en_40_17; n2en_40_18; n2en_40_19; n2en_40_20; n2en_40_21; n2en_40_22; n2en_40_23; n2en_40_24; n2en_40_25; n2en_40_26; n2en_40_27; n2en_40_28; n2en_40_29; n2en_40_30; n2en_40_31].
Local Strategy expand [n2en_40].
Lemma n2eE40 : AxSymExec3B.AX2B.entriesG n2bc_40 (fst n2xc_40_0) n2gl_40 (s_know n2fs_40) (fst (fst n2sc_40)) = n2en_40.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win n2bc_40 (fst n2xc_40_0) n2gl_40 (s_know n2fs_40) (fst (fst n2sc_40)) 32 eq_refl). reflexivity. Qed.
Definition n2st_40 : acs := StartupHSMach.HSM.cl_mk NX0 n2st_39 n2fs_40 (StartupHSMach.HSM.cl_kn n2fs_40 n2lg_40 (StartupHSMach.HSM.cl_sp n2bc_40 n2xc_40_0) n2en_40).
Local Strategy expand [n2st_40].
Lemma n2wt40 : StartupHSMach.HSM.warm_acs n2st_40 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2q_40 : plan := StartupHSMach.HSM.rest 1 n2q_39.
Local Strategy expand [n2q_40].
Lemma n2gE40 : StartupHSMach.HSM.cl_log n2fs_40 = n2lg_40.
Proof. exact eq_refl. Qed.
Lemma n2xF40 : StartupHSMach.HSM.cl_stx n2bc_40 n2lg_40 = n2xc_40_0.
Proof. exact n2xE40. Qed.
Lemma n2sE40 : StartupHSMach.HSM.cl_scan n2bc_40 n2fs_40 n2xc_40_0 = n2sc_40.
Proof. exact eq_refl. Qed.
Lemma n2lE40 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_40)) (fst n2xc_40_0) = n2gl_40.
Proof. exact eq_refl. Qed.
Lemma n2eF40 : StartupHSMach.HSM.cl_en n2bc_40 n2fs_40 n2xc_40_0 (StartupHSMach.HSM.cl_scan n2bc_40 n2fs_40 n2xc_40_0) = n2en_40.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite n2sE40. rewrite n2lE40. exact n2eE40. Qed.
Lemma n2cc40 : StartupHSRunCut.RCUT.rcut_close NX0 n2bc_40 n2st_39 n2fs_40 = Some n2st_40.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts NX0 n2bc_40 n2st_39 n2fs_40). rewrite n2gE40. rewrite n2xF40. rewrite n2eF40. exact eq_refl. Qed.
Lemma n2ra40 : StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_40 n2kx_40 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_39 ++ STOPS ASAN) (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat (StartupHSRunCut.RCUT.rcut_start n2st_39) = n2l_40_7.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_40_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_40_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_40_3; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_40_4; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_40_5; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_40_6; reflexivity|]. unfold n2l_40_7; reflexivity. Qed.
Lemma n2bk40 : StartupHSRunCut.RCUT.rcut_bc n2st_39 = n2bc_40.
Proof. unfold n2bc_40. reflexivity. Qed.
Lemma n2kk40 : StartupHSRunCut.RCUT.rcut_kx n2st_39 = n2kx_40.
Proof. unfold n2kx_40. reflexivity. Qed.
Lemma n2qr40 : n2q_39 = PRun (AsanStartupCertNCm.NCM.pr_stops n2q_39) (AsanStartupCertNCm.NCM.pr_k n2q_39).
Proof. vm_cast_no_check (@eq_refl plan n2q_39). Qed.
Lemma n2fk40 : fresh_ok NX0 n2st_39 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2lq40 : Nat.leb (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e40 : CK 2961 n2st_39 n2q_39 = CK 2960 n2st_40 n2q_40.
Proof. pose proof n2cc40 as H0. unfold n2fs_40 in H0. refine (eq_trans (f_equal (fun p => CK 2961 n2st_39 p) n2qr40) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2960 n2st_39 (AsanStartupCertNCm.NCM.pr_stops n2q_39) (AsanStartupCertNCm.NCM.pr_k n2q_39) (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat n2bc_40 n2kx_40 n2l_40_7 n2st_40 n2bk40 n2kk40 n2fk40 n2lq40 n2ra40 H0) as H. change (AsanStartupCertNCm.NCM.pr_k n2q_39) with n2q_40 in H. exact H. Qed.
Definition n2bc_41 := StartupHSRunCut.RCUT.rcut_bc n2st_40.
Local Strategy expand [n2bc_41].
Definition n2kx_41 := StartupHSRunCut.RCUT.rcut_kx n2st_40.
Local Strategy expand [n2kx_41].
Definition n2l_41_1 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_41 n2kx_41 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_40 ++ STOPS ASAN) 400 (StartupHSRunCut.RCUT.rcut_start n2st_40).
Local Strategy expand [n2l_41_1].
Lemma n2w41_1 : AsanStartupCertNCm.NCM.warm_rcl n2l_41_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_41_2 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_41 n2kx_41 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_40 ++ STOPS ASAN) 400 n2l_41_1.
Local Strategy expand [n2l_41_2].
Lemma n2w41_2 : AsanStartupCertNCm.NCM.warm_rcl n2l_41_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_41_3 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_41 n2kx_41 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_40 ++ STOPS ASAN) 400 n2l_41_2.
Local Strategy expand [n2l_41_3].
Lemma n2w41_3 : AsanStartupCertNCm.NCM.warm_rcl n2l_41_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_41_4 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_41 n2kx_41 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_40 ++ STOPS ASAN) 400 n2l_41_3.
Local Strategy expand [n2l_41_4].
Lemma n2w41_4 : AsanStartupCertNCm.NCM.warm_rcl n2l_41_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_41_5 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_41 n2kx_41 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_40 ++ STOPS ASAN) 400 n2l_41_4.
Local Strategy expand [n2l_41_5].
Lemma n2w41_5 : AsanStartupCertNCm.NCM.warm_rcl n2l_41_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_41_6 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_41 n2kx_41 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_40 ++ STOPS ASAN) 400 n2l_41_5.
Local Strategy expand [n2l_41_6].
Lemma n2w41_6 : AsanStartupCertNCm.NCM.warm_rcl n2l_41_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_41_7 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_41 n2kx_41 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_40 ++ STOPS ASAN) 400 n2l_41_6.
Local Strategy expand [n2l_41_7].
Lemma n2w41_7 : AsanStartupCertNCm.NCM.warm_rcl n2l_41_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2fs_41 : sym_state := StartupHSRunCut.RCUT.rcut_fin ASEGS n2bc_41 n2kx_41 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_40 ++ STOPS ASAN) (BF - (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat) n2l_41_7.
Local Strategy expand [n2fs_41].
Lemma n2wf41 : StartupHSMach.HSM.warm_ss n2fs_41 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2lg_41 : list sentry := StartupHSMach.HSM.cl_log n2fs_41.
Local Strategy expand [n2lg_41].
Lemma n2wg41 : StartupHSMach.HSM.warm_list n2lg_41 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_41_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [n2xc_41_8].
Definition n2xc_41_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_41 (StartupHSMach.HSM.win n2lg_41 7 8 (length n2lg_41)) n2xc_41_8.
Local Strategy expand [n2xc_41_7].
Lemma n2wx41_7 : StartupHSMach.HSM.warm_pair n2xc_41_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_41_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_41 (StartupHSMach.HSM.win n2lg_41 6 8 (length n2lg_41)) n2xc_41_7.
Local Strategy expand [n2xc_41_6].
Lemma n2wx41_6 : StartupHSMach.HSM.warm_pair n2xc_41_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_41_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_41 (StartupHSMach.HSM.win n2lg_41 5 8 (length n2lg_41)) n2xc_41_6.
Local Strategy expand [n2xc_41_5].
Lemma n2wx41_5 : StartupHSMach.HSM.warm_pair n2xc_41_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_41_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_41 (StartupHSMach.HSM.win n2lg_41 4 8 (length n2lg_41)) n2xc_41_5.
Local Strategy expand [n2xc_41_4].
Lemma n2wx41_4 : StartupHSMach.HSM.warm_pair n2xc_41_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_41_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_41 (StartupHSMach.HSM.win n2lg_41 3 8 (length n2lg_41)) n2xc_41_4.
Local Strategy expand [n2xc_41_3].
Lemma n2wx41_3 : StartupHSMach.HSM.warm_pair n2xc_41_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_41_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_41 (StartupHSMach.HSM.win n2lg_41 2 8 (length n2lg_41)) n2xc_41_3.
Local Strategy expand [n2xc_41_2].
Lemma n2wx41_2 : StartupHSMach.HSM.warm_pair n2xc_41_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_41_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_41 (StartupHSMach.HSM.win n2lg_41 1 8 (length n2lg_41)) n2xc_41_2.
Local Strategy expand [n2xc_41_1].
Lemma n2wx41_1 : StartupHSMach.HSM.warm_pair n2xc_41_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_41_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_41 (StartupHSMach.HSM.win n2lg_41 0 8 (length n2lg_41)) n2xc_41_1.
Local Strategy expand [n2xc_41_0].
Lemma n2wx41_0 : StartupHSMach.HSM.warm_pair n2xc_41_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2xE41 : AxSymExec3B.AX2B.mk_stxs n2bc_41 n2lg_41 AxSymExec3B.AX2B.nt_empty = n2xc_41_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win n2bc_41 n2lg_41 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition n2sc_41 := StartupHSMach.HSM.cl_scan n2bc_41 n2fs_41 n2xc_41_0.
Local Strategy expand [n2sc_41].
Lemma n2ws41 : StartupHSMach.HSM.warm_pair n2sc_41 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2gl_41 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_41)) (fst n2xc_41_0).
Local Strategy expand [n2gl_41].
Lemma n2wl41 : AsanStartupCertN2k.N2K.warm_pt n2gl_41 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_41_0 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_41 (fst n2xc_41_0) n2gl_41 (StartupHSMach.HSM.win (s_know n2fs_41) 0 32 (length (s_know n2fs_41))) (StartupHSMach.HSM.win (fst (fst n2sc_41)) 0 32 (length (s_know n2fs_41))).
Local Strategy expand [n2en_41_0].
Lemma n2we41_0 : StartupHSMach.HSM.warm_list n2en_41_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_41_1 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_41 (fst n2xc_41_0) n2gl_41 (StartupHSMach.HSM.win (s_know n2fs_41) 1 32 (length (s_know n2fs_41))) (StartupHSMach.HSM.win (fst (fst n2sc_41)) 1 32 (length (s_know n2fs_41))).
Local Strategy expand [n2en_41_1].
Lemma n2we41_1 : StartupHSMach.HSM.warm_list n2en_41_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_41_2 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_41 (fst n2xc_41_0) n2gl_41 (StartupHSMach.HSM.win (s_know n2fs_41) 2 32 (length (s_know n2fs_41))) (StartupHSMach.HSM.win (fst (fst n2sc_41)) 2 32 (length (s_know n2fs_41))).
Local Strategy expand [n2en_41_2].
Lemma n2we41_2 : StartupHSMach.HSM.warm_list n2en_41_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_41_3 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_41 (fst n2xc_41_0) n2gl_41 (StartupHSMach.HSM.win (s_know n2fs_41) 3 32 (length (s_know n2fs_41))) (StartupHSMach.HSM.win (fst (fst n2sc_41)) 3 32 (length (s_know n2fs_41))).
Local Strategy expand [n2en_41_3].
Lemma n2we41_3 : StartupHSMach.HSM.warm_list n2en_41_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_41_4 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_41 (fst n2xc_41_0) n2gl_41 (StartupHSMach.HSM.win (s_know n2fs_41) 4 32 (length (s_know n2fs_41))) (StartupHSMach.HSM.win (fst (fst n2sc_41)) 4 32 (length (s_know n2fs_41))).
Local Strategy expand [n2en_41_4].
Lemma n2we41_4 : StartupHSMach.HSM.warm_list n2en_41_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_41_5 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_41 (fst n2xc_41_0) n2gl_41 (StartupHSMach.HSM.win (s_know n2fs_41) 5 32 (length (s_know n2fs_41))) (StartupHSMach.HSM.win (fst (fst n2sc_41)) 5 32 (length (s_know n2fs_41))).
Local Strategy expand [n2en_41_5].
Lemma n2we41_5 : StartupHSMach.HSM.warm_list n2en_41_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_41_6 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_41 (fst n2xc_41_0) n2gl_41 (StartupHSMach.HSM.win (s_know n2fs_41) 6 32 (length (s_know n2fs_41))) (StartupHSMach.HSM.win (fst (fst n2sc_41)) 6 32 (length (s_know n2fs_41))).
Local Strategy expand [n2en_41_6].
Lemma n2we41_6 : StartupHSMach.HSM.warm_list n2en_41_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_41_7 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_41 (fst n2xc_41_0) n2gl_41 (StartupHSMach.HSM.win (s_know n2fs_41) 7 32 (length (s_know n2fs_41))) (StartupHSMach.HSM.win (fst (fst n2sc_41)) 7 32 (length (s_know n2fs_41))).
Local Strategy expand [n2en_41_7].
Lemma n2we41_7 : StartupHSMach.HSM.warm_list n2en_41_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_41_8 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_41 (fst n2xc_41_0) n2gl_41 (StartupHSMach.HSM.win (s_know n2fs_41) 8 32 (length (s_know n2fs_41))) (StartupHSMach.HSM.win (fst (fst n2sc_41)) 8 32 (length (s_know n2fs_41))).
Local Strategy expand [n2en_41_8].
Lemma n2we41_8 : StartupHSMach.HSM.warm_list n2en_41_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_41_9 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_41 (fst n2xc_41_0) n2gl_41 (StartupHSMach.HSM.win (s_know n2fs_41) 9 32 (length (s_know n2fs_41))) (StartupHSMach.HSM.win (fst (fst n2sc_41)) 9 32 (length (s_know n2fs_41))).
Local Strategy expand [n2en_41_9].
Lemma n2we41_9 : StartupHSMach.HSM.warm_list n2en_41_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_41_10 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_41 (fst n2xc_41_0) n2gl_41 (StartupHSMach.HSM.win (s_know n2fs_41) 10 32 (length (s_know n2fs_41))) (StartupHSMach.HSM.win (fst (fst n2sc_41)) 10 32 (length (s_know n2fs_41))).
Local Strategy expand [n2en_41_10].
Lemma n2we41_10 : StartupHSMach.HSM.warm_list n2en_41_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_41_11 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_41 (fst n2xc_41_0) n2gl_41 (StartupHSMach.HSM.win (s_know n2fs_41) 11 32 (length (s_know n2fs_41))) (StartupHSMach.HSM.win (fst (fst n2sc_41)) 11 32 (length (s_know n2fs_41))).
Local Strategy expand [n2en_41_11].
Lemma n2we41_11 : StartupHSMach.HSM.warm_list n2en_41_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_41_12 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_41 (fst n2xc_41_0) n2gl_41 (StartupHSMach.HSM.win (s_know n2fs_41) 12 32 (length (s_know n2fs_41))) (StartupHSMach.HSM.win (fst (fst n2sc_41)) 12 32 (length (s_know n2fs_41))).
Local Strategy expand [n2en_41_12].
Lemma n2we41_12 : StartupHSMach.HSM.warm_list n2en_41_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_41_13 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_41 (fst n2xc_41_0) n2gl_41 (StartupHSMach.HSM.win (s_know n2fs_41) 13 32 (length (s_know n2fs_41))) (StartupHSMach.HSM.win (fst (fst n2sc_41)) 13 32 (length (s_know n2fs_41))).
Local Strategy expand [n2en_41_13].
Lemma n2we41_13 : StartupHSMach.HSM.warm_list n2en_41_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_41_14 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_41 (fst n2xc_41_0) n2gl_41 (StartupHSMach.HSM.win (s_know n2fs_41) 14 32 (length (s_know n2fs_41))) (StartupHSMach.HSM.win (fst (fst n2sc_41)) 14 32 (length (s_know n2fs_41))).
Local Strategy expand [n2en_41_14].
Lemma n2we41_14 : StartupHSMach.HSM.warm_list n2en_41_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_41_15 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_41 (fst n2xc_41_0) n2gl_41 (StartupHSMach.HSM.win (s_know n2fs_41) 15 32 (length (s_know n2fs_41))) (StartupHSMach.HSM.win (fst (fst n2sc_41)) 15 32 (length (s_know n2fs_41))).
Local Strategy expand [n2en_41_15].
Lemma n2we41_15 : StartupHSMach.HSM.warm_list n2en_41_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_41_16 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_41 (fst n2xc_41_0) n2gl_41 (StartupHSMach.HSM.win (s_know n2fs_41) 16 32 (length (s_know n2fs_41))) (StartupHSMach.HSM.win (fst (fst n2sc_41)) 16 32 (length (s_know n2fs_41))).
Local Strategy expand [n2en_41_16].
Lemma n2we41_16 : StartupHSMach.HSM.warm_list n2en_41_16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_41_17 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_41 (fst n2xc_41_0) n2gl_41 (StartupHSMach.HSM.win (s_know n2fs_41) 17 32 (length (s_know n2fs_41))) (StartupHSMach.HSM.win (fst (fst n2sc_41)) 17 32 (length (s_know n2fs_41))).
Local Strategy expand [n2en_41_17].
Lemma n2we41_17 : StartupHSMach.HSM.warm_list n2en_41_17 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_41_18 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_41 (fst n2xc_41_0) n2gl_41 (StartupHSMach.HSM.win (s_know n2fs_41) 18 32 (length (s_know n2fs_41))) (StartupHSMach.HSM.win (fst (fst n2sc_41)) 18 32 (length (s_know n2fs_41))).
Local Strategy expand [n2en_41_18].
Lemma n2we41_18 : StartupHSMach.HSM.warm_list n2en_41_18 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_41_19 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_41 (fst n2xc_41_0) n2gl_41 (StartupHSMach.HSM.win (s_know n2fs_41) 19 32 (length (s_know n2fs_41))) (StartupHSMach.HSM.win (fst (fst n2sc_41)) 19 32 (length (s_know n2fs_41))).
Local Strategy expand [n2en_41_19].
Lemma n2we41_19 : StartupHSMach.HSM.warm_list n2en_41_19 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_41_20 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_41 (fst n2xc_41_0) n2gl_41 (StartupHSMach.HSM.win (s_know n2fs_41) 20 32 (length (s_know n2fs_41))) (StartupHSMach.HSM.win (fst (fst n2sc_41)) 20 32 (length (s_know n2fs_41))).
Local Strategy expand [n2en_41_20].
Lemma n2we41_20 : StartupHSMach.HSM.warm_list n2en_41_20 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_41_21 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_41 (fst n2xc_41_0) n2gl_41 (StartupHSMach.HSM.win (s_know n2fs_41) 21 32 (length (s_know n2fs_41))) (StartupHSMach.HSM.win (fst (fst n2sc_41)) 21 32 (length (s_know n2fs_41))).
Local Strategy expand [n2en_41_21].
Lemma n2we41_21 : StartupHSMach.HSM.warm_list n2en_41_21 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_41_22 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_41 (fst n2xc_41_0) n2gl_41 (StartupHSMach.HSM.win (s_know n2fs_41) 22 32 (length (s_know n2fs_41))) (StartupHSMach.HSM.win (fst (fst n2sc_41)) 22 32 (length (s_know n2fs_41))).
Local Strategy expand [n2en_41_22].
Lemma n2we41_22 : StartupHSMach.HSM.warm_list n2en_41_22 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_41_23 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_41 (fst n2xc_41_0) n2gl_41 (StartupHSMach.HSM.win (s_know n2fs_41) 23 32 (length (s_know n2fs_41))) (StartupHSMach.HSM.win (fst (fst n2sc_41)) 23 32 (length (s_know n2fs_41))).
Local Strategy expand [n2en_41_23].
Lemma n2we41_23 : StartupHSMach.HSM.warm_list n2en_41_23 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_41_24 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_41 (fst n2xc_41_0) n2gl_41 (StartupHSMach.HSM.win (s_know n2fs_41) 24 32 (length (s_know n2fs_41))) (StartupHSMach.HSM.win (fst (fst n2sc_41)) 24 32 (length (s_know n2fs_41))).
Local Strategy expand [n2en_41_24].
Lemma n2we41_24 : StartupHSMach.HSM.warm_list n2en_41_24 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_41_25 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_41 (fst n2xc_41_0) n2gl_41 (StartupHSMach.HSM.win (s_know n2fs_41) 25 32 (length (s_know n2fs_41))) (StartupHSMach.HSM.win (fst (fst n2sc_41)) 25 32 (length (s_know n2fs_41))).
Local Strategy expand [n2en_41_25].
Lemma n2we41_25 : StartupHSMach.HSM.warm_list n2en_41_25 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_41_26 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_41 (fst n2xc_41_0) n2gl_41 (StartupHSMach.HSM.win (s_know n2fs_41) 26 32 (length (s_know n2fs_41))) (StartupHSMach.HSM.win (fst (fst n2sc_41)) 26 32 (length (s_know n2fs_41))).
Local Strategy expand [n2en_41_26].
Lemma n2we41_26 : StartupHSMach.HSM.warm_list n2en_41_26 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_41_27 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_41 (fst n2xc_41_0) n2gl_41 (StartupHSMach.HSM.win (s_know n2fs_41) 27 32 (length (s_know n2fs_41))) (StartupHSMach.HSM.win (fst (fst n2sc_41)) 27 32 (length (s_know n2fs_41))).
Local Strategy expand [n2en_41_27].
Lemma n2we41_27 : StartupHSMach.HSM.warm_list n2en_41_27 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_41_28 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_41 (fst n2xc_41_0) n2gl_41 (StartupHSMach.HSM.win (s_know n2fs_41) 28 32 (length (s_know n2fs_41))) (StartupHSMach.HSM.win (fst (fst n2sc_41)) 28 32 (length (s_know n2fs_41))).
Local Strategy expand [n2en_41_28].
Lemma n2we41_28 : StartupHSMach.HSM.warm_list n2en_41_28 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_41_29 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_41 (fst n2xc_41_0) n2gl_41 (StartupHSMach.HSM.win (s_know n2fs_41) 29 32 (length (s_know n2fs_41))) (StartupHSMach.HSM.win (fst (fst n2sc_41)) 29 32 (length (s_know n2fs_41))).
Local Strategy expand [n2en_41_29].
Lemma n2we41_29 : StartupHSMach.HSM.warm_list n2en_41_29 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_41_30 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_41 (fst n2xc_41_0) n2gl_41 (StartupHSMach.HSM.win (s_know n2fs_41) 30 32 (length (s_know n2fs_41))) (StartupHSMach.HSM.win (fst (fst n2sc_41)) 30 32 (length (s_know n2fs_41))).
Local Strategy expand [n2en_41_30].
Lemma n2we41_30 : StartupHSMach.HSM.warm_list n2en_41_30 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_41_31 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_41 (fst n2xc_41_0) n2gl_41 (StartupHSMach.HSM.win (s_know n2fs_41) 31 32 (length (s_know n2fs_41))) (StartupHSMach.HSM.win (fst (fst n2sc_41)) 31 32 (length (s_know n2fs_41))).
Local Strategy expand [n2en_41_31].
Lemma n2we41_31 : StartupHSMach.HSM.warm_list n2en_41_31 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_41 : list kentry := concat [n2en_41_0; n2en_41_1; n2en_41_2; n2en_41_3; n2en_41_4; n2en_41_5; n2en_41_6; n2en_41_7; n2en_41_8; n2en_41_9; n2en_41_10; n2en_41_11; n2en_41_12; n2en_41_13; n2en_41_14; n2en_41_15; n2en_41_16; n2en_41_17; n2en_41_18; n2en_41_19; n2en_41_20; n2en_41_21; n2en_41_22; n2en_41_23; n2en_41_24; n2en_41_25; n2en_41_26; n2en_41_27; n2en_41_28; n2en_41_29; n2en_41_30; n2en_41_31].
Local Strategy expand [n2en_41].
Lemma n2eE41 : AxSymExec3B.AX2B.entriesG n2bc_41 (fst n2xc_41_0) n2gl_41 (s_know n2fs_41) (fst (fst n2sc_41)) = n2en_41.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win n2bc_41 (fst n2xc_41_0) n2gl_41 (s_know n2fs_41) (fst (fst n2sc_41)) 32 eq_refl). reflexivity. Qed.
Definition n2st_41 : acs := StartupHSMach.HSM.cl_mk NX0 n2st_40 n2fs_41 (StartupHSMach.HSM.cl_kn n2fs_41 n2lg_41 (StartupHSMach.HSM.cl_sp n2bc_41 n2xc_41_0) n2en_41).
Local Strategy expand [n2st_41].
Lemma n2wt41 : StartupHSMach.HSM.warm_acs n2st_41 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2q_41 : plan := StartupHSMach.HSM.rest 1 n2q_40.
Local Strategy expand [n2q_41].
Lemma n2gE41 : StartupHSMach.HSM.cl_log n2fs_41 = n2lg_41.
Proof. exact eq_refl. Qed.
Lemma n2xF41 : StartupHSMach.HSM.cl_stx n2bc_41 n2lg_41 = n2xc_41_0.
Proof. exact n2xE41. Qed.
Lemma n2sE41 : StartupHSMach.HSM.cl_scan n2bc_41 n2fs_41 n2xc_41_0 = n2sc_41.
Proof. exact eq_refl. Qed.
Lemma n2lE41 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_41)) (fst n2xc_41_0) = n2gl_41.
Proof. exact eq_refl. Qed.
Lemma n2eF41 : StartupHSMach.HSM.cl_en n2bc_41 n2fs_41 n2xc_41_0 (StartupHSMach.HSM.cl_scan n2bc_41 n2fs_41 n2xc_41_0) = n2en_41.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite n2sE41. rewrite n2lE41. exact n2eE41. Qed.
Lemma n2cc41 : StartupHSRunCut.RCUT.rcut_close NX0 n2bc_41 n2st_40 n2fs_41 = Some n2st_41.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts NX0 n2bc_41 n2st_40 n2fs_41). rewrite n2gE41. rewrite n2xF41. rewrite n2eF41. exact eq_refl. Qed.
Lemma n2ra41 : StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_41 n2kx_41 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_40 ++ STOPS ASAN) (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat (StartupHSRunCut.RCUT.rcut_start n2st_40) = n2l_41_7.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_41_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_41_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_41_3; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_41_4; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_41_5; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_41_6; reflexivity|]. unfold n2l_41_7; reflexivity. Qed.
Lemma n2bk41 : StartupHSRunCut.RCUT.rcut_bc n2st_40 = n2bc_41.
Proof. unfold n2bc_41. reflexivity. Qed.
Lemma n2kk41 : StartupHSRunCut.RCUT.rcut_kx n2st_40 = n2kx_41.
Proof. unfold n2kx_41. reflexivity. Qed.
Lemma n2qr41 : n2q_40 = PRun (AsanStartupCertNCm.NCM.pr_stops n2q_40) (AsanStartupCertNCm.NCM.pr_k n2q_40).
Proof. vm_cast_no_check (@eq_refl plan n2q_40). Qed.
Lemma n2fk41 : fresh_ok NX0 n2st_40 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2lq41 : Nat.leb (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e41 : CK 2960 n2st_40 n2q_40 = CK 2959 n2st_41 n2q_41.
Proof. pose proof n2cc41 as H0. unfold n2fs_41 in H0. refine (eq_trans (f_equal (fun p => CK 2960 n2st_40 p) n2qr41) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2959 n2st_40 (AsanStartupCertNCm.NCM.pr_stops n2q_40) (AsanStartupCertNCm.NCM.pr_k n2q_40) (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat n2bc_41 n2kx_41 n2l_41_7 n2st_41 n2bk41 n2kk41 n2fk41 n2lq41 n2ra41 H0) as H. change (AsanStartupCertNCm.NCM.pr_k n2q_40) with n2q_41 in H. exact H. Qed.
Definition n2bc_42 := StartupHSRunCut.RCUT.rcut_bc n2st_41.
Local Strategy expand [n2bc_42].
Definition n2kx_42 := StartupHSRunCut.RCUT.rcut_kx n2st_41.
Local Strategy expand [n2kx_42].
Definition n2l_42_1 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_42 n2kx_42 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_41 ++ STOPS ASAN) 400 (StartupHSRunCut.RCUT.rcut_start n2st_41).
Local Strategy expand [n2l_42_1].
Lemma n2w42_1 : AsanStartupCertNCm.NCM.warm_rcl n2l_42_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_42_2 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_42 n2kx_42 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_41 ++ STOPS ASAN) 400 n2l_42_1.
Local Strategy expand [n2l_42_2].
Lemma n2w42_2 : AsanStartupCertNCm.NCM.warm_rcl n2l_42_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_42_3 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_42 n2kx_42 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_41 ++ STOPS ASAN) 400 n2l_42_2.
Local Strategy expand [n2l_42_3].
Lemma n2w42_3 : AsanStartupCertNCm.NCM.warm_rcl n2l_42_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_42_4 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_42 n2kx_42 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_41 ++ STOPS ASAN) 400 n2l_42_3.
Local Strategy expand [n2l_42_4].
Lemma n2w42_4 : AsanStartupCertNCm.NCM.warm_rcl n2l_42_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_42_5 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_42 n2kx_42 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_41 ++ STOPS ASAN) 400 n2l_42_4.
Local Strategy expand [n2l_42_5].
Lemma n2w42_5 : AsanStartupCertNCm.NCM.warm_rcl n2l_42_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_42_6 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_42 n2kx_42 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_41 ++ STOPS ASAN) 400 n2l_42_5.
Local Strategy expand [n2l_42_6].
Lemma n2w42_6 : AsanStartupCertNCm.NCM.warm_rcl n2l_42_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_42_7 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_42 n2kx_42 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_41 ++ STOPS ASAN) 400 n2l_42_6.
Local Strategy expand [n2l_42_7].
Lemma n2w42_7 : AsanStartupCertNCm.NCM.warm_rcl n2l_42_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2fs_42 : sym_state := StartupHSRunCut.RCUT.rcut_fin ASEGS n2bc_42 n2kx_42 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_41 ++ STOPS ASAN) (BF - (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat) n2l_42_7.
Local Strategy expand [n2fs_42].
Lemma n2wf42 : StartupHSMach.HSM.warm_ss n2fs_42 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2lg_42 : list sentry := StartupHSMach.HSM.cl_log n2fs_42.
Local Strategy expand [n2lg_42].
Lemma n2wg42 : StartupHSMach.HSM.warm_list n2lg_42 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_42_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [n2xc_42_8].
Definition n2xc_42_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_42 (StartupHSMach.HSM.win n2lg_42 7 8 (length n2lg_42)) n2xc_42_8.
Local Strategy expand [n2xc_42_7].
Lemma n2wx42_7 : StartupHSMach.HSM.warm_pair n2xc_42_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_42_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_42 (StartupHSMach.HSM.win n2lg_42 6 8 (length n2lg_42)) n2xc_42_7.
Local Strategy expand [n2xc_42_6].
Lemma n2wx42_6 : StartupHSMach.HSM.warm_pair n2xc_42_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_42_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_42 (StartupHSMach.HSM.win n2lg_42 5 8 (length n2lg_42)) n2xc_42_6.
Local Strategy expand [n2xc_42_5].
Lemma n2wx42_5 : StartupHSMach.HSM.warm_pair n2xc_42_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_42_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_42 (StartupHSMach.HSM.win n2lg_42 4 8 (length n2lg_42)) n2xc_42_5.
Local Strategy expand [n2xc_42_4].
Lemma n2wx42_4 : StartupHSMach.HSM.warm_pair n2xc_42_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_42_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_42 (StartupHSMach.HSM.win n2lg_42 3 8 (length n2lg_42)) n2xc_42_4.
Local Strategy expand [n2xc_42_3].
Lemma n2wx42_3 : StartupHSMach.HSM.warm_pair n2xc_42_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_42_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_42 (StartupHSMach.HSM.win n2lg_42 2 8 (length n2lg_42)) n2xc_42_3.
Local Strategy expand [n2xc_42_2].
Lemma n2wx42_2 : StartupHSMach.HSM.warm_pair n2xc_42_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_42_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_42 (StartupHSMach.HSM.win n2lg_42 1 8 (length n2lg_42)) n2xc_42_2.
Local Strategy expand [n2xc_42_1].
Lemma n2wx42_1 : StartupHSMach.HSM.warm_pair n2xc_42_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_42_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_42 (StartupHSMach.HSM.win n2lg_42 0 8 (length n2lg_42)) n2xc_42_1.
Local Strategy expand [n2xc_42_0].
Lemma n2wx42_0 : StartupHSMach.HSM.warm_pair n2xc_42_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2xE42 : AxSymExec3B.AX2B.mk_stxs n2bc_42 n2lg_42 AxSymExec3B.AX2B.nt_empty = n2xc_42_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win n2bc_42 n2lg_42 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition n2sc_42 := StartupHSMach.HSM.cl_scan n2bc_42 n2fs_42 n2xc_42_0.
Local Strategy expand [n2sc_42].
Lemma n2ws42 : StartupHSMach.HSM.warm_pair n2sc_42 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2gl_42 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_42)) (fst n2xc_42_0).
Local Strategy expand [n2gl_42].
Lemma n2wl42 : AsanStartupCertN2k.N2K.warm_pt n2gl_42 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_42_0 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_42 (fst n2xc_42_0) n2gl_42 (StartupHSMach.HSM.win (s_know n2fs_42) 0 32 (length (s_know n2fs_42))) (StartupHSMach.HSM.win (fst (fst n2sc_42)) 0 32 (length (s_know n2fs_42))).
Local Strategy expand [n2en_42_0].
Lemma n2we42_0 : StartupHSMach.HSM.warm_list n2en_42_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_42_1 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_42 (fst n2xc_42_0) n2gl_42 (StartupHSMach.HSM.win (s_know n2fs_42) 1 32 (length (s_know n2fs_42))) (StartupHSMach.HSM.win (fst (fst n2sc_42)) 1 32 (length (s_know n2fs_42))).
Local Strategy expand [n2en_42_1].
Lemma n2we42_1 : StartupHSMach.HSM.warm_list n2en_42_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_42_2 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_42 (fst n2xc_42_0) n2gl_42 (StartupHSMach.HSM.win (s_know n2fs_42) 2 32 (length (s_know n2fs_42))) (StartupHSMach.HSM.win (fst (fst n2sc_42)) 2 32 (length (s_know n2fs_42))).
Local Strategy expand [n2en_42_2].
Lemma n2we42_2 : StartupHSMach.HSM.warm_list n2en_42_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_42_3 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_42 (fst n2xc_42_0) n2gl_42 (StartupHSMach.HSM.win (s_know n2fs_42) 3 32 (length (s_know n2fs_42))) (StartupHSMach.HSM.win (fst (fst n2sc_42)) 3 32 (length (s_know n2fs_42))).
Local Strategy expand [n2en_42_3].
Lemma n2we42_3 : StartupHSMach.HSM.warm_list n2en_42_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_42_4 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_42 (fst n2xc_42_0) n2gl_42 (StartupHSMach.HSM.win (s_know n2fs_42) 4 32 (length (s_know n2fs_42))) (StartupHSMach.HSM.win (fst (fst n2sc_42)) 4 32 (length (s_know n2fs_42))).
Local Strategy expand [n2en_42_4].
Lemma n2we42_4 : StartupHSMach.HSM.warm_list n2en_42_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_42_5 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_42 (fst n2xc_42_0) n2gl_42 (StartupHSMach.HSM.win (s_know n2fs_42) 5 32 (length (s_know n2fs_42))) (StartupHSMach.HSM.win (fst (fst n2sc_42)) 5 32 (length (s_know n2fs_42))).
Local Strategy expand [n2en_42_5].
Lemma n2we42_5 : StartupHSMach.HSM.warm_list n2en_42_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_42_6 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_42 (fst n2xc_42_0) n2gl_42 (StartupHSMach.HSM.win (s_know n2fs_42) 6 32 (length (s_know n2fs_42))) (StartupHSMach.HSM.win (fst (fst n2sc_42)) 6 32 (length (s_know n2fs_42))).
Local Strategy expand [n2en_42_6].
Lemma n2we42_6 : StartupHSMach.HSM.warm_list n2en_42_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_42_7 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_42 (fst n2xc_42_0) n2gl_42 (StartupHSMach.HSM.win (s_know n2fs_42) 7 32 (length (s_know n2fs_42))) (StartupHSMach.HSM.win (fst (fst n2sc_42)) 7 32 (length (s_know n2fs_42))).
Local Strategy expand [n2en_42_7].
Lemma n2we42_7 : StartupHSMach.HSM.warm_list n2en_42_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_42_8 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_42 (fst n2xc_42_0) n2gl_42 (StartupHSMach.HSM.win (s_know n2fs_42) 8 32 (length (s_know n2fs_42))) (StartupHSMach.HSM.win (fst (fst n2sc_42)) 8 32 (length (s_know n2fs_42))).
Local Strategy expand [n2en_42_8].
Lemma n2we42_8 : StartupHSMach.HSM.warm_list n2en_42_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_42_9 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_42 (fst n2xc_42_0) n2gl_42 (StartupHSMach.HSM.win (s_know n2fs_42) 9 32 (length (s_know n2fs_42))) (StartupHSMach.HSM.win (fst (fst n2sc_42)) 9 32 (length (s_know n2fs_42))).
Local Strategy expand [n2en_42_9].
Lemma n2we42_9 : StartupHSMach.HSM.warm_list n2en_42_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_42_10 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_42 (fst n2xc_42_0) n2gl_42 (StartupHSMach.HSM.win (s_know n2fs_42) 10 32 (length (s_know n2fs_42))) (StartupHSMach.HSM.win (fst (fst n2sc_42)) 10 32 (length (s_know n2fs_42))).
Local Strategy expand [n2en_42_10].
Lemma n2we42_10 : StartupHSMach.HSM.warm_list n2en_42_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_42_11 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_42 (fst n2xc_42_0) n2gl_42 (StartupHSMach.HSM.win (s_know n2fs_42) 11 32 (length (s_know n2fs_42))) (StartupHSMach.HSM.win (fst (fst n2sc_42)) 11 32 (length (s_know n2fs_42))).
Local Strategy expand [n2en_42_11].
Lemma n2we42_11 : StartupHSMach.HSM.warm_list n2en_42_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_42_12 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_42 (fst n2xc_42_0) n2gl_42 (StartupHSMach.HSM.win (s_know n2fs_42) 12 32 (length (s_know n2fs_42))) (StartupHSMach.HSM.win (fst (fst n2sc_42)) 12 32 (length (s_know n2fs_42))).
Local Strategy expand [n2en_42_12].
Lemma n2we42_12 : StartupHSMach.HSM.warm_list n2en_42_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_42_13 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_42 (fst n2xc_42_0) n2gl_42 (StartupHSMach.HSM.win (s_know n2fs_42) 13 32 (length (s_know n2fs_42))) (StartupHSMach.HSM.win (fst (fst n2sc_42)) 13 32 (length (s_know n2fs_42))).
Local Strategy expand [n2en_42_13].
Lemma n2we42_13 : StartupHSMach.HSM.warm_list n2en_42_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_42_14 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_42 (fst n2xc_42_0) n2gl_42 (StartupHSMach.HSM.win (s_know n2fs_42) 14 32 (length (s_know n2fs_42))) (StartupHSMach.HSM.win (fst (fst n2sc_42)) 14 32 (length (s_know n2fs_42))).
Local Strategy expand [n2en_42_14].
Lemma n2we42_14 : StartupHSMach.HSM.warm_list n2en_42_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_42_15 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_42 (fst n2xc_42_0) n2gl_42 (StartupHSMach.HSM.win (s_know n2fs_42) 15 32 (length (s_know n2fs_42))) (StartupHSMach.HSM.win (fst (fst n2sc_42)) 15 32 (length (s_know n2fs_42))).
Local Strategy expand [n2en_42_15].
Lemma n2we42_15 : StartupHSMach.HSM.warm_list n2en_42_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_42_16 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_42 (fst n2xc_42_0) n2gl_42 (StartupHSMach.HSM.win (s_know n2fs_42) 16 32 (length (s_know n2fs_42))) (StartupHSMach.HSM.win (fst (fst n2sc_42)) 16 32 (length (s_know n2fs_42))).
Local Strategy expand [n2en_42_16].
Lemma n2we42_16 : StartupHSMach.HSM.warm_list n2en_42_16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_42_17 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_42 (fst n2xc_42_0) n2gl_42 (StartupHSMach.HSM.win (s_know n2fs_42) 17 32 (length (s_know n2fs_42))) (StartupHSMach.HSM.win (fst (fst n2sc_42)) 17 32 (length (s_know n2fs_42))).
Local Strategy expand [n2en_42_17].
Lemma n2we42_17 : StartupHSMach.HSM.warm_list n2en_42_17 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_42_18 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_42 (fst n2xc_42_0) n2gl_42 (StartupHSMach.HSM.win (s_know n2fs_42) 18 32 (length (s_know n2fs_42))) (StartupHSMach.HSM.win (fst (fst n2sc_42)) 18 32 (length (s_know n2fs_42))).
Local Strategy expand [n2en_42_18].
Lemma n2we42_18 : StartupHSMach.HSM.warm_list n2en_42_18 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_42_19 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_42 (fst n2xc_42_0) n2gl_42 (StartupHSMach.HSM.win (s_know n2fs_42) 19 32 (length (s_know n2fs_42))) (StartupHSMach.HSM.win (fst (fst n2sc_42)) 19 32 (length (s_know n2fs_42))).
Local Strategy expand [n2en_42_19].
Lemma n2we42_19 : StartupHSMach.HSM.warm_list n2en_42_19 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_42_20 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_42 (fst n2xc_42_0) n2gl_42 (StartupHSMach.HSM.win (s_know n2fs_42) 20 32 (length (s_know n2fs_42))) (StartupHSMach.HSM.win (fst (fst n2sc_42)) 20 32 (length (s_know n2fs_42))).
Local Strategy expand [n2en_42_20].
Lemma n2we42_20 : StartupHSMach.HSM.warm_list n2en_42_20 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_42_21 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_42 (fst n2xc_42_0) n2gl_42 (StartupHSMach.HSM.win (s_know n2fs_42) 21 32 (length (s_know n2fs_42))) (StartupHSMach.HSM.win (fst (fst n2sc_42)) 21 32 (length (s_know n2fs_42))).
Local Strategy expand [n2en_42_21].
Lemma n2we42_21 : StartupHSMach.HSM.warm_list n2en_42_21 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_42_22 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_42 (fst n2xc_42_0) n2gl_42 (StartupHSMach.HSM.win (s_know n2fs_42) 22 32 (length (s_know n2fs_42))) (StartupHSMach.HSM.win (fst (fst n2sc_42)) 22 32 (length (s_know n2fs_42))).
Local Strategy expand [n2en_42_22].
Lemma n2we42_22 : StartupHSMach.HSM.warm_list n2en_42_22 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_42_23 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_42 (fst n2xc_42_0) n2gl_42 (StartupHSMach.HSM.win (s_know n2fs_42) 23 32 (length (s_know n2fs_42))) (StartupHSMach.HSM.win (fst (fst n2sc_42)) 23 32 (length (s_know n2fs_42))).
Local Strategy expand [n2en_42_23].
Lemma n2we42_23 : StartupHSMach.HSM.warm_list n2en_42_23 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_42_24 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_42 (fst n2xc_42_0) n2gl_42 (StartupHSMach.HSM.win (s_know n2fs_42) 24 32 (length (s_know n2fs_42))) (StartupHSMach.HSM.win (fst (fst n2sc_42)) 24 32 (length (s_know n2fs_42))).
Local Strategy expand [n2en_42_24].
Lemma n2we42_24 : StartupHSMach.HSM.warm_list n2en_42_24 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_42_25 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_42 (fst n2xc_42_0) n2gl_42 (StartupHSMach.HSM.win (s_know n2fs_42) 25 32 (length (s_know n2fs_42))) (StartupHSMach.HSM.win (fst (fst n2sc_42)) 25 32 (length (s_know n2fs_42))).
Local Strategy expand [n2en_42_25].
Lemma n2we42_25 : StartupHSMach.HSM.warm_list n2en_42_25 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_42_26 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_42 (fst n2xc_42_0) n2gl_42 (StartupHSMach.HSM.win (s_know n2fs_42) 26 32 (length (s_know n2fs_42))) (StartupHSMach.HSM.win (fst (fst n2sc_42)) 26 32 (length (s_know n2fs_42))).
Local Strategy expand [n2en_42_26].
Lemma n2we42_26 : StartupHSMach.HSM.warm_list n2en_42_26 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_42_27 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_42 (fst n2xc_42_0) n2gl_42 (StartupHSMach.HSM.win (s_know n2fs_42) 27 32 (length (s_know n2fs_42))) (StartupHSMach.HSM.win (fst (fst n2sc_42)) 27 32 (length (s_know n2fs_42))).
Local Strategy expand [n2en_42_27].
Lemma n2we42_27 : StartupHSMach.HSM.warm_list n2en_42_27 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_42_28 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_42 (fst n2xc_42_0) n2gl_42 (StartupHSMach.HSM.win (s_know n2fs_42) 28 32 (length (s_know n2fs_42))) (StartupHSMach.HSM.win (fst (fst n2sc_42)) 28 32 (length (s_know n2fs_42))).
Local Strategy expand [n2en_42_28].
Lemma n2we42_28 : StartupHSMach.HSM.warm_list n2en_42_28 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_42_29 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_42 (fst n2xc_42_0) n2gl_42 (StartupHSMach.HSM.win (s_know n2fs_42) 29 32 (length (s_know n2fs_42))) (StartupHSMach.HSM.win (fst (fst n2sc_42)) 29 32 (length (s_know n2fs_42))).
Local Strategy expand [n2en_42_29].
Lemma n2we42_29 : StartupHSMach.HSM.warm_list n2en_42_29 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_42_30 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_42 (fst n2xc_42_0) n2gl_42 (StartupHSMach.HSM.win (s_know n2fs_42) 30 32 (length (s_know n2fs_42))) (StartupHSMach.HSM.win (fst (fst n2sc_42)) 30 32 (length (s_know n2fs_42))).
Local Strategy expand [n2en_42_30].
Lemma n2we42_30 : StartupHSMach.HSM.warm_list n2en_42_30 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_42_31 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_42 (fst n2xc_42_0) n2gl_42 (StartupHSMach.HSM.win (s_know n2fs_42) 31 32 (length (s_know n2fs_42))) (StartupHSMach.HSM.win (fst (fst n2sc_42)) 31 32 (length (s_know n2fs_42))).
Local Strategy expand [n2en_42_31].
Lemma n2we42_31 : StartupHSMach.HSM.warm_list n2en_42_31 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_42 : list kentry := concat [n2en_42_0; n2en_42_1; n2en_42_2; n2en_42_3; n2en_42_4; n2en_42_5; n2en_42_6; n2en_42_7; n2en_42_8; n2en_42_9; n2en_42_10; n2en_42_11; n2en_42_12; n2en_42_13; n2en_42_14; n2en_42_15; n2en_42_16; n2en_42_17; n2en_42_18; n2en_42_19; n2en_42_20; n2en_42_21; n2en_42_22; n2en_42_23; n2en_42_24; n2en_42_25; n2en_42_26; n2en_42_27; n2en_42_28; n2en_42_29; n2en_42_30; n2en_42_31].
Local Strategy expand [n2en_42].
Lemma n2eE42 : AxSymExec3B.AX2B.entriesG n2bc_42 (fst n2xc_42_0) n2gl_42 (s_know n2fs_42) (fst (fst n2sc_42)) = n2en_42.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win n2bc_42 (fst n2xc_42_0) n2gl_42 (s_know n2fs_42) (fst (fst n2sc_42)) 32 eq_refl). reflexivity. Qed.
Definition n2st_42 : acs := StartupHSMach.HSM.cl_mk NX0 n2st_41 n2fs_42 (StartupHSMach.HSM.cl_kn n2fs_42 n2lg_42 (StartupHSMach.HSM.cl_sp n2bc_42 n2xc_42_0) n2en_42).
Local Strategy expand [n2st_42].
Lemma n2wt42 : StartupHSMach.HSM.warm_acs n2st_42 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2q_42 : plan := StartupHSMach.HSM.rest 1 n2q_41.
Local Strategy expand [n2q_42].
Lemma n2gE42 : StartupHSMach.HSM.cl_log n2fs_42 = n2lg_42.
Proof. exact eq_refl. Qed.
Lemma n2xF42 : StartupHSMach.HSM.cl_stx n2bc_42 n2lg_42 = n2xc_42_0.
Proof. exact n2xE42. Qed.
Lemma n2sE42 : StartupHSMach.HSM.cl_scan n2bc_42 n2fs_42 n2xc_42_0 = n2sc_42.
Proof. exact eq_refl. Qed.
Lemma n2lE42 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_42)) (fst n2xc_42_0) = n2gl_42.
Proof. exact eq_refl. Qed.
Lemma n2eF42 : StartupHSMach.HSM.cl_en n2bc_42 n2fs_42 n2xc_42_0 (StartupHSMach.HSM.cl_scan n2bc_42 n2fs_42 n2xc_42_0) = n2en_42.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite n2sE42. rewrite n2lE42. exact n2eE42. Qed.
Lemma n2cc42 : StartupHSRunCut.RCUT.rcut_close NX0 n2bc_42 n2st_41 n2fs_42 = Some n2st_42.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts NX0 n2bc_42 n2st_41 n2fs_42). rewrite n2gE42. rewrite n2xF42. rewrite n2eF42. exact eq_refl. Qed.
Lemma n2ra42 : StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_42 n2kx_42 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_41 ++ STOPS ASAN) (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat (StartupHSRunCut.RCUT.rcut_start n2st_41) = n2l_42_7.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_42_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_42_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_42_3; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_42_4; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_42_5; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_42_6; reflexivity|]. unfold n2l_42_7; reflexivity. Qed.
Lemma n2bk42 : StartupHSRunCut.RCUT.rcut_bc n2st_41 = n2bc_42.
Proof. unfold n2bc_42. reflexivity. Qed.
Lemma n2kk42 : StartupHSRunCut.RCUT.rcut_kx n2st_41 = n2kx_42.
Proof. unfold n2kx_42. reflexivity. Qed.
Lemma n2qr42 : n2q_41 = PRun (AsanStartupCertNCm.NCM.pr_stops n2q_41) (AsanStartupCertNCm.NCM.pr_k n2q_41).
Proof. vm_cast_no_check (@eq_refl plan n2q_41). Qed.
Lemma n2fk42 : fresh_ok NX0 n2st_41 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2lq42 : Nat.leb (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e42 : CK 2959 n2st_41 n2q_41 = CK 2958 n2st_42 n2q_42.
Proof. pose proof n2cc42 as H0. unfold n2fs_42 in H0. refine (eq_trans (f_equal (fun p => CK 2959 n2st_41 p) n2qr42) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2958 n2st_41 (AsanStartupCertNCm.NCM.pr_stops n2q_41) (AsanStartupCertNCm.NCM.pr_k n2q_41) (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat n2bc_42 n2kx_42 n2l_42_7 n2st_42 n2bk42 n2kk42 n2fk42 n2lq42 n2ra42 H0) as H. change (AsanStartupCertNCm.NCM.pr_k n2q_41) with n2q_42 in H. exact H. Qed.
Definition n2bc_43 := StartupHSRunCut.RCUT.rcut_bc n2st_42.
Local Strategy expand [n2bc_43].
Definition n2kx_43 := StartupHSRunCut.RCUT.rcut_kx n2st_42.
Local Strategy expand [n2kx_43].
Definition n2l_43_1 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_43 n2kx_43 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_42 ++ STOPS ASAN) 400 (StartupHSRunCut.RCUT.rcut_start n2st_42).
Local Strategy expand [n2l_43_1].
Lemma n2w43_1 : AsanStartupCertNCm.NCM.warm_rcl n2l_43_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_43_2 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_43 n2kx_43 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_42 ++ STOPS ASAN) 400 n2l_43_1.
Local Strategy expand [n2l_43_2].
Lemma n2w43_2 : AsanStartupCertNCm.NCM.warm_rcl n2l_43_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_43_3 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_43 n2kx_43 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_42 ++ STOPS ASAN) 400 n2l_43_2.
Local Strategy expand [n2l_43_3].
Lemma n2w43_3 : AsanStartupCertNCm.NCM.warm_rcl n2l_43_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_43_4 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_43 n2kx_43 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_42 ++ STOPS ASAN) 400 n2l_43_3.
Local Strategy expand [n2l_43_4].
Lemma n2w43_4 : AsanStartupCertNCm.NCM.warm_rcl n2l_43_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_43_5 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_43 n2kx_43 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_42 ++ STOPS ASAN) 400 n2l_43_4.
Local Strategy expand [n2l_43_5].
Lemma n2w43_5 : AsanStartupCertNCm.NCM.warm_rcl n2l_43_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_43_6 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_43 n2kx_43 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_42 ++ STOPS ASAN) 400 n2l_43_5.
Local Strategy expand [n2l_43_6].
Lemma n2w43_6 : AsanStartupCertNCm.NCM.warm_rcl n2l_43_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_43_7 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_43 n2kx_43 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_42 ++ STOPS ASAN) 400 n2l_43_6.
Local Strategy expand [n2l_43_7].
Lemma n2w43_7 : AsanStartupCertNCm.NCM.warm_rcl n2l_43_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2fs_43 : sym_state := StartupHSRunCut.RCUT.rcut_fin ASEGS n2bc_43 n2kx_43 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_42 ++ STOPS ASAN) (BF - (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat) n2l_43_7.
Local Strategy expand [n2fs_43].
Lemma n2wf43 : StartupHSMach.HSM.warm_ss n2fs_43 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2lg_43 : list sentry := StartupHSMach.HSM.cl_log n2fs_43.
Local Strategy expand [n2lg_43].
Lemma n2wg43 : StartupHSMach.HSM.warm_list n2lg_43 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_43_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [n2xc_43_8].
Definition n2xc_43_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_43 (StartupHSMach.HSM.win n2lg_43 7 8 (length n2lg_43)) n2xc_43_8.
Local Strategy expand [n2xc_43_7].
Lemma n2wx43_7 : StartupHSMach.HSM.warm_pair n2xc_43_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_43_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_43 (StartupHSMach.HSM.win n2lg_43 6 8 (length n2lg_43)) n2xc_43_7.
Local Strategy expand [n2xc_43_6].
Lemma n2wx43_6 : StartupHSMach.HSM.warm_pair n2xc_43_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_43_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_43 (StartupHSMach.HSM.win n2lg_43 5 8 (length n2lg_43)) n2xc_43_6.
Local Strategy expand [n2xc_43_5].
Lemma n2wx43_5 : StartupHSMach.HSM.warm_pair n2xc_43_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_43_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_43 (StartupHSMach.HSM.win n2lg_43 4 8 (length n2lg_43)) n2xc_43_5.
Local Strategy expand [n2xc_43_4].
Lemma n2wx43_4 : StartupHSMach.HSM.warm_pair n2xc_43_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_43_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_43 (StartupHSMach.HSM.win n2lg_43 3 8 (length n2lg_43)) n2xc_43_4.
Local Strategy expand [n2xc_43_3].
Lemma n2wx43_3 : StartupHSMach.HSM.warm_pair n2xc_43_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_43_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_43 (StartupHSMach.HSM.win n2lg_43 2 8 (length n2lg_43)) n2xc_43_3.
Local Strategy expand [n2xc_43_2].
Lemma n2wx43_2 : StartupHSMach.HSM.warm_pair n2xc_43_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_43_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_43 (StartupHSMach.HSM.win n2lg_43 1 8 (length n2lg_43)) n2xc_43_2.
Local Strategy expand [n2xc_43_1].
Lemma n2wx43_1 : StartupHSMach.HSM.warm_pair n2xc_43_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_43_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_43 (StartupHSMach.HSM.win n2lg_43 0 8 (length n2lg_43)) n2xc_43_1.
Local Strategy expand [n2xc_43_0].
Lemma n2wx43_0 : StartupHSMach.HSM.warm_pair n2xc_43_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2xE43 : AxSymExec3B.AX2B.mk_stxs n2bc_43 n2lg_43 AxSymExec3B.AX2B.nt_empty = n2xc_43_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win n2bc_43 n2lg_43 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition n2sc_43 := StartupHSMach.HSM.cl_scan n2bc_43 n2fs_43 n2xc_43_0.
Local Strategy expand [n2sc_43].
Lemma n2ws43 : StartupHSMach.HSM.warm_pair n2sc_43 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2gl_43 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_43)) (fst n2xc_43_0).
Local Strategy expand [n2gl_43].
Lemma n2wl43 : AsanStartupCertN2k.N2K.warm_pt n2gl_43 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_43_0 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_43 (fst n2xc_43_0) n2gl_43 (StartupHSMach.HSM.win (s_know n2fs_43) 0 32 (length (s_know n2fs_43))) (StartupHSMach.HSM.win (fst (fst n2sc_43)) 0 32 (length (s_know n2fs_43))).
Local Strategy expand [n2en_43_0].
Lemma n2we43_0 : StartupHSMach.HSM.warm_list n2en_43_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_43_1 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_43 (fst n2xc_43_0) n2gl_43 (StartupHSMach.HSM.win (s_know n2fs_43) 1 32 (length (s_know n2fs_43))) (StartupHSMach.HSM.win (fst (fst n2sc_43)) 1 32 (length (s_know n2fs_43))).
Local Strategy expand [n2en_43_1].
Lemma n2we43_1 : StartupHSMach.HSM.warm_list n2en_43_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_43_2 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_43 (fst n2xc_43_0) n2gl_43 (StartupHSMach.HSM.win (s_know n2fs_43) 2 32 (length (s_know n2fs_43))) (StartupHSMach.HSM.win (fst (fst n2sc_43)) 2 32 (length (s_know n2fs_43))).
Local Strategy expand [n2en_43_2].
Lemma n2we43_2 : StartupHSMach.HSM.warm_list n2en_43_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_43_3 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_43 (fst n2xc_43_0) n2gl_43 (StartupHSMach.HSM.win (s_know n2fs_43) 3 32 (length (s_know n2fs_43))) (StartupHSMach.HSM.win (fst (fst n2sc_43)) 3 32 (length (s_know n2fs_43))).
Local Strategy expand [n2en_43_3].
Lemma n2we43_3 : StartupHSMach.HSM.warm_list n2en_43_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_43_4 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_43 (fst n2xc_43_0) n2gl_43 (StartupHSMach.HSM.win (s_know n2fs_43) 4 32 (length (s_know n2fs_43))) (StartupHSMach.HSM.win (fst (fst n2sc_43)) 4 32 (length (s_know n2fs_43))).
Local Strategy expand [n2en_43_4].
Lemma n2we43_4 : StartupHSMach.HSM.warm_list n2en_43_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_43_5 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_43 (fst n2xc_43_0) n2gl_43 (StartupHSMach.HSM.win (s_know n2fs_43) 5 32 (length (s_know n2fs_43))) (StartupHSMach.HSM.win (fst (fst n2sc_43)) 5 32 (length (s_know n2fs_43))).
Local Strategy expand [n2en_43_5].
Lemma n2we43_5 : StartupHSMach.HSM.warm_list n2en_43_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_43_6 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_43 (fst n2xc_43_0) n2gl_43 (StartupHSMach.HSM.win (s_know n2fs_43) 6 32 (length (s_know n2fs_43))) (StartupHSMach.HSM.win (fst (fst n2sc_43)) 6 32 (length (s_know n2fs_43))).
Local Strategy expand [n2en_43_6].
Lemma n2we43_6 : StartupHSMach.HSM.warm_list n2en_43_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_43_7 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_43 (fst n2xc_43_0) n2gl_43 (StartupHSMach.HSM.win (s_know n2fs_43) 7 32 (length (s_know n2fs_43))) (StartupHSMach.HSM.win (fst (fst n2sc_43)) 7 32 (length (s_know n2fs_43))).
Local Strategy expand [n2en_43_7].
Lemma n2we43_7 : StartupHSMach.HSM.warm_list n2en_43_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_43_8 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_43 (fst n2xc_43_0) n2gl_43 (StartupHSMach.HSM.win (s_know n2fs_43) 8 32 (length (s_know n2fs_43))) (StartupHSMach.HSM.win (fst (fst n2sc_43)) 8 32 (length (s_know n2fs_43))).
Local Strategy expand [n2en_43_8].
Lemma n2we43_8 : StartupHSMach.HSM.warm_list n2en_43_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_43_9 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_43 (fst n2xc_43_0) n2gl_43 (StartupHSMach.HSM.win (s_know n2fs_43) 9 32 (length (s_know n2fs_43))) (StartupHSMach.HSM.win (fst (fst n2sc_43)) 9 32 (length (s_know n2fs_43))).
Local Strategy expand [n2en_43_9].
Lemma n2we43_9 : StartupHSMach.HSM.warm_list n2en_43_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_43_10 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_43 (fst n2xc_43_0) n2gl_43 (StartupHSMach.HSM.win (s_know n2fs_43) 10 32 (length (s_know n2fs_43))) (StartupHSMach.HSM.win (fst (fst n2sc_43)) 10 32 (length (s_know n2fs_43))).
Local Strategy expand [n2en_43_10].
Lemma n2we43_10 : StartupHSMach.HSM.warm_list n2en_43_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_43_11 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_43 (fst n2xc_43_0) n2gl_43 (StartupHSMach.HSM.win (s_know n2fs_43) 11 32 (length (s_know n2fs_43))) (StartupHSMach.HSM.win (fst (fst n2sc_43)) 11 32 (length (s_know n2fs_43))).
Local Strategy expand [n2en_43_11].
Lemma n2we43_11 : StartupHSMach.HSM.warm_list n2en_43_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_43_12 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_43 (fst n2xc_43_0) n2gl_43 (StartupHSMach.HSM.win (s_know n2fs_43) 12 32 (length (s_know n2fs_43))) (StartupHSMach.HSM.win (fst (fst n2sc_43)) 12 32 (length (s_know n2fs_43))).
Local Strategy expand [n2en_43_12].
Lemma n2we43_12 : StartupHSMach.HSM.warm_list n2en_43_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_43_13 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_43 (fst n2xc_43_0) n2gl_43 (StartupHSMach.HSM.win (s_know n2fs_43) 13 32 (length (s_know n2fs_43))) (StartupHSMach.HSM.win (fst (fst n2sc_43)) 13 32 (length (s_know n2fs_43))).
Local Strategy expand [n2en_43_13].
Lemma n2we43_13 : StartupHSMach.HSM.warm_list n2en_43_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_43_14 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_43 (fst n2xc_43_0) n2gl_43 (StartupHSMach.HSM.win (s_know n2fs_43) 14 32 (length (s_know n2fs_43))) (StartupHSMach.HSM.win (fst (fst n2sc_43)) 14 32 (length (s_know n2fs_43))).
Local Strategy expand [n2en_43_14].
Lemma n2we43_14 : StartupHSMach.HSM.warm_list n2en_43_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_43_15 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_43 (fst n2xc_43_0) n2gl_43 (StartupHSMach.HSM.win (s_know n2fs_43) 15 32 (length (s_know n2fs_43))) (StartupHSMach.HSM.win (fst (fst n2sc_43)) 15 32 (length (s_know n2fs_43))).
Local Strategy expand [n2en_43_15].
Lemma n2we43_15 : StartupHSMach.HSM.warm_list n2en_43_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_43_16 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_43 (fst n2xc_43_0) n2gl_43 (StartupHSMach.HSM.win (s_know n2fs_43) 16 32 (length (s_know n2fs_43))) (StartupHSMach.HSM.win (fst (fst n2sc_43)) 16 32 (length (s_know n2fs_43))).
Local Strategy expand [n2en_43_16].
Lemma n2we43_16 : StartupHSMach.HSM.warm_list n2en_43_16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_43_17 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_43 (fst n2xc_43_0) n2gl_43 (StartupHSMach.HSM.win (s_know n2fs_43) 17 32 (length (s_know n2fs_43))) (StartupHSMach.HSM.win (fst (fst n2sc_43)) 17 32 (length (s_know n2fs_43))).
Local Strategy expand [n2en_43_17].
Lemma n2we43_17 : StartupHSMach.HSM.warm_list n2en_43_17 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_43_18 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_43 (fst n2xc_43_0) n2gl_43 (StartupHSMach.HSM.win (s_know n2fs_43) 18 32 (length (s_know n2fs_43))) (StartupHSMach.HSM.win (fst (fst n2sc_43)) 18 32 (length (s_know n2fs_43))).
Local Strategy expand [n2en_43_18].
Lemma n2we43_18 : StartupHSMach.HSM.warm_list n2en_43_18 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_43_19 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_43 (fst n2xc_43_0) n2gl_43 (StartupHSMach.HSM.win (s_know n2fs_43) 19 32 (length (s_know n2fs_43))) (StartupHSMach.HSM.win (fst (fst n2sc_43)) 19 32 (length (s_know n2fs_43))).
Local Strategy expand [n2en_43_19].
Lemma n2we43_19 : StartupHSMach.HSM.warm_list n2en_43_19 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_43_20 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_43 (fst n2xc_43_0) n2gl_43 (StartupHSMach.HSM.win (s_know n2fs_43) 20 32 (length (s_know n2fs_43))) (StartupHSMach.HSM.win (fst (fst n2sc_43)) 20 32 (length (s_know n2fs_43))).
Local Strategy expand [n2en_43_20].
Lemma n2we43_20 : StartupHSMach.HSM.warm_list n2en_43_20 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_43_21 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_43 (fst n2xc_43_0) n2gl_43 (StartupHSMach.HSM.win (s_know n2fs_43) 21 32 (length (s_know n2fs_43))) (StartupHSMach.HSM.win (fst (fst n2sc_43)) 21 32 (length (s_know n2fs_43))).
Local Strategy expand [n2en_43_21].
Lemma n2we43_21 : StartupHSMach.HSM.warm_list n2en_43_21 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_43_22 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_43 (fst n2xc_43_0) n2gl_43 (StartupHSMach.HSM.win (s_know n2fs_43) 22 32 (length (s_know n2fs_43))) (StartupHSMach.HSM.win (fst (fst n2sc_43)) 22 32 (length (s_know n2fs_43))).
Local Strategy expand [n2en_43_22].
Lemma n2we43_22 : StartupHSMach.HSM.warm_list n2en_43_22 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_43_23 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_43 (fst n2xc_43_0) n2gl_43 (StartupHSMach.HSM.win (s_know n2fs_43) 23 32 (length (s_know n2fs_43))) (StartupHSMach.HSM.win (fst (fst n2sc_43)) 23 32 (length (s_know n2fs_43))).
Local Strategy expand [n2en_43_23].
Lemma n2we43_23 : StartupHSMach.HSM.warm_list n2en_43_23 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_43_24 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_43 (fst n2xc_43_0) n2gl_43 (StartupHSMach.HSM.win (s_know n2fs_43) 24 32 (length (s_know n2fs_43))) (StartupHSMach.HSM.win (fst (fst n2sc_43)) 24 32 (length (s_know n2fs_43))).
Local Strategy expand [n2en_43_24].
Lemma n2we43_24 : StartupHSMach.HSM.warm_list n2en_43_24 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_43_25 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_43 (fst n2xc_43_0) n2gl_43 (StartupHSMach.HSM.win (s_know n2fs_43) 25 32 (length (s_know n2fs_43))) (StartupHSMach.HSM.win (fst (fst n2sc_43)) 25 32 (length (s_know n2fs_43))).
Local Strategy expand [n2en_43_25].
Lemma n2we43_25 : StartupHSMach.HSM.warm_list n2en_43_25 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_43_26 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_43 (fst n2xc_43_0) n2gl_43 (StartupHSMach.HSM.win (s_know n2fs_43) 26 32 (length (s_know n2fs_43))) (StartupHSMach.HSM.win (fst (fst n2sc_43)) 26 32 (length (s_know n2fs_43))).
Local Strategy expand [n2en_43_26].
Lemma n2we43_26 : StartupHSMach.HSM.warm_list n2en_43_26 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_43_27 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_43 (fst n2xc_43_0) n2gl_43 (StartupHSMach.HSM.win (s_know n2fs_43) 27 32 (length (s_know n2fs_43))) (StartupHSMach.HSM.win (fst (fst n2sc_43)) 27 32 (length (s_know n2fs_43))).
Local Strategy expand [n2en_43_27].
Lemma n2we43_27 : StartupHSMach.HSM.warm_list n2en_43_27 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_43_28 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_43 (fst n2xc_43_0) n2gl_43 (StartupHSMach.HSM.win (s_know n2fs_43) 28 32 (length (s_know n2fs_43))) (StartupHSMach.HSM.win (fst (fst n2sc_43)) 28 32 (length (s_know n2fs_43))).
Local Strategy expand [n2en_43_28].
Lemma n2we43_28 : StartupHSMach.HSM.warm_list n2en_43_28 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_43_29 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_43 (fst n2xc_43_0) n2gl_43 (StartupHSMach.HSM.win (s_know n2fs_43) 29 32 (length (s_know n2fs_43))) (StartupHSMach.HSM.win (fst (fst n2sc_43)) 29 32 (length (s_know n2fs_43))).
Local Strategy expand [n2en_43_29].
Lemma n2we43_29 : StartupHSMach.HSM.warm_list n2en_43_29 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_43_30 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_43 (fst n2xc_43_0) n2gl_43 (StartupHSMach.HSM.win (s_know n2fs_43) 30 32 (length (s_know n2fs_43))) (StartupHSMach.HSM.win (fst (fst n2sc_43)) 30 32 (length (s_know n2fs_43))).
Local Strategy expand [n2en_43_30].
Lemma n2we43_30 : StartupHSMach.HSM.warm_list n2en_43_30 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_43_31 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_43 (fst n2xc_43_0) n2gl_43 (StartupHSMach.HSM.win (s_know n2fs_43) 31 32 (length (s_know n2fs_43))) (StartupHSMach.HSM.win (fst (fst n2sc_43)) 31 32 (length (s_know n2fs_43))).
Local Strategy expand [n2en_43_31].
Lemma n2we43_31 : StartupHSMach.HSM.warm_list n2en_43_31 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_43 : list kentry := concat [n2en_43_0; n2en_43_1; n2en_43_2; n2en_43_3; n2en_43_4; n2en_43_5; n2en_43_6; n2en_43_7; n2en_43_8; n2en_43_9; n2en_43_10; n2en_43_11; n2en_43_12; n2en_43_13; n2en_43_14; n2en_43_15; n2en_43_16; n2en_43_17; n2en_43_18; n2en_43_19; n2en_43_20; n2en_43_21; n2en_43_22; n2en_43_23; n2en_43_24; n2en_43_25; n2en_43_26; n2en_43_27; n2en_43_28; n2en_43_29; n2en_43_30; n2en_43_31].
Local Strategy expand [n2en_43].
Lemma n2eE43 : AxSymExec3B.AX2B.entriesG n2bc_43 (fst n2xc_43_0) n2gl_43 (s_know n2fs_43) (fst (fst n2sc_43)) = n2en_43.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win n2bc_43 (fst n2xc_43_0) n2gl_43 (s_know n2fs_43) (fst (fst n2sc_43)) 32 eq_refl). reflexivity. Qed.
Definition n2st_43 : acs := StartupHSMach.HSM.cl_mk NX0 n2st_42 n2fs_43 (StartupHSMach.HSM.cl_kn n2fs_43 n2lg_43 (StartupHSMach.HSM.cl_sp n2bc_43 n2xc_43_0) n2en_43).
Local Strategy expand [n2st_43].
Lemma n2wt43 : StartupHSMach.HSM.warm_acs n2st_43 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2q_43 : plan := StartupHSMach.HSM.rest 1 n2q_42.
Local Strategy expand [n2q_43].
Lemma n2gE43 : StartupHSMach.HSM.cl_log n2fs_43 = n2lg_43.
Proof. exact eq_refl. Qed.
Lemma n2xF43 : StartupHSMach.HSM.cl_stx n2bc_43 n2lg_43 = n2xc_43_0.
Proof. exact n2xE43. Qed.
Lemma n2sE43 : StartupHSMach.HSM.cl_scan n2bc_43 n2fs_43 n2xc_43_0 = n2sc_43.
Proof. exact eq_refl. Qed.
Lemma n2lE43 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_43)) (fst n2xc_43_0) = n2gl_43.
Proof. exact eq_refl. Qed.
Lemma n2eF43 : StartupHSMach.HSM.cl_en n2bc_43 n2fs_43 n2xc_43_0 (StartupHSMach.HSM.cl_scan n2bc_43 n2fs_43 n2xc_43_0) = n2en_43.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite n2sE43. rewrite n2lE43. exact n2eE43. Qed.
Lemma n2cc43 : StartupHSRunCut.RCUT.rcut_close NX0 n2bc_43 n2st_42 n2fs_43 = Some n2st_43.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts NX0 n2bc_43 n2st_42 n2fs_43). rewrite n2gE43. rewrite n2xF43. rewrite n2eF43. exact eq_refl. Qed.
Lemma n2ra43 : StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_43 n2kx_43 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_42 ++ STOPS ASAN) (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat (StartupHSRunCut.RCUT.rcut_start n2st_42) = n2l_43_7.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_43_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_43_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_43_3; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_43_4; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_43_5; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_43_6; reflexivity|]. unfold n2l_43_7; reflexivity. Qed.
Lemma n2bk43 : StartupHSRunCut.RCUT.rcut_bc n2st_42 = n2bc_43.
Proof. unfold n2bc_43. reflexivity. Qed.
Lemma n2kk43 : StartupHSRunCut.RCUT.rcut_kx n2st_42 = n2kx_43.
Proof. unfold n2kx_43. reflexivity. Qed.
Lemma n2qr43 : n2q_42 = PRun (AsanStartupCertNCm.NCM.pr_stops n2q_42) (AsanStartupCertNCm.NCM.pr_k n2q_42).
Proof. vm_cast_no_check (@eq_refl plan n2q_42). Qed.
Lemma n2fk43 : fresh_ok NX0 n2st_42 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2lq43 : Nat.leb (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e43 : CK 2958 n2st_42 n2q_42 = CK 2957 n2st_43 n2q_43.
Proof. pose proof n2cc43 as H0. unfold n2fs_43 in H0. refine (eq_trans (f_equal (fun p => CK 2958 n2st_42 p) n2qr43) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2957 n2st_42 (AsanStartupCertNCm.NCM.pr_stops n2q_42) (AsanStartupCertNCm.NCM.pr_k n2q_42) (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat n2bc_43 n2kx_43 n2l_43_7 n2st_43 n2bk43 n2kk43 n2fk43 n2lq43 n2ra43 H0) as H. change (AsanStartupCertNCm.NCM.pr_k n2q_42) with n2q_43 in H. exact H. Qed.
Definition n2bc_44 := StartupHSRunCut.RCUT.rcut_bc n2st_43.
Local Strategy expand [n2bc_44].
Definition n2kx_44 := StartupHSRunCut.RCUT.rcut_kx n2st_43.
Local Strategy expand [n2kx_44].
Definition n2l_44_1 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_44 n2kx_44 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_43 ++ STOPS ASAN) 400 (StartupHSRunCut.RCUT.rcut_start n2st_43).
Local Strategy expand [n2l_44_1].
Lemma n2w44_1 : AsanStartupCertNCm.NCM.warm_rcl n2l_44_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_44_2 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_44 n2kx_44 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_43 ++ STOPS ASAN) 400 n2l_44_1.
Local Strategy expand [n2l_44_2].
Lemma n2w44_2 : AsanStartupCertNCm.NCM.warm_rcl n2l_44_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_44_3 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_44 n2kx_44 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_43 ++ STOPS ASAN) 400 n2l_44_2.
Local Strategy expand [n2l_44_3].
Lemma n2w44_3 : AsanStartupCertNCm.NCM.warm_rcl n2l_44_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_44_4 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_44 n2kx_44 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_43 ++ STOPS ASAN) 400 n2l_44_3.
Local Strategy expand [n2l_44_4].
Lemma n2w44_4 : AsanStartupCertNCm.NCM.warm_rcl n2l_44_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_44_5 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_44 n2kx_44 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_43 ++ STOPS ASAN) 400 n2l_44_4.
Local Strategy expand [n2l_44_5].
Lemma n2w44_5 : AsanStartupCertNCm.NCM.warm_rcl n2l_44_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_44_6 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_44 n2kx_44 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_43 ++ STOPS ASAN) 400 n2l_44_5.
Local Strategy expand [n2l_44_6].
Lemma n2w44_6 : AsanStartupCertNCm.NCM.warm_rcl n2l_44_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_44_7 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_44 n2kx_44 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_43 ++ STOPS ASAN) 400 n2l_44_6.
Local Strategy expand [n2l_44_7].
Lemma n2w44_7 : AsanStartupCertNCm.NCM.warm_rcl n2l_44_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2fs_44 : sym_state := StartupHSRunCut.RCUT.rcut_fin ASEGS n2bc_44 n2kx_44 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_43 ++ STOPS ASAN) (BF - (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat) n2l_44_7.
Local Strategy expand [n2fs_44].
Lemma n2wf44 : StartupHSMach.HSM.warm_ss n2fs_44 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2lg_44 : list sentry := StartupHSMach.HSM.cl_log n2fs_44.
Local Strategy expand [n2lg_44].
Lemma n2wg44 : StartupHSMach.HSM.warm_list n2lg_44 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_44_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [n2xc_44_8].
Definition n2xc_44_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_44 (StartupHSMach.HSM.win n2lg_44 7 8 (length n2lg_44)) n2xc_44_8.
Local Strategy expand [n2xc_44_7].
Lemma n2wx44_7 : StartupHSMach.HSM.warm_pair n2xc_44_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_44_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_44 (StartupHSMach.HSM.win n2lg_44 6 8 (length n2lg_44)) n2xc_44_7.
Local Strategy expand [n2xc_44_6].
Lemma n2wx44_6 : StartupHSMach.HSM.warm_pair n2xc_44_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_44_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_44 (StartupHSMach.HSM.win n2lg_44 5 8 (length n2lg_44)) n2xc_44_6.
Local Strategy expand [n2xc_44_5].
Lemma n2wx44_5 : StartupHSMach.HSM.warm_pair n2xc_44_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_44_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_44 (StartupHSMach.HSM.win n2lg_44 4 8 (length n2lg_44)) n2xc_44_5.
Local Strategy expand [n2xc_44_4].
Lemma n2wx44_4 : StartupHSMach.HSM.warm_pair n2xc_44_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_44_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_44 (StartupHSMach.HSM.win n2lg_44 3 8 (length n2lg_44)) n2xc_44_4.
Local Strategy expand [n2xc_44_3].
Lemma n2wx44_3 : StartupHSMach.HSM.warm_pair n2xc_44_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_44_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_44 (StartupHSMach.HSM.win n2lg_44 2 8 (length n2lg_44)) n2xc_44_3.
Local Strategy expand [n2xc_44_2].
Lemma n2wx44_2 : StartupHSMach.HSM.warm_pair n2xc_44_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_44_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_44 (StartupHSMach.HSM.win n2lg_44 1 8 (length n2lg_44)) n2xc_44_2.
Local Strategy expand [n2xc_44_1].
Lemma n2wx44_1 : StartupHSMach.HSM.warm_pair n2xc_44_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_44_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_44 (StartupHSMach.HSM.win n2lg_44 0 8 (length n2lg_44)) n2xc_44_1.
Local Strategy expand [n2xc_44_0].
Lemma n2wx44_0 : StartupHSMach.HSM.warm_pair n2xc_44_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2xE44 : AxSymExec3B.AX2B.mk_stxs n2bc_44 n2lg_44 AxSymExec3B.AX2B.nt_empty = n2xc_44_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win n2bc_44 n2lg_44 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition n2sc_44 := StartupHSMach.HSM.cl_scan n2bc_44 n2fs_44 n2xc_44_0.
Local Strategy expand [n2sc_44].
Lemma n2ws44 : StartupHSMach.HSM.warm_pair n2sc_44 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2gl_44 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_44)) (fst n2xc_44_0).
Local Strategy expand [n2gl_44].
Lemma n2wl44 : AsanStartupCertN2k.N2K.warm_pt n2gl_44 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_44_0 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_44 (fst n2xc_44_0) n2gl_44 (StartupHSMach.HSM.win (s_know n2fs_44) 0 32 (length (s_know n2fs_44))) (StartupHSMach.HSM.win (fst (fst n2sc_44)) 0 32 (length (s_know n2fs_44))).
Local Strategy expand [n2en_44_0].
Lemma n2we44_0 : StartupHSMach.HSM.warm_list n2en_44_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_44_1 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_44 (fst n2xc_44_0) n2gl_44 (StartupHSMach.HSM.win (s_know n2fs_44) 1 32 (length (s_know n2fs_44))) (StartupHSMach.HSM.win (fst (fst n2sc_44)) 1 32 (length (s_know n2fs_44))).
Local Strategy expand [n2en_44_1].
Lemma n2we44_1 : StartupHSMach.HSM.warm_list n2en_44_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_44_2 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_44 (fst n2xc_44_0) n2gl_44 (StartupHSMach.HSM.win (s_know n2fs_44) 2 32 (length (s_know n2fs_44))) (StartupHSMach.HSM.win (fst (fst n2sc_44)) 2 32 (length (s_know n2fs_44))).
Local Strategy expand [n2en_44_2].
Lemma n2we44_2 : StartupHSMach.HSM.warm_list n2en_44_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_44_3 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_44 (fst n2xc_44_0) n2gl_44 (StartupHSMach.HSM.win (s_know n2fs_44) 3 32 (length (s_know n2fs_44))) (StartupHSMach.HSM.win (fst (fst n2sc_44)) 3 32 (length (s_know n2fs_44))).
Local Strategy expand [n2en_44_3].
Lemma n2we44_3 : StartupHSMach.HSM.warm_list n2en_44_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_44_4 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_44 (fst n2xc_44_0) n2gl_44 (StartupHSMach.HSM.win (s_know n2fs_44) 4 32 (length (s_know n2fs_44))) (StartupHSMach.HSM.win (fst (fst n2sc_44)) 4 32 (length (s_know n2fs_44))).
Local Strategy expand [n2en_44_4].
Lemma n2we44_4 : StartupHSMach.HSM.warm_list n2en_44_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_44_5 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_44 (fst n2xc_44_0) n2gl_44 (StartupHSMach.HSM.win (s_know n2fs_44) 5 32 (length (s_know n2fs_44))) (StartupHSMach.HSM.win (fst (fst n2sc_44)) 5 32 (length (s_know n2fs_44))).
Local Strategy expand [n2en_44_5].
Lemma n2we44_5 : StartupHSMach.HSM.warm_list n2en_44_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_44_6 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_44 (fst n2xc_44_0) n2gl_44 (StartupHSMach.HSM.win (s_know n2fs_44) 6 32 (length (s_know n2fs_44))) (StartupHSMach.HSM.win (fst (fst n2sc_44)) 6 32 (length (s_know n2fs_44))).
Local Strategy expand [n2en_44_6].
Lemma n2we44_6 : StartupHSMach.HSM.warm_list n2en_44_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_44_7 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_44 (fst n2xc_44_0) n2gl_44 (StartupHSMach.HSM.win (s_know n2fs_44) 7 32 (length (s_know n2fs_44))) (StartupHSMach.HSM.win (fst (fst n2sc_44)) 7 32 (length (s_know n2fs_44))).
Local Strategy expand [n2en_44_7].
Lemma n2we44_7 : StartupHSMach.HSM.warm_list n2en_44_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_44_8 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_44 (fst n2xc_44_0) n2gl_44 (StartupHSMach.HSM.win (s_know n2fs_44) 8 32 (length (s_know n2fs_44))) (StartupHSMach.HSM.win (fst (fst n2sc_44)) 8 32 (length (s_know n2fs_44))).
Local Strategy expand [n2en_44_8].
Lemma n2we44_8 : StartupHSMach.HSM.warm_list n2en_44_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_44_9 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_44 (fst n2xc_44_0) n2gl_44 (StartupHSMach.HSM.win (s_know n2fs_44) 9 32 (length (s_know n2fs_44))) (StartupHSMach.HSM.win (fst (fst n2sc_44)) 9 32 (length (s_know n2fs_44))).
Local Strategy expand [n2en_44_9].
Lemma n2we44_9 : StartupHSMach.HSM.warm_list n2en_44_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_44_10 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_44 (fst n2xc_44_0) n2gl_44 (StartupHSMach.HSM.win (s_know n2fs_44) 10 32 (length (s_know n2fs_44))) (StartupHSMach.HSM.win (fst (fst n2sc_44)) 10 32 (length (s_know n2fs_44))).
Local Strategy expand [n2en_44_10].
Lemma n2we44_10 : StartupHSMach.HSM.warm_list n2en_44_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_44_11 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_44 (fst n2xc_44_0) n2gl_44 (StartupHSMach.HSM.win (s_know n2fs_44) 11 32 (length (s_know n2fs_44))) (StartupHSMach.HSM.win (fst (fst n2sc_44)) 11 32 (length (s_know n2fs_44))).
Local Strategy expand [n2en_44_11].
Lemma n2we44_11 : StartupHSMach.HSM.warm_list n2en_44_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_44_12 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_44 (fst n2xc_44_0) n2gl_44 (StartupHSMach.HSM.win (s_know n2fs_44) 12 32 (length (s_know n2fs_44))) (StartupHSMach.HSM.win (fst (fst n2sc_44)) 12 32 (length (s_know n2fs_44))).
Local Strategy expand [n2en_44_12].
Lemma n2we44_12 : StartupHSMach.HSM.warm_list n2en_44_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_44_13 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_44 (fst n2xc_44_0) n2gl_44 (StartupHSMach.HSM.win (s_know n2fs_44) 13 32 (length (s_know n2fs_44))) (StartupHSMach.HSM.win (fst (fst n2sc_44)) 13 32 (length (s_know n2fs_44))).
Local Strategy expand [n2en_44_13].
Lemma n2we44_13 : StartupHSMach.HSM.warm_list n2en_44_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_44_14 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_44 (fst n2xc_44_0) n2gl_44 (StartupHSMach.HSM.win (s_know n2fs_44) 14 32 (length (s_know n2fs_44))) (StartupHSMach.HSM.win (fst (fst n2sc_44)) 14 32 (length (s_know n2fs_44))).
Local Strategy expand [n2en_44_14].
Lemma n2we44_14 : StartupHSMach.HSM.warm_list n2en_44_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_44_15 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_44 (fst n2xc_44_0) n2gl_44 (StartupHSMach.HSM.win (s_know n2fs_44) 15 32 (length (s_know n2fs_44))) (StartupHSMach.HSM.win (fst (fst n2sc_44)) 15 32 (length (s_know n2fs_44))).
Local Strategy expand [n2en_44_15].
Lemma n2we44_15 : StartupHSMach.HSM.warm_list n2en_44_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_44_16 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_44 (fst n2xc_44_0) n2gl_44 (StartupHSMach.HSM.win (s_know n2fs_44) 16 32 (length (s_know n2fs_44))) (StartupHSMach.HSM.win (fst (fst n2sc_44)) 16 32 (length (s_know n2fs_44))).
Local Strategy expand [n2en_44_16].
Lemma n2we44_16 : StartupHSMach.HSM.warm_list n2en_44_16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_44_17 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_44 (fst n2xc_44_0) n2gl_44 (StartupHSMach.HSM.win (s_know n2fs_44) 17 32 (length (s_know n2fs_44))) (StartupHSMach.HSM.win (fst (fst n2sc_44)) 17 32 (length (s_know n2fs_44))).
Local Strategy expand [n2en_44_17].
Lemma n2we44_17 : StartupHSMach.HSM.warm_list n2en_44_17 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_44_18 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_44 (fst n2xc_44_0) n2gl_44 (StartupHSMach.HSM.win (s_know n2fs_44) 18 32 (length (s_know n2fs_44))) (StartupHSMach.HSM.win (fst (fst n2sc_44)) 18 32 (length (s_know n2fs_44))).
Local Strategy expand [n2en_44_18].
Lemma n2we44_18 : StartupHSMach.HSM.warm_list n2en_44_18 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_44_19 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_44 (fst n2xc_44_0) n2gl_44 (StartupHSMach.HSM.win (s_know n2fs_44) 19 32 (length (s_know n2fs_44))) (StartupHSMach.HSM.win (fst (fst n2sc_44)) 19 32 (length (s_know n2fs_44))).
Local Strategy expand [n2en_44_19].
Lemma n2we44_19 : StartupHSMach.HSM.warm_list n2en_44_19 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_44_20 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_44 (fst n2xc_44_0) n2gl_44 (StartupHSMach.HSM.win (s_know n2fs_44) 20 32 (length (s_know n2fs_44))) (StartupHSMach.HSM.win (fst (fst n2sc_44)) 20 32 (length (s_know n2fs_44))).
Local Strategy expand [n2en_44_20].
Lemma n2we44_20 : StartupHSMach.HSM.warm_list n2en_44_20 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_44_21 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_44 (fst n2xc_44_0) n2gl_44 (StartupHSMach.HSM.win (s_know n2fs_44) 21 32 (length (s_know n2fs_44))) (StartupHSMach.HSM.win (fst (fst n2sc_44)) 21 32 (length (s_know n2fs_44))).
Local Strategy expand [n2en_44_21].
Lemma n2we44_21 : StartupHSMach.HSM.warm_list n2en_44_21 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_44_22 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_44 (fst n2xc_44_0) n2gl_44 (StartupHSMach.HSM.win (s_know n2fs_44) 22 32 (length (s_know n2fs_44))) (StartupHSMach.HSM.win (fst (fst n2sc_44)) 22 32 (length (s_know n2fs_44))).
Local Strategy expand [n2en_44_22].
Lemma n2we44_22 : StartupHSMach.HSM.warm_list n2en_44_22 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_44_23 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_44 (fst n2xc_44_0) n2gl_44 (StartupHSMach.HSM.win (s_know n2fs_44) 23 32 (length (s_know n2fs_44))) (StartupHSMach.HSM.win (fst (fst n2sc_44)) 23 32 (length (s_know n2fs_44))).
Local Strategy expand [n2en_44_23].
Lemma n2we44_23 : StartupHSMach.HSM.warm_list n2en_44_23 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_44_24 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_44 (fst n2xc_44_0) n2gl_44 (StartupHSMach.HSM.win (s_know n2fs_44) 24 32 (length (s_know n2fs_44))) (StartupHSMach.HSM.win (fst (fst n2sc_44)) 24 32 (length (s_know n2fs_44))).
Local Strategy expand [n2en_44_24].
Lemma n2we44_24 : StartupHSMach.HSM.warm_list n2en_44_24 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_44_25 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_44 (fst n2xc_44_0) n2gl_44 (StartupHSMach.HSM.win (s_know n2fs_44) 25 32 (length (s_know n2fs_44))) (StartupHSMach.HSM.win (fst (fst n2sc_44)) 25 32 (length (s_know n2fs_44))).
Local Strategy expand [n2en_44_25].
Lemma n2we44_25 : StartupHSMach.HSM.warm_list n2en_44_25 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_44_26 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_44 (fst n2xc_44_0) n2gl_44 (StartupHSMach.HSM.win (s_know n2fs_44) 26 32 (length (s_know n2fs_44))) (StartupHSMach.HSM.win (fst (fst n2sc_44)) 26 32 (length (s_know n2fs_44))).
Local Strategy expand [n2en_44_26].
Lemma n2we44_26 : StartupHSMach.HSM.warm_list n2en_44_26 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_44_27 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_44 (fst n2xc_44_0) n2gl_44 (StartupHSMach.HSM.win (s_know n2fs_44) 27 32 (length (s_know n2fs_44))) (StartupHSMach.HSM.win (fst (fst n2sc_44)) 27 32 (length (s_know n2fs_44))).
Local Strategy expand [n2en_44_27].
Lemma n2we44_27 : StartupHSMach.HSM.warm_list n2en_44_27 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_44_28 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_44 (fst n2xc_44_0) n2gl_44 (StartupHSMach.HSM.win (s_know n2fs_44) 28 32 (length (s_know n2fs_44))) (StartupHSMach.HSM.win (fst (fst n2sc_44)) 28 32 (length (s_know n2fs_44))).
Local Strategy expand [n2en_44_28].
Lemma n2we44_28 : StartupHSMach.HSM.warm_list n2en_44_28 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_44_29 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_44 (fst n2xc_44_0) n2gl_44 (StartupHSMach.HSM.win (s_know n2fs_44) 29 32 (length (s_know n2fs_44))) (StartupHSMach.HSM.win (fst (fst n2sc_44)) 29 32 (length (s_know n2fs_44))).
Local Strategy expand [n2en_44_29].
Lemma n2we44_29 : StartupHSMach.HSM.warm_list n2en_44_29 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_44_30 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_44 (fst n2xc_44_0) n2gl_44 (StartupHSMach.HSM.win (s_know n2fs_44) 30 32 (length (s_know n2fs_44))) (StartupHSMach.HSM.win (fst (fst n2sc_44)) 30 32 (length (s_know n2fs_44))).
Local Strategy expand [n2en_44_30].
Lemma n2we44_30 : StartupHSMach.HSM.warm_list n2en_44_30 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_44_31 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_44 (fst n2xc_44_0) n2gl_44 (StartupHSMach.HSM.win (s_know n2fs_44) 31 32 (length (s_know n2fs_44))) (StartupHSMach.HSM.win (fst (fst n2sc_44)) 31 32 (length (s_know n2fs_44))).
Local Strategy expand [n2en_44_31].
Lemma n2we44_31 : StartupHSMach.HSM.warm_list n2en_44_31 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_44 : list kentry := concat [n2en_44_0; n2en_44_1; n2en_44_2; n2en_44_3; n2en_44_4; n2en_44_5; n2en_44_6; n2en_44_7; n2en_44_8; n2en_44_9; n2en_44_10; n2en_44_11; n2en_44_12; n2en_44_13; n2en_44_14; n2en_44_15; n2en_44_16; n2en_44_17; n2en_44_18; n2en_44_19; n2en_44_20; n2en_44_21; n2en_44_22; n2en_44_23; n2en_44_24; n2en_44_25; n2en_44_26; n2en_44_27; n2en_44_28; n2en_44_29; n2en_44_30; n2en_44_31].
Local Strategy expand [n2en_44].
Lemma n2eE44 : AxSymExec3B.AX2B.entriesG n2bc_44 (fst n2xc_44_0) n2gl_44 (s_know n2fs_44) (fst (fst n2sc_44)) = n2en_44.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win n2bc_44 (fst n2xc_44_0) n2gl_44 (s_know n2fs_44) (fst (fst n2sc_44)) 32 eq_refl). reflexivity. Qed.
Definition n2st_44 : acs := StartupHSMach.HSM.cl_mk NX0 n2st_43 n2fs_44 (StartupHSMach.HSM.cl_kn n2fs_44 n2lg_44 (StartupHSMach.HSM.cl_sp n2bc_44 n2xc_44_0) n2en_44).
Local Strategy expand [n2st_44].
Lemma n2wt44 : StartupHSMach.HSM.warm_acs n2st_44 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2q_44 : plan := StartupHSMach.HSM.rest 1 n2q_43.
Local Strategy expand [n2q_44].
Lemma n2gE44 : StartupHSMach.HSM.cl_log n2fs_44 = n2lg_44.
Proof. exact eq_refl. Qed.
Lemma n2xF44 : StartupHSMach.HSM.cl_stx n2bc_44 n2lg_44 = n2xc_44_0.
Proof. exact n2xE44. Qed.
Lemma n2sE44 : StartupHSMach.HSM.cl_scan n2bc_44 n2fs_44 n2xc_44_0 = n2sc_44.
Proof. exact eq_refl. Qed.
Lemma n2lE44 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_44)) (fst n2xc_44_0) = n2gl_44.
Proof. exact eq_refl. Qed.
Lemma n2eF44 : StartupHSMach.HSM.cl_en n2bc_44 n2fs_44 n2xc_44_0 (StartupHSMach.HSM.cl_scan n2bc_44 n2fs_44 n2xc_44_0) = n2en_44.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite n2sE44. rewrite n2lE44. exact n2eE44. Qed.
Lemma n2cc44 : StartupHSRunCut.RCUT.rcut_close NX0 n2bc_44 n2st_43 n2fs_44 = Some n2st_44.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts NX0 n2bc_44 n2st_43 n2fs_44). rewrite n2gE44. rewrite n2xF44. rewrite n2eF44. exact eq_refl. Qed.
Lemma n2ra44 : StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_44 n2kx_44 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_43 ++ STOPS ASAN) (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat (StartupHSRunCut.RCUT.rcut_start n2st_43) = n2l_44_7.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_44_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_44_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_44_3; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_44_4; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_44_5; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_44_6; reflexivity|]. unfold n2l_44_7; reflexivity. Qed.
Lemma n2bk44 : StartupHSRunCut.RCUT.rcut_bc n2st_43 = n2bc_44.
Proof. unfold n2bc_44. reflexivity. Qed.
Lemma n2kk44 : StartupHSRunCut.RCUT.rcut_kx n2st_43 = n2kx_44.
Proof. unfold n2kx_44. reflexivity. Qed.
Lemma n2qr44 : n2q_43 = PRun (AsanStartupCertNCm.NCM.pr_stops n2q_43) (AsanStartupCertNCm.NCM.pr_k n2q_43).
Proof. vm_cast_no_check (@eq_refl plan n2q_43). Qed.
Lemma n2fk44 : fresh_ok NX0 n2st_43 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2lq44 : Nat.leb (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e44 : CK 2957 n2st_43 n2q_43 = CK 2956 n2st_44 n2q_44.
Proof. pose proof n2cc44 as H0. unfold n2fs_44 in H0. refine (eq_trans (f_equal (fun p => CK 2957 n2st_43 p) n2qr44) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2956 n2st_43 (AsanStartupCertNCm.NCM.pr_stops n2q_43) (AsanStartupCertNCm.NCM.pr_k n2q_43) (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat n2bc_44 n2kx_44 n2l_44_7 n2st_44 n2bk44 n2kk44 n2fk44 n2lq44 n2ra44 H0) as H. change (AsanStartupCertNCm.NCM.pr_k n2q_43) with n2q_44 in H. exact H. Qed.
Definition n2bc_45 := StartupHSRunCut.RCUT.rcut_bc n2st_44.
Local Strategy expand [n2bc_45].
Definition n2kx_45 := StartupHSRunCut.RCUT.rcut_kx n2st_44.
Local Strategy expand [n2kx_45].
Definition n2l_45_1 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_45 n2kx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_44 ++ STOPS ASAN) 400 (StartupHSRunCut.RCUT.rcut_start n2st_44).
Local Strategy expand [n2l_45_1].
Lemma n2w45_1 : AsanStartupCertNCm.NCM.warm_rcl n2l_45_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_45_2 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_45 n2kx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_44 ++ STOPS ASAN) 400 n2l_45_1.
Local Strategy expand [n2l_45_2].
Lemma n2w45_2 : AsanStartupCertNCm.NCM.warm_rcl n2l_45_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_45_3 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_45 n2kx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_44 ++ STOPS ASAN) 400 n2l_45_2.
Local Strategy expand [n2l_45_3].
Lemma n2w45_3 : AsanStartupCertNCm.NCM.warm_rcl n2l_45_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_45_4 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_45 n2kx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_44 ++ STOPS ASAN) 400 n2l_45_3.
Local Strategy expand [n2l_45_4].
Lemma n2w45_4 : AsanStartupCertNCm.NCM.warm_rcl n2l_45_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_45_5 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_45 n2kx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_44 ++ STOPS ASAN) 400 n2l_45_4.
Local Strategy expand [n2l_45_5].
Lemma n2w45_5 : AsanStartupCertNCm.NCM.warm_rcl n2l_45_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_45_6 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_45 n2kx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_44 ++ STOPS ASAN) 400 n2l_45_5.
Local Strategy expand [n2l_45_6].
Lemma n2w45_6 : AsanStartupCertNCm.NCM.warm_rcl n2l_45_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_45_7 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_45 n2kx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_44 ++ STOPS ASAN) 400 n2l_45_6.
Local Strategy expand [n2l_45_7].
Lemma n2w45_7 : AsanStartupCertNCm.NCM.warm_rcl n2l_45_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2fs_45 : sym_state := StartupHSRunCut.RCUT.rcut_fin ASEGS n2bc_45 n2kx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_44 ++ STOPS ASAN) (BF - (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat) n2l_45_7.
Local Strategy expand [n2fs_45].
Lemma n2wf45 : StartupHSMach.HSM.warm_ss n2fs_45 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2lg_45 : list sentry := StartupHSMach.HSM.cl_log n2fs_45.
Local Strategy expand [n2lg_45].
Lemma n2wg45 : StartupHSMach.HSM.warm_list n2lg_45 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_45_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [n2xc_45_8].
Definition n2xc_45_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_45 (StartupHSMach.HSM.win n2lg_45 7 8 (length n2lg_45)) n2xc_45_8.
Local Strategy expand [n2xc_45_7].
Lemma n2wx45_7 : StartupHSMach.HSM.warm_pair n2xc_45_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_45_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_45 (StartupHSMach.HSM.win n2lg_45 6 8 (length n2lg_45)) n2xc_45_7.
Local Strategy expand [n2xc_45_6].
Lemma n2wx45_6 : StartupHSMach.HSM.warm_pair n2xc_45_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_45_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_45 (StartupHSMach.HSM.win n2lg_45 5 8 (length n2lg_45)) n2xc_45_6.
Local Strategy expand [n2xc_45_5].
Lemma n2wx45_5 : StartupHSMach.HSM.warm_pair n2xc_45_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_45_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_45 (StartupHSMach.HSM.win n2lg_45 4 8 (length n2lg_45)) n2xc_45_5.
Local Strategy expand [n2xc_45_4].
Lemma n2wx45_4 : StartupHSMach.HSM.warm_pair n2xc_45_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_45_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_45 (StartupHSMach.HSM.win n2lg_45 3 8 (length n2lg_45)) n2xc_45_4.
Local Strategy expand [n2xc_45_3].
Lemma n2wx45_3 : StartupHSMach.HSM.warm_pair n2xc_45_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_45_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_45 (StartupHSMach.HSM.win n2lg_45 2 8 (length n2lg_45)) n2xc_45_3.
Local Strategy expand [n2xc_45_2].
Lemma n2wx45_2 : StartupHSMach.HSM.warm_pair n2xc_45_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_45_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_45 (StartupHSMach.HSM.win n2lg_45 1 8 (length n2lg_45)) n2xc_45_2.
Local Strategy expand [n2xc_45_1].
Lemma n2wx45_1 : StartupHSMach.HSM.warm_pair n2xc_45_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_45_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_45 (StartupHSMach.HSM.win n2lg_45 0 8 (length n2lg_45)) n2xc_45_1.
Local Strategy expand [n2xc_45_0].
Lemma n2wx45_0 : StartupHSMach.HSM.warm_pair n2xc_45_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2xE45 : AxSymExec3B.AX2B.mk_stxs n2bc_45 n2lg_45 AxSymExec3B.AX2B.nt_empty = n2xc_45_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win n2bc_45 n2lg_45 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition n2sc_45 := StartupHSMach.HSM.cl_scan n2bc_45 n2fs_45 n2xc_45_0.
Local Strategy expand [n2sc_45].
Lemma n2ws45 : StartupHSMach.HSM.warm_pair n2sc_45 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2gl_45 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_45)) (fst n2xc_45_0).
Local Strategy expand [n2gl_45].
Lemma n2wl45 : AsanStartupCertN2k.N2K.warm_pt n2gl_45 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_45_0 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_45 (fst n2xc_45_0) n2gl_45 (StartupHSMach.HSM.win (s_know n2fs_45) 0 32 (length (s_know n2fs_45))) (StartupHSMach.HSM.win (fst (fst n2sc_45)) 0 32 (length (s_know n2fs_45))).
Local Strategy expand [n2en_45_0].
Lemma n2we45_0 : StartupHSMach.HSM.warm_list n2en_45_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_45_1 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_45 (fst n2xc_45_0) n2gl_45 (StartupHSMach.HSM.win (s_know n2fs_45) 1 32 (length (s_know n2fs_45))) (StartupHSMach.HSM.win (fst (fst n2sc_45)) 1 32 (length (s_know n2fs_45))).
Local Strategy expand [n2en_45_1].
Lemma n2we45_1 : StartupHSMach.HSM.warm_list n2en_45_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_45_2 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_45 (fst n2xc_45_0) n2gl_45 (StartupHSMach.HSM.win (s_know n2fs_45) 2 32 (length (s_know n2fs_45))) (StartupHSMach.HSM.win (fst (fst n2sc_45)) 2 32 (length (s_know n2fs_45))).
Local Strategy expand [n2en_45_2].
Lemma n2we45_2 : StartupHSMach.HSM.warm_list n2en_45_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_45_3 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_45 (fst n2xc_45_0) n2gl_45 (StartupHSMach.HSM.win (s_know n2fs_45) 3 32 (length (s_know n2fs_45))) (StartupHSMach.HSM.win (fst (fst n2sc_45)) 3 32 (length (s_know n2fs_45))).
Local Strategy expand [n2en_45_3].
Lemma n2we45_3 : StartupHSMach.HSM.warm_list n2en_45_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_45_4 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_45 (fst n2xc_45_0) n2gl_45 (StartupHSMach.HSM.win (s_know n2fs_45) 4 32 (length (s_know n2fs_45))) (StartupHSMach.HSM.win (fst (fst n2sc_45)) 4 32 (length (s_know n2fs_45))).
Local Strategy expand [n2en_45_4].
Lemma n2we45_4 : StartupHSMach.HSM.warm_list n2en_45_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_45_5 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_45 (fst n2xc_45_0) n2gl_45 (StartupHSMach.HSM.win (s_know n2fs_45) 5 32 (length (s_know n2fs_45))) (StartupHSMach.HSM.win (fst (fst n2sc_45)) 5 32 (length (s_know n2fs_45))).
Local Strategy expand [n2en_45_5].
Lemma n2we45_5 : StartupHSMach.HSM.warm_list n2en_45_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_45_6 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_45 (fst n2xc_45_0) n2gl_45 (StartupHSMach.HSM.win (s_know n2fs_45) 6 32 (length (s_know n2fs_45))) (StartupHSMach.HSM.win (fst (fst n2sc_45)) 6 32 (length (s_know n2fs_45))).
Local Strategy expand [n2en_45_6].
Lemma n2we45_6 : StartupHSMach.HSM.warm_list n2en_45_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_45_7 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_45 (fst n2xc_45_0) n2gl_45 (StartupHSMach.HSM.win (s_know n2fs_45) 7 32 (length (s_know n2fs_45))) (StartupHSMach.HSM.win (fst (fst n2sc_45)) 7 32 (length (s_know n2fs_45))).
Local Strategy expand [n2en_45_7].
Lemma n2we45_7 : StartupHSMach.HSM.warm_list n2en_45_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_45_8 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_45 (fst n2xc_45_0) n2gl_45 (StartupHSMach.HSM.win (s_know n2fs_45) 8 32 (length (s_know n2fs_45))) (StartupHSMach.HSM.win (fst (fst n2sc_45)) 8 32 (length (s_know n2fs_45))).
Local Strategy expand [n2en_45_8].
Lemma n2we45_8 : StartupHSMach.HSM.warm_list n2en_45_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_45_9 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_45 (fst n2xc_45_0) n2gl_45 (StartupHSMach.HSM.win (s_know n2fs_45) 9 32 (length (s_know n2fs_45))) (StartupHSMach.HSM.win (fst (fst n2sc_45)) 9 32 (length (s_know n2fs_45))).
Local Strategy expand [n2en_45_9].
Lemma n2we45_9 : StartupHSMach.HSM.warm_list n2en_45_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_45_10 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_45 (fst n2xc_45_0) n2gl_45 (StartupHSMach.HSM.win (s_know n2fs_45) 10 32 (length (s_know n2fs_45))) (StartupHSMach.HSM.win (fst (fst n2sc_45)) 10 32 (length (s_know n2fs_45))).
Local Strategy expand [n2en_45_10].
Lemma n2we45_10 : StartupHSMach.HSM.warm_list n2en_45_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_45_11 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_45 (fst n2xc_45_0) n2gl_45 (StartupHSMach.HSM.win (s_know n2fs_45) 11 32 (length (s_know n2fs_45))) (StartupHSMach.HSM.win (fst (fst n2sc_45)) 11 32 (length (s_know n2fs_45))).
Local Strategy expand [n2en_45_11].
Lemma n2we45_11 : StartupHSMach.HSM.warm_list n2en_45_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_45_12 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_45 (fst n2xc_45_0) n2gl_45 (StartupHSMach.HSM.win (s_know n2fs_45) 12 32 (length (s_know n2fs_45))) (StartupHSMach.HSM.win (fst (fst n2sc_45)) 12 32 (length (s_know n2fs_45))).
Local Strategy expand [n2en_45_12].
Lemma n2we45_12 : StartupHSMach.HSM.warm_list n2en_45_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_45_13 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_45 (fst n2xc_45_0) n2gl_45 (StartupHSMach.HSM.win (s_know n2fs_45) 13 32 (length (s_know n2fs_45))) (StartupHSMach.HSM.win (fst (fst n2sc_45)) 13 32 (length (s_know n2fs_45))).
Local Strategy expand [n2en_45_13].
Lemma n2we45_13 : StartupHSMach.HSM.warm_list n2en_45_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_45_14 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_45 (fst n2xc_45_0) n2gl_45 (StartupHSMach.HSM.win (s_know n2fs_45) 14 32 (length (s_know n2fs_45))) (StartupHSMach.HSM.win (fst (fst n2sc_45)) 14 32 (length (s_know n2fs_45))).
Local Strategy expand [n2en_45_14].
Lemma n2we45_14 : StartupHSMach.HSM.warm_list n2en_45_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_45_15 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_45 (fst n2xc_45_0) n2gl_45 (StartupHSMach.HSM.win (s_know n2fs_45) 15 32 (length (s_know n2fs_45))) (StartupHSMach.HSM.win (fst (fst n2sc_45)) 15 32 (length (s_know n2fs_45))).
Local Strategy expand [n2en_45_15].
Lemma n2we45_15 : StartupHSMach.HSM.warm_list n2en_45_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_45_16 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_45 (fst n2xc_45_0) n2gl_45 (StartupHSMach.HSM.win (s_know n2fs_45) 16 32 (length (s_know n2fs_45))) (StartupHSMach.HSM.win (fst (fst n2sc_45)) 16 32 (length (s_know n2fs_45))).
Local Strategy expand [n2en_45_16].
Lemma n2we45_16 : StartupHSMach.HSM.warm_list n2en_45_16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_45_17 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_45 (fst n2xc_45_0) n2gl_45 (StartupHSMach.HSM.win (s_know n2fs_45) 17 32 (length (s_know n2fs_45))) (StartupHSMach.HSM.win (fst (fst n2sc_45)) 17 32 (length (s_know n2fs_45))).
Local Strategy expand [n2en_45_17].
Lemma n2we45_17 : StartupHSMach.HSM.warm_list n2en_45_17 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_45_18 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_45 (fst n2xc_45_0) n2gl_45 (StartupHSMach.HSM.win (s_know n2fs_45) 18 32 (length (s_know n2fs_45))) (StartupHSMach.HSM.win (fst (fst n2sc_45)) 18 32 (length (s_know n2fs_45))).
Local Strategy expand [n2en_45_18].
Lemma n2we45_18 : StartupHSMach.HSM.warm_list n2en_45_18 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_45_19 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_45 (fst n2xc_45_0) n2gl_45 (StartupHSMach.HSM.win (s_know n2fs_45) 19 32 (length (s_know n2fs_45))) (StartupHSMach.HSM.win (fst (fst n2sc_45)) 19 32 (length (s_know n2fs_45))).
Local Strategy expand [n2en_45_19].
Lemma n2we45_19 : StartupHSMach.HSM.warm_list n2en_45_19 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_45_20 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_45 (fst n2xc_45_0) n2gl_45 (StartupHSMach.HSM.win (s_know n2fs_45) 20 32 (length (s_know n2fs_45))) (StartupHSMach.HSM.win (fst (fst n2sc_45)) 20 32 (length (s_know n2fs_45))).
Local Strategy expand [n2en_45_20].
Lemma n2we45_20 : StartupHSMach.HSM.warm_list n2en_45_20 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_45_21 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_45 (fst n2xc_45_0) n2gl_45 (StartupHSMach.HSM.win (s_know n2fs_45) 21 32 (length (s_know n2fs_45))) (StartupHSMach.HSM.win (fst (fst n2sc_45)) 21 32 (length (s_know n2fs_45))).
Local Strategy expand [n2en_45_21].
Lemma n2we45_21 : StartupHSMach.HSM.warm_list n2en_45_21 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_45_22 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_45 (fst n2xc_45_0) n2gl_45 (StartupHSMach.HSM.win (s_know n2fs_45) 22 32 (length (s_know n2fs_45))) (StartupHSMach.HSM.win (fst (fst n2sc_45)) 22 32 (length (s_know n2fs_45))).
Local Strategy expand [n2en_45_22].
Lemma n2we45_22 : StartupHSMach.HSM.warm_list n2en_45_22 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_45_23 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_45 (fst n2xc_45_0) n2gl_45 (StartupHSMach.HSM.win (s_know n2fs_45) 23 32 (length (s_know n2fs_45))) (StartupHSMach.HSM.win (fst (fst n2sc_45)) 23 32 (length (s_know n2fs_45))).
Local Strategy expand [n2en_45_23].
Lemma n2we45_23 : StartupHSMach.HSM.warm_list n2en_45_23 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_45_24 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_45 (fst n2xc_45_0) n2gl_45 (StartupHSMach.HSM.win (s_know n2fs_45) 24 32 (length (s_know n2fs_45))) (StartupHSMach.HSM.win (fst (fst n2sc_45)) 24 32 (length (s_know n2fs_45))).
Local Strategy expand [n2en_45_24].
Lemma n2we45_24 : StartupHSMach.HSM.warm_list n2en_45_24 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_45_25 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_45 (fst n2xc_45_0) n2gl_45 (StartupHSMach.HSM.win (s_know n2fs_45) 25 32 (length (s_know n2fs_45))) (StartupHSMach.HSM.win (fst (fst n2sc_45)) 25 32 (length (s_know n2fs_45))).
Local Strategy expand [n2en_45_25].
Lemma n2we45_25 : StartupHSMach.HSM.warm_list n2en_45_25 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_45_26 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_45 (fst n2xc_45_0) n2gl_45 (StartupHSMach.HSM.win (s_know n2fs_45) 26 32 (length (s_know n2fs_45))) (StartupHSMach.HSM.win (fst (fst n2sc_45)) 26 32 (length (s_know n2fs_45))).
Local Strategy expand [n2en_45_26].
Lemma n2we45_26 : StartupHSMach.HSM.warm_list n2en_45_26 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_45_27 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_45 (fst n2xc_45_0) n2gl_45 (StartupHSMach.HSM.win (s_know n2fs_45) 27 32 (length (s_know n2fs_45))) (StartupHSMach.HSM.win (fst (fst n2sc_45)) 27 32 (length (s_know n2fs_45))).
Local Strategy expand [n2en_45_27].
Lemma n2we45_27 : StartupHSMach.HSM.warm_list n2en_45_27 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_45_28 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_45 (fst n2xc_45_0) n2gl_45 (StartupHSMach.HSM.win (s_know n2fs_45) 28 32 (length (s_know n2fs_45))) (StartupHSMach.HSM.win (fst (fst n2sc_45)) 28 32 (length (s_know n2fs_45))).
Local Strategy expand [n2en_45_28].
Lemma n2we45_28 : StartupHSMach.HSM.warm_list n2en_45_28 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_45_29 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_45 (fst n2xc_45_0) n2gl_45 (StartupHSMach.HSM.win (s_know n2fs_45) 29 32 (length (s_know n2fs_45))) (StartupHSMach.HSM.win (fst (fst n2sc_45)) 29 32 (length (s_know n2fs_45))).
Local Strategy expand [n2en_45_29].
Lemma n2we45_29 : StartupHSMach.HSM.warm_list n2en_45_29 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_45_30 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_45 (fst n2xc_45_0) n2gl_45 (StartupHSMach.HSM.win (s_know n2fs_45) 30 32 (length (s_know n2fs_45))) (StartupHSMach.HSM.win (fst (fst n2sc_45)) 30 32 (length (s_know n2fs_45))).
Local Strategy expand [n2en_45_30].
Lemma n2we45_30 : StartupHSMach.HSM.warm_list n2en_45_30 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_45_31 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_45 (fst n2xc_45_0) n2gl_45 (StartupHSMach.HSM.win (s_know n2fs_45) 31 32 (length (s_know n2fs_45))) (StartupHSMach.HSM.win (fst (fst n2sc_45)) 31 32 (length (s_know n2fs_45))).
Local Strategy expand [n2en_45_31].
Lemma n2we45_31 : StartupHSMach.HSM.warm_list n2en_45_31 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_45 : list kentry := concat [n2en_45_0; n2en_45_1; n2en_45_2; n2en_45_3; n2en_45_4; n2en_45_5; n2en_45_6; n2en_45_7; n2en_45_8; n2en_45_9; n2en_45_10; n2en_45_11; n2en_45_12; n2en_45_13; n2en_45_14; n2en_45_15; n2en_45_16; n2en_45_17; n2en_45_18; n2en_45_19; n2en_45_20; n2en_45_21; n2en_45_22; n2en_45_23; n2en_45_24; n2en_45_25; n2en_45_26; n2en_45_27; n2en_45_28; n2en_45_29; n2en_45_30; n2en_45_31].
Local Strategy expand [n2en_45].
Lemma n2eE45 : AxSymExec3B.AX2B.entriesG n2bc_45 (fst n2xc_45_0) n2gl_45 (s_know n2fs_45) (fst (fst n2sc_45)) = n2en_45.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win n2bc_45 (fst n2xc_45_0) n2gl_45 (s_know n2fs_45) (fst (fst n2sc_45)) 32 eq_refl). reflexivity. Qed.
Definition n2st_45 : acs := StartupHSMach.HSM.cl_mk NX0 n2st_44 n2fs_45 (StartupHSMach.HSM.cl_kn n2fs_45 n2lg_45 (StartupHSMach.HSM.cl_sp n2bc_45 n2xc_45_0) n2en_45).
Local Strategy expand [n2st_45].
Lemma n2wt45 : StartupHSMach.HSM.warm_acs n2st_45 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2q_45 : plan := StartupHSMach.HSM.rest 1 n2q_44.
Local Strategy expand [n2q_45].
Lemma n2gE45 : StartupHSMach.HSM.cl_log n2fs_45 = n2lg_45.
Proof. exact eq_refl. Qed.
Lemma n2xF45 : StartupHSMach.HSM.cl_stx n2bc_45 n2lg_45 = n2xc_45_0.
Proof. exact n2xE45. Qed.
Lemma n2sE45 : StartupHSMach.HSM.cl_scan n2bc_45 n2fs_45 n2xc_45_0 = n2sc_45.
Proof. exact eq_refl. Qed.
Lemma n2lE45 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_45)) (fst n2xc_45_0) = n2gl_45.
Proof. exact eq_refl. Qed.
Lemma n2eF45 : StartupHSMach.HSM.cl_en n2bc_45 n2fs_45 n2xc_45_0 (StartupHSMach.HSM.cl_scan n2bc_45 n2fs_45 n2xc_45_0) = n2en_45.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite n2sE45. rewrite n2lE45. exact n2eE45. Qed.
Lemma n2cc45 : StartupHSRunCut.RCUT.rcut_close NX0 n2bc_45 n2st_44 n2fs_45 = Some n2st_45.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts NX0 n2bc_45 n2st_44 n2fs_45). rewrite n2gE45. rewrite n2xF45. rewrite n2eF45. exact eq_refl. Qed.
Lemma n2ra45 : StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_45 n2kx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_44 ++ STOPS ASAN) (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat (StartupHSRunCut.RCUT.rcut_start n2st_44) = n2l_45_7.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_45_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_45_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_45_3; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_45_4; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_45_5; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_45_6; reflexivity|]. unfold n2l_45_7; reflexivity. Qed.
Lemma n2bk45 : StartupHSRunCut.RCUT.rcut_bc n2st_44 = n2bc_45.
Proof. unfold n2bc_45. reflexivity. Qed.
Lemma n2kk45 : StartupHSRunCut.RCUT.rcut_kx n2st_44 = n2kx_45.
Proof. unfold n2kx_45. reflexivity. Qed.
Lemma n2qr45 : n2q_44 = PRun (AsanStartupCertNCm.NCM.pr_stops n2q_44) (AsanStartupCertNCm.NCM.pr_k n2q_44).
Proof. vm_cast_no_check (@eq_refl plan n2q_44). Qed.
Lemma n2fk45 : fresh_ok NX0 n2st_44 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2lq45 : Nat.leb (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e45 : CK 2956 n2st_44 n2q_44 = CK 2955 n2st_45 n2q_45.
Proof. pose proof n2cc45 as H0. unfold n2fs_45 in H0. refine (eq_trans (f_equal (fun p => CK 2956 n2st_44 p) n2qr45) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2955 n2st_44 (AsanStartupCertNCm.NCM.pr_stops n2q_44) (AsanStartupCertNCm.NCM.pr_k n2q_44) (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat n2bc_45 n2kx_45 n2l_45_7 n2st_45 n2bk45 n2kk45 n2fk45 n2lq45 n2ra45 H0) as H. change (AsanStartupCertNCm.NCM.pr_k n2q_44) with n2q_45 in H. exact H. Qed.
Definition n2bc_46 := StartupHSRunCut.RCUT.rcut_bc n2st_45.
Local Strategy expand [n2bc_46].
Definition n2kx_46 := StartupHSRunCut.RCUT.rcut_kx n2st_45.
Local Strategy expand [n2kx_46].
Definition n2l_46_1 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_46 n2kx_46 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_45 ++ STOPS ASAN) 400 (StartupHSRunCut.RCUT.rcut_start n2st_45).
Local Strategy expand [n2l_46_1].
Lemma n2w46_1 : AsanStartupCertNCm.NCM.warm_rcl n2l_46_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_46_2 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_46 n2kx_46 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_45 ++ STOPS ASAN) 400 n2l_46_1.
Local Strategy expand [n2l_46_2].
Lemma n2w46_2 : AsanStartupCertNCm.NCM.warm_rcl n2l_46_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_46_3 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_46 n2kx_46 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_45 ++ STOPS ASAN) 400 n2l_46_2.
Local Strategy expand [n2l_46_3].
Lemma n2w46_3 : AsanStartupCertNCm.NCM.warm_rcl n2l_46_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_46_4 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_46 n2kx_46 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_45 ++ STOPS ASAN) 400 n2l_46_3.
Local Strategy expand [n2l_46_4].
Lemma n2w46_4 : AsanStartupCertNCm.NCM.warm_rcl n2l_46_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_46_5 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_46 n2kx_46 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_45 ++ STOPS ASAN) 400 n2l_46_4.
Local Strategy expand [n2l_46_5].
Lemma n2w46_5 : AsanStartupCertNCm.NCM.warm_rcl n2l_46_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_46_6 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_46 n2kx_46 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_45 ++ STOPS ASAN) 400 n2l_46_5.
Local Strategy expand [n2l_46_6].
Lemma n2w46_6 : AsanStartupCertNCm.NCM.warm_rcl n2l_46_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_46_7 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_46 n2kx_46 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_45 ++ STOPS ASAN) 400 n2l_46_6.
Local Strategy expand [n2l_46_7].
Lemma n2w46_7 : AsanStartupCertNCm.NCM.warm_rcl n2l_46_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2fs_46 : sym_state := StartupHSRunCut.RCUT.rcut_fin ASEGS n2bc_46 n2kx_46 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_45 ++ STOPS ASAN) (BF - (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat) n2l_46_7.
Local Strategy expand [n2fs_46].
Lemma n2wf46 : StartupHSMach.HSM.warm_ss n2fs_46 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2lg_46 : list sentry := StartupHSMach.HSM.cl_log n2fs_46.
Local Strategy expand [n2lg_46].
Lemma n2wg46 : StartupHSMach.HSM.warm_list n2lg_46 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_46_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [n2xc_46_8].
Definition n2xc_46_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_46 (StartupHSMach.HSM.win n2lg_46 7 8 (length n2lg_46)) n2xc_46_8.
Local Strategy expand [n2xc_46_7].
Lemma n2wx46_7 : StartupHSMach.HSM.warm_pair n2xc_46_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_46_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_46 (StartupHSMach.HSM.win n2lg_46 6 8 (length n2lg_46)) n2xc_46_7.
Local Strategy expand [n2xc_46_6].
Lemma n2wx46_6 : StartupHSMach.HSM.warm_pair n2xc_46_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_46_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_46 (StartupHSMach.HSM.win n2lg_46 5 8 (length n2lg_46)) n2xc_46_6.
Local Strategy expand [n2xc_46_5].
Lemma n2wx46_5 : StartupHSMach.HSM.warm_pair n2xc_46_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_46_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_46 (StartupHSMach.HSM.win n2lg_46 4 8 (length n2lg_46)) n2xc_46_5.
Local Strategy expand [n2xc_46_4].
Lemma n2wx46_4 : StartupHSMach.HSM.warm_pair n2xc_46_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_46_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_46 (StartupHSMach.HSM.win n2lg_46 3 8 (length n2lg_46)) n2xc_46_4.
Local Strategy expand [n2xc_46_3].
Lemma n2wx46_3 : StartupHSMach.HSM.warm_pair n2xc_46_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_46_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_46 (StartupHSMach.HSM.win n2lg_46 2 8 (length n2lg_46)) n2xc_46_3.
Local Strategy expand [n2xc_46_2].
Lemma n2wx46_2 : StartupHSMach.HSM.warm_pair n2xc_46_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_46_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_46 (StartupHSMach.HSM.win n2lg_46 1 8 (length n2lg_46)) n2xc_46_2.
Local Strategy expand [n2xc_46_1].
Lemma n2wx46_1 : StartupHSMach.HSM.warm_pair n2xc_46_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_46_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_46 (StartupHSMach.HSM.win n2lg_46 0 8 (length n2lg_46)) n2xc_46_1.
Local Strategy expand [n2xc_46_0].
Lemma n2wx46_0 : StartupHSMach.HSM.warm_pair n2xc_46_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2xE46 : AxSymExec3B.AX2B.mk_stxs n2bc_46 n2lg_46 AxSymExec3B.AX2B.nt_empty = n2xc_46_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win n2bc_46 n2lg_46 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition n2sc_46 := StartupHSMach.HSM.cl_scan n2bc_46 n2fs_46 n2xc_46_0.
Local Strategy expand [n2sc_46].
Lemma n2ws46 : StartupHSMach.HSM.warm_pair n2sc_46 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2gl_46 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_46)) (fst n2xc_46_0).
Local Strategy expand [n2gl_46].
Lemma n2wl46 : AsanStartupCertN2k.N2K.warm_pt n2gl_46 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_46_0 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_46 (fst n2xc_46_0) n2gl_46 (StartupHSMach.HSM.win (s_know n2fs_46) 0 32 (length (s_know n2fs_46))) (StartupHSMach.HSM.win (fst (fst n2sc_46)) 0 32 (length (s_know n2fs_46))).
Local Strategy expand [n2en_46_0].
Lemma n2we46_0 : StartupHSMach.HSM.warm_list n2en_46_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_46_1 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_46 (fst n2xc_46_0) n2gl_46 (StartupHSMach.HSM.win (s_know n2fs_46) 1 32 (length (s_know n2fs_46))) (StartupHSMach.HSM.win (fst (fst n2sc_46)) 1 32 (length (s_know n2fs_46))).
Local Strategy expand [n2en_46_1].
Lemma n2we46_1 : StartupHSMach.HSM.warm_list n2en_46_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_46_2 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_46 (fst n2xc_46_0) n2gl_46 (StartupHSMach.HSM.win (s_know n2fs_46) 2 32 (length (s_know n2fs_46))) (StartupHSMach.HSM.win (fst (fst n2sc_46)) 2 32 (length (s_know n2fs_46))).
Local Strategy expand [n2en_46_2].
Lemma n2we46_2 : StartupHSMach.HSM.warm_list n2en_46_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_46_3 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_46 (fst n2xc_46_0) n2gl_46 (StartupHSMach.HSM.win (s_know n2fs_46) 3 32 (length (s_know n2fs_46))) (StartupHSMach.HSM.win (fst (fst n2sc_46)) 3 32 (length (s_know n2fs_46))).
Local Strategy expand [n2en_46_3].
Lemma n2we46_3 : StartupHSMach.HSM.warm_list n2en_46_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_46_4 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_46 (fst n2xc_46_0) n2gl_46 (StartupHSMach.HSM.win (s_know n2fs_46) 4 32 (length (s_know n2fs_46))) (StartupHSMach.HSM.win (fst (fst n2sc_46)) 4 32 (length (s_know n2fs_46))).
Local Strategy expand [n2en_46_4].
Lemma n2we46_4 : StartupHSMach.HSM.warm_list n2en_46_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_46_5 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_46 (fst n2xc_46_0) n2gl_46 (StartupHSMach.HSM.win (s_know n2fs_46) 5 32 (length (s_know n2fs_46))) (StartupHSMach.HSM.win (fst (fst n2sc_46)) 5 32 (length (s_know n2fs_46))).
Local Strategy expand [n2en_46_5].
Lemma n2we46_5 : StartupHSMach.HSM.warm_list n2en_46_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_46_6 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_46 (fst n2xc_46_0) n2gl_46 (StartupHSMach.HSM.win (s_know n2fs_46) 6 32 (length (s_know n2fs_46))) (StartupHSMach.HSM.win (fst (fst n2sc_46)) 6 32 (length (s_know n2fs_46))).
Local Strategy expand [n2en_46_6].
Lemma n2we46_6 : StartupHSMach.HSM.warm_list n2en_46_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_46_7 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_46 (fst n2xc_46_0) n2gl_46 (StartupHSMach.HSM.win (s_know n2fs_46) 7 32 (length (s_know n2fs_46))) (StartupHSMach.HSM.win (fst (fst n2sc_46)) 7 32 (length (s_know n2fs_46))).
Local Strategy expand [n2en_46_7].
Lemma n2we46_7 : StartupHSMach.HSM.warm_list n2en_46_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_46_8 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_46 (fst n2xc_46_0) n2gl_46 (StartupHSMach.HSM.win (s_know n2fs_46) 8 32 (length (s_know n2fs_46))) (StartupHSMach.HSM.win (fst (fst n2sc_46)) 8 32 (length (s_know n2fs_46))).
Local Strategy expand [n2en_46_8].
Lemma n2we46_8 : StartupHSMach.HSM.warm_list n2en_46_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_46_9 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_46 (fst n2xc_46_0) n2gl_46 (StartupHSMach.HSM.win (s_know n2fs_46) 9 32 (length (s_know n2fs_46))) (StartupHSMach.HSM.win (fst (fst n2sc_46)) 9 32 (length (s_know n2fs_46))).
Local Strategy expand [n2en_46_9].
Lemma n2we46_9 : StartupHSMach.HSM.warm_list n2en_46_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_46_10 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_46 (fst n2xc_46_0) n2gl_46 (StartupHSMach.HSM.win (s_know n2fs_46) 10 32 (length (s_know n2fs_46))) (StartupHSMach.HSM.win (fst (fst n2sc_46)) 10 32 (length (s_know n2fs_46))).
Local Strategy expand [n2en_46_10].
Lemma n2we46_10 : StartupHSMach.HSM.warm_list n2en_46_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_46_11 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_46 (fst n2xc_46_0) n2gl_46 (StartupHSMach.HSM.win (s_know n2fs_46) 11 32 (length (s_know n2fs_46))) (StartupHSMach.HSM.win (fst (fst n2sc_46)) 11 32 (length (s_know n2fs_46))).
Local Strategy expand [n2en_46_11].
Lemma n2we46_11 : StartupHSMach.HSM.warm_list n2en_46_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_46_12 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_46 (fst n2xc_46_0) n2gl_46 (StartupHSMach.HSM.win (s_know n2fs_46) 12 32 (length (s_know n2fs_46))) (StartupHSMach.HSM.win (fst (fst n2sc_46)) 12 32 (length (s_know n2fs_46))).
Local Strategy expand [n2en_46_12].
Lemma n2we46_12 : StartupHSMach.HSM.warm_list n2en_46_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_46_13 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_46 (fst n2xc_46_0) n2gl_46 (StartupHSMach.HSM.win (s_know n2fs_46) 13 32 (length (s_know n2fs_46))) (StartupHSMach.HSM.win (fst (fst n2sc_46)) 13 32 (length (s_know n2fs_46))).
Local Strategy expand [n2en_46_13].
Lemma n2we46_13 : StartupHSMach.HSM.warm_list n2en_46_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_46_14 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_46 (fst n2xc_46_0) n2gl_46 (StartupHSMach.HSM.win (s_know n2fs_46) 14 32 (length (s_know n2fs_46))) (StartupHSMach.HSM.win (fst (fst n2sc_46)) 14 32 (length (s_know n2fs_46))).
Local Strategy expand [n2en_46_14].
Lemma n2we46_14 : StartupHSMach.HSM.warm_list n2en_46_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_46_15 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_46 (fst n2xc_46_0) n2gl_46 (StartupHSMach.HSM.win (s_know n2fs_46) 15 32 (length (s_know n2fs_46))) (StartupHSMach.HSM.win (fst (fst n2sc_46)) 15 32 (length (s_know n2fs_46))).
Local Strategy expand [n2en_46_15].
Lemma n2we46_15 : StartupHSMach.HSM.warm_list n2en_46_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_46_16 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_46 (fst n2xc_46_0) n2gl_46 (StartupHSMach.HSM.win (s_know n2fs_46) 16 32 (length (s_know n2fs_46))) (StartupHSMach.HSM.win (fst (fst n2sc_46)) 16 32 (length (s_know n2fs_46))).
Local Strategy expand [n2en_46_16].
Lemma n2we46_16 : StartupHSMach.HSM.warm_list n2en_46_16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_46_17 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_46 (fst n2xc_46_0) n2gl_46 (StartupHSMach.HSM.win (s_know n2fs_46) 17 32 (length (s_know n2fs_46))) (StartupHSMach.HSM.win (fst (fst n2sc_46)) 17 32 (length (s_know n2fs_46))).
Local Strategy expand [n2en_46_17].
Lemma n2we46_17 : StartupHSMach.HSM.warm_list n2en_46_17 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_46_18 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_46 (fst n2xc_46_0) n2gl_46 (StartupHSMach.HSM.win (s_know n2fs_46) 18 32 (length (s_know n2fs_46))) (StartupHSMach.HSM.win (fst (fst n2sc_46)) 18 32 (length (s_know n2fs_46))).
Local Strategy expand [n2en_46_18].
Lemma n2we46_18 : StartupHSMach.HSM.warm_list n2en_46_18 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_46_19 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_46 (fst n2xc_46_0) n2gl_46 (StartupHSMach.HSM.win (s_know n2fs_46) 19 32 (length (s_know n2fs_46))) (StartupHSMach.HSM.win (fst (fst n2sc_46)) 19 32 (length (s_know n2fs_46))).
Local Strategy expand [n2en_46_19].
Lemma n2we46_19 : StartupHSMach.HSM.warm_list n2en_46_19 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_46_20 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_46 (fst n2xc_46_0) n2gl_46 (StartupHSMach.HSM.win (s_know n2fs_46) 20 32 (length (s_know n2fs_46))) (StartupHSMach.HSM.win (fst (fst n2sc_46)) 20 32 (length (s_know n2fs_46))).
Local Strategy expand [n2en_46_20].
Lemma n2we46_20 : StartupHSMach.HSM.warm_list n2en_46_20 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_46_21 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_46 (fst n2xc_46_0) n2gl_46 (StartupHSMach.HSM.win (s_know n2fs_46) 21 32 (length (s_know n2fs_46))) (StartupHSMach.HSM.win (fst (fst n2sc_46)) 21 32 (length (s_know n2fs_46))).
Local Strategy expand [n2en_46_21].
Lemma n2we46_21 : StartupHSMach.HSM.warm_list n2en_46_21 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_46_22 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_46 (fst n2xc_46_0) n2gl_46 (StartupHSMach.HSM.win (s_know n2fs_46) 22 32 (length (s_know n2fs_46))) (StartupHSMach.HSM.win (fst (fst n2sc_46)) 22 32 (length (s_know n2fs_46))).
Local Strategy expand [n2en_46_22].
Lemma n2we46_22 : StartupHSMach.HSM.warm_list n2en_46_22 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_46_23 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_46 (fst n2xc_46_0) n2gl_46 (StartupHSMach.HSM.win (s_know n2fs_46) 23 32 (length (s_know n2fs_46))) (StartupHSMach.HSM.win (fst (fst n2sc_46)) 23 32 (length (s_know n2fs_46))).
Local Strategy expand [n2en_46_23].
Lemma n2we46_23 : StartupHSMach.HSM.warm_list n2en_46_23 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_46_24 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_46 (fst n2xc_46_0) n2gl_46 (StartupHSMach.HSM.win (s_know n2fs_46) 24 32 (length (s_know n2fs_46))) (StartupHSMach.HSM.win (fst (fst n2sc_46)) 24 32 (length (s_know n2fs_46))).
Local Strategy expand [n2en_46_24].
Lemma n2we46_24 : StartupHSMach.HSM.warm_list n2en_46_24 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_46_25 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_46 (fst n2xc_46_0) n2gl_46 (StartupHSMach.HSM.win (s_know n2fs_46) 25 32 (length (s_know n2fs_46))) (StartupHSMach.HSM.win (fst (fst n2sc_46)) 25 32 (length (s_know n2fs_46))).
Local Strategy expand [n2en_46_25].
Lemma n2we46_25 : StartupHSMach.HSM.warm_list n2en_46_25 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_46_26 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_46 (fst n2xc_46_0) n2gl_46 (StartupHSMach.HSM.win (s_know n2fs_46) 26 32 (length (s_know n2fs_46))) (StartupHSMach.HSM.win (fst (fst n2sc_46)) 26 32 (length (s_know n2fs_46))).
Local Strategy expand [n2en_46_26].
Lemma n2we46_26 : StartupHSMach.HSM.warm_list n2en_46_26 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_46_27 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_46 (fst n2xc_46_0) n2gl_46 (StartupHSMach.HSM.win (s_know n2fs_46) 27 32 (length (s_know n2fs_46))) (StartupHSMach.HSM.win (fst (fst n2sc_46)) 27 32 (length (s_know n2fs_46))).
Local Strategy expand [n2en_46_27].
Lemma n2we46_27 : StartupHSMach.HSM.warm_list n2en_46_27 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_46_28 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_46 (fst n2xc_46_0) n2gl_46 (StartupHSMach.HSM.win (s_know n2fs_46) 28 32 (length (s_know n2fs_46))) (StartupHSMach.HSM.win (fst (fst n2sc_46)) 28 32 (length (s_know n2fs_46))).
Local Strategy expand [n2en_46_28].
Lemma n2we46_28 : StartupHSMach.HSM.warm_list n2en_46_28 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_46_29 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_46 (fst n2xc_46_0) n2gl_46 (StartupHSMach.HSM.win (s_know n2fs_46) 29 32 (length (s_know n2fs_46))) (StartupHSMach.HSM.win (fst (fst n2sc_46)) 29 32 (length (s_know n2fs_46))).
Local Strategy expand [n2en_46_29].
Lemma n2we46_29 : StartupHSMach.HSM.warm_list n2en_46_29 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_46_30 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_46 (fst n2xc_46_0) n2gl_46 (StartupHSMach.HSM.win (s_know n2fs_46) 30 32 (length (s_know n2fs_46))) (StartupHSMach.HSM.win (fst (fst n2sc_46)) 30 32 (length (s_know n2fs_46))).
Local Strategy expand [n2en_46_30].
Lemma n2we46_30 : StartupHSMach.HSM.warm_list n2en_46_30 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_46_31 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_46 (fst n2xc_46_0) n2gl_46 (StartupHSMach.HSM.win (s_know n2fs_46) 31 32 (length (s_know n2fs_46))) (StartupHSMach.HSM.win (fst (fst n2sc_46)) 31 32 (length (s_know n2fs_46))).
Local Strategy expand [n2en_46_31].
Lemma n2we46_31 : StartupHSMach.HSM.warm_list n2en_46_31 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_46 : list kentry := concat [n2en_46_0; n2en_46_1; n2en_46_2; n2en_46_3; n2en_46_4; n2en_46_5; n2en_46_6; n2en_46_7; n2en_46_8; n2en_46_9; n2en_46_10; n2en_46_11; n2en_46_12; n2en_46_13; n2en_46_14; n2en_46_15; n2en_46_16; n2en_46_17; n2en_46_18; n2en_46_19; n2en_46_20; n2en_46_21; n2en_46_22; n2en_46_23; n2en_46_24; n2en_46_25; n2en_46_26; n2en_46_27; n2en_46_28; n2en_46_29; n2en_46_30; n2en_46_31].
Local Strategy expand [n2en_46].
Lemma n2eE46 : AxSymExec3B.AX2B.entriesG n2bc_46 (fst n2xc_46_0) n2gl_46 (s_know n2fs_46) (fst (fst n2sc_46)) = n2en_46.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win n2bc_46 (fst n2xc_46_0) n2gl_46 (s_know n2fs_46) (fst (fst n2sc_46)) 32 eq_refl). reflexivity. Qed.
Definition n2st_46 : acs := StartupHSMach.HSM.cl_mk NX0 n2st_45 n2fs_46 (StartupHSMach.HSM.cl_kn n2fs_46 n2lg_46 (StartupHSMach.HSM.cl_sp n2bc_46 n2xc_46_0) n2en_46).
Local Strategy expand [n2st_46].
Lemma n2wt46 : StartupHSMach.HSM.warm_acs n2st_46 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2q_46 : plan := StartupHSMach.HSM.rest 1 n2q_45.
Local Strategy expand [n2q_46].
Lemma n2gE46 : StartupHSMach.HSM.cl_log n2fs_46 = n2lg_46.
Proof. exact eq_refl. Qed.
Lemma n2xF46 : StartupHSMach.HSM.cl_stx n2bc_46 n2lg_46 = n2xc_46_0.
Proof. exact n2xE46. Qed.
Lemma n2sE46 : StartupHSMach.HSM.cl_scan n2bc_46 n2fs_46 n2xc_46_0 = n2sc_46.
Proof. exact eq_refl. Qed.
Lemma n2lE46 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_46)) (fst n2xc_46_0) = n2gl_46.
Proof. exact eq_refl. Qed.
Lemma n2eF46 : StartupHSMach.HSM.cl_en n2bc_46 n2fs_46 n2xc_46_0 (StartupHSMach.HSM.cl_scan n2bc_46 n2fs_46 n2xc_46_0) = n2en_46.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite n2sE46. rewrite n2lE46. exact n2eE46. Qed.
Lemma n2cc46 : StartupHSRunCut.RCUT.rcut_close NX0 n2bc_46 n2st_45 n2fs_46 = Some n2st_46.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts NX0 n2bc_46 n2st_45 n2fs_46). rewrite n2gE46. rewrite n2xF46. rewrite n2eF46. exact eq_refl. Qed.
Lemma n2ra46 : StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_46 n2kx_46 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_45 ++ STOPS ASAN) (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat (StartupHSRunCut.RCUT.rcut_start n2st_45) = n2l_46_7.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_46_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_46_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_46_3; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_46_4; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_46_5; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_46_6; reflexivity|]. unfold n2l_46_7; reflexivity. Qed.
Lemma n2bk46 : StartupHSRunCut.RCUT.rcut_bc n2st_45 = n2bc_46.
Proof. unfold n2bc_46. reflexivity. Qed.
Lemma n2kk46 : StartupHSRunCut.RCUT.rcut_kx n2st_45 = n2kx_46.
Proof. unfold n2kx_46. reflexivity. Qed.
Lemma n2qr46 : n2q_45 = PRun (AsanStartupCertNCm.NCM.pr_stops n2q_45) (AsanStartupCertNCm.NCM.pr_k n2q_45).
Proof. vm_cast_no_check (@eq_refl plan n2q_45). Qed.
Lemma n2fk46 : fresh_ok NX0 n2st_45 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2lq46 : Nat.leb (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e46 : CK 2955 n2st_45 n2q_45 = CK 2954 n2st_46 n2q_46.
Proof. pose proof n2cc46 as H0. unfold n2fs_46 in H0. refine (eq_trans (f_equal (fun p => CK 2955 n2st_45 p) n2qr46) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2954 n2st_45 (AsanStartupCertNCm.NCM.pr_stops n2q_45) (AsanStartupCertNCm.NCM.pr_k n2q_45) (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat n2bc_46 n2kx_46 n2l_46_7 n2st_46 n2bk46 n2kk46 n2fk46 n2lq46 n2ra46 H0) as H. change (AsanStartupCertNCm.NCM.pr_k n2q_45) with n2q_46 in H. exact H. Qed.
Definition n2bc_47 := StartupHSRunCut.RCUT.rcut_bc n2st_46.
Local Strategy expand [n2bc_47].
Definition n2kx_47 := StartupHSRunCut.RCUT.rcut_kx n2st_46.
Local Strategy expand [n2kx_47].
Definition n2l_47_1 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_47 n2kx_47 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_46 ++ STOPS ASAN) 400 (StartupHSRunCut.RCUT.rcut_start n2st_46).
Local Strategy expand [n2l_47_1].
Lemma n2w47_1 : AsanStartupCertNCm.NCM.warm_rcl n2l_47_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_47_2 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_47 n2kx_47 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_46 ++ STOPS ASAN) 400 n2l_47_1.
Local Strategy expand [n2l_47_2].
Lemma n2w47_2 : AsanStartupCertNCm.NCM.warm_rcl n2l_47_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_47_3 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_47 n2kx_47 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_46 ++ STOPS ASAN) 400 n2l_47_2.
Local Strategy expand [n2l_47_3].
Lemma n2w47_3 : AsanStartupCertNCm.NCM.warm_rcl n2l_47_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_47_4 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_47 n2kx_47 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_46 ++ STOPS ASAN) 400 n2l_47_3.
Local Strategy expand [n2l_47_4].
Lemma n2w47_4 : AsanStartupCertNCm.NCM.warm_rcl n2l_47_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_47_5 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_47 n2kx_47 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_46 ++ STOPS ASAN) 400 n2l_47_4.
Local Strategy expand [n2l_47_5].
Lemma n2w47_5 : AsanStartupCertNCm.NCM.warm_rcl n2l_47_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_47_6 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_47 n2kx_47 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_46 ++ STOPS ASAN) 400 n2l_47_5.
Local Strategy expand [n2l_47_6].
Lemma n2w47_6 : AsanStartupCertNCm.NCM.warm_rcl n2l_47_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_47_7 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_47 n2kx_47 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_46 ++ STOPS ASAN) 400 n2l_47_6.
Local Strategy expand [n2l_47_7].
Lemma n2w47_7 : AsanStartupCertNCm.NCM.warm_rcl n2l_47_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2fs_47 : sym_state := StartupHSRunCut.RCUT.rcut_fin ASEGS n2bc_47 n2kx_47 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_46 ++ STOPS ASAN) (BF - (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat) n2l_47_7.
Local Strategy expand [n2fs_47].
Lemma n2wf47 : StartupHSMach.HSM.warm_ss n2fs_47 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2lg_47 : list sentry := StartupHSMach.HSM.cl_log n2fs_47.
Local Strategy expand [n2lg_47].
Lemma n2wg47 : StartupHSMach.HSM.warm_list n2lg_47 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_47_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [n2xc_47_8].
Definition n2xc_47_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_47 (StartupHSMach.HSM.win n2lg_47 7 8 (length n2lg_47)) n2xc_47_8.
Local Strategy expand [n2xc_47_7].
Lemma n2wx47_7 : StartupHSMach.HSM.warm_pair n2xc_47_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_47_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_47 (StartupHSMach.HSM.win n2lg_47 6 8 (length n2lg_47)) n2xc_47_7.
Local Strategy expand [n2xc_47_6].
Lemma n2wx47_6 : StartupHSMach.HSM.warm_pair n2xc_47_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_47_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_47 (StartupHSMach.HSM.win n2lg_47 5 8 (length n2lg_47)) n2xc_47_6.
Local Strategy expand [n2xc_47_5].
Lemma n2wx47_5 : StartupHSMach.HSM.warm_pair n2xc_47_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_47_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_47 (StartupHSMach.HSM.win n2lg_47 4 8 (length n2lg_47)) n2xc_47_5.
Local Strategy expand [n2xc_47_4].
Lemma n2wx47_4 : StartupHSMach.HSM.warm_pair n2xc_47_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_47_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_47 (StartupHSMach.HSM.win n2lg_47 3 8 (length n2lg_47)) n2xc_47_4.
Local Strategy expand [n2xc_47_3].
Lemma n2wx47_3 : StartupHSMach.HSM.warm_pair n2xc_47_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_47_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_47 (StartupHSMach.HSM.win n2lg_47 2 8 (length n2lg_47)) n2xc_47_3.
Local Strategy expand [n2xc_47_2].
Lemma n2wx47_2 : StartupHSMach.HSM.warm_pair n2xc_47_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_47_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_47 (StartupHSMach.HSM.win n2lg_47 1 8 (length n2lg_47)) n2xc_47_2.
Local Strategy expand [n2xc_47_1].
Lemma n2wx47_1 : StartupHSMach.HSM.warm_pair n2xc_47_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_47_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_47 (StartupHSMach.HSM.win n2lg_47 0 8 (length n2lg_47)) n2xc_47_1.
Local Strategy expand [n2xc_47_0].
Lemma n2wx47_0 : StartupHSMach.HSM.warm_pair n2xc_47_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2xE47 : AxSymExec3B.AX2B.mk_stxs n2bc_47 n2lg_47 AxSymExec3B.AX2B.nt_empty = n2xc_47_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win n2bc_47 n2lg_47 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition n2sc_47 := StartupHSMach.HSM.cl_scan n2bc_47 n2fs_47 n2xc_47_0.
Local Strategy expand [n2sc_47].
Lemma n2ws47 : StartupHSMach.HSM.warm_pair n2sc_47 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2gl_47 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_47)) (fst n2xc_47_0).
Local Strategy expand [n2gl_47].
Lemma n2wl47 : AsanStartupCertN2k.N2K.warm_pt n2gl_47 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_47_0 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_47 (fst n2xc_47_0) n2gl_47 (StartupHSMach.HSM.win (s_know n2fs_47) 0 32 (length (s_know n2fs_47))) (StartupHSMach.HSM.win (fst (fst n2sc_47)) 0 32 (length (s_know n2fs_47))).
Local Strategy expand [n2en_47_0].
Lemma n2we47_0 : StartupHSMach.HSM.warm_list n2en_47_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_47_1 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_47 (fst n2xc_47_0) n2gl_47 (StartupHSMach.HSM.win (s_know n2fs_47) 1 32 (length (s_know n2fs_47))) (StartupHSMach.HSM.win (fst (fst n2sc_47)) 1 32 (length (s_know n2fs_47))).
Local Strategy expand [n2en_47_1].
Lemma n2we47_1 : StartupHSMach.HSM.warm_list n2en_47_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_47_2 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_47 (fst n2xc_47_0) n2gl_47 (StartupHSMach.HSM.win (s_know n2fs_47) 2 32 (length (s_know n2fs_47))) (StartupHSMach.HSM.win (fst (fst n2sc_47)) 2 32 (length (s_know n2fs_47))).
Local Strategy expand [n2en_47_2].
Lemma n2we47_2 : StartupHSMach.HSM.warm_list n2en_47_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_47_3 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_47 (fst n2xc_47_0) n2gl_47 (StartupHSMach.HSM.win (s_know n2fs_47) 3 32 (length (s_know n2fs_47))) (StartupHSMach.HSM.win (fst (fst n2sc_47)) 3 32 (length (s_know n2fs_47))).
Local Strategy expand [n2en_47_3].
Lemma n2we47_3 : StartupHSMach.HSM.warm_list n2en_47_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_47_4 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_47 (fst n2xc_47_0) n2gl_47 (StartupHSMach.HSM.win (s_know n2fs_47) 4 32 (length (s_know n2fs_47))) (StartupHSMach.HSM.win (fst (fst n2sc_47)) 4 32 (length (s_know n2fs_47))).
Local Strategy expand [n2en_47_4].
Lemma n2we47_4 : StartupHSMach.HSM.warm_list n2en_47_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_47_5 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_47 (fst n2xc_47_0) n2gl_47 (StartupHSMach.HSM.win (s_know n2fs_47) 5 32 (length (s_know n2fs_47))) (StartupHSMach.HSM.win (fst (fst n2sc_47)) 5 32 (length (s_know n2fs_47))).
Local Strategy expand [n2en_47_5].
Lemma n2we47_5 : StartupHSMach.HSM.warm_list n2en_47_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_47_6 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_47 (fst n2xc_47_0) n2gl_47 (StartupHSMach.HSM.win (s_know n2fs_47) 6 32 (length (s_know n2fs_47))) (StartupHSMach.HSM.win (fst (fst n2sc_47)) 6 32 (length (s_know n2fs_47))).
Local Strategy expand [n2en_47_6].
Lemma n2we47_6 : StartupHSMach.HSM.warm_list n2en_47_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_47_7 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_47 (fst n2xc_47_0) n2gl_47 (StartupHSMach.HSM.win (s_know n2fs_47) 7 32 (length (s_know n2fs_47))) (StartupHSMach.HSM.win (fst (fst n2sc_47)) 7 32 (length (s_know n2fs_47))).
Local Strategy expand [n2en_47_7].
Lemma n2we47_7 : StartupHSMach.HSM.warm_list n2en_47_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_47_8 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_47 (fst n2xc_47_0) n2gl_47 (StartupHSMach.HSM.win (s_know n2fs_47) 8 32 (length (s_know n2fs_47))) (StartupHSMach.HSM.win (fst (fst n2sc_47)) 8 32 (length (s_know n2fs_47))).
Local Strategy expand [n2en_47_8].
Lemma n2we47_8 : StartupHSMach.HSM.warm_list n2en_47_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_47_9 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_47 (fst n2xc_47_0) n2gl_47 (StartupHSMach.HSM.win (s_know n2fs_47) 9 32 (length (s_know n2fs_47))) (StartupHSMach.HSM.win (fst (fst n2sc_47)) 9 32 (length (s_know n2fs_47))).
Local Strategy expand [n2en_47_9].
Lemma n2we47_9 : StartupHSMach.HSM.warm_list n2en_47_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_47_10 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_47 (fst n2xc_47_0) n2gl_47 (StartupHSMach.HSM.win (s_know n2fs_47) 10 32 (length (s_know n2fs_47))) (StartupHSMach.HSM.win (fst (fst n2sc_47)) 10 32 (length (s_know n2fs_47))).
Local Strategy expand [n2en_47_10].
Lemma n2we47_10 : StartupHSMach.HSM.warm_list n2en_47_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_47_11 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_47 (fst n2xc_47_0) n2gl_47 (StartupHSMach.HSM.win (s_know n2fs_47) 11 32 (length (s_know n2fs_47))) (StartupHSMach.HSM.win (fst (fst n2sc_47)) 11 32 (length (s_know n2fs_47))).
Local Strategy expand [n2en_47_11].
Lemma n2we47_11 : StartupHSMach.HSM.warm_list n2en_47_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_47_12 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_47 (fst n2xc_47_0) n2gl_47 (StartupHSMach.HSM.win (s_know n2fs_47) 12 32 (length (s_know n2fs_47))) (StartupHSMach.HSM.win (fst (fst n2sc_47)) 12 32 (length (s_know n2fs_47))).
Local Strategy expand [n2en_47_12].
Lemma n2we47_12 : StartupHSMach.HSM.warm_list n2en_47_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_47_13 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_47 (fst n2xc_47_0) n2gl_47 (StartupHSMach.HSM.win (s_know n2fs_47) 13 32 (length (s_know n2fs_47))) (StartupHSMach.HSM.win (fst (fst n2sc_47)) 13 32 (length (s_know n2fs_47))).
Local Strategy expand [n2en_47_13].
Lemma n2we47_13 : StartupHSMach.HSM.warm_list n2en_47_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_47_14 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_47 (fst n2xc_47_0) n2gl_47 (StartupHSMach.HSM.win (s_know n2fs_47) 14 32 (length (s_know n2fs_47))) (StartupHSMach.HSM.win (fst (fst n2sc_47)) 14 32 (length (s_know n2fs_47))).
Local Strategy expand [n2en_47_14].
Lemma n2we47_14 : StartupHSMach.HSM.warm_list n2en_47_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_47_15 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_47 (fst n2xc_47_0) n2gl_47 (StartupHSMach.HSM.win (s_know n2fs_47) 15 32 (length (s_know n2fs_47))) (StartupHSMach.HSM.win (fst (fst n2sc_47)) 15 32 (length (s_know n2fs_47))).
Local Strategy expand [n2en_47_15].
Lemma n2we47_15 : StartupHSMach.HSM.warm_list n2en_47_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_47_16 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_47 (fst n2xc_47_0) n2gl_47 (StartupHSMach.HSM.win (s_know n2fs_47) 16 32 (length (s_know n2fs_47))) (StartupHSMach.HSM.win (fst (fst n2sc_47)) 16 32 (length (s_know n2fs_47))).
Local Strategy expand [n2en_47_16].
Lemma n2we47_16 : StartupHSMach.HSM.warm_list n2en_47_16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_47_17 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_47 (fst n2xc_47_0) n2gl_47 (StartupHSMach.HSM.win (s_know n2fs_47) 17 32 (length (s_know n2fs_47))) (StartupHSMach.HSM.win (fst (fst n2sc_47)) 17 32 (length (s_know n2fs_47))).
Local Strategy expand [n2en_47_17].
Lemma n2we47_17 : StartupHSMach.HSM.warm_list n2en_47_17 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_47_18 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_47 (fst n2xc_47_0) n2gl_47 (StartupHSMach.HSM.win (s_know n2fs_47) 18 32 (length (s_know n2fs_47))) (StartupHSMach.HSM.win (fst (fst n2sc_47)) 18 32 (length (s_know n2fs_47))).
Local Strategy expand [n2en_47_18].
Lemma n2we47_18 : StartupHSMach.HSM.warm_list n2en_47_18 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_47_19 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_47 (fst n2xc_47_0) n2gl_47 (StartupHSMach.HSM.win (s_know n2fs_47) 19 32 (length (s_know n2fs_47))) (StartupHSMach.HSM.win (fst (fst n2sc_47)) 19 32 (length (s_know n2fs_47))).
Local Strategy expand [n2en_47_19].
Lemma n2we47_19 : StartupHSMach.HSM.warm_list n2en_47_19 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_47_20 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_47 (fst n2xc_47_0) n2gl_47 (StartupHSMach.HSM.win (s_know n2fs_47) 20 32 (length (s_know n2fs_47))) (StartupHSMach.HSM.win (fst (fst n2sc_47)) 20 32 (length (s_know n2fs_47))).
Local Strategy expand [n2en_47_20].
Lemma n2we47_20 : StartupHSMach.HSM.warm_list n2en_47_20 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_47_21 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_47 (fst n2xc_47_0) n2gl_47 (StartupHSMach.HSM.win (s_know n2fs_47) 21 32 (length (s_know n2fs_47))) (StartupHSMach.HSM.win (fst (fst n2sc_47)) 21 32 (length (s_know n2fs_47))).
Local Strategy expand [n2en_47_21].
Lemma n2we47_21 : StartupHSMach.HSM.warm_list n2en_47_21 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_47_22 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_47 (fst n2xc_47_0) n2gl_47 (StartupHSMach.HSM.win (s_know n2fs_47) 22 32 (length (s_know n2fs_47))) (StartupHSMach.HSM.win (fst (fst n2sc_47)) 22 32 (length (s_know n2fs_47))).
Local Strategy expand [n2en_47_22].
Lemma n2we47_22 : StartupHSMach.HSM.warm_list n2en_47_22 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_47_23 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_47 (fst n2xc_47_0) n2gl_47 (StartupHSMach.HSM.win (s_know n2fs_47) 23 32 (length (s_know n2fs_47))) (StartupHSMach.HSM.win (fst (fst n2sc_47)) 23 32 (length (s_know n2fs_47))).
Local Strategy expand [n2en_47_23].
Lemma n2we47_23 : StartupHSMach.HSM.warm_list n2en_47_23 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_47_24 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_47 (fst n2xc_47_0) n2gl_47 (StartupHSMach.HSM.win (s_know n2fs_47) 24 32 (length (s_know n2fs_47))) (StartupHSMach.HSM.win (fst (fst n2sc_47)) 24 32 (length (s_know n2fs_47))).
Local Strategy expand [n2en_47_24].
Lemma n2we47_24 : StartupHSMach.HSM.warm_list n2en_47_24 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_47_25 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_47 (fst n2xc_47_0) n2gl_47 (StartupHSMach.HSM.win (s_know n2fs_47) 25 32 (length (s_know n2fs_47))) (StartupHSMach.HSM.win (fst (fst n2sc_47)) 25 32 (length (s_know n2fs_47))).
Local Strategy expand [n2en_47_25].
Lemma n2we47_25 : StartupHSMach.HSM.warm_list n2en_47_25 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_47_26 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_47 (fst n2xc_47_0) n2gl_47 (StartupHSMach.HSM.win (s_know n2fs_47) 26 32 (length (s_know n2fs_47))) (StartupHSMach.HSM.win (fst (fst n2sc_47)) 26 32 (length (s_know n2fs_47))).
Local Strategy expand [n2en_47_26].
Lemma n2we47_26 : StartupHSMach.HSM.warm_list n2en_47_26 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_47_27 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_47 (fst n2xc_47_0) n2gl_47 (StartupHSMach.HSM.win (s_know n2fs_47) 27 32 (length (s_know n2fs_47))) (StartupHSMach.HSM.win (fst (fst n2sc_47)) 27 32 (length (s_know n2fs_47))).
Local Strategy expand [n2en_47_27].
Lemma n2we47_27 : StartupHSMach.HSM.warm_list n2en_47_27 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_47_28 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_47 (fst n2xc_47_0) n2gl_47 (StartupHSMach.HSM.win (s_know n2fs_47) 28 32 (length (s_know n2fs_47))) (StartupHSMach.HSM.win (fst (fst n2sc_47)) 28 32 (length (s_know n2fs_47))).
Local Strategy expand [n2en_47_28].
Lemma n2we47_28 : StartupHSMach.HSM.warm_list n2en_47_28 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_47_29 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_47 (fst n2xc_47_0) n2gl_47 (StartupHSMach.HSM.win (s_know n2fs_47) 29 32 (length (s_know n2fs_47))) (StartupHSMach.HSM.win (fst (fst n2sc_47)) 29 32 (length (s_know n2fs_47))).
Local Strategy expand [n2en_47_29].
Lemma n2we47_29 : StartupHSMach.HSM.warm_list n2en_47_29 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_47_30 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_47 (fst n2xc_47_0) n2gl_47 (StartupHSMach.HSM.win (s_know n2fs_47) 30 32 (length (s_know n2fs_47))) (StartupHSMach.HSM.win (fst (fst n2sc_47)) 30 32 (length (s_know n2fs_47))).
Local Strategy expand [n2en_47_30].
Lemma n2we47_30 : StartupHSMach.HSM.warm_list n2en_47_30 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_47_31 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_47 (fst n2xc_47_0) n2gl_47 (StartupHSMach.HSM.win (s_know n2fs_47) 31 32 (length (s_know n2fs_47))) (StartupHSMach.HSM.win (fst (fst n2sc_47)) 31 32 (length (s_know n2fs_47))).
Local Strategy expand [n2en_47_31].
Lemma n2we47_31 : StartupHSMach.HSM.warm_list n2en_47_31 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_47 : list kentry := concat [n2en_47_0; n2en_47_1; n2en_47_2; n2en_47_3; n2en_47_4; n2en_47_5; n2en_47_6; n2en_47_7; n2en_47_8; n2en_47_9; n2en_47_10; n2en_47_11; n2en_47_12; n2en_47_13; n2en_47_14; n2en_47_15; n2en_47_16; n2en_47_17; n2en_47_18; n2en_47_19; n2en_47_20; n2en_47_21; n2en_47_22; n2en_47_23; n2en_47_24; n2en_47_25; n2en_47_26; n2en_47_27; n2en_47_28; n2en_47_29; n2en_47_30; n2en_47_31].
Local Strategy expand [n2en_47].
Lemma n2eE47 : AxSymExec3B.AX2B.entriesG n2bc_47 (fst n2xc_47_0) n2gl_47 (s_know n2fs_47) (fst (fst n2sc_47)) = n2en_47.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win n2bc_47 (fst n2xc_47_0) n2gl_47 (s_know n2fs_47) (fst (fst n2sc_47)) 32 eq_refl). reflexivity. Qed.
Definition n2st_47 : acs := StartupHSMach.HSM.cl_mk NX0 n2st_46 n2fs_47 (StartupHSMach.HSM.cl_kn n2fs_47 n2lg_47 (StartupHSMach.HSM.cl_sp n2bc_47 n2xc_47_0) n2en_47).
Local Strategy expand [n2st_47].
Lemma n2wt47 : StartupHSMach.HSM.warm_acs n2st_47 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2q_47 : plan := StartupHSMach.HSM.rest 1 n2q_46.
Local Strategy expand [n2q_47].
Lemma n2gE47 : StartupHSMach.HSM.cl_log n2fs_47 = n2lg_47.
Proof. exact eq_refl. Qed.
Lemma n2xF47 : StartupHSMach.HSM.cl_stx n2bc_47 n2lg_47 = n2xc_47_0.
Proof. exact n2xE47. Qed.
Lemma n2sE47 : StartupHSMach.HSM.cl_scan n2bc_47 n2fs_47 n2xc_47_0 = n2sc_47.
Proof. exact eq_refl. Qed.
Lemma n2lE47 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_47)) (fst n2xc_47_0) = n2gl_47.
Proof. exact eq_refl. Qed.
Lemma n2eF47 : StartupHSMach.HSM.cl_en n2bc_47 n2fs_47 n2xc_47_0 (StartupHSMach.HSM.cl_scan n2bc_47 n2fs_47 n2xc_47_0) = n2en_47.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite n2sE47. rewrite n2lE47. exact n2eE47. Qed.
Lemma n2cc47 : StartupHSRunCut.RCUT.rcut_close NX0 n2bc_47 n2st_46 n2fs_47 = Some n2st_47.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts NX0 n2bc_47 n2st_46 n2fs_47). rewrite n2gE47. rewrite n2xF47. rewrite n2eF47. exact eq_refl. Qed.
Lemma n2ra47 : StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_47 n2kx_47 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_46 ++ STOPS ASAN) (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat (StartupHSRunCut.RCUT.rcut_start n2st_46) = n2l_47_7.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_47_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_47_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_47_3; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_47_4; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_47_5; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_47_6; reflexivity|]. unfold n2l_47_7; reflexivity. Qed.
Lemma n2bk47 : StartupHSRunCut.RCUT.rcut_bc n2st_46 = n2bc_47.
Proof. unfold n2bc_47. reflexivity. Qed.
Lemma n2kk47 : StartupHSRunCut.RCUT.rcut_kx n2st_46 = n2kx_47.
Proof. unfold n2kx_47. reflexivity. Qed.
Lemma n2qr47 : n2q_46 = PRun (AsanStartupCertNCm.NCM.pr_stops n2q_46) (AsanStartupCertNCm.NCM.pr_k n2q_46).
Proof. vm_cast_no_check (@eq_refl plan n2q_46). Qed.
Lemma n2fk47 : fresh_ok NX0 n2st_46 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2lq47 : Nat.leb (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e47 : CK 2954 n2st_46 n2q_46 = CK 2953 n2st_47 n2q_47.
Proof. pose proof n2cc47 as H0. unfold n2fs_47 in H0. refine (eq_trans (f_equal (fun p => CK 2954 n2st_46 p) n2qr47) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2953 n2st_46 (AsanStartupCertNCm.NCM.pr_stops n2q_46) (AsanStartupCertNCm.NCM.pr_k n2q_46) (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat n2bc_47 n2kx_47 n2l_47_7 n2st_47 n2bk47 n2kk47 n2fk47 n2lq47 n2ra47 H0) as H. change (AsanStartupCertNCm.NCM.pr_k n2q_46) with n2q_47 in H. exact H. Qed.
Definition n2bc_48 := StartupHSRunCut.RCUT.rcut_bc n2st_47.
Local Strategy expand [n2bc_48].
Definition n2kx_48 := StartupHSRunCut.RCUT.rcut_kx n2st_47.
Local Strategy expand [n2kx_48].
Definition n2l_48_1 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_48 n2kx_48 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_47 ++ STOPS ASAN) 400 (StartupHSRunCut.RCUT.rcut_start n2st_47).
Local Strategy expand [n2l_48_1].
Lemma n2w48_1 : AsanStartupCertNCm.NCM.warm_rcl n2l_48_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_48_2 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_48 n2kx_48 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_47 ++ STOPS ASAN) 400 n2l_48_1.
Local Strategy expand [n2l_48_2].
Lemma n2w48_2 : AsanStartupCertNCm.NCM.warm_rcl n2l_48_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_48_3 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_48 n2kx_48 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_47 ++ STOPS ASAN) 400 n2l_48_2.
Local Strategy expand [n2l_48_3].
Lemma n2w48_3 : AsanStartupCertNCm.NCM.warm_rcl n2l_48_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_48_4 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_48 n2kx_48 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_47 ++ STOPS ASAN) 400 n2l_48_3.
Local Strategy expand [n2l_48_4].
Lemma n2w48_4 : AsanStartupCertNCm.NCM.warm_rcl n2l_48_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_48_5 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_48 n2kx_48 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_47 ++ STOPS ASAN) 400 n2l_48_4.
Local Strategy expand [n2l_48_5].
Lemma n2w48_5 : AsanStartupCertNCm.NCM.warm_rcl n2l_48_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_48_6 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_48 n2kx_48 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_47 ++ STOPS ASAN) 400 n2l_48_5.
Local Strategy expand [n2l_48_6].
Lemma n2w48_6 : AsanStartupCertNCm.NCM.warm_rcl n2l_48_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_48_7 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_48 n2kx_48 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_47 ++ STOPS ASAN) 400 n2l_48_6.
Local Strategy expand [n2l_48_7].
Lemma n2w48_7 : AsanStartupCertNCm.NCM.warm_rcl n2l_48_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2fs_48 : sym_state := StartupHSRunCut.RCUT.rcut_fin ASEGS n2bc_48 n2kx_48 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_47 ++ STOPS ASAN) (BF - (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat) n2l_48_7.
Local Strategy expand [n2fs_48].
Lemma n2wf48 : StartupHSMach.HSM.warm_ss n2fs_48 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2lg_48 : list sentry := StartupHSMach.HSM.cl_log n2fs_48.
Local Strategy expand [n2lg_48].
Lemma n2wg48 : StartupHSMach.HSM.warm_list n2lg_48 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_48_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [n2xc_48_8].
Definition n2xc_48_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_48 (StartupHSMach.HSM.win n2lg_48 7 8 (length n2lg_48)) n2xc_48_8.
Local Strategy expand [n2xc_48_7].
Lemma n2wx48_7 : StartupHSMach.HSM.warm_pair n2xc_48_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_48_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_48 (StartupHSMach.HSM.win n2lg_48 6 8 (length n2lg_48)) n2xc_48_7.
Local Strategy expand [n2xc_48_6].
Lemma n2wx48_6 : StartupHSMach.HSM.warm_pair n2xc_48_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_48_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_48 (StartupHSMach.HSM.win n2lg_48 5 8 (length n2lg_48)) n2xc_48_6.
Local Strategy expand [n2xc_48_5].
Lemma n2wx48_5 : StartupHSMach.HSM.warm_pair n2xc_48_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_48_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_48 (StartupHSMach.HSM.win n2lg_48 4 8 (length n2lg_48)) n2xc_48_5.
Local Strategy expand [n2xc_48_4].
Lemma n2wx48_4 : StartupHSMach.HSM.warm_pair n2xc_48_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_48_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_48 (StartupHSMach.HSM.win n2lg_48 3 8 (length n2lg_48)) n2xc_48_4.
Local Strategy expand [n2xc_48_3].
Lemma n2wx48_3 : StartupHSMach.HSM.warm_pair n2xc_48_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_48_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_48 (StartupHSMach.HSM.win n2lg_48 2 8 (length n2lg_48)) n2xc_48_3.
Local Strategy expand [n2xc_48_2].
Lemma n2wx48_2 : StartupHSMach.HSM.warm_pair n2xc_48_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_48_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_48 (StartupHSMach.HSM.win n2lg_48 1 8 (length n2lg_48)) n2xc_48_2.
Local Strategy expand [n2xc_48_1].
Lemma n2wx48_1 : StartupHSMach.HSM.warm_pair n2xc_48_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_48_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_48 (StartupHSMach.HSM.win n2lg_48 0 8 (length n2lg_48)) n2xc_48_1.
Local Strategy expand [n2xc_48_0].
Lemma n2wx48_0 : StartupHSMach.HSM.warm_pair n2xc_48_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2xE48 : AxSymExec3B.AX2B.mk_stxs n2bc_48 n2lg_48 AxSymExec3B.AX2B.nt_empty = n2xc_48_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win n2bc_48 n2lg_48 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition n2sc_48 := StartupHSMach.HSM.cl_scan n2bc_48 n2fs_48 n2xc_48_0.
Local Strategy expand [n2sc_48].
Lemma n2ws48 : StartupHSMach.HSM.warm_pair n2sc_48 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2gl_48 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_48)) (fst n2xc_48_0).
Local Strategy expand [n2gl_48].
Lemma n2wl48 : AsanStartupCertN2k.N2K.warm_pt n2gl_48 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_48_0 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_48 (fst n2xc_48_0) n2gl_48 (StartupHSMach.HSM.win (s_know n2fs_48) 0 32 (length (s_know n2fs_48))) (StartupHSMach.HSM.win (fst (fst n2sc_48)) 0 32 (length (s_know n2fs_48))).
Local Strategy expand [n2en_48_0].
Lemma n2we48_0 : StartupHSMach.HSM.warm_list n2en_48_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_48_1 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_48 (fst n2xc_48_0) n2gl_48 (StartupHSMach.HSM.win (s_know n2fs_48) 1 32 (length (s_know n2fs_48))) (StartupHSMach.HSM.win (fst (fst n2sc_48)) 1 32 (length (s_know n2fs_48))).
Local Strategy expand [n2en_48_1].
Lemma n2we48_1 : StartupHSMach.HSM.warm_list n2en_48_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_48_2 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_48 (fst n2xc_48_0) n2gl_48 (StartupHSMach.HSM.win (s_know n2fs_48) 2 32 (length (s_know n2fs_48))) (StartupHSMach.HSM.win (fst (fst n2sc_48)) 2 32 (length (s_know n2fs_48))).
Local Strategy expand [n2en_48_2].
Lemma n2we48_2 : StartupHSMach.HSM.warm_list n2en_48_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_48_3 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_48 (fst n2xc_48_0) n2gl_48 (StartupHSMach.HSM.win (s_know n2fs_48) 3 32 (length (s_know n2fs_48))) (StartupHSMach.HSM.win (fst (fst n2sc_48)) 3 32 (length (s_know n2fs_48))).
Local Strategy expand [n2en_48_3].
Lemma n2we48_3 : StartupHSMach.HSM.warm_list n2en_48_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_48_4 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_48 (fst n2xc_48_0) n2gl_48 (StartupHSMach.HSM.win (s_know n2fs_48) 4 32 (length (s_know n2fs_48))) (StartupHSMach.HSM.win (fst (fst n2sc_48)) 4 32 (length (s_know n2fs_48))).
Local Strategy expand [n2en_48_4].
Lemma n2we48_4 : StartupHSMach.HSM.warm_list n2en_48_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_48_5 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_48 (fst n2xc_48_0) n2gl_48 (StartupHSMach.HSM.win (s_know n2fs_48) 5 32 (length (s_know n2fs_48))) (StartupHSMach.HSM.win (fst (fst n2sc_48)) 5 32 (length (s_know n2fs_48))).
Local Strategy expand [n2en_48_5].
Lemma n2we48_5 : StartupHSMach.HSM.warm_list n2en_48_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_48_6 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_48 (fst n2xc_48_0) n2gl_48 (StartupHSMach.HSM.win (s_know n2fs_48) 6 32 (length (s_know n2fs_48))) (StartupHSMach.HSM.win (fst (fst n2sc_48)) 6 32 (length (s_know n2fs_48))).
Local Strategy expand [n2en_48_6].
Lemma n2we48_6 : StartupHSMach.HSM.warm_list n2en_48_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_48_7 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_48 (fst n2xc_48_0) n2gl_48 (StartupHSMach.HSM.win (s_know n2fs_48) 7 32 (length (s_know n2fs_48))) (StartupHSMach.HSM.win (fst (fst n2sc_48)) 7 32 (length (s_know n2fs_48))).
Local Strategy expand [n2en_48_7].
Lemma n2we48_7 : StartupHSMach.HSM.warm_list n2en_48_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_48_8 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_48 (fst n2xc_48_0) n2gl_48 (StartupHSMach.HSM.win (s_know n2fs_48) 8 32 (length (s_know n2fs_48))) (StartupHSMach.HSM.win (fst (fst n2sc_48)) 8 32 (length (s_know n2fs_48))).
Local Strategy expand [n2en_48_8].
Lemma n2we48_8 : StartupHSMach.HSM.warm_list n2en_48_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_48_9 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_48 (fst n2xc_48_0) n2gl_48 (StartupHSMach.HSM.win (s_know n2fs_48) 9 32 (length (s_know n2fs_48))) (StartupHSMach.HSM.win (fst (fst n2sc_48)) 9 32 (length (s_know n2fs_48))).
Local Strategy expand [n2en_48_9].
Lemma n2we48_9 : StartupHSMach.HSM.warm_list n2en_48_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_48_10 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_48 (fst n2xc_48_0) n2gl_48 (StartupHSMach.HSM.win (s_know n2fs_48) 10 32 (length (s_know n2fs_48))) (StartupHSMach.HSM.win (fst (fst n2sc_48)) 10 32 (length (s_know n2fs_48))).
Local Strategy expand [n2en_48_10].
Lemma n2we48_10 : StartupHSMach.HSM.warm_list n2en_48_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_48_11 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_48 (fst n2xc_48_0) n2gl_48 (StartupHSMach.HSM.win (s_know n2fs_48) 11 32 (length (s_know n2fs_48))) (StartupHSMach.HSM.win (fst (fst n2sc_48)) 11 32 (length (s_know n2fs_48))).
Local Strategy expand [n2en_48_11].
Lemma n2we48_11 : StartupHSMach.HSM.warm_list n2en_48_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_48_12 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_48 (fst n2xc_48_0) n2gl_48 (StartupHSMach.HSM.win (s_know n2fs_48) 12 32 (length (s_know n2fs_48))) (StartupHSMach.HSM.win (fst (fst n2sc_48)) 12 32 (length (s_know n2fs_48))).
Local Strategy expand [n2en_48_12].
Lemma n2we48_12 : StartupHSMach.HSM.warm_list n2en_48_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_48_13 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_48 (fst n2xc_48_0) n2gl_48 (StartupHSMach.HSM.win (s_know n2fs_48) 13 32 (length (s_know n2fs_48))) (StartupHSMach.HSM.win (fst (fst n2sc_48)) 13 32 (length (s_know n2fs_48))).
Local Strategy expand [n2en_48_13].
Lemma n2we48_13 : StartupHSMach.HSM.warm_list n2en_48_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_48_14 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_48 (fst n2xc_48_0) n2gl_48 (StartupHSMach.HSM.win (s_know n2fs_48) 14 32 (length (s_know n2fs_48))) (StartupHSMach.HSM.win (fst (fst n2sc_48)) 14 32 (length (s_know n2fs_48))).
Local Strategy expand [n2en_48_14].
Lemma n2we48_14 : StartupHSMach.HSM.warm_list n2en_48_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_48_15 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_48 (fst n2xc_48_0) n2gl_48 (StartupHSMach.HSM.win (s_know n2fs_48) 15 32 (length (s_know n2fs_48))) (StartupHSMach.HSM.win (fst (fst n2sc_48)) 15 32 (length (s_know n2fs_48))).
Local Strategy expand [n2en_48_15].
Lemma n2we48_15 : StartupHSMach.HSM.warm_list n2en_48_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_48_16 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_48 (fst n2xc_48_0) n2gl_48 (StartupHSMach.HSM.win (s_know n2fs_48) 16 32 (length (s_know n2fs_48))) (StartupHSMach.HSM.win (fst (fst n2sc_48)) 16 32 (length (s_know n2fs_48))).
Local Strategy expand [n2en_48_16].
Lemma n2we48_16 : StartupHSMach.HSM.warm_list n2en_48_16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_48_17 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_48 (fst n2xc_48_0) n2gl_48 (StartupHSMach.HSM.win (s_know n2fs_48) 17 32 (length (s_know n2fs_48))) (StartupHSMach.HSM.win (fst (fst n2sc_48)) 17 32 (length (s_know n2fs_48))).
Local Strategy expand [n2en_48_17].
Lemma n2we48_17 : StartupHSMach.HSM.warm_list n2en_48_17 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_48_18 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_48 (fst n2xc_48_0) n2gl_48 (StartupHSMach.HSM.win (s_know n2fs_48) 18 32 (length (s_know n2fs_48))) (StartupHSMach.HSM.win (fst (fst n2sc_48)) 18 32 (length (s_know n2fs_48))).
Local Strategy expand [n2en_48_18].
Lemma n2we48_18 : StartupHSMach.HSM.warm_list n2en_48_18 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_48_19 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_48 (fst n2xc_48_0) n2gl_48 (StartupHSMach.HSM.win (s_know n2fs_48) 19 32 (length (s_know n2fs_48))) (StartupHSMach.HSM.win (fst (fst n2sc_48)) 19 32 (length (s_know n2fs_48))).
Local Strategy expand [n2en_48_19].
Lemma n2we48_19 : StartupHSMach.HSM.warm_list n2en_48_19 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_48_20 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_48 (fst n2xc_48_0) n2gl_48 (StartupHSMach.HSM.win (s_know n2fs_48) 20 32 (length (s_know n2fs_48))) (StartupHSMach.HSM.win (fst (fst n2sc_48)) 20 32 (length (s_know n2fs_48))).
Local Strategy expand [n2en_48_20].
Lemma n2we48_20 : StartupHSMach.HSM.warm_list n2en_48_20 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_48_21 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_48 (fst n2xc_48_0) n2gl_48 (StartupHSMach.HSM.win (s_know n2fs_48) 21 32 (length (s_know n2fs_48))) (StartupHSMach.HSM.win (fst (fst n2sc_48)) 21 32 (length (s_know n2fs_48))).
Local Strategy expand [n2en_48_21].
Lemma n2we48_21 : StartupHSMach.HSM.warm_list n2en_48_21 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_48_22 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_48 (fst n2xc_48_0) n2gl_48 (StartupHSMach.HSM.win (s_know n2fs_48) 22 32 (length (s_know n2fs_48))) (StartupHSMach.HSM.win (fst (fst n2sc_48)) 22 32 (length (s_know n2fs_48))).
Local Strategy expand [n2en_48_22].
Lemma n2we48_22 : StartupHSMach.HSM.warm_list n2en_48_22 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_48_23 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_48 (fst n2xc_48_0) n2gl_48 (StartupHSMach.HSM.win (s_know n2fs_48) 23 32 (length (s_know n2fs_48))) (StartupHSMach.HSM.win (fst (fst n2sc_48)) 23 32 (length (s_know n2fs_48))).
Local Strategy expand [n2en_48_23].
Lemma n2we48_23 : StartupHSMach.HSM.warm_list n2en_48_23 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_48_24 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_48 (fst n2xc_48_0) n2gl_48 (StartupHSMach.HSM.win (s_know n2fs_48) 24 32 (length (s_know n2fs_48))) (StartupHSMach.HSM.win (fst (fst n2sc_48)) 24 32 (length (s_know n2fs_48))).
Local Strategy expand [n2en_48_24].
Lemma n2we48_24 : StartupHSMach.HSM.warm_list n2en_48_24 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_48_25 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_48 (fst n2xc_48_0) n2gl_48 (StartupHSMach.HSM.win (s_know n2fs_48) 25 32 (length (s_know n2fs_48))) (StartupHSMach.HSM.win (fst (fst n2sc_48)) 25 32 (length (s_know n2fs_48))).
Local Strategy expand [n2en_48_25].
Lemma n2we48_25 : StartupHSMach.HSM.warm_list n2en_48_25 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_48_26 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_48 (fst n2xc_48_0) n2gl_48 (StartupHSMach.HSM.win (s_know n2fs_48) 26 32 (length (s_know n2fs_48))) (StartupHSMach.HSM.win (fst (fst n2sc_48)) 26 32 (length (s_know n2fs_48))).
Local Strategy expand [n2en_48_26].
Lemma n2we48_26 : StartupHSMach.HSM.warm_list n2en_48_26 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_48_27 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_48 (fst n2xc_48_0) n2gl_48 (StartupHSMach.HSM.win (s_know n2fs_48) 27 32 (length (s_know n2fs_48))) (StartupHSMach.HSM.win (fst (fst n2sc_48)) 27 32 (length (s_know n2fs_48))).
Local Strategy expand [n2en_48_27].
Lemma n2we48_27 : StartupHSMach.HSM.warm_list n2en_48_27 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_48_28 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_48 (fst n2xc_48_0) n2gl_48 (StartupHSMach.HSM.win (s_know n2fs_48) 28 32 (length (s_know n2fs_48))) (StartupHSMach.HSM.win (fst (fst n2sc_48)) 28 32 (length (s_know n2fs_48))).
Local Strategy expand [n2en_48_28].
Lemma n2we48_28 : StartupHSMach.HSM.warm_list n2en_48_28 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_48_29 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_48 (fst n2xc_48_0) n2gl_48 (StartupHSMach.HSM.win (s_know n2fs_48) 29 32 (length (s_know n2fs_48))) (StartupHSMach.HSM.win (fst (fst n2sc_48)) 29 32 (length (s_know n2fs_48))).
Local Strategy expand [n2en_48_29].
Lemma n2we48_29 : StartupHSMach.HSM.warm_list n2en_48_29 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_48_30 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_48 (fst n2xc_48_0) n2gl_48 (StartupHSMach.HSM.win (s_know n2fs_48) 30 32 (length (s_know n2fs_48))) (StartupHSMach.HSM.win (fst (fst n2sc_48)) 30 32 (length (s_know n2fs_48))).
Local Strategy expand [n2en_48_30].
Lemma n2we48_30 : StartupHSMach.HSM.warm_list n2en_48_30 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_48_31 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_48 (fst n2xc_48_0) n2gl_48 (StartupHSMach.HSM.win (s_know n2fs_48) 31 32 (length (s_know n2fs_48))) (StartupHSMach.HSM.win (fst (fst n2sc_48)) 31 32 (length (s_know n2fs_48))).
Local Strategy expand [n2en_48_31].
Lemma n2we48_31 : StartupHSMach.HSM.warm_list n2en_48_31 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_48 : list kentry := concat [n2en_48_0; n2en_48_1; n2en_48_2; n2en_48_3; n2en_48_4; n2en_48_5; n2en_48_6; n2en_48_7; n2en_48_8; n2en_48_9; n2en_48_10; n2en_48_11; n2en_48_12; n2en_48_13; n2en_48_14; n2en_48_15; n2en_48_16; n2en_48_17; n2en_48_18; n2en_48_19; n2en_48_20; n2en_48_21; n2en_48_22; n2en_48_23; n2en_48_24; n2en_48_25; n2en_48_26; n2en_48_27; n2en_48_28; n2en_48_29; n2en_48_30; n2en_48_31].
Local Strategy expand [n2en_48].
Lemma n2eE48 : AxSymExec3B.AX2B.entriesG n2bc_48 (fst n2xc_48_0) n2gl_48 (s_know n2fs_48) (fst (fst n2sc_48)) = n2en_48.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win n2bc_48 (fst n2xc_48_0) n2gl_48 (s_know n2fs_48) (fst (fst n2sc_48)) 32 eq_refl). reflexivity. Qed.
Definition n2st_48 : acs := StartupHSMach.HSM.cl_mk NX0 n2st_47 n2fs_48 (StartupHSMach.HSM.cl_kn n2fs_48 n2lg_48 (StartupHSMach.HSM.cl_sp n2bc_48 n2xc_48_0) n2en_48).
Local Strategy expand [n2st_48].
Lemma n2wt48 : StartupHSMach.HSM.warm_acs n2st_48 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2q_48 : plan := StartupHSMach.HSM.rest 1 n2q_47.
Local Strategy expand [n2q_48].
Lemma n2gE48 : StartupHSMach.HSM.cl_log n2fs_48 = n2lg_48.
Proof. exact eq_refl. Qed.
Lemma n2xF48 : StartupHSMach.HSM.cl_stx n2bc_48 n2lg_48 = n2xc_48_0.
Proof. exact n2xE48. Qed.
Lemma n2sE48 : StartupHSMach.HSM.cl_scan n2bc_48 n2fs_48 n2xc_48_0 = n2sc_48.
Proof. exact eq_refl. Qed.
Lemma n2lE48 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_48)) (fst n2xc_48_0) = n2gl_48.
Proof. exact eq_refl. Qed.
Lemma n2eF48 : StartupHSMach.HSM.cl_en n2bc_48 n2fs_48 n2xc_48_0 (StartupHSMach.HSM.cl_scan n2bc_48 n2fs_48 n2xc_48_0) = n2en_48.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite n2sE48. rewrite n2lE48. exact n2eE48. Qed.
Lemma n2cc48 : StartupHSRunCut.RCUT.rcut_close NX0 n2bc_48 n2st_47 n2fs_48 = Some n2st_48.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts NX0 n2bc_48 n2st_47 n2fs_48). rewrite n2gE48. rewrite n2xF48. rewrite n2eF48. exact eq_refl. Qed.
Lemma n2ra48 : StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_48 n2kx_48 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_47 ++ STOPS ASAN) (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat (StartupHSRunCut.RCUT.rcut_start n2st_47) = n2l_48_7.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_48_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_48_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_48_3; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_48_4; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_48_5; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_48_6; reflexivity|]. unfold n2l_48_7; reflexivity. Qed.
Lemma n2bk48 : StartupHSRunCut.RCUT.rcut_bc n2st_47 = n2bc_48.
Proof. unfold n2bc_48. reflexivity. Qed.
Lemma n2kk48 : StartupHSRunCut.RCUT.rcut_kx n2st_47 = n2kx_48.
Proof. unfold n2kx_48. reflexivity. Qed.
Lemma n2qr48 : n2q_47 = PRun (AsanStartupCertNCm.NCM.pr_stops n2q_47) (AsanStartupCertNCm.NCM.pr_k n2q_47).
Proof. vm_cast_no_check (@eq_refl plan n2q_47). Qed.
Lemma n2fk48 : fresh_ok NX0 n2st_47 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2lq48 : Nat.leb (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e48 : CK 2953 n2st_47 n2q_47 = CK 2952 n2st_48 n2q_48.
Proof. pose proof n2cc48 as H0. unfold n2fs_48 in H0. refine (eq_trans (f_equal (fun p => CK 2953 n2st_47 p) n2qr48) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2952 n2st_47 (AsanStartupCertNCm.NCM.pr_stops n2q_47) (AsanStartupCertNCm.NCM.pr_k n2q_47) (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat n2bc_48 n2kx_48 n2l_48_7 n2st_48 n2bk48 n2kk48 n2fk48 n2lq48 n2ra48 H0) as H. change (AsanStartupCertNCm.NCM.pr_k n2q_47) with n2q_48 in H. exact H. Qed.
Definition n2bc_49 := StartupHSRunCut.RCUT.rcut_bc n2st_48.
Local Strategy expand [n2bc_49].
Definition n2kx_49 := StartupHSRunCut.RCUT.rcut_kx n2st_48.
Local Strategy expand [n2kx_49].
Definition n2l_49_1 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_49 n2kx_49 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_48 ++ STOPS ASAN) 400 (StartupHSRunCut.RCUT.rcut_start n2st_48).
Local Strategy expand [n2l_49_1].
Lemma n2w49_1 : AsanStartupCertNCm.NCM.warm_rcl n2l_49_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_49_2 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_49 n2kx_49 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_48 ++ STOPS ASAN) 400 n2l_49_1.
Local Strategy expand [n2l_49_2].
Lemma n2w49_2 : AsanStartupCertNCm.NCM.warm_rcl n2l_49_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_49_3 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_49 n2kx_49 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_48 ++ STOPS ASAN) 400 n2l_49_2.
Local Strategy expand [n2l_49_3].
Lemma n2w49_3 : AsanStartupCertNCm.NCM.warm_rcl n2l_49_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_49_4 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_49 n2kx_49 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_48 ++ STOPS ASAN) 400 n2l_49_3.
Local Strategy expand [n2l_49_4].
Lemma n2w49_4 : AsanStartupCertNCm.NCM.warm_rcl n2l_49_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_49_5 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_49 n2kx_49 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_48 ++ STOPS ASAN) 400 n2l_49_4.
Local Strategy expand [n2l_49_5].
Lemma n2w49_5 : AsanStartupCertNCm.NCM.warm_rcl n2l_49_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_49_6 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_49 n2kx_49 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_48 ++ STOPS ASAN) 400 n2l_49_5.
Local Strategy expand [n2l_49_6].
Lemma n2w49_6 : AsanStartupCertNCm.NCM.warm_rcl n2l_49_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_49_7 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_49 n2kx_49 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_48 ++ STOPS ASAN) 400 n2l_49_6.
Local Strategy expand [n2l_49_7].
Lemma n2w49_7 : AsanStartupCertNCm.NCM.warm_rcl n2l_49_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2fs_49 : sym_state := StartupHSRunCut.RCUT.rcut_fin ASEGS n2bc_49 n2kx_49 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_48 ++ STOPS ASAN) (BF - (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat) n2l_49_7.
Local Strategy expand [n2fs_49].
Lemma n2wf49 : StartupHSMach.HSM.warm_ss n2fs_49 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2lg_49 : list sentry := StartupHSMach.HSM.cl_log n2fs_49.
Local Strategy expand [n2lg_49].
Lemma n2wg49 : StartupHSMach.HSM.warm_list n2lg_49 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_49_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [n2xc_49_8].
Definition n2xc_49_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_49 (StartupHSMach.HSM.win n2lg_49 7 8 (length n2lg_49)) n2xc_49_8.
Local Strategy expand [n2xc_49_7].
Lemma n2wx49_7 : StartupHSMach.HSM.warm_pair n2xc_49_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_49_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_49 (StartupHSMach.HSM.win n2lg_49 6 8 (length n2lg_49)) n2xc_49_7.
Local Strategy expand [n2xc_49_6].
Lemma n2wx49_6 : StartupHSMach.HSM.warm_pair n2xc_49_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_49_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_49 (StartupHSMach.HSM.win n2lg_49 5 8 (length n2lg_49)) n2xc_49_6.
Local Strategy expand [n2xc_49_5].
Lemma n2wx49_5 : StartupHSMach.HSM.warm_pair n2xc_49_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_49_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_49 (StartupHSMach.HSM.win n2lg_49 4 8 (length n2lg_49)) n2xc_49_5.
Local Strategy expand [n2xc_49_4].
Lemma n2wx49_4 : StartupHSMach.HSM.warm_pair n2xc_49_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_49_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_49 (StartupHSMach.HSM.win n2lg_49 3 8 (length n2lg_49)) n2xc_49_4.
Local Strategy expand [n2xc_49_3].
Lemma n2wx49_3 : StartupHSMach.HSM.warm_pair n2xc_49_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_49_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_49 (StartupHSMach.HSM.win n2lg_49 2 8 (length n2lg_49)) n2xc_49_3.
Local Strategy expand [n2xc_49_2].
Lemma n2wx49_2 : StartupHSMach.HSM.warm_pair n2xc_49_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_49_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_49 (StartupHSMach.HSM.win n2lg_49 1 8 (length n2lg_49)) n2xc_49_2.
Local Strategy expand [n2xc_49_1].
Lemma n2wx49_1 : StartupHSMach.HSM.warm_pair n2xc_49_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_49_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_49 (StartupHSMach.HSM.win n2lg_49 0 8 (length n2lg_49)) n2xc_49_1.
Local Strategy expand [n2xc_49_0].
Lemma n2wx49_0 : StartupHSMach.HSM.warm_pair n2xc_49_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2xE49 : AxSymExec3B.AX2B.mk_stxs n2bc_49 n2lg_49 AxSymExec3B.AX2B.nt_empty = n2xc_49_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win n2bc_49 n2lg_49 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition n2sc_49 := StartupHSMach.HSM.cl_scan n2bc_49 n2fs_49 n2xc_49_0.
Local Strategy expand [n2sc_49].
Lemma n2ws49 : StartupHSMach.HSM.warm_pair n2sc_49 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2gl_49 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_49)) (fst n2xc_49_0).
Local Strategy expand [n2gl_49].
Lemma n2wl49 : AsanStartupCertN2k.N2K.warm_pt n2gl_49 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_49_0 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_49 (fst n2xc_49_0) n2gl_49 (StartupHSMach.HSM.win (s_know n2fs_49) 0 32 (length (s_know n2fs_49))) (StartupHSMach.HSM.win (fst (fst n2sc_49)) 0 32 (length (s_know n2fs_49))).
Local Strategy expand [n2en_49_0].
Lemma n2we49_0 : StartupHSMach.HSM.warm_list n2en_49_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_49_1 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_49 (fst n2xc_49_0) n2gl_49 (StartupHSMach.HSM.win (s_know n2fs_49) 1 32 (length (s_know n2fs_49))) (StartupHSMach.HSM.win (fst (fst n2sc_49)) 1 32 (length (s_know n2fs_49))).
Local Strategy expand [n2en_49_1].
Lemma n2we49_1 : StartupHSMach.HSM.warm_list n2en_49_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_49_2 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_49 (fst n2xc_49_0) n2gl_49 (StartupHSMach.HSM.win (s_know n2fs_49) 2 32 (length (s_know n2fs_49))) (StartupHSMach.HSM.win (fst (fst n2sc_49)) 2 32 (length (s_know n2fs_49))).
Local Strategy expand [n2en_49_2].
Lemma n2we49_2 : StartupHSMach.HSM.warm_list n2en_49_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_49_3 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_49 (fst n2xc_49_0) n2gl_49 (StartupHSMach.HSM.win (s_know n2fs_49) 3 32 (length (s_know n2fs_49))) (StartupHSMach.HSM.win (fst (fst n2sc_49)) 3 32 (length (s_know n2fs_49))).
Local Strategy expand [n2en_49_3].
Lemma n2we49_3 : StartupHSMach.HSM.warm_list n2en_49_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_49_4 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_49 (fst n2xc_49_0) n2gl_49 (StartupHSMach.HSM.win (s_know n2fs_49) 4 32 (length (s_know n2fs_49))) (StartupHSMach.HSM.win (fst (fst n2sc_49)) 4 32 (length (s_know n2fs_49))).
Local Strategy expand [n2en_49_4].
Lemma n2we49_4 : StartupHSMach.HSM.warm_list n2en_49_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_49_5 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_49 (fst n2xc_49_0) n2gl_49 (StartupHSMach.HSM.win (s_know n2fs_49) 5 32 (length (s_know n2fs_49))) (StartupHSMach.HSM.win (fst (fst n2sc_49)) 5 32 (length (s_know n2fs_49))).
Local Strategy expand [n2en_49_5].
Lemma n2we49_5 : StartupHSMach.HSM.warm_list n2en_49_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_49_6 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_49 (fst n2xc_49_0) n2gl_49 (StartupHSMach.HSM.win (s_know n2fs_49) 6 32 (length (s_know n2fs_49))) (StartupHSMach.HSM.win (fst (fst n2sc_49)) 6 32 (length (s_know n2fs_49))).
Local Strategy expand [n2en_49_6].
Lemma n2we49_6 : StartupHSMach.HSM.warm_list n2en_49_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_49_7 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_49 (fst n2xc_49_0) n2gl_49 (StartupHSMach.HSM.win (s_know n2fs_49) 7 32 (length (s_know n2fs_49))) (StartupHSMach.HSM.win (fst (fst n2sc_49)) 7 32 (length (s_know n2fs_49))).
Local Strategy expand [n2en_49_7].
Lemma n2we49_7 : StartupHSMach.HSM.warm_list n2en_49_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_49_8 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_49 (fst n2xc_49_0) n2gl_49 (StartupHSMach.HSM.win (s_know n2fs_49) 8 32 (length (s_know n2fs_49))) (StartupHSMach.HSM.win (fst (fst n2sc_49)) 8 32 (length (s_know n2fs_49))).
Local Strategy expand [n2en_49_8].
Lemma n2we49_8 : StartupHSMach.HSM.warm_list n2en_49_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_49_9 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_49 (fst n2xc_49_0) n2gl_49 (StartupHSMach.HSM.win (s_know n2fs_49) 9 32 (length (s_know n2fs_49))) (StartupHSMach.HSM.win (fst (fst n2sc_49)) 9 32 (length (s_know n2fs_49))).
Local Strategy expand [n2en_49_9].
Lemma n2we49_9 : StartupHSMach.HSM.warm_list n2en_49_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_49_10 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_49 (fst n2xc_49_0) n2gl_49 (StartupHSMach.HSM.win (s_know n2fs_49) 10 32 (length (s_know n2fs_49))) (StartupHSMach.HSM.win (fst (fst n2sc_49)) 10 32 (length (s_know n2fs_49))).
Local Strategy expand [n2en_49_10].
Lemma n2we49_10 : StartupHSMach.HSM.warm_list n2en_49_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_49_11 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_49 (fst n2xc_49_0) n2gl_49 (StartupHSMach.HSM.win (s_know n2fs_49) 11 32 (length (s_know n2fs_49))) (StartupHSMach.HSM.win (fst (fst n2sc_49)) 11 32 (length (s_know n2fs_49))).
Local Strategy expand [n2en_49_11].
Lemma n2we49_11 : StartupHSMach.HSM.warm_list n2en_49_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_49_12 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_49 (fst n2xc_49_0) n2gl_49 (StartupHSMach.HSM.win (s_know n2fs_49) 12 32 (length (s_know n2fs_49))) (StartupHSMach.HSM.win (fst (fst n2sc_49)) 12 32 (length (s_know n2fs_49))).
Local Strategy expand [n2en_49_12].
Lemma n2we49_12 : StartupHSMach.HSM.warm_list n2en_49_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_49_13 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_49 (fst n2xc_49_0) n2gl_49 (StartupHSMach.HSM.win (s_know n2fs_49) 13 32 (length (s_know n2fs_49))) (StartupHSMach.HSM.win (fst (fst n2sc_49)) 13 32 (length (s_know n2fs_49))).
Local Strategy expand [n2en_49_13].
Lemma n2we49_13 : StartupHSMach.HSM.warm_list n2en_49_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_49_14 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_49 (fst n2xc_49_0) n2gl_49 (StartupHSMach.HSM.win (s_know n2fs_49) 14 32 (length (s_know n2fs_49))) (StartupHSMach.HSM.win (fst (fst n2sc_49)) 14 32 (length (s_know n2fs_49))).
Local Strategy expand [n2en_49_14].
Lemma n2we49_14 : StartupHSMach.HSM.warm_list n2en_49_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_49_15 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_49 (fst n2xc_49_0) n2gl_49 (StartupHSMach.HSM.win (s_know n2fs_49) 15 32 (length (s_know n2fs_49))) (StartupHSMach.HSM.win (fst (fst n2sc_49)) 15 32 (length (s_know n2fs_49))).
Local Strategy expand [n2en_49_15].
Lemma n2we49_15 : StartupHSMach.HSM.warm_list n2en_49_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_49_16 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_49 (fst n2xc_49_0) n2gl_49 (StartupHSMach.HSM.win (s_know n2fs_49) 16 32 (length (s_know n2fs_49))) (StartupHSMach.HSM.win (fst (fst n2sc_49)) 16 32 (length (s_know n2fs_49))).
Local Strategy expand [n2en_49_16].
Lemma n2we49_16 : StartupHSMach.HSM.warm_list n2en_49_16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_49_17 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_49 (fst n2xc_49_0) n2gl_49 (StartupHSMach.HSM.win (s_know n2fs_49) 17 32 (length (s_know n2fs_49))) (StartupHSMach.HSM.win (fst (fst n2sc_49)) 17 32 (length (s_know n2fs_49))).
Local Strategy expand [n2en_49_17].
Lemma n2we49_17 : StartupHSMach.HSM.warm_list n2en_49_17 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_49_18 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_49 (fst n2xc_49_0) n2gl_49 (StartupHSMach.HSM.win (s_know n2fs_49) 18 32 (length (s_know n2fs_49))) (StartupHSMach.HSM.win (fst (fst n2sc_49)) 18 32 (length (s_know n2fs_49))).
Local Strategy expand [n2en_49_18].
Lemma n2we49_18 : StartupHSMach.HSM.warm_list n2en_49_18 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_49_19 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_49 (fst n2xc_49_0) n2gl_49 (StartupHSMach.HSM.win (s_know n2fs_49) 19 32 (length (s_know n2fs_49))) (StartupHSMach.HSM.win (fst (fst n2sc_49)) 19 32 (length (s_know n2fs_49))).
Local Strategy expand [n2en_49_19].
Lemma n2we49_19 : StartupHSMach.HSM.warm_list n2en_49_19 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_49_20 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_49 (fst n2xc_49_0) n2gl_49 (StartupHSMach.HSM.win (s_know n2fs_49) 20 32 (length (s_know n2fs_49))) (StartupHSMach.HSM.win (fst (fst n2sc_49)) 20 32 (length (s_know n2fs_49))).
Local Strategy expand [n2en_49_20].
Lemma n2we49_20 : StartupHSMach.HSM.warm_list n2en_49_20 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_49_21 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_49 (fst n2xc_49_0) n2gl_49 (StartupHSMach.HSM.win (s_know n2fs_49) 21 32 (length (s_know n2fs_49))) (StartupHSMach.HSM.win (fst (fst n2sc_49)) 21 32 (length (s_know n2fs_49))).
Local Strategy expand [n2en_49_21].
Lemma n2we49_21 : StartupHSMach.HSM.warm_list n2en_49_21 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_49_22 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_49 (fst n2xc_49_0) n2gl_49 (StartupHSMach.HSM.win (s_know n2fs_49) 22 32 (length (s_know n2fs_49))) (StartupHSMach.HSM.win (fst (fst n2sc_49)) 22 32 (length (s_know n2fs_49))).
Local Strategy expand [n2en_49_22].
Lemma n2we49_22 : StartupHSMach.HSM.warm_list n2en_49_22 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_49_23 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_49 (fst n2xc_49_0) n2gl_49 (StartupHSMach.HSM.win (s_know n2fs_49) 23 32 (length (s_know n2fs_49))) (StartupHSMach.HSM.win (fst (fst n2sc_49)) 23 32 (length (s_know n2fs_49))).
Local Strategy expand [n2en_49_23].
Lemma n2we49_23 : StartupHSMach.HSM.warm_list n2en_49_23 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_49_24 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_49 (fst n2xc_49_0) n2gl_49 (StartupHSMach.HSM.win (s_know n2fs_49) 24 32 (length (s_know n2fs_49))) (StartupHSMach.HSM.win (fst (fst n2sc_49)) 24 32 (length (s_know n2fs_49))).
Local Strategy expand [n2en_49_24].
Lemma n2we49_24 : StartupHSMach.HSM.warm_list n2en_49_24 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_49_25 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_49 (fst n2xc_49_0) n2gl_49 (StartupHSMach.HSM.win (s_know n2fs_49) 25 32 (length (s_know n2fs_49))) (StartupHSMach.HSM.win (fst (fst n2sc_49)) 25 32 (length (s_know n2fs_49))).
Local Strategy expand [n2en_49_25].
Lemma n2we49_25 : StartupHSMach.HSM.warm_list n2en_49_25 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_49_26 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_49 (fst n2xc_49_0) n2gl_49 (StartupHSMach.HSM.win (s_know n2fs_49) 26 32 (length (s_know n2fs_49))) (StartupHSMach.HSM.win (fst (fst n2sc_49)) 26 32 (length (s_know n2fs_49))).
Local Strategy expand [n2en_49_26].
Lemma n2we49_26 : StartupHSMach.HSM.warm_list n2en_49_26 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_49_27 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_49 (fst n2xc_49_0) n2gl_49 (StartupHSMach.HSM.win (s_know n2fs_49) 27 32 (length (s_know n2fs_49))) (StartupHSMach.HSM.win (fst (fst n2sc_49)) 27 32 (length (s_know n2fs_49))).
Local Strategy expand [n2en_49_27].
Lemma n2we49_27 : StartupHSMach.HSM.warm_list n2en_49_27 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_49_28 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_49 (fst n2xc_49_0) n2gl_49 (StartupHSMach.HSM.win (s_know n2fs_49) 28 32 (length (s_know n2fs_49))) (StartupHSMach.HSM.win (fst (fst n2sc_49)) 28 32 (length (s_know n2fs_49))).
Local Strategy expand [n2en_49_28].
Lemma n2we49_28 : StartupHSMach.HSM.warm_list n2en_49_28 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_49_29 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_49 (fst n2xc_49_0) n2gl_49 (StartupHSMach.HSM.win (s_know n2fs_49) 29 32 (length (s_know n2fs_49))) (StartupHSMach.HSM.win (fst (fst n2sc_49)) 29 32 (length (s_know n2fs_49))).
Local Strategy expand [n2en_49_29].
Lemma n2we49_29 : StartupHSMach.HSM.warm_list n2en_49_29 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_49_30 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_49 (fst n2xc_49_0) n2gl_49 (StartupHSMach.HSM.win (s_know n2fs_49) 30 32 (length (s_know n2fs_49))) (StartupHSMach.HSM.win (fst (fst n2sc_49)) 30 32 (length (s_know n2fs_49))).
Local Strategy expand [n2en_49_30].
Lemma n2we49_30 : StartupHSMach.HSM.warm_list n2en_49_30 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_49_31 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_49 (fst n2xc_49_0) n2gl_49 (StartupHSMach.HSM.win (s_know n2fs_49) 31 32 (length (s_know n2fs_49))) (StartupHSMach.HSM.win (fst (fst n2sc_49)) 31 32 (length (s_know n2fs_49))).
Local Strategy expand [n2en_49_31].
Lemma n2we49_31 : StartupHSMach.HSM.warm_list n2en_49_31 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_49 : list kentry := concat [n2en_49_0; n2en_49_1; n2en_49_2; n2en_49_3; n2en_49_4; n2en_49_5; n2en_49_6; n2en_49_7; n2en_49_8; n2en_49_9; n2en_49_10; n2en_49_11; n2en_49_12; n2en_49_13; n2en_49_14; n2en_49_15; n2en_49_16; n2en_49_17; n2en_49_18; n2en_49_19; n2en_49_20; n2en_49_21; n2en_49_22; n2en_49_23; n2en_49_24; n2en_49_25; n2en_49_26; n2en_49_27; n2en_49_28; n2en_49_29; n2en_49_30; n2en_49_31].
Local Strategy expand [n2en_49].
Lemma n2eE49 : AxSymExec3B.AX2B.entriesG n2bc_49 (fst n2xc_49_0) n2gl_49 (s_know n2fs_49) (fst (fst n2sc_49)) = n2en_49.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win n2bc_49 (fst n2xc_49_0) n2gl_49 (s_know n2fs_49) (fst (fst n2sc_49)) 32 eq_refl). reflexivity. Qed.
Definition n2st_49 : acs := StartupHSMach.HSM.cl_mk NX0 n2st_48 n2fs_49 (StartupHSMach.HSM.cl_kn n2fs_49 n2lg_49 (StartupHSMach.HSM.cl_sp n2bc_49 n2xc_49_0) n2en_49).
Local Strategy expand [n2st_49].
Lemma n2wt49 : StartupHSMach.HSM.warm_acs n2st_49 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2q_49 : plan := StartupHSMach.HSM.rest 1 n2q_48.
Local Strategy expand [n2q_49].
Lemma n2gE49 : StartupHSMach.HSM.cl_log n2fs_49 = n2lg_49.
Proof. exact eq_refl. Qed.
Lemma n2xF49 : StartupHSMach.HSM.cl_stx n2bc_49 n2lg_49 = n2xc_49_0.
Proof. exact n2xE49. Qed.
Lemma n2sE49 : StartupHSMach.HSM.cl_scan n2bc_49 n2fs_49 n2xc_49_0 = n2sc_49.
Proof. exact eq_refl. Qed.
Lemma n2lE49 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_49)) (fst n2xc_49_0) = n2gl_49.
Proof. exact eq_refl. Qed.
Lemma n2eF49 : StartupHSMach.HSM.cl_en n2bc_49 n2fs_49 n2xc_49_0 (StartupHSMach.HSM.cl_scan n2bc_49 n2fs_49 n2xc_49_0) = n2en_49.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite n2sE49. rewrite n2lE49. exact n2eE49. Qed.
Lemma n2cc49 : StartupHSRunCut.RCUT.rcut_close NX0 n2bc_49 n2st_48 n2fs_49 = Some n2st_49.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts NX0 n2bc_49 n2st_48 n2fs_49). rewrite n2gE49. rewrite n2xF49. rewrite n2eF49. exact eq_refl. Qed.
Lemma n2ra49 : StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_49 n2kx_49 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_48 ++ STOPS ASAN) (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat (StartupHSRunCut.RCUT.rcut_start n2st_48) = n2l_49_7.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_49_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_49_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_49_3; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_49_4; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_49_5; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_49_6; reflexivity|]. unfold n2l_49_7; reflexivity. Qed.
Lemma n2bk49 : StartupHSRunCut.RCUT.rcut_bc n2st_48 = n2bc_49.
Proof. unfold n2bc_49. reflexivity. Qed.
Lemma n2kk49 : StartupHSRunCut.RCUT.rcut_kx n2st_48 = n2kx_49.
Proof. unfold n2kx_49. reflexivity. Qed.
Lemma n2qr49 : n2q_48 = PRun (AsanStartupCertNCm.NCM.pr_stops n2q_48) (AsanStartupCertNCm.NCM.pr_k n2q_48).
Proof. vm_cast_no_check (@eq_refl plan n2q_48). Qed.
Lemma n2fk49 : fresh_ok NX0 n2st_48 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2lq49 : Nat.leb (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e49 : CK 2952 n2st_48 n2q_48 = CK 2951 n2st_49 n2q_49.
Proof. pose proof n2cc49 as H0. unfold n2fs_49 in H0. refine (eq_trans (f_equal (fun p => CK 2952 n2st_48 p) n2qr49) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2951 n2st_48 (AsanStartupCertNCm.NCM.pr_stops n2q_48) (AsanStartupCertNCm.NCM.pr_k n2q_48) (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat n2bc_49 n2kx_49 n2l_49_7 n2st_49 n2bk49 n2kk49 n2fk49 n2lq49 n2ra49 H0) as H. change (AsanStartupCertNCm.NCM.pr_k n2q_48) with n2q_49 in H. exact H. Qed.
Definition n2bc_50 := StartupHSRunCut.RCUT.rcut_bc n2st_49.
Local Strategy expand [n2bc_50].
Definition n2kx_50 := StartupHSRunCut.RCUT.rcut_kx n2st_49.
Local Strategy expand [n2kx_50].
Definition n2l_50_1 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_50 n2kx_50 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_49 ++ STOPS ASAN) 400 (StartupHSRunCut.RCUT.rcut_start n2st_49).
Local Strategy expand [n2l_50_1].
Lemma n2w50_1 : AsanStartupCertNCm.NCM.warm_rcl n2l_50_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_50_2 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_50 n2kx_50 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_49 ++ STOPS ASAN) 400 n2l_50_1.
Local Strategy expand [n2l_50_2].
Lemma n2w50_2 : AsanStartupCertNCm.NCM.warm_rcl n2l_50_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_50_3 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_50 n2kx_50 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_49 ++ STOPS ASAN) 400 n2l_50_2.
Local Strategy expand [n2l_50_3].
Lemma n2w50_3 : AsanStartupCertNCm.NCM.warm_rcl n2l_50_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_50_4 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_50 n2kx_50 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_49 ++ STOPS ASAN) 400 n2l_50_3.
Local Strategy expand [n2l_50_4].
Lemma n2w50_4 : AsanStartupCertNCm.NCM.warm_rcl n2l_50_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_50_5 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_50 n2kx_50 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_49 ++ STOPS ASAN) 400 n2l_50_4.
Local Strategy expand [n2l_50_5].
Lemma n2w50_5 : AsanStartupCertNCm.NCM.warm_rcl n2l_50_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_50_6 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_50 n2kx_50 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_49 ++ STOPS ASAN) 400 n2l_50_5.
Local Strategy expand [n2l_50_6].
Lemma n2w50_6 : AsanStartupCertNCm.NCM.warm_rcl n2l_50_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_50_7 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_50 n2kx_50 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_49 ++ STOPS ASAN) 400 n2l_50_6.
Local Strategy expand [n2l_50_7].
Lemma n2w50_7 : AsanStartupCertNCm.NCM.warm_rcl n2l_50_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2fs_50 : sym_state := StartupHSRunCut.RCUT.rcut_fin ASEGS n2bc_50 n2kx_50 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_49 ++ STOPS ASAN) (BF - (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat) n2l_50_7.
Local Strategy expand [n2fs_50].
Lemma n2wf50 : StartupHSMach.HSM.warm_ss n2fs_50 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2lg_50 : list sentry := StartupHSMach.HSM.cl_log n2fs_50.
Local Strategy expand [n2lg_50].
Lemma n2wg50 : StartupHSMach.HSM.warm_list n2lg_50 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_50_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [n2xc_50_8].
Definition n2xc_50_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_50 (StartupHSMach.HSM.win n2lg_50 7 8 (length n2lg_50)) n2xc_50_8.
Local Strategy expand [n2xc_50_7].
Lemma n2wx50_7 : StartupHSMach.HSM.warm_pair n2xc_50_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_50_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_50 (StartupHSMach.HSM.win n2lg_50 6 8 (length n2lg_50)) n2xc_50_7.
Local Strategy expand [n2xc_50_6].
Lemma n2wx50_6 : StartupHSMach.HSM.warm_pair n2xc_50_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_50_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_50 (StartupHSMach.HSM.win n2lg_50 5 8 (length n2lg_50)) n2xc_50_6.
Local Strategy expand [n2xc_50_5].
Lemma n2wx50_5 : StartupHSMach.HSM.warm_pair n2xc_50_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_50_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_50 (StartupHSMach.HSM.win n2lg_50 4 8 (length n2lg_50)) n2xc_50_5.
Local Strategy expand [n2xc_50_4].
Lemma n2wx50_4 : StartupHSMach.HSM.warm_pair n2xc_50_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_50_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_50 (StartupHSMach.HSM.win n2lg_50 3 8 (length n2lg_50)) n2xc_50_4.
Local Strategy expand [n2xc_50_3].
Lemma n2wx50_3 : StartupHSMach.HSM.warm_pair n2xc_50_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_50_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_50 (StartupHSMach.HSM.win n2lg_50 2 8 (length n2lg_50)) n2xc_50_3.
Local Strategy expand [n2xc_50_2].
Lemma n2wx50_2 : StartupHSMach.HSM.warm_pair n2xc_50_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_50_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_50 (StartupHSMach.HSM.win n2lg_50 1 8 (length n2lg_50)) n2xc_50_2.
Local Strategy expand [n2xc_50_1].
Lemma n2wx50_1 : StartupHSMach.HSM.warm_pair n2xc_50_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_50_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_50 (StartupHSMach.HSM.win n2lg_50 0 8 (length n2lg_50)) n2xc_50_1.
Local Strategy expand [n2xc_50_0].
Lemma n2wx50_0 : StartupHSMach.HSM.warm_pair n2xc_50_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2xE50 : AxSymExec3B.AX2B.mk_stxs n2bc_50 n2lg_50 AxSymExec3B.AX2B.nt_empty = n2xc_50_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win n2bc_50 n2lg_50 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition n2sc_50 := StartupHSMach.HSM.cl_scan n2bc_50 n2fs_50 n2xc_50_0.
Local Strategy expand [n2sc_50].
Lemma n2ws50 : StartupHSMach.HSM.warm_pair n2sc_50 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2gl_50 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_50)) (fst n2xc_50_0).
Local Strategy expand [n2gl_50].
Lemma n2wl50 : AsanStartupCertN2k.N2K.warm_pt n2gl_50 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_50_0 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_50 (fst n2xc_50_0) n2gl_50 (StartupHSMach.HSM.win (s_know n2fs_50) 0 32 (length (s_know n2fs_50))) (StartupHSMach.HSM.win (fst (fst n2sc_50)) 0 32 (length (s_know n2fs_50))).
Local Strategy expand [n2en_50_0].
Lemma n2we50_0 : StartupHSMach.HSM.warm_list n2en_50_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_50_1 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_50 (fst n2xc_50_0) n2gl_50 (StartupHSMach.HSM.win (s_know n2fs_50) 1 32 (length (s_know n2fs_50))) (StartupHSMach.HSM.win (fst (fst n2sc_50)) 1 32 (length (s_know n2fs_50))).
Local Strategy expand [n2en_50_1].
Lemma n2we50_1 : StartupHSMach.HSM.warm_list n2en_50_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_50_2 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_50 (fst n2xc_50_0) n2gl_50 (StartupHSMach.HSM.win (s_know n2fs_50) 2 32 (length (s_know n2fs_50))) (StartupHSMach.HSM.win (fst (fst n2sc_50)) 2 32 (length (s_know n2fs_50))).
Local Strategy expand [n2en_50_2].
Lemma n2we50_2 : StartupHSMach.HSM.warm_list n2en_50_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_50_3 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_50 (fst n2xc_50_0) n2gl_50 (StartupHSMach.HSM.win (s_know n2fs_50) 3 32 (length (s_know n2fs_50))) (StartupHSMach.HSM.win (fst (fst n2sc_50)) 3 32 (length (s_know n2fs_50))).
Local Strategy expand [n2en_50_3].
Lemma n2we50_3 : StartupHSMach.HSM.warm_list n2en_50_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_50_4 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_50 (fst n2xc_50_0) n2gl_50 (StartupHSMach.HSM.win (s_know n2fs_50) 4 32 (length (s_know n2fs_50))) (StartupHSMach.HSM.win (fst (fst n2sc_50)) 4 32 (length (s_know n2fs_50))).
Local Strategy expand [n2en_50_4].
Lemma n2we50_4 : StartupHSMach.HSM.warm_list n2en_50_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_50_5 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_50 (fst n2xc_50_0) n2gl_50 (StartupHSMach.HSM.win (s_know n2fs_50) 5 32 (length (s_know n2fs_50))) (StartupHSMach.HSM.win (fst (fst n2sc_50)) 5 32 (length (s_know n2fs_50))).
Local Strategy expand [n2en_50_5].
Lemma n2we50_5 : StartupHSMach.HSM.warm_list n2en_50_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_50_6 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_50 (fst n2xc_50_0) n2gl_50 (StartupHSMach.HSM.win (s_know n2fs_50) 6 32 (length (s_know n2fs_50))) (StartupHSMach.HSM.win (fst (fst n2sc_50)) 6 32 (length (s_know n2fs_50))).
Local Strategy expand [n2en_50_6].
Lemma n2we50_6 : StartupHSMach.HSM.warm_list n2en_50_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_50_7 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_50 (fst n2xc_50_0) n2gl_50 (StartupHSMach.HSM.win (s_know n2fs_50) 7 32 (length (s_know n2fs_50))) (StartupHSMach.HSM.win (fst (fst n2sc_50)) 7 32 (length (s_know n2fs_50))).
Local Strategy expand [n2en_50_7].
Lemma n2we50_7 : StartupHSMach.HSM.warm_list n2en_50_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_50_8 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_50 (fst n2xc_50_0) n2gl_50 (StartupHSMach.HSM.win (s_know n2fs_50) 8 32 (length (s_know n2fs_50))) (StartupHSMach.HSM.win (fst (fst n2sc_50)) 8 32 (length (s_know n2fs_50))).
Local Strategy expand [n2en_50_8].
Lemma n2we50_8 : StartupHSMach.HSM.warm_list n2en_50_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_50_9 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_50 (fst n2xc_50_0) n2gl_50 (StartupHSMach.HSM.win (s_know n2fs_50) 9 32 (length (s_know n2fs_50))) (StartupHSMach.HSM.win (fst (fst n2sc_50)) 9 32 (length (s_know n2fs_50))).
Local Strategy expand [n2en_50_9].
Lemma n2we50_9 : StartupHSMach.HSM.warm_list n2en_50_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_50_10 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_50 (fst n2xc_50_0) n2gl_50 (StartupHSMach.HSM.win (s_know n2fs_50) 10 32 (length (s_know n2fs_50))) (StartupHSMach.HSM.win (fst (fst n2sc_50)) 10 32 (length (s_know n2fs_50))).
Local Strategy expand [n2en_50_10].
Lemma n2we50_10 : StartupHSMach.HSM.warm_list n2en_50_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_50_11 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_50 (fst n2xc_50_0) n2gl_50 (StartupHSMach.HSM.win (s_know n2fs_50) 11 32 (length (s_know n2fs_50))) (StartupHSMach.HSM.win (fst (fst n2sc_50)) 11 32 (length (s_know n2fs_50))).
Local Strategy expand [n2en_50_11].
Lemma n2we50_11 : StartupHSMach.HSM.warm_list n2en_50_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_50_12 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_50 (fst n2xc_50_0) n2gl_50 (StartupHSMach.HSM.win (s_know n2fs_50) 12 32 (length (s_know n2fs_50))) (StartupHSMach.HSM.win (fst (fst n2sc_50)) 12 32 (length (s_know n2fs_50))).
Local Strategy expand [n2en_50_12].
Lemma n2we50_12 : StartupHSMach.HSM.warm_list n2en_50_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_50_13 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_50 (fst n2xc_50_0) n2gl_50 (StartupHSMach.HSM.win (s_know n2fs_50) 13 32 (length (s_know n2fs_50))) (StartupHSMach.HSM.win (fst (fst n2sc_50)) 13 32 (length (s_know n2fs_50))).
Local Strategy expand [n2en_50_13].
Lemma n2we50_13 : StartupHSMach.HSM.warm_list n2en_50_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_50_14 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_50 (fst n2xc_50_0) n2gl_50 (StartupHSMach.HSM.win (s_know n2fs_50) 14 32 (length (s_know n2fs_50))) (StartupHSMach.HSM.win (fst (fst n2sc_50)) 14 32 (length (s_know n2fs_50))).
Local Strategy expand [n2en_50_14].
Lemma n2we50_14 : StartupHSMach.HSM.warm_list n2en_50_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_50_15 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_50 (fst n2xc_50_0) n2gl_50 (StartupHSMach.HSM.win (s_know n2fs_50) 15 32 (length (s_know n2fs_50))) (StartupHSMach.HSM.win (fst (fst n2sc_50)) 15 32 (length (s_know n2fs_50))).
Local Strategy expand [n2en_50_15].
Lemma n2we50_15 : StartupHSMach.HSM.warm_list n2en_50_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_50_16 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_50 (fst n2xc_50_0) n2gl_50 (StartupHSMach.HSM.win (s_know n2fs_50) 16 32 (length (s_know n2fs_50))) (StartupHSMach.HSM.win (fst (fst n2sc_50)) 16 32 (length (s_know n2fs_50))).
Local Strategy expand [n2en_50_16].
Lemma n2we50_16 : StartupHSMach.HSM.warm_list n2en_50_16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_50_17 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_50 (fst n2xc_50_0) n2gl_50 (StartupHSMach.HSM.win (s_know n2fs_50) 17 32 (length (s_know n2fs_50))) (StartupHSMach.HSM.win (fst (fst n2sc_50)) 17 32 (length (s_know n2fs_50))).
Local Strategy expand [n2en_50_17].
Lemma n2we50_17 : StartupHSMach.HSM.warm_list n2en_50_17 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_50_18 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_50 (fst n2xc_50_0) n2gl_50 (StartupHSMach.HSM.win (s_know n2fs_50) 18 32 (length (s_know n2fs_50))) (StartupHSMach.HSM.win (fst (fst n2sc_50)) 18 32 (length (s_know n2fs_50))).
Local Strategy expand [n2en_50_18].
Lemma n2we50_18 : StartupHSMach.HSM.warm_list n2en_50_18 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_50_19 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_50 (fst n2xc_50_0) n2gl_50 (StartupHSMach.HSM.win (s_know n2fs_50) 19 32 (length (s_know n2fs_50))) (StartupHSMach.HSM.win (fst (fst n2sc_50)) 19 32 (length (s_know n2fs_50))).
Local Strategy expand [n2en_50_19].
Lemma n2we50_19 : StartupHSMach.HSM.warm_list n2en_50_19 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_50_20 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_50 (fst n2xc_50_0) n2gl_50 (StartupHSMach.HSM.win (s_know n2fs_50) 20 32 (length (s_know n2fs_50))) (StartupHSMach.HSM.win (fst (fst n2sc_50)) 20 32 (length (s_know n2fs_50))).
Local Strategy expand [n2en_50_20].
Lemma n2we50_20 : StartupHSMach.HSM.warm_list n2en_50_20 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_50_21 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_50 (fst n2xc_50_0) n2gl_50 (StartupHSMach.HSM.win (s_know n2fs_50) 21 32 (length (s_know n2fs_50))) (StartupHSMach.HSM.win (fst (fst n2sc_50)) 21 32 (length (s_know n2fs_50))).
Local Strategy expand [n2en_50_21].
Lemma n2we50_21 : StartupHSMach.HSM.warm_list n2en_50_21 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_50_22 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_50 (fst n2xc_50_0) n2gl_50 (StartupHSMach.HSM.win (s_know n2fs_50) 22 32 (length (s_know n2fs_50))) (StartupHSMach.HSM.win (fst (fst n2sc_50)) 22 32 (length (s_know n2fs_50))).
Local Strategy expand [n2en_50_22].
Lemma n2we50_22 : StartupHSMach.HSM.warm_list n2en_50_22 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_50_23 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_50 (fst n2xc_50_0) n2gl_50 (StartupHSMach.HSM.win (s_know n2fs_50) 23 32 (length (s_know n2fs_50))) (StartupHSMach.HSM.win (fst (fst n2sc_50)) 23 32 (length (s_know n2fs_50))).
Local Strategy expand [n2en_50_23].
Lemma n2we50_23 : StartupHSMach.HSM.warm_list n2en_50_23 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_50_24 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_50 (fst n2xc_50_0) n2gl_50 (StartupHSMach.HSM.win (s_know n2fs_50) 24 32 (length (s_know n2fs_50))) (StartupHSMach.HSM.win (fst (fst n2sc_50)) 24 32 (length (s_know n2fs_50))).
Local Strategy expand [n2en_50_24].
Lemma n2we50_24 : StartupHSMach.HSM.warm_list n2en_50_24 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_50_25 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_50 (fst n2xc_50_0) n2gl_50 (StartupHSMach.HSM.win (s_know n2fs_50) 25 32 (length (s_know n2fs_50))) (StartupHSMach.HSM.win (fst (fst n2sc_50)) 25 32 (length (s_know n2fs_50))).
Local Strategy expand [n2en_50_25].
Lemma n2we50_25 : StartupHSMach.HSM.warm_list n2en_50_25 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_50_26 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_50 (fst n2xc_50_0) n2gl_50 (StartupHSMach.HSM.win (s_know n2fs_50) 26 32 (length (s_know n2fs_50))) (StartupHSMach.HSM.win (fst (fst n2sc_50)) 26 32 (length (s_know n2fs_50))).
Local Strategy expand [n2en_50_26].
Lemma n2we50_26 : StartupHSMach.HSM.warm_list n2en_50_26 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_50_27 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_50 (fst n2xc_50_0) n2gl_50 (StartupHSMach.HSM.win (s_know n2fs_50) 27 32 (length (s_know n2fs_50))) (StartupHSMach.HSM.win (fst (fst n2sc_50)) 27 32 (length (s_know n2fs_50))).
Local Strategy expand [n2en_50_27].
Lemma n2we50_27 : StartupHSMach.HSM.warm_list n2en_50_27 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_50_28 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_50 (fst n2xc_50_0) n2gl_50 (StartupHSMach.HSM.win (s_know n2fs_50) 28 32 (length (s_know n2fs_50))) (StartupHSMach.HSM.win (fst (fst n2sc_50)) 28 32 (length (s_know n2fs_50))).
Local Strategy expand [n2en_50_28].
Lemma n2we50_28 : StartupHSMach.HSM.warm_list n2en_50_28 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_50_29 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_50 (fst n2xc_50_0) n2gl_50 (StartupHSMach.HSM.win (s_know n2fs_50) 29 32 (length (s_know n2fs_50))) (StartupHSMach.HSM.win (fst (fst n2sc_50)) 29 32 (length (s_know n2fs_50))).
Local Strategy expand [n2en_50_29].
Lemma n2we50_29 : StartupHSMach.HSM.warm_list n2en_50_29 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_50_30 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_50 (fst n2xc_50_0) n2gl_50 (StartupHSMach.HSM.win (s_know n2fs_50) 30 32 (length (s_know n2fs_50))) (StartupHSMach.HSM.win (fst (fst n2sc_50)) 30 32 (length (s_know n2fs_50))).
Local Strategy expand [n2en_50_30].
Lemma n2we50_30 : StartupHSMach.HSM.warm_list n2en_50_30 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_50_31 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_50 (fst n2xc_50_0) n2gl_50 (StartupHSMach.HSM.win (s_know n2fs_50) 31 32 (length (s_know n2fs_50))) (StartupHSMach.HSM.win (fst (fst n2sc_50)) 31 32 (length (s_know n2fs_50))).
Local Strategy expand [n2en_50_31].
Lemma n2we50_31 : StartupHSMach.HSM.warm_list n2en_50_31 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_50 : list kentry := concat [n2en_50_0; n2en_50_1; n2en_50_2; n2en_50_3; n2en_50_4; n2en_50_5; n2en_50_6; n2en_50_7; n2en_50_8; n2en_50_9; n2en_50_10; n2en_50_11; n2en_50_12; n2en_50_13; n2en_50_14; n2en_50_15; n2en_50_16; n2en_50_17; n2en_50_18; n2en_50_19; n2en_50_20; n2en_50_21; n2en_50_22; n2en_50_23; n2en_50_24; n2en_50_25; n2en_50_26; n2en_50_27; n2en_50_28; n2en_50_29; n2en_50_30; n2en_50_31].
Local Strategy expand [n2en_50].
Lemma n2eE50 : AxSymExec3B.AX2B.entriesG n2bc_50 (fst n2xc_50_0) n2gl_50 (s_know n2fs_50) (fst (fst n2sc_50)) = n2en_50.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win n2bc_50 (fst n2xc_50_0) n2gl_50 (s_know n2fs_50) (fst (fst n2sc_50)) 32 eq_refl). reflexivity. Qed.
Definition n2st_50 : acs := StartupHSMach.HSM.cl_mk NX0 n2st_49 n2fs_50 (StartupHSMach.HSM.cl_kn n2fs_50 n2lg_50 (StartupHSMach.HSM.cl_sp n2bc_50 n2xc_50_0) n2en_50).
Local Strategy expand [n2st_50].
Lemma n2wt50 : StartupHSMach.HSM.warm_acs n2st_50 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2q_50 : plan := StartupHSMach.HSM.rest 1 n2q_49.
Local Strategy expand [n2q_50].
Lemma n2gE50 : StartupHSMach.HSM.cl_log n2fs_50 = n2lg_50.
Proof. exact eq_refl. Qed.
Lemma n2xF50 : StartupHSMach.HSM.cl_stx n2bc_50 n2lg_50 = n2xc_50_0.
Proof. exact n2xE50. Qed.
Lemma n2sE50 : StartupHSMach.HSM.cl_scan n2bc_50 n2fs_50 n2xc_50_0 = n2sc_50.
Proof. exact eq_refl. Qed.
Lemma n2lE50 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_50)) (fst n2xc_50_0) = n2gl_50.
Proof. exact eq_refl. Qed.
Lemma n2eF50 : StartupHSMach.HSM.cl_en n2bc_50 n2fs_50 n2xc_50_0 (StartupHSMach.HSM.cl_scan n2bc_50 n2fs_50 n2xc_50_0) = n2en_50.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite n2sE50. rewrite n2lE50. exact n2eE50. Qed.
Lemma n2cc50 : StartupHSRunCut.RCUT.rcut_close NX0 n2bc_50 n2st_49 n2fs_50 = Some n2st_50.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts NX0 n2bc_50 n2st_49 n2fs_50). rewrite n2gE50. rewrite n2xF50. rewrite n2eF50. exact eq_refl. Qed.
Lemma n2ra50 : StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_50 n2kx_50 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_49 ++ STOPS ASAN) (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat (StartupHSRunCut.RCUT.rcut_start n2st_49) = n2l_50_7.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_50_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_50_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_50_3; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_50_4; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_50_5; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_50_6; reflexivity|]. unfold n2l_50_7; reflexivity. Qed.
Lemma n2bk50 : StartupHSRunCut.RCUT.rcut_bc n2st_49 = n2bc_50.
Proof. unfold n2bc_50. reflexivity. Qed.
Lemma n2kk50 : StartupHSRunCut.RCUT.rcut_kx n2st_49 = n2kx_50.
Proof. unfold n2kx_50. reflexivity. Qed.
Lemma n2qr50 : n2q_49 = PRun (AsanStartupCertNCm.NCM.pr_stops n2q_49) (AsanStartupCertNCm.NCM.pr_k n2q_49).
Proof. vm_cast_no_check (@eq_refl plan n2q_49). Qed.
Lemma n2fk50 : fresh_ok NX0 n2st_49 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2lq50 : Nat.leb (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e50 : CK 2951 n2st_49 n2q_49 = CK 2950 n2st_50 n2q_50.
Proof. pose proof n2cc50 as H0. unfold n2fs_50 in H0. refine (eq_trans (f_equal (fun p => CK 2951 n2st_49 p) n2qr50) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2950 n2st_49 (AsanStartupCertNCm.NCM.pr_stops n2q_49) (AsanStartupCertNCm.NCM.pr_k n2q_49) (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat n2bc_50 n2kx_50 n2l_50_7 n2st_50 n2bk50 n2kk50 n2fk50 n2lq50 n2ra50 H0) as H. change (AsanStartupCertNCm.NCM.pr_k n2q_49) with n2q_50 in H. exact H. Qed.
Definition n2bc_51 := StartupHSRunCut.RCUT.rcut_bc n2st_50.
Local Strategy expand [n2bc_51].
Definition n2kx_51 := StartupHSRunCut.RCUT.rcut_kx n2st_50.
Local Strategy expand [n2kx_51].
Definition n2l_51_1 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_51 n2kx_51 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_50 ++ STOPS ASAN) 400 (StartupHSRunCut.RCUT.rcut_start n2st_50).
Local Strategy expand [n2l_51_1].
Lemma n2w51_1 : AsanStartupCertNCm.NCM.warm_rcl n2l_51_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_51_2 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_51 n2kx_51 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_50 ++ STOPS ASAN) 400 n2l_51_1.
Local Strategy expand [n2l_51_2].
Lemma n2w51_2 : AsanStartupCertNCm.NCM.warm_rcl n2l_51_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_51_3 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_51 n2kx_51 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_50 ++ STOPS ASAN) 400 n2l_51_2.
Local Strategy expand [n2l_51_3].
Lemma n2w51_3 : AsanStartupCertNCm.NCM.warm_rcl n2l_51_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_51_4 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_51 n2kx_51 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_50 ++ STOPS ASAN) 400 n2l_51_3.
Local Strategy expand [n2l_51_4].
Lemma n2w51_4 : AsanStartupCertNCm.NCM.warm_rcl n2l_51_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_51_5 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_51 n2kx_51 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_50 ++ STOPS ASAN) 400 n2l_51_4.
Local Strategy expand [n2l_51_5].
Lemma n2w51_5 : AsanStartupCertNCm.NCM.warm_rcl n2l_51_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_51_6 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_51 n2kx_51 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_50 ++ STOPS ASAN) 400 n2l_51_5.
Local Strategy expand [n2l_51_6].
Lemma n2w51_6 : AsanStartupCertNCm.NCM.warm_rcl n2l_51_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_51_7 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_51 n2kx_51 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_50 ++ STOPS ASAN) 400 n2l_51_6.
Local Strategy expand [n2l_51_7].
Lemma n2w51_7 : AsanStartupCertNCm.NCM.warm_rcl n2l_51_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2fs_51 : sym_state := StartupHSRunCut.RCUT.rcut_fin ASEGS n2bc_51 n2kx_51 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_50 ++ STOPS ASAN) (BF - (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat) n2l_51_7.
Local Strategy expand [n2fs_51].
Lemma n2wf51 : StartupHSMach.HSM.warm_ss n2fs_51 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2lg_51 : list sentry := StartupHSMach.HSM.cl_log n2fs_51.
Local Strategy expand [n2lg_51].
Lemma n2wg51 : StartupHSMach.HSM.warm_list n2lg_51 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_51_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [n2xc_51_8].
Definition n2xc_51_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_51 (StartupHSMach.HSM.win n2lg_51 7 8 (length n2lg_51)) n2xc_51_8.
Local Strategy expand [n2xc_51_7].
Lemma n2wx51_7 : StartupHSMach.HSM.warm_pair n2xc_51_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_51_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_51 (StartupHSMach.HSM.win n2lg_51 6 8 (length n2lg_51)) n2xc_51_7.
Local Strategy expand [n2xc_51_6].
Lemma n2wx51_6 : StartupHSMach.HSM.warm_pair n2xc_51_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_51_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_51 (StartupHSMach.HSM.win n2lg_51 5 8 (length n2lg_51)) n2xc_51_6.
Local Strategy expand [n2xc_51_5].
Lemma n2wx51_5 : StartupHSMach.HSM.warm_pair n2xc_51_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_51_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_51 (StartupHSMach.HSM.win n2lg_51 4 8 (length n2lg_51)) n2xc_51_5.
Local Strategy expand [n2xc_51_4].
Lemma n2wx51_4 : StartupHSMach.HSM.warm_pair n2xc_51_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_51_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_51 (StartupHSMach.HSM.win n2lg_51 3 8 (length n2lg_51)) n2xc_51_4.
Local Strategy expand [n2xc_51_3].
Lemma n2wx51_3 : StartupHSMach.HSM.warm_pair n2xc_51_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_51_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_51 (StartupHSMach.HSM.win n2lg_51 2 8 (length n2lg_51)) n2xc_51_3.
Local Strategy expand [n2xc_51_2].
Lemma n2wx51_2 : StartupHSMach.HSM.warm_pair n2xc_51_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_51_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_51 (StartupHSMach.HSM.win n2lg_51 1 8 (length n2lg_51)) n2xc_51_2.
Local Strategy expand [n2xc_51_1].
Lemma n2wx51_1 : StartupHSMach.HSM.warm_pair n2xc_51_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_51_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_51 (StartupHSMach.HSM.win n2lg_51 0 8 (length n2lg_51)) n2xc_51_1.
Local Strategy expand [n2xc_51_0].
Lemma n2wx51_0 : StartupHSMach.HSM.warm_pair n2xc_51_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2xE51 : AxSymExec3B.AX2B.mk_stxs n2bc_51 n2lg_51 AxSymExec3B.AX2B.nt_empty = n2xc_51_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win n2bc_51 n2lg_51 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition n2sc_51 := StartupHSMach.HSM.cl_scan n2bc_51 n2fs_51 n2xc_51_0.
Local Strategy expand [n2sc_51].
Lemma n2ws51 : StartupHSMach.HSM.warm_pair n2sc_51 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2gl_51 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_51)) (fst n2xc_51_0).
Local Strategy expand [n2gl_51].
Lemma n2wl51 : AsanStartupCertN2k.N2K.warm_pt n2gl_51 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_51_0 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_51 (fst n2xc_51_0) n2gl_51 (StartupHSMach.HSM.win (s_know n2fs_51) 0 32 (length (s_know n2fs_51))) (StartupHSMach.HSM.win (fst (fst n2sc_51)) 0 32 (length (s_know n2fs_51))).
Local Strategy expand [n2en_51_0].
Lemma n2we51_0 : StartupHSMach.HSM.warm_list n2en_51_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_51_1 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_51 (fst n2xc_51_0) n2gl_51 (StartupHSMach.HSM.win (s_know n2fs_51) 1 32 (length (s_know n2fs_51))) (StartupHSMach.HSM.win (fst (fst n2sc_51)) 1 32 (length (s_know n2fs_51))).
Local Strategy expand [n2en_51_1].
Lemma n2we51_1 : StartupHSMach.HSM.warm_list n2en_51_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_51_2 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_51 (fst n2xc_51_0) n2gl_51 (StartupHSMach.HSM.win (s_know n2fs_51) 2 32 (length (s_know n2fs_51))) (StartupHSMach.HSM.win (fst (fst n2sc_51)) 2 32 (length (s_know n2fs_51))).
Local Strategy expand [n2en_51_2].
Lemma n2we51_2 : StartupHSMach.HSM.warm_list n2en_51_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_51_3 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_51 (fst n2xc_51_0) n2gl_51 (StartupHSMach.HSM.win (s_know n2fs_51) 3 32 (length (s_know n2fs_51))) (StartupHSMach.HSM.win (fst (fst n2sc_51)) 3 32 (length (s_know n2fs_51))).
Local Strategy expand [n2en_51_3].
Lemma n2we51_3 : StartupHSMach.HSM.warm_list n2en_51_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_51_4 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_51 (fst n2xc_51_0) n2gl_51 (StartupHSMach.HSM.win (s_know n2fs_51) 4 32 (length (s_know n2fs_51))) (StartupHSMach.HSM.win (fst (fst n2sc_51)) 4 32 (length (s_know n2fs_51))).
Local Strategy expand [n2en_51_4].
Lemma n2we51_4 : StartupHSMach.HSM.warm_list n2en_51_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_51_5 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_51 (fst n2xc_51_0) n2gl_51 (StartupHSMach.HSM.win (s_know n2fs_51) 5 32 (length (s_know n2fs_51))) (StartupHSMach.HSM.win (fst (fst n2sc_51)) 5 32 (length (s_know n2fs_51))).
Local Strategy expand [n2en_51_5].
Lemma n2we51_5 : StartupHSMach.HSM.warm_list n2en_51_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_51_6 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_51 (fst n2xc_51_0) n2gl_51 (StartupHSMach.HSM.win (s_know n2fs_51) 6 32 (length (s_know n2fs_51))) (StartupHSMach.HSM.win (fst (fst n2sc_51)) 6 32 (length (s_know n2fs_51))).
Local Strategy expand [n2en_51_6].
Lemma n2we51_6 : StartupHSMach.HSM.warm_list n2en_51_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_51_7 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_51 (fst n2xc_51_0) n2gl_51 (StartupHSMach.HSM.win (s_know n2fs_51) 7 32 (length (s_know n2fs_51))) (StartupHSMach.HSM.win (fst (fst n2sc_51)) 7 32 (length (s_know n2fs_51))).
Local Strategy expand [n2en_51_7].
Lemma n2we51_7 : StartupHSMach.HSM.warm_list n2en_51_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_51_8 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_51 (fst n2xc_51_0) n2gl_51 (StartupHSMach.HSM.win (s_know n2fs_51) 8 32 (length (s_know n2fs_51))) (StartupHSMach.HSM.win (fst (fst n2sc_51)) 8 32 (length (s_know n2fs_51))).
Local Strategy expand [n2en_51_8].
Lemma n2we51_8 : StartupHSMach.HSM.warm_list n2en_51_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_51_9 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_51 (fst n2xc_51_0) n2gl_51 (StartupHSMach.HSM.win (s_know n2fs_51) 9 32 (length (s_know n2fs_51))) (StartupHSMach.HSM.win (fst (fst n2sc_51)) 9 32 (length (s_know n2fs_51))).
Local Strategy expand [n2en_51_9].
Lemma n2we51_9 : StartupHSMach.HSM.warm_list n2en_51_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_51_10 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_51 (fst n2xc_51_0) n2gl_51 (StartupHSMach.HSM.win (s_know n2fs_51) 10 32 (length (s_know n2fs_51))) (StartupHSMach.HSM.win (fst (fst n2sc_51)) 10 32 (length (s_know n2fs_51))).
Local Strategy expand [n2en_51_10].
Lemma n2we51_10 : StartupHSMach.HSM.warm_list n2en_51_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_51_11 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_51 (fst n2xc_51_0) n2gl_51 (StartupHSMach.HSM.win (s_know n2fs_51) 11 32 (length (s_know n2fs_51))) (StartupHSMach.HSM.win (fst (fst n2sc_51)) 11 32 (length (s_know n2fs_51))).
Local Strategy expand [n2en_51_11].
Lemma n2we51_11 : StartupHSMach.HSM.warm_list n2en_51_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_51_12 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_51 (fst n2xc_51_0) n2gl_51 (StartupHSMach.HSM.win (s_know n2fs_51) 12 32 (length (s_know n2fs_51))) (StartupHSMach.HSM.win (fst (fst n2sc_51)) 12 32 (length (s_know n2fs_51))).
Local Strategy expand [n2en_51_12].
Lemma n2we51_12 : StartupHSMach.HSM.warm_list n2en_51_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_51_13 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_51 (fst n2xc_51_0) n2gl_51 (StartupHSMach.HSM.win (s_know n2fs_51) 13 32 (length (s_know n2fs_51))) (StartupHSMach.HSM.win (fst (fst n2sc_51)) 13 32 (length (s_know n2fs_51))).
Local Strategy expand [n2en_51_13].
Lemma n2we51_13 : StartupHSMach.HSM.warm_list n2en_51_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_51_14 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_51 (fst n2xc_51_0) n2gl_51 (StartupHSMach.HSM.win (s_know n2fs_51) 14 32 (length (s_know n2fs_51))) (StartupHSMach.HSM.win (fst (fst n2sc_51)) 14 32 (length (s_know n2fs_51))).
Local Strategy expand [n2en_51_14].
Lemma n2we51_14 : StartupHSMach.HSM.warm_list n2en_51_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_51_15 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_51 (fst n2xc_51_0) n2gl_51 (StartupHSMach.HSM.win (s_know n2fs_51) 15 32 (length (s_know n2fs_51))) (StartupHSMach.HSM.win (fst (fst n2sc_51)) 15 32 (length (s_know n2fs_51))).
Local Strategy expand [n2en_51_15].
Lemma n2we51_15 : StartupHSMach.HSM.warm_list n2en_51_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_51_16 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_51 (fst n2xc_51_0) n2gl_51 (StartupHSMach.HSM.win (s_know n2fs_51) 16 32 (length (s_know n2fs_51))) (StartupHSMach.HSM.win (fst (fst n2sc_51)) 16 32 (length (s_know n2fs_51))).
Local Strategy expand [n2en_51_16].
Lemma n2we51_16 : StartupHSMach.HSM.warm_list n2en_51_16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_51_17 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_51 (fst n2xc_51_0) n2gl_51 (StartupHSMach.HSM.win (s_know n2fs_51) 17 32 (length (s_know n2fs_51))) (StartupHSMach.HSM.win (fst (fst n2sc_51)) 17 32 (length (s_know n2fs_51))).
Local Strategy expand [n2en_51_17].
Lemma n2we51_17 : StartupHSMach.HSM.warm_list n2en_51_17 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_51_18 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_51 (fst n2xc_51_0) n2gl_51 (StartupHSMach.HSM.win (s_know n2fs_51) 18 32 (length (s_know n2fs_51))) (StartupHSMach.HSM.win (fst (fst n2sc_51)) 18 32 (length (s_know n2fs_51))).
Local Strategy expand [n2en_51_18].
Lemma n2we51_18 : StartupHSMach.HSM.warm_list n2en_51_18 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_51_19 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_51 (fst n2xc_51_0) n2gl_51 (StartupHSMach.HSM.win (s_know n2fs_51) 19 32 (length (s_know n2fs_51))) (StartupHSMach.HSM.win (fst (fst n2sc_51)) 19 32 (length (s_know n2fs_51))).
Local Strategy expand [n2en_51_19].
Lemma n2we51_19 : StartupHSMach.HSM.warm_list n2en_51_19 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_51_20 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_51 (fst n2xc_51_0) n2gl_51 (StartupHSMach.HSM.win (s_know n2fs_51) 20 32 (length (s_know n2fs_51))) (StartupHSMach.HSM.win (fst (fst n2sc_51)) 20 32 (length (s_know n2fs_51))).
Local Strategy expand [n2en_51_20].
Lemma n2we51_20 : StartupHSMach.HSM.warm_list n2en_51_20 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_51_21 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_51 (fst n2xc_51_0) n2gl_51 (StartupHSMach.HSM.win (s_know n2fs_51) 21 32 (length (s_know n2fs_51))) (StartupHSMach.HSM.win (fst (fst n2sc_51)) 21 32 (length (s_know n2fs_51))).
Local Strategy expand [n2en_51_21].
Lemma n2we51_21 : StartupHSMach.HSM.warm_list n2en_51_21 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_51_22 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_51 (fst n2xc_51_0) n2gl_51 (StartupHSMach.HSM.win (s_know n2fs_51) 22 32 (length (s_know n2fs_51))) (StartupHSMach.HSM.win (fst (fst n2sc_51)) 22 32 (length (s_know n2fs_51))).
Local Strategy expand [n2en_51_22].
Lemma n2we51_22 : StartupHSMach.HSM.warm_list n2en_51_22 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_51_23 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_51 (fst n2xc_51_0) n2gl_51 (StartupHSMach.HSM.win (s_know n2fs_51) 23 32 (length (s_know n2fs_51))) (StartupHSMach.HSM.win (fst (fst n2sc_51)) 23 32 (length (s_know n2fs_51))).
Local Strategy expand [n2en_51_23].
Lemma n2we51_23 : StartupHSMach.HSM.warm_list n2en_51_23 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_51_24 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_51 (fst n2xc_51_0) n2gl_51 (StartupHSMach.HSM.win (s_know n2fs_51) 24 32 (length (s_know n2fs_51))) (StartupHSMach.HSM.win (fst (fst n2sc_51)) 24 32 (length (s_know n2fs_51))).
Local Strategy expand [n2en_51_24].
Lemma n2we51_24 : StartupHSMach.HSM.warm_list n2en_51_24 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_51_25 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_51 (fst n2xc_51_0) n2gl_51 (StartupHSMach.HSM.win (s_know n2fs_51) 25 32 (length (s_know n2fs_51))) (StartupHSMach.HSM.win (fst (fst n2sc_51)) 25 32 (length (s_know n2fs_51))).
Local Strategy expand [n2en_51_25].
Lemma n2we51_25 : StartupHSMach.HSM.warm_list n2en_51_25 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_51_26 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_51 (fst n2xc_51_0) n2gl_51 (StartupHSMach.HSM.win (s_know n2fs_51) 26 32 (length (s_know n2fs_51))) (StartupHSMach.HSM.win (fst (fst n2sc_51)) 26 32 (length (s_know n2fs_51))).
Local Strategy expand [n2en_51_26].
Lemma n2we51_26 : StartupHSMach.HSM.warm_list n2en_51_26 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_51_27 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_51 (fst n2xc_51_0) n2gl_51 (StartupHSMach.HSM.win (s_know n2fs_51) 27 32 (length (s_know n2fs_51))) (StartupHSMach.HSM.win (fst (fst n2sc_51)) 27 32 (length (s_know n2fs_51))).
Local Strategy expand [n2en_51_27].
Lemma n2we51_27 : StartupHSMach.HSM.warm_list n2en_51_27 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_51_28 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_51 (fst n2xc_51_0) n2gl_51 (StartupHSMach.HSM.win (s_know n2fs_51) 28 32 (length (s_know n2fs_51))) (StartupHSMach.HSM.win (fst (fst n2sc_51)) 28 32 (length (s_know n2fs_51))).
Local Strategy expand [n2en_51_28].
Lemma n2we51_28 : StartupHSMach.HSM.warm_list n2en_51_28 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_51_29 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_51 (fst n2xc_51_0) n2gl_51 (StartupHSMach.HSM.win (s_know n2fs_51) 29 32 (length (s_know n2fs_51))) (StartupHSMach.HSM.win (fst (fst n2sc_51)) 29 32 (length (s_know n2fs_51))).
Local Strategy expand [n2en_51_29].
Lemma n2we51_29 : StartupHSMach.HSM.warm_list n2en_51_29 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_51_30 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_51 (fst n2xc_51_0) n2gl_51 (StartupHSMach.HSM.win (s_know n2fs_51) 30 32 (length (s_know n2fs_51))) (StartupHSMach.HSM.win (fst (fst n2sc_51)) 30 32 (length (s_know n2fs_51))).
Local Strategy expand [n2en_51_30].
Lemma n2we51_30 : StartupHSMach.HSM.warm_list n2en_51_30 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_51_31 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_51 (fst n2xc_51_0) n2gl_51 (StartupHSMach.HSM.win (s_know n2fs_51) 31 32 (length (s_know n2fs_51))) (StartupHSMach.HSM.win (fst (fst n2sc_51)) 31 32 (length (s_know n2fs_51))).
Local Strategy expand [n2en_51_31].
Lemma n2we51_31 : StartupHSMach.HSM.warm_list n2en_51_31 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_51 : list kentry := concat [n2en_51_0; n2en_51_1; n2en_51_2; n2en_51_3; n2en_51_4; n2en_51_5; n2en_51_6; n2en_51_7; n2en_51_8; n2en_51_9; n2en_51_10; n2en_51_11; n2en_51_12; n2en_51_13; n2en_51_14; n2en_51_15; n2en_51_16; n2en_51_17; n2en_51_18; n2en_51_19; n2en_51_20; n2en_51_21; n2en_51_22; n2en_51_23; n2en_51_24; n2en_51_25; n2en_51_26; n2en_51_27; n2en_51_28; n2en_51_29; n2en_51_30; n2en_51_31].
Local Strategy expand [n2en_51].
Lemma n2eE51 : AxSymExec3B.AX2B.entriesG n2bc_51 (fst n2xc_51_0) n2gl_51 (s_know n2fs_51) (fst (fst n2sc_51)) = n2en_51.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win n2bc_51 (fst n2xc_51_0) n2gl_51 (s_know n2fs_51) (fst (fst n2sc_51)) 32 eq_refl). reflexivity. Qed.
Definition n2st_51 : acs := StartupHSMach.HSM.cl_mk NX0 n2st_50 n2fs_51 (StartupHSMach.HSM.cl_kn n2fs_51 n2lg_51 (StartupHSMach.HSM.cl_sp n2bc_51 n2xc_51_0) n2en_51).
Local Strategy expand [n2st_51].
Lemma n2wt51 : StartupHSMach.HSM.warm_acs n2st_51 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2q_51 : plan := StartupHSMach.HSM.rest 1 n2q_50.
Local Strategy expand [n2q_51].
Lemma n2gE51 : StartupHSMach.HSM.cl_log n2fs_51 = n2lg_51.
Proof. exact eq_refl. Qed.
Lemma n2xF51 : StartupHSMach.HSM.cl_stx n2bc_51 n2lg_51 = n2xc_51_0.
Proof. exact n2xE51. Qed.
Lemma n2sE51 : StartupHSMach.HSM.cl_scan n2bc_51 n2fs_51 n2xc_51_0 = n2sc_51.
Proof. exact eq_refl. Qed.
Lemma n2lE51 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_51)) (fst n2xc_51_0) = n2gl_51.
Proof. exact eq_refl. Qed.
Lemma n2eF51 : StartupHSMach.HSM.cl_en n2bc_51 n2fs_51 n2xc_51_0 (StartupHSMach.HSM.cl_scan n2bc_51 n2fs_51 n2xc_51_0) = n2en_51.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite n2sE51. rewrite n2lE51. exact n2eE51. Qed.
Lemma n2cc51 : StartupHSRunCut.RCUT.rcut_close NX0 n2bc_51 n2st_50 n2fs_51 = Some n2st_51.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts NX0 n2bc_51 n2st_50 n2fs_51). rewrite n2gE51. rewrite n2xF51. rewrite n2eF51. exact eq_refl. Qed.
Lemma n2ra51 : StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_51 n2kx_51 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_50 ++ STOPS ASAN) (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat (StartupHSRunCut.RCUT.rcut_start n2st_50) = n2l_51_7.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_51_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_51_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_51_3; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_51_4; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_51_5; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_51_6; reflexivity|]. unfold n2l_51_7; reflexivity. Qed.
Lemma n2bk51 : StartupHSRunCut.RCUT.rcut_bc n2st_50 = n2bc_51.
Proof. unfold n2bc_51. reflexivity. Qed.
Lemma n2kk51 : StartupHSRunCut.RCUT.rcut_kx n2st_50 = n2kx_51.
Proof. unfold n2kx_51. reflexivity. Qed.
Lemma n2qr51 : n2q_50 = PRun (AsanStartupCertNCm.NCM.pr_stops n2q_50) (AsanStartupCertNCm.NCM.pr_k n2q_50).
Proof. vm_cast_no_check (@eq_refl plan n2q_50). Qed.
Lemma n2fk51 : fresh_ok NX0 n2st_50 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2lq51 : Nat.leb (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e51 : CK 2950 n2st_50 n2q_50 = CK 2949 n2st_51 n2q_51.
Proof. pose proof n2cc51 as H0. unfold n2fs_51 in H0. refine (eq_trans (f_equal (fun p => CK 2950 n2st_50 p) n2qr51) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2949 n2st_50 (AsanStartupCertNCm.NCM.pr_stops n2q_50) (AsanStartupCertNCm.NCM.pr_k n2q_50) (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat n2bc_51 n2kx_51 n2l_51_7 n2st_51 n2bk51 n2kk51 n2fk51 n2lq51 n2ra51 H0) as H. change (AsanStartupCertNCm.NCM.pr_k n2q_50) with n2q_51 in H. exact H. Qed.
Definition n2bc_52 := StartupHSRunCut.RCUT.rcut_bc n2st_51.
Local Strategy expand [n2bc_52].
Definition n2kx_52 := StartupHSRunCut.RCUT.rcut_kx n2st_51.
Local Strategy expand [n2kx_52].
Definition n2l_52_1 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_52 n2kx_52 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_51 ++ STOPS ASAN) 400 (StartupHSRunCut.RCUT.rcut_start n2st_51).
Local Strategy expand [n2l_52_1].
Lemma n2w52_1 : AsanStartupCertNCm.NCM.warm_rcl n2l_52_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_52_2 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_52 n2kx_52 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_51 ++ STOPS ASAN) 400 n2l_52_1.
Local Strategy expand [n2l_52_2].
Lemma n2w52_2 : AsanStartupCertNCm.NCM.warm_rcl n2l_52_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_52_3 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_52 n2kx_52 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_51 ++ STOPS ASAN) 400 n2l_52_2.
Local Strategy expand [n2l_52_3].
Lemma n2w52_3 : AsanStartupCertNCm.NCM.warm_rcl n2l_52_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_52_4 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_52 n2kx_52 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_51 ++ STOPS ASAN) 400 n2l_52_3.
Local Strategy expand [n2l_52_4].
Lemma n2w52_4 : AsanStartupCertNCm.NCM.warm_rcl n2l_52_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_52_5 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_52 n2kx_52 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_51 ++ STOPS ASAN) 400 n2l_52_4.
Local Strategy expand [n2l_52_5].
Lemma n2w52_5 : AsanStartupCertNCm.NCM.warm_rcl n2l_52_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_52_6 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_52 n2kx_52 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_51 ++ STOPS ASAN) 400 n2l_52_5.
Local Strategy expand [n2l_52_6].
Lemma n2w52_6 : AsanStartupCertNCm.NCM.warm_rcl n2l_52_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_52_7 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_52 n2kx_52 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_51 ++ STOPS ASAN) 400 n2l_52_6.
Local Strategy expand [n2l_52_7].
Lemma n2w52_7 : AsanStartupCertNCm.NCM.warm_rcl n2l_52_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2fs_52 : sym_state := StartupHSRunCut.RCUT.rcut_fin ASEGS n2bc_52 n2kx_52 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_51 ++ STOPS ASAN) (BF - (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat) n2l_52_7.
Local Strategy expand [n2fs_52].
Lemma n2wf52 : StartupHSMach.HSM.warm_ss n2fs_52 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2lg_52 : list sentry := StartupHSMach.HSM.cl_log n2fs_52.
Local Strategy expand [n2lg_52].
Lemma n2wg52 : StartupHSMach.HSM.warm_list n2lg_52 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_52_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [n2xc_52_8].
Definition n2xc_52_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_52 (StartupHSMach.HSM.win n2lg_52 7 8 (length n2lg_52)) n2xc_52_8.
Local Strategy expand [n2xc_52_7].
Lemma n2wx52_7 : StartupHSMach.HSM.warm_pair n2xc_52_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_52_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_52 (StartupHSMach.HSM.win n2lg_52 6 8 (length n2lg_52)) n2xc_52_7.
Local Strategy expand [n2xc_52_6].
Lemma n2wx52_6 : StartupHSMach.HSM.warm_pair n2xc_52_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_52_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_52 (StartupHSMach.HSM.win n2lg_52 5 8 (length n2lg_52)) n2xc_52_6.
Local Strategy expand [n2xc_52_5].
Lemma n2wx52_5 : StartupHSMach.HSM.warm_pair n2xc_52_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_52_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_52 (StartupHSMach.HSM.win n2lg_52 4 8 (length n2lg_52)) n2xc_52_5.
Local Strategy expand [n2xc_52_4].
Lemma n2wx52_4 : StartupHSMach.HSM.warm_pair n2xc_52_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_52_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_52 (StartupHSMach.HSM.win n2lg_52 3 8 (length n2lg_52)) n2xc_52_4.
Local Strategy expand [n2xc_52_3].
Lemma n2wx52_3 : StartupHSMach.HSM.warm_pair n2xc_52_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_52_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_52 (StartupHSMach.HSM.win n2lg_52 2 8 (length n2lg_52)) n2xc_52_3.
Local Strategy expand [n2xc_52_2].
Lemma n2wx52_2 : StartupHSMach.HSM.warm_pair n2xc_52_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_52_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_52 (StartupHSMach.HSM.win n2lg_52 1 8 (length n2lg_52)) n2xc_52_2.
Local Strategy expand [n2xc_52_1].
Lemma n2wx52_1 : StartupHSMach.HSM.warm_pair n2xc_52_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_52_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_52 (StartupHSMach.HSM.win n2lg_52 0 8 (length n2lg_52)) n2xc_52_1.
Local Strategy expand [n2xc_52_0].
Lemma n2wx52_0 : StartupHSMach.HSM.warm_pair n2xc_52_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2xE52 : AxSymExec3B.AX2B.mk_stxs n2bc_52 n2lg_52 AxSymExec3B.AX2B.nt_empty = n2xc_52_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win n2bc_52 n2lg_52 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition n2sc_52 := StartupHSMach.HSM.cl_scan n2bc_52 n2fs_52 n2xc_52_0.
Local Strategy expand [n2sc_52].
Lemma n2ws52 : StartupHSMach.HSM.warm_pair n2sc_52 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2gl_52 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_52)) (fst n2xc_52_0).
Local Strategy expand [n2gl_52].
Lemma n2wl52 : AsanStartupCertN2k.N2K.warm_pt n2gl_52 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_52_0 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_52 (fst n2xc_52_0) n2gl_52 (StartupHSMach.HSM.win (s_know n2fs_52) 0 32 (length (s_know n2fs_52))) (StartupHSMach.HSM.win (fst (fst n2sc_52)) 0 32 (length (s_know n2fs_52))).
Local Strategy expand [n2en_52_0].
Lemma n2we52_0 : StartupHSMach.HSM.warm_list n2en_52_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_52_1 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_52 (fst n2xc_52_0) n2gl_52 (StartupHSMach.HSM.win (s_know n2fs_52) 1 32 (length (s_know n2fs_52))) (StartupHSMach.HSM.win (fst (fst n2sc_52)) 1 32 (length (s_know n2fs_52))).
Local Strategy expand [n2en_52_1].
Lemma n2we52_1 : StartupHSMach.HSM.warm_list n2en_52_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_52_2 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_52 (fst n2xc_52_0) n2gl_52 (StartupHSMach.HSM.win (s_know n2fs_52) 2 32 (length (s_know n2fs_52))) (StartupHSMach.HSM.win (fst (fst n2sc_52)) 2 32 (length (s_know n2fs_52))).
Local Strategy expand [n2en_52_2].
Lemma n2we52_2 : StartupHSMach.HSM.warm_list n2en_52_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_52_3 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_52 (fst n2xc_52_0) n2gl_52 (StartupHSMach.HSM.win (s_know n2fs_52) 3 32 (length (s_know n2fs_52))) (StartupHSMach.HSM.win (fst (fst n2sc_52)) 3 32 (length (s_know n2fs_52))).
Local Strategy expand [n2en_52_3].
Lemma n2we52_3 : StartupHSMach.HSM.warm_list n2en_52_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_52_4 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_52 (fst n2xc_52_0) n2gl_52 (StartupHSMach.HSM.win (s_know n2fs_52) 4 32 (length (s_know n2fs_52))) (StartupHSMach.HSM.win (fst (fst n2sc_52)) 4 32 (length (s_know n2fs_52))).
Local Strategy expand [n2en_52_4].
Lemma n2we52_4 : StartupHSMach.HSM.warm_list n2en_52_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_52_5 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_52 (fst n2xc_52_0) n2gl_52 (StartupHSMach.HSM.win (s_know n2fs_52) 5 32 (length (s_know n2fs_52))) (StartupHSMach.HSM.win (fst (fst n2sc_52)) 5 32 (length (s_know n2fs_52))).
Local Strategy expand [n2en_52_5].
Lemma n2we52_5 : StartupHSMach.HSM.warm_list n2en_52_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_52_6 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_52 (fst n2xc_52_0) n2gl_52 (StartupHSMach.HSM.win (s_know n2fs_52) 6 32 (length (s_know n2fs_52))) (StartupHSMach.HSM.win (fst (fst n2sc_52)) 6 32 (length (s_know n2fs_52))).
Local Strategy expand [n2en_52_6].
Lemma n2we52_6 : StartupHSMach.HSM.warm_list n2en_52_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_52_7 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_52 (fst n2xc_52_0) n2gl_52 (StartupHSMach.HSM.win (s_know n2fs_52) 7 32 (length (s_know n2fs_52))) (StartupHSMach.HSM.win (fst (fst n2sc_52)) 7 32 (length (s_know n2fs_52))).
Local Strategy expand [n2en_52_7].
Lemma n2we52_7 : StartupHSMach.HSM.warm_list n2en_52_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_52_8 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_52 (fst n2xc_52_0) n2gl_52 (StartupHSMach.HSM.win (s_know n2fs_52) 8 32 (length (s_know n2fs_52))) (StartupHSMach.HSM.win (fst (fst n2sc_52)) 8 32 (length (s_know n2fs_52))).
Local Strategy expand [n2en_52_8].
Lemma n2we52_8 : StartupHSMach.HSM.warm_list n2en_52_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_52_9 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_52 (fst n2xc_52_0) n2gl_52 (StartupHSMach.HSM.win (s_know n2fs_52) 9 32 (length (s_know n2fs_52))) (StartupHSMach.HSM.win (fst (fst n2sc_52)) 9 32 (length (s_know n2fs_52))).
Local Strategy expand [n2en_52_9].
Lemma n2we52_9 : StartupHSMach.HSM.warm_list n2en_52_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_52_10 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_52 (fst n2xc_52_0) n2gl_52 (StartupHSMach.HSM.win (s_know n2fs_52) 10 32 (length (s_know n2fs_52))) (StartupHSMach.HSM.win (fst (fst n2sc_52)) 10 32 (length (s_know n2fs_52))).
Local Strategy expand [n2en_52_10].
Lemma n2we52_10 : StartupHSMach.HSM.warm_list n2en_52_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_52_11 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_52 (fst n2xc_52_0) n2gl_52 (StartupHSMach.HSM.win (s_know n2fs_52) 11 32 (length (s_know n2fs_52))) (StartupHSMach.HSM.win (fst (fst n2sc_52)) 11 32 (length (s_know n2fs_52))).
Local Strategy expand [n2en_52_11].
Lemma n2we52_11 : StartupHSMach.HSM.warm_list n2en_52_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_52_12 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_52 (fst n2xc_52_0) n2gl_52 (StartupHSMach.HSM.win (s_know n2fs_52) 12 32 (length (s_know n2fs_52))) (StartupHSMach.HSM.win (fst (fst n2sc_52)) 12 32 (length (s_know n2fs_52))).
Local Strategy expand [n2en_52_12].
Lemma n2we52_12 : StartupHSMach.HSM.warm_list n2en_52_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_52_13 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_52 (fst n2xc_52_0) n2gl_52 (StartupHSMach.HSM.win (s_know n2fs_52) 13 32 (length (s_know n2fs_52))) (StartupHSMach.HSM.win (fst (fst n2sc_52)) 13 32 (length (s_know n2fs_52))).
Local Strategy expand [n2en_52_13].
Lemma n2we52_13 : StartupHSMach.HSM.warm_list n2en_52_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_52_14 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_52 (fst n2xc_52_0) n2gl_52 (StartupHSMach.HSM.win (s_know n2fs_52) 14 32 (length (s_know n2fs_52))) (StartupHSMach.HSM.win (fst (fst n2sc_52)) 14 32 (length (s_know n2fs_52))).
Local Strategy expand [n2en_52_14].
Lemma n2we52_14 : StartupHSMach.HSM.warm_list n2en_52_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_52_15 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_52 (fst n2xc_52_0) n2gl_52 (StartupHSMach.HSM.win (s_know n2fs_52) 15 32 (length (s_know n2fs_52))) (StartupHSMach.HSM.win (fst (fst n2sc_52)) 15 32 (length (s_know n2fs_52))).
Local Strategy expand [n2en_52_15].
Lemma n2we52_15 : StartupHSMach.HSM.warm_list n2en_52_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_52_16 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_52 (fst n2xc_52_0) n2gl_52 (StartupHSMach.HSM.win (s_know n2fs_52) 16 32 (length (s_know n2fs_52))) (StartupHSMach.HSM.win (fst (fst n2sc_52)) 16 32 (length (s_know n2fs_52))).
Local Strategy expand [n2en_52_16].
Lemma n2we52_16 : StartupHSMach.HSM.warm_list n2en_52_16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_52_17 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_52 (fst n2xc_52_0) n2gl_52 (StartupHSMach.HSM.win (s_know n2fs_52) 17 32 (length (s_know n2fs_52))) (StartupHSMach.HSM.win (fst (fst n2sc_52)) 17 32 (length (s_know n2fs_52))).
Local Strategy expand [n2en_52_17].
Lemma n2we52_17 : StartupHSMach.HSM.warm_list n2en_52_17 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_52_18 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_52 (fst n2xc_52_0) n2gl_52 (StartupHSMach.HSM.win (s_know n2fs_52) 18 32 (length (s_know n2fs_52))) (StartupHSMach.HSM.win (fst (fst n2sc_52)) 18 32 (length (s_know n2fs_52))).
Local Strategy expand [n2en_52_18].
Lemma n2we52_18 : StartupHSMach.HSM.warm_list n2en_52_18 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_52_19 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_52 (fst n2xc_52_0) n2gl_52 (StartupHSMach.HSM.win (s_know n2fs_52) 19 32 (length (s_know n2fs_52))) (StartupHSMach.HSM.win (fst (fst n2sc_52)) 19 32 (length (s_know n2fs_52))).
Local Strategy expand [n2en_52_19].
Lemma n2we52_19 : StartupHSMach.HSM.warm_list n2en_52_19 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_52_20 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_52 (fst n2xc_52_0) n2gl_52 (StartupHSMach.HSM.win (s_know n2fs_52) 20 32 (length (s_know n2fs_52))) (StartupHSMach.HSM.win (fst (fst n2sc_52)) 20 32 (length (s_know n2fs_52))).
Local Strategy expand [n2en_52_20].
Lemma n2we52_20 : StartupHSMach.HSM.warm_list n2en_52_20 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_52_21 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_52 (fst n2xc_52_0) n2gl_52 (StartupHSMach.HSM.win (s_know n2fs_52) 21 32 (length (s_know n2fs_52))) (StartupHSMach.HSM.win (fst (fst n2sc_52)) 21 32 (length (s_know n2fs_52))).
Local Strategy expand [n2en_52_21].
Lemma n2we52_21 : StartupHSMach.HSM.warm_list n2en_52_21 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_52_22 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_52 (fst n2xc_52_0) n2gl_52 (StartupHSMach.HSM.win (s_know n2fs_52) 22 32 (length (s_know n2fs_52))) (StartupHSMach.HSM.win (fst (fst n2sc_52)) 22 32 (length (s_know n2fs_52))).
Local Strategy expand [n2en_52_22].
Lemma n2we52_22 : StartupHSMach.HSM.warm_list n2en_52_22 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_52_23 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_52 (fst n2xc_52_0) n2gl_52 (StartupHSMach.HSM.win (s_know n2fs_52) 23 32 (length (s_know n2fs_52))) (StartupHSMach.HSM.win (fst (fst n2sc_52)) 23 32 (length (s_know n2fs_52))).
Local Strategy expand [n2en_52_23].
Lemma n2we52_23 : StartupHSMach.HSM.warm_list n2en_52_23 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_52_24 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_52 (fst n2xc_52_0) n2gl_52 (StartupHSMach.HSM.win (s_know n2fs_52) 24 32 (length (s_know n2fs_52))) (StartupHSMach.HSM.win (fst (fst n2sc_52)) 24 32 (length (s_know n2fs_52))).
Local Strategy expand [n2en_52_24].
Lemma n2we52_24 : StartupHSMach.HSM.warm_list n2en_52_24 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_52_25 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_52 (fst n2xc_52_0) n2gl_52 (StartupHSMach.HSM.win (s_know n2fs_52) 25 32 (length (s_know n2fs_52))) (StartupHSMach.HSM.win (fst (fst n2sc_52)) 25 32 (length (s_know n2fs_52))).
Local Strategy expand [n2en_52_25].
Lemma n2we52_25 : StartupHSMach.HSM.warm_list n2en_52_25 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_52_26 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_52 (fst n2xc_52_0) n2gl_52 (StartupHSMach.HSM.win (s_know n2fs_52) 26 32 (length (s_know n2fs_52))) (StartupHSMach.HSM.win (fst (fst n2sc_52)) 26 32 (length (s_know n2fs_52))).
Local Strategy expand [n2en_52_26].
Lemma n2we52_26 : StartupHSMach.HSM.warm_list n2en_52_26 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_52_27 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_52 (fst n2xc_52_0) n2gl_52 (StartupHSMach.HSM.win (s_know n2fs_52) 27 32 (length (s_know n2fs_52))) (StartupHSMach.HSM.win (fst (fst n2sc_52)) 27 32 (length (s_know n2fs_52))).
Local Strategy expand [n2en_52_27].
Lemma n2we52_27 : StartupHSMach.HSM.warm_list n2en_52_27 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_52_28 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_52 (fst n2xc_52_0) n2gl_52 (StartupHSMach.HSM.win (s_know n2fs_52) 28 32 (length (s_know n2fs_52))) (StartupHSMach.HSM.win (fst (fst n2sc_52)) 28 32 (length (s_know n2fs_52))).
Local Strategy expand [n2en_52_28].
Lemma n2we52_28 : StartupHSMach.HSM.warm_list n2en_52_28 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_52_29 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_52 (fst n2xc_52_0) n2gl_52 (StartupHSMach.HSM.win (s_know n2fs_52) 29 32 (length (s_know n2fs_52))) (StartupHSMach.HSM.win (fst (fst n2sc_52)) 29 32 (length (s_know n2fs_52))).
Local Strategy expand [n2en_52_29].
Lemma n2we52_29 : StartupHSMach.HSM.warm_list n2en_52_29 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_52_30 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_52 (fst n2xc_52_0) n2gl_52 (StartupHSMach.HSM.win (s_know n2fs_52) 30 32 (length (s_know n2fs_52))) (StartupHSMach.HSM.win (fst (fst n2sc_52)) 30 32 (length (s_know n2fs_52))).
Local Strategy expand [n2en_52_30].
Lemma n2we52_30 : StartupHSMach.HSM.warm_list n2en_52_30 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_52_31 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_52 (fst n2xc_52_0) n2gl_52 (StartupHSMach.HSM.win (s_know n2fs_52) 31 32 (length (s_know n2fs_52))) (StartupHSMach.HSM.win (fst (fst n2sc_52)) 31 32 (length (s_know n2fs_52))).
Local Strategy expand [n2en_52_31].
Lemma n2we52_31 : StartupHSMach.HSM.warm_list n2en_52_31 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_52 : list kentry := concat [n2en_52_0; n2en_52_1; n2en_52_2; n2en_52_3; n2en_52_4; n2en_52_5; n2en_52_6; n2en_52_7; n2en_52_8; n2en_52_9; n2en_52_10; n2en_52_11; n2en_52_12; n2en_52_13; n2en_52_14; n2en_52_15; n2en_52_16; n2en_52_17; n2en_52_18; n2en_52_19; n2en_52_20; n2en_52_21; n2en_52_22; n2en_52_23; n2en_52_24; n2en_52_25; n2en_52_26; n2en_52_27; n2en_52_28; n2en_52_29; n2en_52_30; n2en_52_31].
Local Strategy expand [n2en_52].
Lemma n2eE52 : AxSymExec3B.AX2B.entriesG n2bc_52 (fst n2xc_52_0) n2gl_52 (s_know n2fs_52) (fst (fst n2sc_52)) = n2en_52.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win n2bc_52 (fst n2xc_52_0) n2gl_52 (s_know n2fs_52) (fst (fst n2sc_52)) 32 eq_refl). reflexivity. Qed.
Definition n2st_52 : acs := StartupHSMach.HSM.cl_mk NX0 n2st_51 n2fs_52 (StartupHSMach.HSM.cl_kn n2fs_52 n2lg_52 (StartupHSMach.HSM.cl_sp n2bc_52 n2xc_52_0) n2en_52).
Local Strategy expand [n2st_52].
Lemma n2wt52 : StartupHSMach.HSM.warm_acs n2st_52 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2q_52 : plan := StartupHSMach.HSM.rest 1 n2q_51.
Local Strategy expand [n2q_52].
Lemma n2gE52 : StartupHSMach.HSM.cl_log n2fs_52 = n2lg_52.
Proof. exact eq_refl. Qed.
Lemma n2xF52 : StartupHSMach.HSM.cl_stx n2bc_52 n2lg_52 = n2xc_52_0.
Proof. exact n2xE52. Qed.
Lemma n2sE52 : StartupHSMach.HSM.cl_scan n2bc_52 n2fs_52 n2xc_52_0 = n2sc_52.
Proof. exact eq_refl. Qed.
Lemma n2lE52 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_52)) (fst n2xc_52_0) = n2gl_52.
Proof. exact eq_refl. Qed.
Lemma n2eF52 : StartupHSMach.HSM.cl_en n2bc_52 n2fs_52 n2xc_52_0 (StartupHSMach.HSM.cl_scan n2bc_52 n2fs_52 n2xc_52_0) = n2en_52.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite n2sE52. rewrite n2lE52. exact n2eE52. Qed.
Lemma n2cc52 : StartupHSRunCut.RCUT.rcut_close NX0 n2bc_52 n2st_51 n2fs_52 = Some n2st_52.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts NX0 n2bc_52 n2st_51 n2fs_52). rewrite n2gE52. rewrite n2xF52. rewrite n2eF52. exact eq_refl. Qed.
Lemma n2ra52 : StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_52 n2kx_52 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_51 ++ STOPS ASAN) (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat (StartupHSRunCut.RCUT.rcut_start n2st_51) = n2l_52_7.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_52_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_52_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_52_3; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_52_4; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_52_5; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_52_6; reflexivity|]. unfold n2l_52_7; reflexivity. Qed.
Lemma n2bk52 : StartupHSRunCut.RCUT.rcut_bc n2st_51 = n2bc_52.
Proof. unfold n2bc_52. reflexivity. Qed.
Lemma n2kk52 : StartupHSRunCut.RCUT.rcut_kx n2st_51 = n2kx_52.
Proof. unfold n2kx_52. reflexivity. Qed.
Lemma n2qr52 : n2q_51 = PRun (AsanStartupCertNCm.NCM.pr_stops n2q_51) (AsanStartupCertNCm.NCM.pr_k n2q_51).
Proof. vm_cast_no_check (@eq_refl plan n2q_51). Qed.
Lemma n2fk52 : fresh_ok NX0 n2st_51 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2lq52 : Nat.leb (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e52 : CK 2949 n2st_51 n2q_51 = CK 2948 n2st_52 n2q_52.
Proof. pose proof n2cc52 as H0. unfold n2fs_52 in H0. refine (eq_trans (f_equal (fun p => CK 2949 n2st_51 p) n2qr52) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2948 n2st_51 (AsanStartupCertNCm.NCM.pr_stops n2q_51) (AsanStartupCertNCm.NCM.pr_k n2q_51) (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat n2bc_52 n2kx_52 n2l_52_7 n2st_52 n2bk52 n2kk52 n2fk52 n2lq52 n2ra52 H0) as H. change (AsanStartupCertNCm.NCM.pr_k n2q_51) with n2q_52 in H. exact H. Qed.
Definition n2r_53 : cres := CK 2948 n2st_52 (StartupHSMach.HSM.cutl HZ 1 n2q_52).
Local Strategy expand [n2r_53].
Definition n2st_53 : acs := StartupHSMach.HSM.hole_st n2r_53 n2st_52.
Local Strategy expand [n2st_53].
Definition n2q_53 : plan := StartupHSMach.HSM.rest 1 n2q_52.
Local Strategy expand [n2q_53].
Lemma n2pc53 : n2r_53 = CErr 4 (PHandoff HZ) n2st_53.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_53)). Qed.
Lemma n2ln53 : StartupHSMach.HSM.lin 1 n2q_52 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e53 : CK 2948 n2st_52 n2q_52 = CK 2947 n2st_53 n2q_53.
Proof. pose proof n2pc53 as H0. unfold n2r_53 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2947 2948 None n2st_52 n2q_52 n2st_53 hz2 n2ln53 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_52) with n2q_53 in H. exact H. Qed.
Definition n2r_54 : cres := CK 2947 n2st_53 (StartupHSMach.HSM.cutl HZ 1 n2q_53).
Local Strategy expand [n2r_54].
Definition n2st_54 : acs := StartupHSMach.HSM.hole_st n2r_54 n2st_53.
Local Strategy expand [n2st_54].
Definition n2q_54 : plan := StartupHSMach.HSM.rest 1 n2q_53.
Local Strategy expand [n2q_54].
Lemma n2pc54 : n2r_54 = CErr 4 (PHandoff HZ) n2st_54.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_54)). Qed.
Lemma n2ln54 : StartupHSMach.HSM.lin 1 n2q_53 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e54 : CK 2947 n2st_53 n2q_53 = CK 2946 n2st_54 n2q_54.
Proof. pose proof n2pc54 as H0. unfold n2r_54 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2946 2947 None n2st_53 n2q_53 n2st_54 hz2 n2ln54 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_53) with n2q_54 in H. exact H. Qed.
Definition n2r_55 : cres := CK 2946 n2st_54 (StartupHSMach.HSM.cutl HZ 1 n2q_54).
Local Strategy expand [n2r_55].
Definition n2st_55 : acs := StartupHSMach.HSM.hole_st n2r_55 n2st_54.
Local Strategy expand [n2st_55].
Definition n2q_55 : plan := StartupHSMach.HSM.rest 1 n2q_54.
Local Strategy expand [n2q_55].
Lemma n2pc55 : n2r_55 = CErr 4 (PHandoff HZ) n2st_55.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_55)). Qed.
Lemma n2ln55 : StartupHSMach.HSM.lin 1 n2q_54 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e55 : CK 2946 n2st_54 n2q_54 = CK 2945 n2st_55 n2q_55.
Proof. pose proof n2pc55 as H0. unfold n2r_55 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2945 2946 None n2st_54 n2q_54 n2st_55 hz2 n2ln55 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_54) with n2q_55 in H. exact H. Qed.
Definition n2r_56 : cres := CK 2945 n2st_55 (StartupHSMach.HSM.cutl HZ 1 n2q_55).
Local Strategy expand [n2r_56].
Definition n2st_56 : acs := StartupHSMach.HSM.hole_st n2r_56 n2st_55.
Local Strategy expand [n2st_56].
Definition n2q_56 : plan := StartupHSMach.HSM.rest 1 n2q_55.
Local Strategy expand [n2q_56].
Lemma n2pc56 : n2r_56 = CErr 4 (PHandoff HZ) n2st_56.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_56)). Qed.
Lemma n2ln56 : StartupHSMach.HSM.lin 1 n2q_55 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e56 : CK 2945 n2st_55 n2q_55 = CK 2944 n2st_56 n2q_56.
Proof. pose proof n2pc56 as H0. unfold n2r_56 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2944 2945 None n2st_55 n2q_55 n2st_56 hz2 n2ln56 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_55) with n2q_56 in H. exact H. Qed.
Definition n2bc_57 := StartupHSRunCut.RCUT.rcut_bc n2st_56.
Local Strategy expand [n2bc_57].
Definition n2kx_57 := StartupHSRunCut.RCUT.rcut_kx n2st_56.
Local Strategy expand [n2kx_57].
Definition n2l_57_1 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_57 n2kx_57 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_56 ++ STOPS ASAN) 400 (StartupHSRunCut.RCUT.rcut_start n2st_56).
Local Strategy expand [n2l_57_1].
Lemma n2w57_1 : AsanStartupCertNCm.NCM.warm_rcl n2l_57_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_57_2 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_57 n2kx_57 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_56 ++ STOPS ASAN) 400 n2l_57_1.
Local Strategy expand [n2l_57_2].
Lemma n2w57_2 : AsanStartupCertNCm.NCM.warm_rcl n2l_57_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_57_3 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_57 n2kx_57 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_56 ++ STOPS ASAN) 400 n2l_57_2.
Local Strategy expand [n2l_57_3].
Lemma n2w57_3 : AsanStartupCertNCm.NCM.warm_rcl n2l_57_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_57_4 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_57 n2kx_57 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_56 ++ STOPS ASAN) 400 n2l_57_3.
Local Strategy expand [n2l_57_4].
Lemma n2w57_4 : AsanStartupCertNCm.NCM.warm_rcl n2l_57_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_57_5 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_57 n2kx_57 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_56 ++ STOPS ASAN) 400 n2l_57_4.
Local Strategy expand [n2l_57_5].
Lemma n2w57_5 : AsanStartupCertNCm.NCM.warm_rcl n2l_57_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_57_6 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_57 n2kx_57 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_56 ++ STOPS ASAN) 400 n2l_57_5.
Local Strategy expand [n2l_57_6].
Lemma n2w57_6 : AsanStartupCertNCm.NCM.warm_rcl n2l_57_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_57_7 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_57 n2kx_57 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_56 ++ STOPS ASAN) 400 n2l_57_6.
Local Strategy expand [n2l_57_7].
Lemma n2w57_7 : AsanStartupCertNCm.NCM.warm_rcl n2l_57_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2fs_57 : sym_state := StartupHSRunCut.RCUT.rcut_fin ASEGS n2bc_57 n2kx_57 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_56 ++ STOPS ASAN) (BF - (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat) n2l_57_7.
Local Strategy expand [n2fs_57].
Lemma n2wf57 : StartupHSMach.HSM.warm_ss n2fs_57 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2lg_57 : list sentry := StartupHSMach.HSM.cl_log n2fs_57.
Local Strategy expand [n2lg_57].
Lemma n2wg57 : StartupHSMach.HSM.warm_list n2lg_57 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_57_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [n2xc_57_8].
Definition n2xc_57_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_57 (StartupHSMach.HSM.win n2lg_57 7 8 (length n2lg_57)) n2xc_57_8.
Local Strategy expand [n2xc_57_7].
Lemma n2wx57_7 : StartupHSMach.HSM.warm_pair n2xc_57_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_57_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_57 (StartupHSMach.HSM.win n2lg_57 6 8 (length n2lg_57)) n2xc_57_7.
Local Strategy expand [n2xc_57_6].
Lemma n2wx57_6 : StartupHSMach.HSM.warm_pair n2xc_57_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_57_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_57 (StartupHSMach.HSM.win n2lg_57 5 8 (length n2lg_57)) n2xc_57_6.
Local Strategy expand [n2xc_57_5].
Lemma n2wx57_5 : StartupHSMach.HSM.warm_pair n2xc_57_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_57_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_57 (StartupHSMach.HSM.win n2lg_57 4 8 (length n2lg_57)) n2xc_57_5.
Local Strategy expand [n2xc_57_4].
Lemma n2wx57_4 : StartupHSMach.HSM.warm_pair n2xc_57_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_57_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_57 (StartupHSMach.HSM.win n2lg_57 3 8 (length n2lg_57)) n2xc_57_4.
Local Strategy expand [n2xc_57_3].
Lemma n2wx57_3 : StartupHSMach.HSM.warm_pair n2xc_57_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_57_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_57 (StartupHSMach.HSM.win n2lg_57 2 8 (length n2lg_57)) n2xc_57_3.
Local Strategy expand [n2xc_57_2].
Lemma n2wx57_2 : StartupHSMach.HSM.warm_pair n2xc_57_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_57_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_57 (StartupHSMach.HSM.win n2lg_57 1 8 (length n2lg_57)) n2xc_57_2.
Local Strategy expand [n2xc_57_1].
Lemma n2wx57_1 : StartupHSMach.HSM.warm_pair n2xc_57_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_57_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_57 (StartupHSMach.HSM.win n2lg_57 0 8 (length n2lg_57)) n2xc_57_1.
Local Strategy expand [n2xc_57_0].
Lemma n2wx57_0 : StartupHSMach.HSM.warm_pair n2xc_57_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2xE57 : AxSymExec3B.AX2B.mk_stxs n2bc_57 n2lg_57 AxSymExec3B.AX2B.nt_empty = n2xc_57_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win n2bc_57 n2lg_57 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition n2sc_57 := StartupHSMach.HSM.cl_scan n2bc_57 n2fs_57 n2xc_57_0.
Local Strategy expand [n2sc_57].
Lemma n2ws57 : StartupHSMach.HSM.warm_pair n2sc_57 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2gl_57 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_57)) (fst n2xc_57_0).
Local Strategy expand [n2gl_57].
Lemma n2wl57 : AsanStartupCertN2k.N2K.warm_pt n2gl_57 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_57_0 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_57 (fst n2xc_57_0) n2gl_57 (StartupHSMach.HSM.win (s_know n2fs_57) 0 32 (length (s_know n2fs_57))) (StartupHSMach.HSM.win (fst (fst n2sc_57)) 0 32 (length (s_know n2fs_57))).
Local Strategy expand [n2en_57_0].
Lemma n2we57_0 : StartupHSMach.HSM.warm_list n2en_57_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_57_1 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_57 (fst n2xc_57_0) n2gl_57 (StartupHSMach.HSM.win (s_know n2fs_57) 1 32 (length (s_know n2fs_57))) (StartupHSMach.HSM.win (fst (fst n2sc_57)) 1 32 (length (s_know n2fs_57))).
Local Strategy expand [n2en_57_1].
Lemma n2we57_1 : StartupHSMach.HSM.warm_list n2en_57_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_57_2 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_57 (fst n2xc_57_0) n2gl_57 (StartupHSMach.HSM.win (s_know n2fs_57) 2 32 (length (s_know n2fs_57))) (StartupHSMach.HSM.win (fst (fst n2sc_57)) 2 32 (length (s_know n2fs_57))).
Local Strategy expand [n2en_57_2].
Lemma n2we57_2 : StartupHSMach.HSM.warm_list n2en_57_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_57_3 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_57 (fst n2xc_57_0) n2gl_57 (StartupHSMach.HSM.win (s_know n2fs_57) 3 32 (length (s_know n2fs_57))) (StartupHSMach.HSM.win (fst (fst n2sc_57)) 3 32 (length (s_know n2fs_57))).
Local Strategy expand [n2en_57_3].
Lemma n2we57_3 : StartupHSMach.HSM.warm_list n2en_57_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_57_4 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_57 (fst n2xc_57_0) n2gl_57 (StartupHSMach.HSM.win (s_know n2fs_57) 4 32 (length (s_know n2fs_57))) (StartupHSMach.HSM.win (fst (fst n2sc_57)) 4 32 (length (s_know n2fs_57))).
Local Strategy expand [n2en_57_4].
Lemma n2we57_4 : StartupHSMach.HSM.warm_list n2en_57_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_57_5 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_57 (fst n2xc_57_0) n2gl_57 (StartupHSMach.HSM.win (s_know n2fs_57) 5 32 (length (s_know n2fs_57))) (StartupHSMach.HSM.win (fst (fst n2sc_57)) 5 32 (length (s_know n2fs_57))).
Local Strategy expand [n2en_57_5].
Lemma n2we57_5 : StartupHSMach.HSM.warm_list n2en_57_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_57_6 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_57 (fst n2xc_57_0) n2gl_57 (StartupHSMach.HSM.win (s_know n2fs_57) 6 32 (length (s_know n2fs_57))) (StartupHSMach.HSM.win (fst (fst n2sc_57)) 6 32 (length (s_know n2fs_57))).
Local Strategy expand [n2en_57_6].
Lemma n2we57_6 : StartupHSMach.HSM.warm_list n2en_57_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_57_7 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_57 (fst n2xc_57_0) n2gl_57 (StartupHSMach.HSM.win (s_know n2fs_57) 7 32 (length (s_know n2fs_57))) (StartupHSMach.HSM.win (fst (fst n2sc_57)) 7 32 (length (s_know n2fs_57))).
Local Strategy expand [n2en_57_7].
Lemma n2we57_7 : StartupHSMach.HSM.warm_list n2en_57_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_57_8 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_57 (fst n2xc_57_0) n2gl_57 (StartupHSMach.HSM.win (s_know n2fs_57) 8 32 (length (s_know n2fs_57))) (StartupHSMach.HSM.win (fst (fst n2sc_57)) 8 32 (length (s_know n2fs_57))).
Local Strategy expand [n2en_57_8].
Lemma n2we57_8 : StartupHSMach.HSM.warm_list n2en_57_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_57_9 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_57 (fst n2xc_57_0) n2gl_57 (StartupHSMach.HSM.win (s_know n2fs_57) 9 32 (length (s_know n2fs_57))) (StartupHSMach.HSM.win (fst (fst n2sc_57)) 9 32 (length (s_know n2fs_57))).
Local Strategy expand [n2en_57_9].
Lemma n2we57_9 : StartupHSMach.HSM.warm_list n2en_57_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_57_10 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_57 (fst n2xc_57_0) n2gl_57 (StartupHSMach.HSM.win (s_know n2fs_57) 10 32 (length (s_know n2fs_57))) (StartupHSMach.HSM.win (fst (fst n2sc_57)) 10 32 (length (s_know n2fs_57))).
Local Strategy expand [n2en_57_10].
Lemma n2we57_10 : StartupHSMach.HSM.warm_list n2en_57_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_57_11 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_57 (fst n2xc_57_0) n2gl_57 (StartupHSMach.HSM.win (s_know n2fs_57) 11 32 (length (s_know n2fs_57))) (StartupHSMach.HSM.win (fst (fst n2sc_57)) 11 32 (length (s_know n2fs_57))).
Local Strategy expand [n2en_57_11].
Lemma n2we57_11 : StartupHSMach.HSM.warm_list n2en_57_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_57_12 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_57 (fst n2xc_57_0) n2gl_57 (StartupHSMach.HSM.win (s_know n2fs_57) 12 32 (length (s_know n2fs_57))) (StartupHSMach.HSM.win (fst (fst n2sc_57)) 12 32 (length (s_know n2fs_57))).
Local Strategy expand [n2en_57_12].
Lemma n2we57_12 : StartupHSMach.HSM.warm_list n2en_57_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_57_13 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_57 (fst n2xc_57_0) n2gl_57 (StartupHSMach.HSM.win (s_know n2fs_57) 13 32 (length (s_know n2fs_57))) (StartupHSMach.HSM.win (fst (fst n2sc_57)) 13 32 (length (s_know n2fs_57))).
Local Strategy expand [n2en_57_13].
Lemma n2we57_13 : StartupHSMach.HSM.warm_list n2en_57_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_57_14 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_57 (fst n2xc_57_0) n2gl_57 (StartupHSMach.HSM.win (s_know n2fs_57) 14 32 (length (s_know n2fs_57))) (StartupHSMach.HSM.win (fst (fst n2sc_57)) 14 32 (length (s_know n2fs_57))).
Local Strategy expand [n2en_57_14].
Lemma n2we57_14 : StartupHSMach.HSM.warm_list n2en_57_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_57_15 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_57 (fst n2xc_57_0) n2gl_57 (StartupHSMach.HSM.win (s_know n2fs_57) 15 32 (length (s_know n2fs_57))) (StartupHSMach.HSM.win (fst (fst n2sc_57)) 15 32 (length (s_know n2fs_57))).
Local Strategy expand [n2en_57_15].
Lemma n2we57_15 : StartupHSMach.HSM.warm_list n2en_57_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_57_16 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_57 (fst n2xc_57_0) n2gl_57 (StartupHSMach.HSM.win (s_know n2fs_57) 16 32 (length (s_know n2fs_57))) (StartupHSMach.HSM.win (fst (fst n2sc_57)) 16 32 (length (s_know n2fs_57))).
Local Strategy expand [n2en_57_16].
Lemma n2we57_16 : StartupHSMach.HSM.warm_list n2en_57_16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_57_17 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_57 (fst n2xc_57_0) n2gl_57 (StartupHSMach.HSM.win (s_know n2fs_57) 17 32 (length (s_know n2fs_57))) (StartupHSMach.HSM.win (fst (fst n2sc_57)) 17 32 (length (s_know n2fs_57))).
Local Strategy expand [n2en_57_17].
Lemma n2we57_17 : StartupHSMach.HSM.warm_list n2en_57_17 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_57_18 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_57 (fst n2xc_57_0) n2gl_57 (StartupHSMach.HSM.win (s_know n2fs_57) 18 32 (length (s_know n2fs_57))) (StartupHSMach.HSM.win (fst (fst n2sc_57)) 18 32 (length (s_know n2fs_57))).
Local Strategy expand [n2en_57_18].
Lemma n2we57_18 : StartupHSMach.HSM.warm_list n2en_57_18 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_57_19 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_57 (fst n2xc_57_0) n2gl_57 (StartupHSMach.HSM.win (s_know n2fs_57) 19 32 (length (s_know n2fs_57))) (StartupHSMach.HSM.win (fst (fst n2sc_57)) 19 32 (length (s_know n2fs_57))).
Local Strategy expand [n2en_57_19].
Lemma n2we57_19 : StartupHSMach.HSM.warm_list n2en_57_19 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_57_20 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_57 (fst n2xc_57_0) n2gl_57 (StartupHSMach.HSM.win (s_know n2fs_57) 20 32 (length (s_know n2fs_57))) (StartupHSMach.HSM.win (fst (fst n2sc_57)) 20 32 (length (s_know n2fs_57))).
Local Strategy expand [n2en_57_20].
Lemma n2we57_20 : StartupHSMach.HSM.warm_list n2en_57_20 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_57_21 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_57 (fst n2xc_57_0) n2gl_57 (StartupHSMach.HSM.win (s_know n2fs_57) 21 32 (length (s_know n2fs_57))) (StartupHSMach.HSM.win (fst (fst n2sc_57)) 21 32 (length (s_know n2fs_57))).
Local Strategy expand [n2en_57_21].
Lemma n2we57_21 : StartupHSMach.HSM.warm_list n2en_57_21 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_57_22 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_57 (fst n2xc_57_0) n2gl_57 (StartupHSMach.HSM.win (s_know n2fs_57) 22 32 (length (s_know n2fs_57))) (StartupHSMach.HSM.win (fst (fst n2sc_57)) 22 32 (length (s_know n2fs_57))).
Local Strategy expand [n2en_57_22].
Lemma n2we57_22 : StartupHSMach.HSM.warm_list n2en_57_22 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_57_23 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_57 (fst n2xc_57_0) n2gl_57 (StartupHSMach.HSM.win (s_know n2fs_57) 23 32 (length (s_know n2fs_57))) (StartupHSMach.HSM.win (fst (fst n2sc_57)) 23 32 (length (s_know n2fs_57))).
Local Strategy expand [n2en_57_23].
Lemma n2we57_23 : StartupHSMach.HSM.warm_list n2en_57_23 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_57_24 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_57 (fst n2xc_57_0) n2gl_57 (StartupHSMach.HSM.win (s_know n2fs_57) 24 32 (length (s_know n2fs_57))) (StartupHSMach.HSM.win (fst (fst n2sc_57)) 24 32 (length (s_know n2fs_57))).
Local Strategy expand [n2en_57_24].
Lemma n2we57_24 : StartupHSMach.HSM.warm_list n2en_57_24 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_57_25 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_57 (fst n2xc_57_0) n2gl_57 (StartupHSMach.HSM.win (s_know n2fs_57) 25 32 (length (s_know n2fs_57))) (StartupHSMach.HSM.win (fst (fst n2sc_57)) 25 32 (length (s_know n2fs_57))).
Local Strategy expand [n2en_57_25].
Lemma n2we57_25 : StartupHSMach.HSM.warm_list n2en_57_25 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_57_26 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_57 (fst n2xc_57_0) n2gl_57 (StartupHSMach.HSM.win (s_know n2fs_57) 26 32 (length (s_know n2fs_57))) (StartupHSMach.HSM.win (fst (fst n2sc_57)) 26 32 (length (s_know n2fs_57))).
Local Strategy expand [n2en_57_26].
Lemma n2we57_26 : StartupHSMach.HSM.warm_list n2en_57_26 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_57_27 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_57 (fst n2xc_57_0) n2gl_57 (StartupHSMach.HSM.win (s_know n2fs_57) 27 32 (length (s_know n2fs_57))) (StartupHSMach.HSM.win (fst (fst n2sc_57)) 27 32 (length (s_know n2fs_57))).
Local Strategy expand [n2en_57_27].
Lemma n2we57_27 : StartupHSMach.HSM.warm_list n2en_57_27 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_57_28 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_57 (fst n2xc_57_0) n2gl_57 (StartupHSMach.HSM.win (s_know n2fs_57) 28 32 (length (s_know n2fs_57))) (StartupHSMach.HSM.win (fst (fst n2sc_57)) 28 32 (length (s_know n2fs_57))).
Local Strategy expand [n2en_57_28].
Lemma n2we57_28 : StartupHSMach.HSM.warm_list n2en_57_28 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_57_29 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_57 (fst n2xc_57_0) n2gl_57 (StartupHSMach.HSM.win (s_know n2fs_57) 29 32 (length (s_know n2fs_57))) (StartupHSMach.HSM.win (fst (fst n2sc_57)) 29 32 (length (s_know n2fs_57))).
Local Strategy expand [n2en_57_29].
Lemma n2we57_29 : StartupHSMach.HSM.warm_list n2en_57_29 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_57_30 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_57 (fst n2xc_57_0) n2gl_57 (StartupHSMach.HSM.win (s_know n2fs_57) 30 32 (length (s_know n2fs_57))) (StartupHSMach.HSM.win (fst (fst n2sc_57)) 30 32 (length (s_know n2fs_57))).
Local Strategy expand [n2en_57_30].
Lemma n2we57_30 : StartupHSMach.HSM.warm_list n2en_57_30 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_57_31 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_57 (fst n2xc_57_0) n2gl_57 (StartupHSMach.HSM.win (s_know n2fs_57) 31 32 (length (s_know n2fs_57))) (StartupHSMach.HSM.win (fst (fst n2sc_57)) 31 32 (length (s_know n2fs_57))).
Local Strategy expand [n2en_57_31].
Lemma n2we57_31 : StartupHSMach.HSM.warm_list n2en_57_31 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_57 : list kentry := concat [n2en_57_0; n2en_57_1; n2en_57_2; n2en_57_3; n2en_57_4; n2en_57_5; n2en_57_6; n2en_57_7; n2en_57_8; n2en_57_9; n2en_57_10; n2en_57_11; n2en_57_12; n2en_57_13; n2en_57_14; n2en_57_15; n2en_57_16; n2en_57_17; n2en_57_18; n2en_57_19; n2en_57_20; n2en_57_21; n2en_57_22; n2en_57_23; n2en_57_24; n2en_57_25; n2en_57_26; n2en_57_27; n2en_57_28; n2en_57_29; n2en_57_30; n2en_57_31].
Local Strategy expand [n2en_57].
Lemma n2eE57 : AxSymExec3B.AX2B.entriesG n2bc_57 (fst n2xc_57_0) n2gl_57 (s_know n2fs_57) (fst (fst n2sc_57)) = n2en_57.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win n2bc_57 (fst n2xc_57_0) n2gl_57 (s_know n2fs_57) (fst (fst n2sc_57)) 32 eq_refl). reflexivity. Qed.
Definition n2st_57 : acs := StartupHSMach.HSM.cl_mk NX0 n2st_56 n2fs_57 (StartupHSMach.HSM.cl_kn n2fs_57 n2lg_57 (StartupHSMach.HSM.cl_sp n2bc_57 n2xc_57_0) n2en_57).
Local Strategy expand [n2st_57].
Lemma n2wt57 : StartupHSMach.HSM.warm_acs n2st_57 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2q_57 : plan := StartupHSMach.HSM.rest 1 n2q_56.
Local Strategy expand [n2q_57].
Lemma n2gE57 : StartupHSMach.HSM.cl_log n2fs_57 = n2lg_57.
Proof. exact eq_refl. Qed.
Lemma n2xF57 : StartupHSMach.HSM.cl_stx n2bc_57 n2lg_57 = n2xc_57_0.
Proof. exact n2xE57. Qed.
Lemma n2sE57 : StartupHSMach.HSM.cl_scan n2bc_57 n2fs_57 n2xc_57_0 = n2sc_57.
Proof. exact eq_refl. Qed.
Lemma n2lE57 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_57)) (fst n2xc_57_0) = n2gl_57.
Proof. exact eq_refl. Qed.
Lemma n2eF57 : StartupHSMach.HSM.cl_en n2bc_57 n2fs_57 n2xc_57_0 (StartupHSMach.HSM.cl_scan n2bc_57 n2fs_57 n2xc_57_0) = n2en_57.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite n2sE57. rewrite n2lE57. exact n2eE57. Qed.
Lemma n2cc57 : StartupHSRunCut.RCUT.rcut_close NX0 n2bc_57 n2st_56 n2fs_57 = Some n2st_57.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts NX0 n2bc_57 n2st_56 n2fs_57). rewrite n2gE57. rewrite n2xF57. rewrite n2eF57. exact eq_refl. Qed.
Lemma n2ra57 : StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_57 n2kx_57 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_56 ++ STOPS ASAN) (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat (StartupHSRunCut.RCUT.rcut_start n2st_56) = n2l_57_7.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_57_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_57_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_57_3; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_57_4; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_57_5; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_57_6; reflexivity|]. unfold n2l_57_7; reflexivity. Qed.
Lemma n2bk57 : StartupHSRunCut.RCUT.rcut_bc n2st_56 = n2bc_57.
Proof. unfold n2bc_57. reflexivity. Qed.
Lemma n2kk57 : StartupHSRunCut.RCUT.rcut_kx n2st_56 = n2kx_57.
Proof. unfold n2kx_57. reflexivity. Qed.
Lemma n2qr57 : n2q_56 = PRun (AsanStartupCertNCm.NCM.pr_stops n2q_56) (AsanStartupCertNCm.NCM.pr_k n2q_56).
Proof. vm_cast_no_check (@eq_refl plan n2q_56). Qed.
Lemma n2fk57 : fresh_ok NX0 n2st_56 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2lq57 : Nat.leb (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e57 : CK 2944 n2st_56 n2q_56 = CK 2943 n2st_57 n2q_57.
Proof. pose proof n2cc57 as H0. unfold n2fs_57 in H0. refine (eq_trans (f_equal (fun p => CK 2944 n2st_56 p) n2qr57) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2943 n2st_56 (AsanStartupCertNCm.NCM.pr_stops n2q_56) (AsanStartupCertNCm.NCM.pr_k n2q_56) (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat n2bc_57 n2kx_57 n2l_57_7 n2st_57 n2bk57 n2kk57 n2fk57 n2lq57 n2ra57 H0) as H. change (AsanStartupCertNCm.NCM.pr_k n2q_56) with n2q_57 in H. exact H. Qed.
Definition n2r_58 : cres := CK 2943 n2st_57 (StartupHSMach.HSM.cutl HZ 1 n2q_57).
Local Strategy expand [n2r_58].
Definition n2st_58 : acs := StartupHSMach.HSM.hole_st n2r_58 n2st_57.
Local Strategy expand [n2st_58].
Definition n2q_58 : plan := StartupHSMach.HSM.rest 1 n2q_57.
Local Strategy expand [n2q_58].
Lemma n2pc58 : n2r_58 = CErr 4 (PHandoff HZ) n2st_58.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_58)). Qed.
Lemma n2ln58 : StartupHSMach.HSM.lin 1 n2q_57 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e58 : CK 2943 n2st_57 n2q_57 = CK 2942 n2st_58 n2q_58.
Proof. pose proof n2pc58 as H0. unfold n2r_58 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2942 2943 None n2st_57 n2q_57 n2st_58 hz2 n2ln58 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_57) with n2q_58 in H. exact H. Qed.
Definition n2r_59 : cres := CK 2942 n2st_58 (StartupHSMach.HSM.cutl HZ 1 n2q_58).
Local Strategy expand [n2r_59].
Definition n2st_59 : acs := StartupHSMach.HSM.hole_st n2r_59 n2st_58.
Local Strategy expand [n2st_59].
Definition n2q_59 : plan := StartupHSMach.HSM.rest 1 n2q_58.
Local Strategy expand [n2q_59].
Lemma n2pc59 : n2r_59 = CErr 4 (PHandoff HZ) n2st_59.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_59)). Qed.
Lemma n2ln59 : StartupHSMach.HSM.lin 1 n2q_58 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e59 : CK 2942 n2st_58 n2q_58 = CK 2941 n2st_59 n2q_59.
Proof. pose proof n2pc59 as H0. unfold n2r_59 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2941 2942 None n2st_58 n2q_58 n2st_59 hz2 n2ln59 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_58) with n2q_59 in H. exact H. Qed.
Definition n2r_60 : cres := CK 2941 n2st_59 (StartupHSMach.HSM.cutl HZ 1 n2q_59).
Local Strategy expand [n2r_60].
Definition n2st_60 : acs := StartupHSMach.HSM.hole_st n2r_60 n2st_59.
Local Strategy expand [n2st_60].
Definition n2q_60 : plan := StartupHSMach.HSM.rest 1 n2q_59.
Local Strategy expand [n2q_60].
Lemma n2pc60 : n2r_60 = CErr 4 (PHandoff HZ) n2st_60.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_60)). Qed.
Lemma n2ln60 : StartupHSMach.HSM.lin 1 n2q_59 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e60 : CK 2941 n2st_59 n2q_59 = CK 2940 n2st_60 n2q_60.
Proof. pose proof n2pc60 as H0. unfold n2r_60 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2940 2941 None n2st_59 n2q_59 n2st_60 hz2 n2ln60 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_59) with n2q_60 in H. exact H. Qed.
Definition n2r_61 : cres := CK 2940 n2st_60 (StartupHSMach.HSM.cutl HZ 1 n2q_60).
Local Strategy expand [n2r_61].
Definition n2st_61 : acs := StartupHSMach.HSM.hole_st n2r_61 n2st_60.
Local Strategy expand [n2st_61].
Definition n2q_61 : plan := StartupHSMach.HSM.rest 1 n2q_60.
Local Strategy expand [n2q_61].
Lemma n2pc61 : n2r_61 = CErr 4 (PHandoff HZ) n2st_61.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_61)). Qed.
Lemma n2ln61 : StartupHSMach.HSM.lin 1 n2q_60 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e61 : CK 2940 n2st_60 n2q_60 = CK 2939 n2st_61 n2q_61.
Proof. pose proof n2pc61 as H0. unfold n2r_61 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2939 2940 None n2st_60 n2q_60 n2st_61 hz2 n2ln61 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_60) with n2q_61 in H. exact H. Qed.
Definition n2r_62 : cres := CK 2939 n2st_61 (StartupHSMach.HSM.cutl HZ 1 n2q_61).
Local Strategy expand [n2r_62].
Definition n2st_62 : acs := StartupHSMach.HSM.hole_st n2r_62 n2st_61.
Local Strategy expand [n2st_62].
Definition n2q_62 : plan := StartupHSMach.HSM.rest 1 n2q_61.
Local Strategy expand [n2q_62].
Lemma n2pc62 : n2r_62 = CErr 4 (PHandoff HZ) n2st_62.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_62)). Qed.
Lemma n2ln62 : StartupHSMach.HSM.lin 1 n2q_61 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e62 : CK 2939 n2st_61 n2q_61 = CK 2938 n2st_62 n2q_62.
Proof. pose proof n2pc62 as H0. unfold n2r_62 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2938 2939 None n2st_61 n2q_61 n2st_62 hz2 n2ln62 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_61) with n2q_62 in H. exact H. Qed.
Definition n2r_63 : cres := CK 2938 n2st_62 (StartupHSMach.HSM.cutl HZ 1 n2q_62).
Local Strategy expand [n2r_63].
Definition n2st_63 : acs := StartupHSMach.HSM.hole_st n2r_63 n2st_62.
Local Strategy expand [n2st_63].
Definition n2q_63 : plan := StartupHSMach.HSM.rest 1 n2q_62.
Local Strategy expand [n2q_63].
Lemma n2pc63 : n2r_63 = CErr 4 (PHandoff HZ) n2st_63.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_63)). Qed.
Lemma n2ln63 : StartupHSMach.HSM.lin 1 n2q_62 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e63 : CK 2938 n2st_62 n2q_62 = CK 2937 n2st_63 n2q_63.
Proof. pose proof n2pc63 as H0. unfold n2r_63 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2937 2938 None n2st_62 n2q_62 n2st_63 hz2 n2ln63 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_62) with n2q_63 in H. exact H. Qed.
Lemma n2dq64 : n2q_63 = PDropRange (StartupHSMach.HSM.dr_b n2q_63) (StartupHSMach.HSM.dr_n n2q_63) (StartupHSMach.HSM.rest 1 n2q_63).
Proof. vm_cast_no_check (@eq_refl plan n2q_63). Qed.
Definition n2dsp_64 : sprep := StartupHSMach.HSM.dr_sp n2st_63 n2q_63.
Local Strategy expand [n2dsp_64].
Lemma n2dw64 : StartupHSMach.HSM.warm_sp n2dsp_64 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2dp_64_0 : list kentry := StartupHSMach.HSM.dr_part n2st_63 n2q_63 n2dsp_64 0 4.
Local Strategy expand [n2dp_64_0].
Lemma n2dv64_0 : StartupHSMach.HSM.warm_list n2dp_64_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2dp_64_1 : list kentry := StartupHSMach.HSM.dr_part n2st_63 n2q_63 n2dsp_64 1 4.
Local Strategy expand [n2dp_64_1].
Lemma n2dv64_1 : StartupHSMach.HSM.warm_list n2dp_64_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2dp_64_2 : list kentry := StartupHSMach.HSM.dr_part n2st_63 n2q_63 n2dsp_64 2 4.
Local Strategy expand [n2dp_64_2].
Lemma n2dv64_2 : StartupHSMach.HSM.warm_list n2dp_64_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2dp_64_3 : list kentry := StartupHSMach.HSM.dr_part n2st_63 n2q_63 n2dsp_64 3 4.
Local Strategy expand [n2dp_64_3].
Lemma n2dv64_3 : StartupHSMach.HSM.warm_list n2dp_64_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2st_64 : acs := StartupHSMach.HSM.dr_fin n2st_63 [n2dp_64_0; n2dp_64_1; n2dp_64_2; n2dp_64_3].
Local Strategy expand [n2st_64].
Lemma n2dt64 : StartupHSMach.HSM.warm_acs n2st_64 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2q_64 : plan := StartupHSMach.HSM.rest 1 n2q_63.
Local Strategy expand [n2q_64].
Lemma n2dE64 : node_droprange n2st_63 (StartupHSMach.HSM.dr_b n2q_63) (StartupHSMach.HSM.dr_n n2q_63) = n2st_64.
Proof. rewrite (AsanStartupCertNAk.NAK.drop_ok n2st_63 n2q_63 (StartupHSMach.HSM.dr_b n2q_63) (StartupHSMach.HSM.dr_n n2q_63) (StartupHSMach.HSM.rest 1 n2q_63) 4 n2dq64 eq_refl). exact eq_refl. Qed.
Lemma n2e64 : CK 2937 n2st_63 n2q_63 = CK 2936 n2st_64 n2q_64.
Proof. refine (eq_trans (f_equal (fun p => CK 2937 n2st_63 p) n2dq64) _). refine (eq_trans (AsanStartupCertNAk.NAK.check_drop ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2936 n2st_63 (StartupHSMach.HSM.dr_b n2q_63) (StartupHSMach.HSM.dr_n n2q_63) (StartupHSMach.HSM.rest 1 n2q_63)) _). rewrite n2dE64. exact eq_refl. Qed.
Lemma n2hq1 : n2q_64 = PHandoff (StartupHSMach.HSM.leaf_h n2q_64).
Proof. vm_cast_no_check (@eq_refl plan n2q_64). Qed.
Definition n2ch_1 : acs := StartupHSMach.HSM.opt_st (HSr (StartupHSMach.HSM.leaf_h n2q_64)) n2st_64.
Local Strategy expand [n2ch_1].
Lemma n2hh1 : HSr (StartupHSMach.HSM.leaf_h n2q_64) = Some n2ch_1.
Proof. vm_cast_no_check (@eq_refl (option acs) (Some n2ch_1)). Qed.
Lemma n2hp1 : StartupHSMach.HSM.ent_pre n2st_64 (Some n2ch_1) = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw1_0 : StartupHSMach.HSM.ent_win n2st_64 (Some n2ch_1) 0 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw1_1 : StartupHSMach.HSM.ent_win n2st_64 (Some n2ch_1) 1 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw1_2 : StartupHSMach.HSM.ent_win n2st_64 (Some n2ch_1) 2 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw1_3 : StartupHSMach.HSM.ent_win n2st_64 (Some n2ch_1) 3 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw1_4 : StartupHSMach.HSM.ent_win n2st_64 (Some n2ch_1) 4 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw1_5 : StartupHSMach.HSM.ent_win n2st_64 (Some n2ch_1) 5 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw1_6 : StartupHSMach.HSM.ent_win n2st_64 (Some n2ch_1) 6 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw1_7 : StartupHSMach.HSM.ent_win n2st_64 (Some n2ch_1) 7 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw1_8 : StartupHSMach.HSM.ent_win n2st_64 (Some n2ch_1) 8 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw1_9 : StartupHSMach.HSM.ent_win n2st_64 (Some n2ch_1) 9 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw1_10 : StartupHSMach.HSM.ent_win n2st_64 (Some n2ch_1) 10 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw1_11 : StartupHSMach.HSM.ent_win n2st_64 (Some n2ch_1) 11 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw1_12 : StartupHSMach.HSM.ent_win n2st_64 (Some n2ch_1) 12 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw1_13 : StartupHSMach.HSM.ent_win n2st_64 (Some n2ch_1) 13 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw1_14 : StartupHSMach.HSM.ent_win n2st_64 (Some n2ch_1) 14 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw1_15 : StartupHSMach.HSM.ent_win n2st_64 (Some n2ch_1) 15 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2ha1 : forallb (fun b => b) (map (fun i => StartupHSMach.HSM.ent_win n2st_64 (Some n2ch_1) i 16) (seq 0 16)) = true.
Proof. cbn [seq map forallb]. rewrite n2hw1_0, n2hw1_1, n2hw1_2, n2hw1_3, n2hw1_4, n2hw1_5, n2hw1_6, n2hw1_7, n2hw1_8, n2hw1_9, n2hw1_10, n2hw1_11, n2hw1_12, n2hw1_13, n2hw1_14, n2hw1_15. reflexivity. Qed.
Lemma n2lf1 : CK 2936 n2st_64 n2q_64 = COk (AsanStartupCertNCm.NCM.lf_sh n2q_64).
Proof. refine (eq_trans (f_equal (fun p => CK 2936 n2st_64 p) n2hq1) _). refine (eq_trans (AsanStartupCertN2k.N2K.leaf_ok ASEGS ITv ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2935 n2st_64 (StartupHSMach.HSM.leaf_h n2q_64) n2ch_1 16 eq_refl n2hh1 n2hp1 n2ha1) _). vm_cast_no_check (@eq_refl cres (COk (AsanStartupCertNCm.NCM.lf_sh n2q_64))). Qed.
Lemma n2pt_T : CK 3000 n2st_0 n2q_0 = COk (AsanStartupCertNCm.NCM.lf_sh n2q_64).
Proof. exact (eq_trans n2e1 (eq_trans n2e2 (eq_trans n2e3 (eq_trans n2e4 (eq_trans n2e5 (eq_trans n2e6 (eq_trans n2e7 (eq_trans n2e8 (eq_trans n2e9 (eq_trans n2e10 (eq_trans n2e11 (eq_trans n2e12 (eq_trans n2e13 (eq_trans n2e14 (eq_trans n2e15 (eq_trans n2e16 (eq_trans n2e17 (eq_trans n2e18 (eq_trans n2e19 (eq_trans n2e20 (eq_trans n2e21 (eq_trans n2e22 (eq_trans n2e23 (eq_trans n2e24 (eq_trans n2e25 (eq_trans n2e26 (eq_trans n2e27 (eq_trans n2e28 (eq_trans n2e29 (eq_trans n2e30 (eq_trans n2e31 (eq_trans n2e32 (eq_trans n2e33 (eq_trans n2e34 (eq_trans n2e35 (eq_trans n2e36 (eq_trans n2e37 (eq_trans n2e38 (eq_trans n2e39 (eq_trans n2e40 (eq_trans n2e41 (eq_trans n2e42 (eq_trans n2e43 (eq_trans n2e44 (eq_trans n2e45 (eq_trans n2e46 (eq_trans n2e47 (eq_trans n2e48 (eq_trans n2e49 (eq_trans n2e50 (eq_trans n2e51 (eq_trans n2e52 (eq_trans n2e53 (eq_trans n2e54 (eq_trans n2e55 (eq_trans n2e56 (eq_trans n2e57 (eq_trans n2e58 (eq_trans n2e59 (eq_trans n2e60 (eq_trans n2e61 (eq_trans n2e62 (eq_trans n2e63 (eq_trans n2e64 n2lf1)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))). Qed.
Definition n2sh_f : shape := (AsanStartupCertNCm.NCM.lf_sh n2q_64).
Local Strategy expand [n2sh_f].
Lemma n2certT_f : check ASEGS AHS.IT0n ASAN NX0 LIMIT_T (XNS ASEGS ASAN NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0
  (AHC.HSA false) 0 400048 3000 None (asan_init false) startup_plan = COk n2sh_f.
Proof.
  rewrite <- StartupHSTabs.HST.IT0v_eq. change (asan_init false) with n2st_0. change startup_plan with n2q_0.
  fold StartupHSMach.HSM.BFUEL. exact n2pt_T.
Qed.
