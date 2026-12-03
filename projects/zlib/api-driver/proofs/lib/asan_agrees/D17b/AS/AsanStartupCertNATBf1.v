(* SPDX-License-Identifier: MIT *)
(* Part 1 of 1 of the target-limit twin (LIMIT_T, XNS, the empty extra / block tables) of the start-up run of stage B on the ASan image for CONFIG_RSEQ = false (startup_plan_segA), checked in the kernel piece by
   piece: every piece state is a plain Definition and every piece lemma is about the piece's own constant, so each
   piece is computed once; the pieces are joined by StartupHSMach.cut_step / check_split_*,
   AsanStartupCertNCm.split_both_c, StartupHSRunCut.rcut_prun_step, AsanStartupCertN2k.leaf_ok and the
   AsanStartupCertNAk steps (PDropRange, PCase2, PBrk2). A state that the next part needs is read back once into a
   literal, with its equation. The table StartupHSTabs.HST.ITBv is forced part by part. The last part joins the paths: n2certT_f is the target-limit check statement with the computed shape n2sh_f. *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AS Require AxSymExec3B.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require Import AsanPlanCore AsanPlan AsanPlanImages AsanNodesWJoin StartupPlanAsan AsanHoleStates AsanHSChains AsanLimitT.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require AsanStartup StartupHSMach StartupHSTabs StartupHSRunCut AsanStartupCertNCm AsanStartupCertN2k AsanStartupCertNAk.
Import ListNotations. Import AX2. Import AP. Import AHS.
Open Scope Z_scope.

Local Notation HZ := StartupHSMach.HSM.HZ.
Local Notation ITv := StartupHSTabs.HST.ITBv.
Local Notation HSr := (AHC.HSB false).
(* chk's step budget (AsanHoleStates.chk's bfuel, a nat count, not an address), StartupHSMach's named constant *)
Local Notation BF := StartupHSMach.HSM.BFUEL.
Local Notation CK F cs p := (check ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF F None cs p).

Definition n2wt_0 : bool := Eval vm_compute in StartupHSMach.HSM.warm StartupHSTabs.HST.TB_1.
Definition n2wt_1 : bool := Eval vm_compute in StartupHSMach.HSM.warm StartupHSTabs.HST.TB_2a.
Definition n2wt_2 : bool := Eval vm_compute in StartupHSMach.HSM.warm StartupHSTabs.HST.TB_2.
Definition n2wt_3 : bool := Eval vm_compute in StartupHSMach.HSM.warm StartupHSTabs.HST.ITBv.
Lemma hz2 : HSr HZ = None.
Proof. vm_cast_no_check (@eq_refl (option acs) None). Qed.

Definition n2st_0 : acs := AHC.stB false.
Local Strategy expand [n2st_0].
Definition n2q_0 : plan := startup_plan_segA.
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
Proof. pose proof n2pc1 as H0. unfold n2r_1 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2999 3000 None n2st_0 n2q_0 n2st_1 hz2 n2ln1 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_0) with n2q_1 in H. exact H. Qed.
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
Proof. pose proof n2pc2 as H0. unfold n2r_2 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2998 2999 None n2st_1 n2q_1 n2st_2 hz2 n2ln2 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1) with n2q_2 in H. exact H. Qed.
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
Proof. pose proof n2pc3 as H0. unfold n2r_3 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2997 2998 None n2st_2 n2q_2 n2st_3 hz2 n2ln3 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_2) with n2q_3 in H. exact H. Qed.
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
Proof. pose proof n2pc4 as H0. unfold n2r_4 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2996 2997 None n2st_3 n2q_3 n2st_4 hz2 n2ln4 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_3) with n2q_4 in H. exact H. Qed.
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
Proof. pose proof n2pc5 as H0. unfold n2r_5 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2995 2996 None n2st_4 n2q_4 n2st_5 hz2 n2ln5 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_4) with n2q_5 in H. exact H. Qed.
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
Proof. pose proof n2pc6 as H0. unfold n2r_6 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2994 2995 None n2st_5 n2q_5 n2st_6 hz2 n2ln6 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_5) with n2q_6 in H. exact H. Qed.
Definition n2W_7_2000 : nat := 2000.
Definition n2bc_7 := StartupHSRunCut.RCUT.rcut_bc n2st_6.
Local Strategy expand [n2bc_7].
Definition n2kx_7 := StartupHSRunCut.RCUT.rcut_kx n2st_6.
Local Strategy expand [n2kx_7].
Definition n2l_7_1 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_7 n2kx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_6 ++ STOPS ASAN) n2W_7_2000 (StartupHSRunCut.RCUT.rcut_start n2st_6).
Local Strategy expand [n2l_7_1].
Lemma n2w7_1 : AsanStartupCertNCm.NCM.warm_rcl n2l_7_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_7_2 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_7 n2kx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_6 ++ STOPS ASAN) n2W_7_2000 n2l_7_1.
Local Strategy expand [n2l_7_2].
Lemma n2w7_2 : AsanStartupCertNCm.NCM.warm_rcl n2l_7_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_7_3 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_7 n2kx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_6 ++ STOPS ASAN) n2W_7_2000 n2l_7_2.
Local Strategy expand [n2l_7_3].
Lemma n2w7_3 : AsanStartupCertNCm.NCM.warm_rcl n2l_7_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_7_4 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_7 n2kx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_6 ++ STOPS ASAN) n2W_7_2000 n2l_7_3.
Local Strategy expand [n2l_7_4].
Lemma n2w7_4 : AsanStartupCertNCm.NCM.warm_rcl n2l_7_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_7_5 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_7 n2kx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_6 ++ STOPS ASAN) n2W_7_2000 n2l_7_4.
Local Strategy expand [n2l_7_5].
Lemma n2w7_5 : AsanStartupCertNCm.NCM.warm_rcl n2l_7_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_7_6 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_7 n2kx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_6 ++ STOPS ASAN) n2W_7_2000 n2l_7_5.
Local Strategy expand [n2l_7_6].
Lemma n2w7_6 : AsanStartupCertNCm.NCM.warm_rcl n2l_7_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_7_7 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_7 n2kx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_6 ++ STOPS ASAN) n2W_7_2000 n2l_7_6.
Local Strategy expand [n2l_7_7].
Lemma n2w7_7 : AsanStartupCertNCm.NCM.warm_rcl n2l_7_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_7_8 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_7 n2kx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_6 ++ STOPS ASAN) n2W_7_2000 n2l_7_7.
Local Strategy expand [n2l_7_8].
Lemma n2w7_8 : AsanStartupCertNCm.NCM.warm_rcl n2l_7_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_7_9 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_7 n2kx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_6 ++ STOPS ASAN) n2W_7_2000 n2l_7_8.
Local Strategy expand [n2l_7_9].
Lemma n2w7_9 : AsanStartupCertNCm.NCM.warm_rcl n2l_7_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_7_10 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_7 n2kx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_6 ++ STOPS ASAN) n2W_7_2000 n2l_7_9.
Local Strategy expand [n2l_7_10].
Lemma n2w7_10 : AsanStartupCertNCm.NCM.warm_rcl n2l_7_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_7_11 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_7 n2kx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_6 ++ STOPS ASAN) n2W_7_2000 n2l_7_10.
Local Strategy expand [n2l_7_11].
Lemma n2w7_11 : AsanStartupCertNCm.NCM.warm_rcl n2l_7_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_7_12 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_7 n2kx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_6 ++ STOPS ASAN) n2W_7_2000 n2l_7_11.
Local Strategy expand [n2l_7_12].
Lemma n2w7_12 : AsanStartupCertNCm.NCM.warm_rcl n2l_7_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_7_13 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_7 n2kx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_6 ++ STOPS ASAN) n2W_7_2000 n2l_7_12.
Local Strategy expand [n2l_7_13].
Lemma n2w7_13 : AsanStartupCertNCm.NCM.warm_rcl n2l_7_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_7_14 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_7 n2kx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_6 ++ STOPS ASAN) n2W_7_2000 n2l_7_13.
Local Strategy expand [n2l_7_14].
Lemma n2w7_14 : AsanStartupCertNCm.NCM.warm_rcl n2l_7_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_7_15 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_7 n2kx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_6 ++ STOPS ASAN) n2W_7_2000 n2l_7_14.
Local Strategy expand [n2l_7_15].
Lemma n2w7_15 : AsanStartupCertNCm.NCM.warm_rcl n2l_7_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_7_16 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_7 n2kx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_6 ++ STOPS ASAN) n2W_7_2000 n2l_7_15.
Local Strategy expand [n2l_7_16].
Lemma n2w7_16 : AsanStartupCertNCm.NCM.warm_rcl n2l_7_16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_7_17 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_7 n2kx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_6 ++ STOPS ASAN) n2W_7_2000 n2l_7_16.
Local Strategy expand [n2l_7_17].
Lemma n2w7_17 : AsanStartupCertNCm.NCM.warm_rcl n2l_7_17 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_7_18 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_7 n2kx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_6 ++ STOPS ASAN) n2W_7_2000 n2l_7_17.
Local Strategy expand [n2l_7_18].
Lemma n2w7_18 : AsanStartupCertNCm.NCM.warm_rcl n2l_7_18 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_7_19 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_7 n2kx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_6 ++ STOPS ASAN) n2W_7_2000 n2l_7_18.
Local Strategy expand [n2l_7_19].
Lemma n2w7_19 : AsanStartupCertNCm.NCM.warm_rcl n2l_7_19 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_7_20 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_7 n2kx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_6 ++ STOPS ASAN) n2W_7_2000 n2l_7_19.
Local Strategy expand [n2l_7_20].
Lemma n2w7_20 : AsanStartupCertNCm.NCM.warm_rcl n2l_7_20 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_7_21 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_7 n2kx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_6 ++ STOPS ASAN) n2W_7_2000 n2l_7_20.
Local Strategy expand [n2l_7_21].
Lemma n2w7_21 : AsanStartupCertNCm.NCM.warm_rcl n2l_7_21 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_7_22 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_7 n2kx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_6 ++ STOPS ASAN) n2W_7_2000 n2l_7_21.
Local Strategy expand [n2l_7_22].
Lemma n2w7_22 : AsanStartupCertNCm.NCM.warm_rcl n2l_7_22 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_7_23 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_7 n2kx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_6 ++ STOPS ASAN) n2W_7_2000 n2l_7_22.
Local Strategy expand [n2l_7_23].
Lemma n2w7_23 : AsanStartupCertNCm.NCM.warm_rcl n2l_7_23 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_7_24 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_7 n2kx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_6 ++ STOPS ASAN) n2W_7_2000 n2l_7_23.
Local Strategy expand [n2l_7_24].
Lemma n2w7_24 : AsanStartupCertNCm.NCM.warm_rcl n2l_7_24 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_7_25 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_7 n2kx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_6 ++ STOPS ASAN) n2W_7_2000 n2l_7_24.
Local Strategy expand [n2l_7_25].
Lemma n2w7_25 : AsanStartupCertNCm.NCM.warm_rcl n2l_7_25 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_7_26 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_7 n2kx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_6 ++ STOPS ASAN) n2W_7_2000 n2l_7_25.
Local Strategy expand [n2l_7_26].
Lemma n2w7_26 : AsanStartupCertNCm.NCM.warm_rcl n2l_7_26 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_7_27 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_7 n2kx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_6 ++ STOPS ASAN) n2W_7_2000 n2l_7_26.
Local Strategy expand [n2l_7_27].
Lemma n2w7_27 : AsanStartupCertNCm.NCM.warm_rcl n2l_7_27 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_7_28 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_7 n2kx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_6 ++ STOPS ASAN) n2W_7_2000 n2l_7_27.
Local Strategy expand [n2l_7_28].
Lemma n2w7_28 : AsanStartupCertNCm.NCM.warm_rcl n2l_7_28 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_7_29 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_7 n2kx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_6 ++ STOPS ASAN) n2W_7_2000 n2l_7_28.
Local Strategy expand [n2l_7_29].
Lemma n2w7_29 : AsanStartupCertNCm.NCM.warm_rcl n2l_7_29 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_7_30 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_7 n2kx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_6 ++ STOPS ASAN) n2W_7_2000 n2l_7_29.
Local Strategy expand [n2l_7_30].
Lemma n2w7_30 : AsanStartupCertNCm.NCM.warm_rcl n2l_7_30 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_7_31 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_7 n2kx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_6 ++ STOPS ASAN) n2W_7_2000 n2l_7_30.
Local Strategy expand [n2l_7_31].
Lemma n2w7_31 : AsanStartupCertNCm.NCM.warm_rcl n2l_7_31 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_7_32 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_7 n2kx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_6 ++ STOPS ASAN) n2W_7_2000 n2l_7_31.
Local Strategy expand [n2l_7_32].
Lemma n2w7_32 : AsanStartupCertNCm.NCM.warm_rcl n2l_7_32 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_7_33 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_7 n2kx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_6 ++ STOPS ASAN) n2W_7_2000 n2l_7_32.
Local Strategy expand [n2l_7_33].
Lemma n2w7_33 : AsanStartupCertNCm.NCM.warm_rcl n2l_7_33 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_7_34 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_7 n2kx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_6 ++ STOPS ASAN) n2W_7_2000 n2l_7_33.
Local Strategy expand [n2l_7_34].
Lemma n2w7_34 : AsanStartupCertNCm.NCM.warm_rcl n2l_7_34 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_7_35 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_7 n2kx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_6 ++ STOPS ASAN) n2W_7_2000 n2l_7_34.
Local Strategy expand [n2l_7_35].
Lemma n2w7_35 : AsanStartupCertNCm.NCM.warm_rcl n2l_7_35 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_7_36 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_7 n2kx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_6 ++ STOPS ASAN) n2W_7_2000 n2l_7_35.
Local Strategy expand [n2l_7_36].
Lemma n2w7_36 : AsanStartupCertNCm.NCM.warm_rcl n2l_7_36 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_7_37 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_7 n2kx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_6 ++ STOPS ASAN) n2W_7_2000 n2l_7_36.
Local Strategy expand [n2l_7_37].
Lemma n2w7_37 : AsanStartupCertNCm.NCM.warm_rcl n2l_7_37 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_7_38 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_7 n2kx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_6 ++ STOPS ASAN) n2W_7_2000 n2l_7_37.
Local Strategy expand [n2l_7_38].
Lemma n2w7_38 : AsanStartupCertNCm.NCM.warm_rcl n2l_7_38 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_7_39 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_7 n2kx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_6 ++ STOPS ASAN) n2W_7_2000 n2l_7_38.
Local Strategy expand [n2l_7_39].
Lemma n2w7_39 : AsanStartupCertNCm.NCM.warm_rcl n2l_7_39 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_7_40 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_7 n2kx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_6 ++ STOPS ASAN) n2W_7_2000 n2l_7_39.
Local Strategy expand [n2l_7_40].
Lemma n2w7_40 : AsanStartupCertNCm.NCM.warm_rcl n2l_7_40 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_7_41 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_7 n2kx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_6 ++ STOPS ASAN) n2W_7_2000 n2l_7_40.
Local Strategy expand [n2l_7_41].
Lemma n2w7_41 : AsanStartupCertNCm.NCM.warm_rcl n2l_7_41 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_7_42 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_7 n2kx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_6 ++ STOPS ASAN) n2W_7_2000 n2l_7_41.
Local Strategy expand [n2l_7_42].
Lemma n2w7_42 : AsanStartupCertNCm.NCM.warm_rcl n2l_7_42 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_7_43 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_7 n2kx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_6 ++ STOPS ASAN) n2W_7_2000 n2l_7_42.
Local Strategy expand [n2l_7_43].
Lemma n2w7_43 : AsanStartupCertNCm.NCM.warm_rcl n2l_7_43 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_7_44 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_7 n2kx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_6 ++ STOPS ASAN) n2W_7_2000 n2l_7_43.
Local Strategy expand [n2l_7_44].
Lemma n2w7_44 : AsanStartupCertNCm.NCM.warm_rcl n2l_7_44 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_7_45 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_7 n2kx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_6 ++ STOPS ASAN) n2W_7_2000 n2l_7_44.
Local Strategy expand [n2l_7_45].
Lemma n2w7_45 : AsanStartupCertNCm.NCM.warm_rcl n2l_7_45 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_7_46 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_7 n2kx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_6 ++ STOPS ASAN) n2W_7_2000 n2l_7_45.
Local Strategy expand [n2l_7_46].
Lemma n2w7_46 : AsanStartupCertNCm.NCM.warm_rcl n2l_7_46 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2fs_7 : sym_state := StartupHSRunCut.RCUT.rcut_fin ASEGS n2bc_7 n2kx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_6 ++ STOPS ASAN) (BF - (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000))))))))))))))))))))))))))))))))))))))))))))))%nat) n2l_7_46.
Local Strategy expand [n2fs_7].
Lemma n2wf7 : StartupHSMach.HSM.warm_ss n2fs_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2lg_7 : list sentry := StartupHSMach.HSM.cl_log n2fs_7.
Local Strategy expand [n2lg_7].
Lemma n2wg7 : StartupHSMach.HSM.warm_list n2lg_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_7_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [n2xc_7_8].
Definition n2xc_7_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_7 (StartupHSMach.HSM.win n2lg_7 7 8 (length n2lg_7)) n2xc_7_8.
Local Strategy expand [n2xc_7_7].
Lemma n2wx7_7 : StartupHSMach.HSM.warm_pair n2xc_7_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_7_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_7 (StartupHSMach.HSM.win n2lg_7 6 8 (length n2lg_7)) n2xc_7_7.
Local Strategy expand [n2xc_7_6].
Lemma n2wx7_6 : StartupHSMach.HSM.warm_pair n2xc_7_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_7_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_7 (StartupHSMach.HSM.win n2lg_7 5 8 (length n2lg_7)) n2xc_7_6.
Local Strategy expand [n2xc_7_5].
Lemma n2wx7_5 : StartupHSMach.HSM.warm_pair n2xc_7_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_7_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_7 (StartupHSMach.HSM.win n2lg_7 4 8 (length n2lg_7)) n2xc_7_5.
Local Strategy expand [n2xc_7_4].
Lemma n2wx7_4 : StartupHSMach.HSM.warm_pair n2xc_7_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_7_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_7 (StartupHSMach.HSM.win n2lg_7 3 8 (length n2lg_7)) n2xc_7_4.
Local Strategy expand [n2xc_7_3].
Lemma n2wx7_3 : StartupHSMach.HSM.warm_pair n2xc_7_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_7_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_7 (StartupHSMach.HSM.win n2lg_7 2 8 (length n2lg_7)) n2xc_7_3.
Local Strategy expand [n2xc_7_2].
Lemma n2wx7_2 : StartupHSMach.HSM.warm_pair n2xc_7_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_7_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_7 (StartupHSMach.HSM.win n2lg_7 1 8 (length n2lg_7)) n2xc_7_2.
Local Strategy expand [n2xc_7_1].
Lemma n2wx7_1 : StartupHSMach.HSM.warm_pair n2xc_7_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_7_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_7 (StartupHSMach.HSM.win n2lg_7 0 8 (length n2lg_7)) n2xc_7_1.
Local Strategy expand [n2xc_7_0].
Lemma n2wx7_0 : StartupHSMach.HSM.warm_pair n2xc_7_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2xE7 : AxSymExec3B.AX2B.mk_stxs n2bc_7 n2lg_7 AxSymExec3B.AX2B.nt_empty = n2xc_7_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win n2bc_7 n2lg_7 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition n2sc_7 := StartupHSMach.HSM.cl_scan n2bc_7 n2fs_7 n2xc_7_0.
Local Strategy expand [n2sc_7].
Lemma n2ws7 : StartupHSMach.HSM.warm_pair n2sc_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2gl_7 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_7)) (fst n2xc_7_0).
Local Strategy expand [n2gl_7].
Lemma n2wl7 : AsanStartupCertN2k.N2K.warm_pt n2gl_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_7_0 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_7 (fst n2xc_7_0) n2gl_7 (StartupHSMach.HSM.win (s_know n2fs_7) 0 16 (length (s_know n2fs_7))) (StartupHSMach.HSM.win (fst (fst n2sc_7)) 0 16 (length (s_know n2fs_7))).
Local Strategy expand [n2en_7_0].
Lemma n2we7_0 : StartupHSMach.HSM.warm_list n2en_7_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_7_1 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_7 (fst n2xc_7_0) n2gl_7 (StartupHSMach.HSM.win (s_know n2fs_7) 1 16 (length (s_know n2fs_7))) (StartupHSMach.HSM.win (fst (fst n2sc_7)) 1 16 (length (s_know n2fs_7))).
Local Strategy expand [n2en_7_1].
Lemma n2we7_1 : StartupHSMach.HSM.warm_list n2en_7_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_7_2 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_7 (fst n2xc_7_0) n2gl_7 (StartupHSMach.HSM.win (s_know n2fs_7) 2 16 (length (s_know n2fs_7))) (StartupHSMach.HSM.win (fst (fst n2sc_7)) 2 16 (length (s_know n2fs_7))).
Local Strategy expand [n2en_7_2].
Lemma n2we7_2 : StartupHSMach.HSM.warm_list n2en_7_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_7_3 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_7 (fst n2xc_7_0) n2gl_7 (StartupHSMach.HSM.win (s_know n2fs_7) 3 16 (length (s_know n2fs_7))) (StartupHSMach.HSM.win (fst (fst n2sc_7)) 3 16 (length (s_know n2fs_7))).
Local Strategy expand [n2en_7_3].
Lemma n2we7_3 : StartupHSMach.HSM.warm_list n2en_7_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_7_4 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_7 (fst n2xc_7_0) n2gl_7 (StartupHSMach.HSM.win (s_know n2fs_7) 4 16 (length (s_know n2fs_7))) (StartupHSMach.HSM.win (fst (fst n2sc_7)) 4 16 (length (s_know n2fs_7))).
Local Strategy expand [n2en_7_4].
Lemma n2we7_4 : StartupHSMach.HSM.warm_list n2en_7_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_7_5 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_7 (fst n2xc_7_0) n2gl_7 (StartupHSMach.HSM.win (s_know n2fs_7) 5 16 (length (s_know n2fs_7))) (StartupHSMach.HSM.win (fst (fst n2sc_7)) 5 16 (length (s_know n2fs_7))).
Local Strategy expand [n2en_7_5].
Lemma n2we7_5 : StartupHSMach.HSM.warm_list n2en_7_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_7_6 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_7 (fst n2xc_7_0) n2gl_7 (StartupHSMach.HSM.win (s_know n2fs_7) 6 16 (length (s_know n2fs_7))) (StartupHSMach.HSM.win (fst (fst n2sc_7)) 6 16 (length (s_know n2fs_7))).
Local Strategy expand [n2en_7_6].
Lemma n2we7_6 : StartupHSMach.HSM.warm_list n2en_7_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_7_7 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_7 (fst n2xc_7_0) n2gl_7 (StartupHSMach.HSM.win (s_know n2fs_7) 7 16 (length (s_know n2fs_7))) (StartupHSMach.HSM.win (fst (fst n2sc_7)) 7 16 (length (s_know n2fs_7))).
Local Strategy expand [n2en_7_7].
Lemma n2we7_7 : StartupHSMach.HSM.warm_list n2en_7_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_7_8 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_7 (fst n2xc_7_0) n2gl_7 (StartupHSMach.HSM.win (s_know n2fs_7) 8 16 (length (s_know n2fs_7))) (StartupHSMach.HSM.win (fst (fst n2sc_7)) 8 16 (length (s_know n2fs_7))).
Local Strategy expand [n2en_7_8].
Lemma n2we7_8 : StartupHSMach.HSM.warm_list n2en_7_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_7_9 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_7 (fst n2xc_7_0) n2gl_7 (StartupHSMach.HSM.win (s_know n2fs_7) 9 16 (length (s_know n2fs_7))) (StartupHSMach.HSM.win (fst (fst n2sc_7)) 9 16 (length (s_know n2fs_7))).
Local Strategy expand [n2en_7_9].
Lemma n2we7_9 : StartupHSMach.HSM.warm_list n2en_7_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_7_10 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_7 (fst n2xc_7_0) n2gl_7 (StartupHSMach.HSM.win (s_know n2fs_7) 10 16 (length (s_know n2fs_7))) (StartupHSMach.HSM.win (fst (fst n2sc_7)) 10 16 (length (s_know n2fs_7))).
Local Strategy expand [n2en_7_10].
Lemma n2we7_10 : StartupHSMach.HSM.warm_list n2en_7_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_7_11 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_7 (fst n2xc_7_0) n2gl_7 (StartupHSMach.HSM.win (s_know n2fs_7) 11 16 (length (s_know n2fs_7))) (StartupHSMach.HSM.win (fst (fst n2sc_7)) 11 16 (length (s_know n2fs_7))).
Local Strategy expand [n2en_7_11].
Lemma n2we7_11 : StartupHSMach.HSM.warm_list n2en_7_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_7_12 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_7 (fst n2xc_7_0) n2gl_7 (StartupHSMach.HSM.win (s_know n2fs_7) 12 16 (length (s_know n2fs_7))) (StartupHSMach.HSM.win (fst (fst n2sc_7)) 12 16 (length (s_know n2fs_7))).
Local Strategy expand [n2en_7_12].
Lemma n2we7_12 : StartupHSMach.HSM.warm_list n2en_7_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_7_13 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_7 (fst n2xc_7_0) n2gl_7 (StartupHSMach.HSM.win (s_know n2fs_7) 13 16 (length (s_know n2fs_7))) (StartupHSMach.HSM.win (fst (fst n2sc_7)) 13 16 (length (s_know n2fs_7))).
Local Strategy expand [n2en_7_13].
Lemma n2we7_13 : StartupHSMach.HSM.warm_list n2en_7_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_7_14 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_7 (fst n2xc_7_0) n2gl_7 (StartupHSMach.HSM.win (s_know n2fs_7) 14 16 (length (s_know n2fs_7))) (StartupHSMach.HSM.win (fst (fst n2sc_7)) 14 16 (length (s_know n2fs_7))).
Local Strategy expand [n2en_7_14].
Lemma n2we7_14 : StartupHSMach.HSM.warm_list n2en_7_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_7_15 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_7 (fst n2xc_7_0) n2gl_7 (StartupHSMach.HSM.win (s_know n2fs_7) 15 16 (length (s_know n2fs_7))) (StartupHSMach.HSM.win (fst (fst n2sc_7)) 15 16 (length (s_know n2fs_7))).
Local Strategy expand [n2en_7_15].
Lemma n2we7_15 : StartupHSMach.HSM.warm_list n2en_7_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_7 : list kentry := concat [n2en_7_0; n2en_7_1; n2en_7_2; n2en_7_3; n2en_7_4; n2en_7_5; n2en_7_6; n2en_7_7; n2en_7_8; n2en_7_9; n2en_7_10; n2en_7_11; n2en_7_12; n2en_7_13; n2en_7_14; n2en_7_15].
Local Strategy expand [n2en_7].
Lemma n2eE7 : AxSymExec3B.AX2B.entriesG n2bc_7 (fst n2xc_7_0) n2gl_7 (s_know n2fs_7) (fst (fst n2sc_7)) = n2en_7.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win n2bc_7 (fst n2xc_7_0) n2gl_7 (s_know n2fs_7) (fst (fst n2sc_7)) 16 eq_refl). reflexivity. Qed.
Definition n2st_7 : acs := StartupHSMach.HSM.cl_mk 207 n2st_6 n2fs_7 (StartupHSMach.HSM.cl_kn n2fs_7 n2lg_7 (StartupHSMach.HSM.cl_sp n2bc_7 n2xc_7_0) n2en_7).
Local Strategy expand [n2st_7].
Lemma n2wt7 : StartupHSMach.HSM.warm_acs n2st_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2q_7 : plan := StartupHSMach.HSM.rest 1 n2q_6.
Local Strategy expand [n2q_7].
Lemma n2gE7 : StartupHSMach.HSM.cl_log n2fs_7 = n2lg_7.
Proof. exact eq_refl. Qed.
Lemma n2xF7 : StartupHSMach.HSM.cl_stx n2bc_7 n2lg_7 = n2xc_7_0.
Proof. exact n2xE7. Qed.
Lemma n2sE7 : StartupHSMach.HSM.cl_scan n2bc_7 n2fs_7 n2xc_7_0 = n2sc_7.
Proof. exact eq_refl. Qed.
Lemma n2lE7 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_7)) (fst n2xc_7_0) = n2gl_7.
Proof. exact eq_refl. Qed.
Lemma n2eF7 : StartupHSMach.HSM.cl_en n2bc_7 n2fs_7 n2xc_7_0 (StartupHSMach.HSM.cl_scan n2bc_7 n2fs_7 n2xc_7_0) = n2en_7.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite n2sE7. rewrite n2lE7. exact n2eE7. Qed.
Lemma n2cc7 : StartupHSRunCut.RCUT.rcut_close 207 n2bc_7 n2st_6 n2fs_7 = Some n2st_7.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts 207 n2bc_7 n2st_6 n2fs_7). rewrite n2gE7. rewrite n2xF7. rewrite n2eF7. exact eq_refl. Qed.
Lemma n2ra7 : StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_7 n2kx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_6 ++ STOPS ASAN) (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000))))))))))))))))))))))))))))))))))))))))))))))%nat (StartupHSRunCut.RCUT.rcut_start n2st_6) = n2l_7_46.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_7_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_7_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_7_3; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_7_4; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_7_5; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_7_6; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_7_7; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_7_8; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_7_9; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_7_10; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_7_11; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_7_12; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_7_13; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_7_14; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_7_15; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_7_16; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_7_17; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_7_18; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_7_19; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_7_20; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_7_21; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_7_22; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_7_23; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_7_24; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_7_25; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_7_26; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_7_27; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_7_28; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_7_29; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_7_30; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_7_31; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_7_32; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_7_33; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_7_34; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_7_35; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_7_36; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_7_37; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_7_38; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_7_39; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_7_40; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_7_41; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_7_42; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_7_43; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_7_44; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_7_45; reflexivity|]. unfold n2l_7_46; reflexivity. Qed.
Lemma n2bk7 : StartupHSRunCut.RCUT.rcut_bc n2st_6 = n2bc_7.
Proof. unfold n2bc_7. reflexivity. Qed.
Lemma n2kk7 : StartupHSRunCut.RCUT.rcut_kx n2st_6 = n2kx_7.
Proof. unfold n2kx_7. reflexivity. Qed.
Lemma n2qr7 : n2q_6 = PRun (AsanStartupCertNCm.NCM.pr_stops n2q_6) (AsanStartupCertNCm.NCM.pr_k n2q_6).
Proof. vm_cast_no_check (@eq_refl plan n2q_6). Qed.
Lemma n2fk7 : fresh_ok 207 n2st_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2lq7 : Nat.leb (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000))))))))))))))))))))))))))))))))))))))))))))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e7 : CK 2994 n2st_6 n2q_6 = CK 2993 n2st_7 n2q_7.
Proof. pose proof n2cc7 as H0. unfold n2fs_7 in H0. refine (eq_trans (f_equal (fun p => CK 2994 n2st_6 p) n2qr7) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2993 n2st_6 (AsanStartupCertNCm.NCM.pr_stops n2q_6) (AsanStartupCertNCm.NCM.pr_k n2q_6) (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000 + (n2W_7_2000))))))))))))))))))))))))))))))))))))))))))))))%nat n2bc_7 n2kx_7 n2l_7_46 n2st_7 n2bk7 n2kk7 n2fk7 n2lq7 n2ra7 H0) as H. change (AsanStartupCertNCm.NCM.pr_k n2q_6) with n2q_7 in H. exact H. Qed.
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
Proof. pose proof n2pc8 as H0. unfold n2r_8 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2992 2993 None n2st_7 n2q_7 n2st_8 hz2 n2ln8 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_7) with n2q_8 in H. exact H. Qed.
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
Proof. pose proof n2pc9 as H0. unfold n2r_9 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2991 2992 None n2st_8 n2q_8 n2st_9 hz2 n2ln9 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_8) with n2q_9 in H. exact H. Qed.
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
Proof. pose proof n2pc10 as H0. unfold n2r_10 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2990 2991 None n2st_9 n2q_9 n2st_10 hz2 n2ln10 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_9) with n2q_10 in H. exact H. Qed.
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
Proof. pose proof n2pc11 as H0. unfold n2r_11 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2989 2990 None n2st_10 n2q_10 n2st_11 hz2 n2ln11 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_10) with n2q_11 in H. exact H. Qed.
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
Proof. pose proof n2pc12 as H0. unfold n2r_12 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2988 2989 None n2st_11 n2q_11 n2st_12 hz2 n2ln12 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_11) with n2q_12 in H. exact H. Qed.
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
Proof. pose proof n2pc13 as H0. unfold n2r_13 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2987 2988 None n2st_12 n2q_12 n2st_13 hz2 n2ln13 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_12) with n2q_13 in H. exact H. Qed.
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
Proof. pose proof n2pc14 as H0. unfold n2r_14 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2986 2987 None n2st_13 n2q_13 n2st_14 hz2 n2ln14 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_13) with n2q_14 in H. exact H. Qed.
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
Proof. pose proof n2pc15 as H0. unfold n2r_15 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2985 2986 None n2st_14 n2q_14 n2st_15 hz2 n2ln15 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_14) with n2q_15 in H. exact H. Qed.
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
Proof. pose proof n2pc16 as H0. unfold n2r_16 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2984 2985 None n2st_15 n2q_15 n2st_16 hz2 n2ln16 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_15) with n2q_16 in H. exact H. Qed.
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
Proof. pose proof n2pc17 as H0. unfold n2r_17 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2983 2984 None n2st_16 n2q_16 n2st_17 hz2 n2ln17 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_16) with n2q_17 in H. exact H. Qed.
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
Proof. pose proof n2pc18 as H0. unfold n2r_18 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2982 2983 None n2st_17 n2q_17 n2st_18 hz2 n2ln18 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_17) with n2q_18 in H. exact H. Qed.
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
Proof. pose proof n2pc19 as H0. unfold n2r_19 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2981 2982 None n2st_18 n2q_18 n2st_19 hz2 n2ln19 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_18) with n2q_19 in H. exact H. Qed.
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
Proof. pose proof n2pc20 as H0. unfold n2r_20 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2980 2981 None n2st_19 n2q_19 n2st_20 hz2 n2ln20 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_19) with n2q_20 in H. exact H. Qed.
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
Proof. pose proof n2pc21 as H0. unfold n2r_21 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2979 2980 None n2st_20 n2q_20 n2st_21 hz2 n2ln21 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_20) with n2q_21 in H. exact H. Qed.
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
Proof. pose proof n2pc22 as H0. unfold n2r_22 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2978 2979 None n2st_21 n2q_21 n2st_22 hz2 n2ln22 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_21) with n2q_22 in H. exact H. Qed.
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
Proof. pose proof n2pc23 as H0. unfold n2r_23 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2977 2978 None n2st_22 n2q_22 n2st_23 hz2 n2ln23 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_22) with n2q_23 in H. exact H. Qed.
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
Proof. pose proof n2pc24 as H0. unfold n2r_24 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2976 2977 None n2st_23 n2q_23 n2st_24 hz2 n2ln24 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_23) with n2q_24 in H. exact H. Qed.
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
Proof. pose proof n2pc25 as H0. unfold n2r_25 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2975 2976 None n2st_24 n2q_24 n2st_25 hz2 n2ln25 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_24) with n2q_25 in H. exact H. Qed.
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
Proof. pose proof n2pc26 as H0. unfold n2r_26 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2974 2975 None n2st_25 n2q_25 n2st_26 hz2 n2ln26 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_25) with n2q_26 in H. exact H. Qed.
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
Proof. pose proof n2pc27 as H0. unfold n2r_27 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2973 2974 None n2st_26 n2q_26 n2st_27 hz2 n2ln27 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_26) with n2q_27 in H. exact H. Qed.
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
Proof. pose proof n2pc28 as H0. unfold n2r_28 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2972 2973 None n2st_27 n2q_27 n2st_28 hz2 n2ln28 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_27) with n2q_28 in H. exact H. Qed.
Definition n2cE_1 : expr := AsanStartupCertNAk.NAK.c2_e n2q_28.
Local Strategy expand [n2cE_1].
Definition n2cM_1 : Z := AsanStartupCertNAk.NAK.c2_mid n2q_28.
Local Strategy expand [n2cM_1].
Definition n2cr_1 : option (Z * Z) := erange (kn n2st_28) n2cE_1.
Local Strategy expand [n2cr_1].
Definition n2ca_1 : plan := AsanStartupCertNAk.NAK.c2_k1 n2q_28.
Local Strategy expand [n2ca_1].
Definition n2cb_1 : plan := AsanStartupCertNAk.NAK.c2_k2 n2q_28.
Local Strategy expand [n2cb_1].
Lemma n2cq1 : n2q_28 = PCase2 n2cE_1 n2cM_1 n2ca_1 n2cb_1.
Proof. vm_cast_no_check (@eq_refl plan n2q_28). Qed.
Lemma n2cs1 : erange (kn n2st_28) n2cE_1 = Some ((AsanStartupCertNCm.NCM.lo_of n2cr_1), (AsanStartupCertNCm.NCM.hi_of n2cr_1)).
Proof. vm_cast_no_check (@eq_refl (option (Z * Z)) n2cr_1). Qed.
Definition n2c1_1 : acs := set_kn n2st_28 (KRange n2cE_1 (AsanStartupCertNCm.NCM.lo_of n2cr_1) n2cM_1 :: kn n2st_28).
Local Strategy expand [n2c1_1].
Definition n2c2_1 : acs := set_kn n2st_28 (KRange n2cE_1 (n2cM_1 + 1) (AsanStartupCertNCm.NCM.hi_of n2cr_1) :: kn n2st_28).
Local Strategy expand [n2c2_1].
Lemma n2cm1 : (Z.leb (AsanStartupCertNCm.NCM.lo_of n2cr_1) n2cM_1 && Z.ltb n2cM_1 (AsanStartupCertNCm.NCM.hi_of n2cr_1))%bool = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2ck1_1 : kn_contra (kn (set_kn n2st_28 (KRange n2cE_1 (AsanStartupCertNCm.NCM.lo_of n2cr_1) n2cM_1 :: kn n2st_28))) = false.
Proof. vm_cast_no_check (@eq_refl bool false). Qed.
Lemma n2ck1_2 : kn_contra (kn (set_kn n2st_28 (KRange n2cE_1 (n2cM_1 + 1) (AsanStartupCertNCm.NCM.hi_of n2cr_1) :: kn n2st_28))) = false.
Proof. vm_cast_no_check (@eq_refl bool false). Qed.
Definition n2r_29 : cres := CK 2971 n2c1_1 (StartupHSMach.HSM.cutl HZ 1 n2ca_1).
Local Strategy expand [n2r_29].
Definition n2st_29 : acs := StartupHSMach.HSM.hole_st n2r_29 n2c1_1.
Local Strategy expand [n2st_29].
Definition n2q_29 : plan := StartupHSMach.HSM.rest 1 n2ca_1.
Local Strategy expand [n2q_29].
Lemma n2pc29 : n2r_29 = CErr 4 (PHandoff HZ) n2st_29.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_29)). Qed.
Lemma n2ln29 : StartupHSMach.HSM.lin 1 n2ca_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e29 : CK 2971 n2c1_1 n2ca_1 = CK 2970 n2st_29 n2q_29.
Proof. pose proof n2pc29 as H0. unfold n2r_29 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2970 2971 None n2c1_1 n2ca_1 n2st_29 hz2 n2ln29 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2ca_1) with n2q_29 in H. exact H. Qed.
Definition n2r_30 : cres := CK 2970 n2st_29 (StartupHSMach.HSM.cutl HZ 1 n2q_29).
Local Strategy expand [n2r_30].
Definition n2st_30 : acs := StartupHSMach.HSM.hole_st n2r_30 n2st_29.
Local Strategy expand [n2st_30].
Definition n2q_30 : plan := StartupHSMach.HSM.rest 1 n2q_29.
Local Strategy expand [n2q_30].
Lemma n2pc30 : n2r_30 = CErr 4 (PHandoff HZ) n2st_30.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_30)). Qed.
Lemma n2ln30 : StartupHSMach.HSM.lin 1 n2q_29 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e30 : CK 2970 n2st_29 n2q_29 = CK 2969 n2st_30 n2q_30.
Proof. pose proof n2pc30 as H0. unfold n2r_30 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2969 2970 None n2st_29 n2q_29 n2st_30 hz2 n2ln30 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_29) with n2q_30 in H. exact H. Qed.
Definition n2r_31 : cres := CK 2969 n2st_30 (StartupHSMach.HSM.cutl HZ 1 n2q_30).
Local Strategy expand [n2r_31].
Definition n2st_31 : acs := StartupHSMach.HSM.hole_st n2r_31 n2st_30.
Local Strategy expand [n2st_31].
Definition n2q_31 : plan := StartupHSMach.HSM.rest 1 n2q_30.
Local Strategy expand [n2q_31].
Lemma n2pc31 : n2r_31 = CErr 4 (PHandoff HZ) n2st_31.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_31)). Qed.
Lemma n2ln31 : StartupHSMach.HSM.lin 1 n2q_30 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e31 : CK 2969 n2st_30 n2q_30 = CK 2968 n2st_31 n2q_31.
Proof. pose proof n2pc31 as H0. unfold n2r_31 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2968 2969 None n2st_30 n2q_30 n2st_31 hz2 n2ln31 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_30) with n2q_31 in H. exact H. Qed.
Definition n2r_32 : cres := CK 2968 n2st_31 (StartupHSMach.HSM.cutl HZ 1 n2q_31).
Local Strategy expand [n2r_32].
Definition n2st_32 : acs := StartupHSMach.HSM.hole_st n2r_32 n2st_31.
Local Strategy expand [n2st_32].
Definition n2q_32 : plan := StartupHSMach.HSM.rest 1 n2q_31.
Local Strategy expand [n2q_32].
Lemma n2pc32 : n2r_32 = CErr 4 (PHandoff HZ) n2st_32.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_32)). Qed.
Lemma n2ln32 : StartupHSMach.HSM.lin 1 n2q_31 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e32 : CK 2968 n2st_31 n2q_31 = CK 2967 n2st_32 n2q_32.
Proof. pose proof n2pc32 as H0. unfold n2r_32 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2967 2968 None n2st_31 n2q_31 n2st_32 hz2 n2ln32 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_31) with n2q_32 in H. exact H. Qed.
Definition n2r_33 : cres := CK 2967 n2st_32 (StartupHSMach.HSM.cutl HZ 1 n2q_32).
Local Strategy expand [n2r_33].
Definition n2st_33 : acs := StartupHSMach.HSM.hole_st n2r_33 n2st_32.
Local Strategy expand [n2st_33].
Definition n2q_33 : plan := StartupHSMach.HSM.rest 1 n2q_32.
Local Strategy expand [n2q_33].
Lemma n2pc33 : n2r_33 = CErr 4 (PHandoff HZ) n2st_33.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_33)). Qed.
Lemma n2ln33 : StartupHSMach.HSM.lin 1 n2q_32 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e33 : CK 2967 n2st_32 n2q_32 = CK 2966 n2st_33 n2q_33.
Proof. pose proof n2pc33 as H0. unfold n2r_33 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2966 2967 None n2st_32 n2q_32 n2st_33 hz2 n2ln33 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_32) with n2q_33 in H. exact H. Qed.
Definition n2r_34 : cres := CK 2966 n2st_33 (StartupHSMach.HSM.cutl HZ 1 n2q_33).
Local Strategy expand [n2r_34].
Definition n2st_34 : acs := StartupHSMach.HSM.hole_st n2r_34 n2st_33.
Local Strategy expand [n2st_34].
Definition n2q_34 : plan := StartupHSMach.HSM.rest 1 n2q_33.
Local Strategy expand [n2q_34].
Lemma n2pc34 : n2r_34 = CErr 4 (PHandoff HZ) n2st_34.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_34)). Qed.
Lemma n2ln34 : StartupHSMach.HSM.lin 1 n2q_33 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e34 : CK 2966 n2st_33 n2q_33 = CK 2965 n2st_34 n2q_34.
Proof. pose proof n2pc34 as H0. unfold n2r_34 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2965 2966 None n2st_33 n2q_33 n2st_34 hz2 n2ln34 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_33) with n2q_34 in H. exact H. Qed.
Definition n2r_35 : cres := CK 2965 n2st_34 (StartupHSMach.HSM.cutl HZ 1 n2q_34).
Local Strategy expand [n2r_35].
Definition n2st_35 : acs := StartupHSMach.HSM.hole_st n2r_35 n2st_34.
Local Strategy expand [n2st_35].
Definition n2q_35 : plan := StartupHSMach.HSM.rest 1 n2q_34.
Local Strategy expand [n2q_35].
Lemma n2pc35 : n2r_35 = CErr 4 (PHandoff HZ) n2st_35.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_35)). Qed.
Lemma n2ln35 : StartupHSMach.HSM.lin 1 n2q_34 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e35 : CK 2965 n2st_34 n2q_34 = CK 2964 n2st_35 n2q_35.
Proof. pose proof n2pc35 as H0. unfold n2r_35 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2964 2965 None n2st_34 n2q_34 n2st_35 hz2 n2ln35 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_34) with n2q_35 in H. exact H. Qed.
Definition n2r_36 : cres := CK 2964 n2st_35 (StartupHSMach.HSM.cutl HZ 1 n2q_35).
Local Strategy expand [n2r_36].
Definition n2st_36 : acs := StartupHSMach.HSM.hole_st n2r_36 n2st_35.
Local Strategy expand [n2st_36].
Definition n2q_36 : plan := StartupHSMach.HSM.rest 1 n2q_35.
Local Strategy expand [n2q_36].
Lemma n2pc36 : n2r_36 = CErr 4 (PHandoff HZ) n2st_36.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_36)). Qed.
Lemma n2ln36 : StartupHSMach.HSM.lin 1 n2q_35 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e36 : CK 2964 n2st_35 n2q_35 = CK 2963 n2st_36 n2q_36.
Proof. pose proof n2pc36 as H0. unfold n2r_36 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2963 2964 None n2st_35 n2q_35 n2st_36 hz2 n2ln36 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_35) with n2q_36 in H. exact H. Qed.
Definition n2r_37 : cres := CK 2963 n2st_36 (StartupHSMach.HSM.cutl HZ 1 n2q_36).
Local Strategy expand [n2r_37].
Definition n2st_37 : acs := StartupHSMach.HSM.hole_st n2r_37 n2st_36.
Local Strategy expand [n2st_37].
Definition n2q_37 : plan := StartupHSMach.HSM.rest 1 n2q_36.
Local Strategy expand [n2q_37].
Lemma n2pc37 : n2r_37 = CErr 4 (PHandoff HZ) n2st_37.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_37)). Qed.
Lemma n2ln37 : StartupHSMach.HSM.lin 1 n2q_36 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e37 : CK 2963 n2st_36 n2q_36 = CK 2962 n2st_37 n2q_37.
Proof. pose proof n2pc37 as H0. unfold n2r_37 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2962 2963 None n2st_36 n2q_36 n2st_37 hz2 n2ln37 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_36) with n2q_37 in H. exact H. Qed.
Definition n2r_38 : cres := CK 2962 n2st_37 (StartupHSMach.HSM.cutl HZ 1 n2q_37).
Local Strategy expand [n2r_38].
Definition n2st_38 : acs := StartupHSMach.HSM.hole_st n2r_38 n2st_37.
Local Strategy expand [n2st_38].
Definition n2q_38 : plan := StartupHSMach.HSM.rest 1 n2q_37.
Local Strategy expand [n2q_38].
Lemma n2pc38 : n2r_38 = CErr 4 (PHandoff HZ) n2st_38.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_38)). Qed.
Lemma n2ln38 : StartupHSMach.HSM.lin 1 n2q_37 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e38 : CK 2962 n2st_37 n2q_37 = CK 2961 n2st_38 n2q_38.
Proof. pose proof n2pc38 as H0. unfold n2r_38 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2961 2962 None n2st_37 n2q_37 n2st_38 hz2 n2ln38 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_37) with n2q_38 in H. exact H. Qed.
Definition n2r_39 : cres := CK 2961 n2st_38 (StartupHSMach.HSM.cutl HZ 1 n2q_38).
Local Strategy expand [n2r_39].
Definition n2st_39 : acs := StartupHSMach.HSM.hole_st n2r_39 n2st_38.
Local Strategy expand [n2st_39].
Definition n2q_39 : plan := StartupHSMach.HSM.rest 1 n2q_38.
Local Strategy expand [n2q_39].
Lemma n2pc39 : n2r_39 = CErr 4 (PHandoff HZ) n2st_39.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_39)). Qed.
Lemma n2ln39 : StartupHSMach.HSM.lin 1 n2q_38 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e39 : CK 2961 n2st_38 n2q_38 = CK 2960 n2st_39 n2q_39.
Proof. pose proof n2pc39 as H0. unfold n2r_39 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2960 2961 None n2st_38 n2q_38 n2st_39 hz2 n2ln39 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_38) with n2q_39 in H. exact H. Qed.
Definition n2r_40 : cres := CK 2960 n2st_39 (StartupHSMach.HSM.cutl HZ 1 n2q_39).
Local Strategy expand [n2r_40].
Definition n2st_40 : acs := StartupHSMach.HSM.hole_st n2r_40 n2st_39.
Local Strategy expand [n2st_40].
Definition n2q_40 : plan := StartupHSMach.HSM.rest 1 n2q_39.
Local Strategy expand [n2q_40].
Lemma n2pc40 : n2r_40 = CErr 4 (PHandoff HZ) n2st_40.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_40)). Qed.
Lemma n2ln40 : StartupHSMach.HSM.lin 1 n2q_39 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e40 : CK 2960 n2st_39 n2q_39 = CK 2959 n2st_40 n2q_40.
Proof. pose proof n2pc40 as H0. unfold n2r_40 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2959 2960 None n2st_39 n2q_39 n2st_40 hz2 n2ln40 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_39) with n2q_40 in H. exact H. Qed.
Definition n2bc_41 := StartupHSRunCut.RCUT.rcut_bc n2st_40.
Local Strategy expand [n2bc_41].
Definition n2kx_41 := StartupHSRunCut.RCUT.rcut_kx n2st_40.
Local Strategy expand [n2kx_41].
Definition n2l_41_1 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_41 n2kx_41 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_40 ++ STOPS ASAN) 150 (StartupHSRunCut.RCUT.rcut_start n2st_40).
Local Strategy expand [n2l_41_1].
Lemma n2w41_1 : AsanStartupCertNCm.NCM.warm_rcl n2l_41_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_41_2 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_41 n2kx_41 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_40 ++ STOPS ASAN) 150 n2l_41_1.
Local Strategy expand [n2l_41_2].
Lemma n2w41_2 : AsanStartupCertNCm.NCM.warm_rcl n2l_41_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_41_3 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_41 n2kx_41 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_40 ++ STOPS ASAN) 150 n2l_41_2.
Local Strategy expand [n2l_41_3].
Lemma n2w41_3 : AsanStartupCertNCm.NCM.warm_rcl n2l_41_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_41_4 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_41 n2kx_41 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_40 ++ STOPS ASAN) 150 n2l_41_3.
Local Strategy expand [n2l_41_4].
Lemma n2w41_4 : AsanStartupCertNCm.NCM.warm_rcl n2l_41_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2fs_41 : sym_state := StartupHSRunCut.RCUT.rcut_fin ASEGS n2bc_41 n2kx_41 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_40 ++ STOPS ASAN) (BF - (150 + (150 + (150 + (150))))%nat) n2l_41_4.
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
Definition n2en_41_0 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_41 (fst n2xc_41_0) n2gl_41 (StartupHSMach.HSM.win (s_know n2fs_41) 0 16 (length (s_know n2fs_41))) (StartupHSMach.HSM.win (fst (fst n2sc_41)) 0 16 (length (s_know n2fs_41))).
Local Strategy expand [n2en_41_0].
Lemma n2we41_0 : StartupHSMach.HSM.warm_list n2en_41_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_41_1 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_41 (fst n2xc_41_0) n2gl_41 (StartupHSMach.HSM.win (s_know n2fs_41) 1 16 (length (s_know n2fs_41))) (StartupHSMach.HSM.win (fst (fst n2sc_41)) 1 16 (length (s_know n2fs_41))).
Local Strategy expand [n2en_41_1].
Lemma n2we41_1 : StartupHSMach.HSM.warm_list n2en_41_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_41_2 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_41 (fst n2xc_41_0) n2gl_41 (StartupHSMach.HSM.win (s_know n2fs_41) 2 16 (length (s_know n2fs_41))) (StartupHSMach.HSM.win (fst (fst n2sc_41)) 2 16 (length (s_know n2fs_41))).
Local Strategy expand [n2en_41_2].
Lemma n2we41_2 : StartupHSMach.HSM.warm_list n2en_41_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_41_3 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_41 (fst n2xc_41_0) n2gl_41 (StartupHSMach.HSM.win (s_know n2fs_41) 3 16 (length (s_know n2fs_41))) (StartupHSMach.HSM.win (fst (fst n2sc_41)) 3 16 (length (s_know n2fs_41))).
Local Strategy expand [n2en_41_3].
Lemma n2we41_3 : StartupHSMach.HSM.warm_list n2en_41_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_41_4 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_41 (fst n2xc_41_0) n2gl_41 (StartupHSMach.HSM.win (s_know n2fs_41) 4 16 (length (s_know n2fs_41))) (StartupHSMach.HSM.win (fst (fst n2sc_41)) 4 16 (length (s_know n2fs_41))).
Local Strategy expand [n2en_41_4].
Lemma n2we41_4 : StartupHSMach.HSM.warm_list n2en_41_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_41_5 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_41 (fst n2xc_41_0) n2gl_41 (StartupHSMach.HSM.win (s_know n2fs_41) 5 16 (length (s_know n2fs_41))) (StartupHSMach.HSM.win (fst (fst n2sc_41)) 5 16 (length (s_know n2fs_41))).
Local Strategy expand [n2en_41_5].
Lemma n2we41_5 : StartupHSMach.HSM.warm_list n2en_41_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_41_6 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_41 (fst n2xc_41_0) n2gl_41 (StartupHSMach.HSM.win (s_know n2fs_41) 6 16 (length (s_know n2fs_41))) (StartupHSMach.HSM.win (fst (fst n2sc_41)) 6 16 (length (s_know n2fs_41))).
Local Strategy expand [n2en_41_6].
Lemma n2we41_6 : StartupHSMach.HSM.warm_list n2en_41_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_41_7 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_41 (fst n2xc_41_0) n2gl_41 (StartupHSMach.HSM.win (s_know n2fs_41) 7 16 (length (s_know n2fs_41))) (StartupHSMach.HSM.win (fst (fst n2sc_41)) 7 16 (length (s_know n2fs_41))).
Local Strategy expand [n2en_41_7].
Lemma n2we41_7 : StartupHSMach.HSM.warm_list n2en_41_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_41_8 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_41 (fst n2xc_41_0) n2gl_41 (StartupHSMach.HSM.win (s_know n2fs_41) 8 16 (length (s_know n2fs_41))) (StartupHSMach.HSM.win (fst (fst n2sc_41)) 8 16 (length (s_know n2fs_41))).
Local Strategy expand [n2en_41_8].
Lemma n2we41_8 : StartupHSMach.HSM.warm_list n2en_41_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_41_9 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_41 (fst n2xc_41_0) n2gl_41 (StartupHSMach.HSM.win (s_know n2fs_41) 9 16 (length (s_know n2fs_41))) (StartupHSMach.HSM.win (fst (fst n2sc_41)) 9 16 (length (s_know n2fs_41))).
Local Strategy expand [n2en_41_9].
Lemma n2we41_9 : StartupHSMach.HSM.warm_list n2en_41_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_41_10 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_41 (fst n2xc_41_0) n2gl_41 (StartupHSMach.HSM.win (s_know n2fs_41) 10 16 (length (s_know n2fs_41))) (StartupHSMach.HSM.win (fst (fst n2sc_41)) 10 16 (length (s_know n2fs_41))).
Local Strategy expand [n2en_41_10].
Lemma n2we41_10 : StartupHSMach.HSM.warm_list n2en_41_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_41_11 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_41 (fst n2xc_41_0) n2gl_41 (StartupHSMach.HSM.win (s_know n2fs_41) 11 16 (length (s_know n2fs_41))) (StartupHSMach.HSM.win (fst (fst n2sc_41)) 11 16 (length (s_know n2fs_41))).
Local Strategy expand [n2en_41_11].
Lemma n2we41_11 : StartupHSMach.HSM.warm_list n2en_41_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_41_12 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_41 (fst n2xc_41_0) n2gl_41 (StartupHSMach.HSM.win (s_know n2fs_41) 12 16 (length (s_know n2fs_41))) (StartupHSMach.HSM.win (fst (fst n2sc_41)) 12 16 (length (s_know n2fs_41))).
Local Strategy expand [n2en_41_12].
Lemma n2we41_12 : StartupHSMach.HSM.warm_list n2en_41_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_41_13 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_41 (fst n2xc_41_0) n2gl_41 (StartupHSMach.HSM.win (s_know n2fs_41) 13 16 (length (s_know n2fs_41))) (StartupHSMach.HSM.win (fst (fst n2sc_41)) 13 16 (length (s_know n2fs_41))).
Local Strategy expand [n2en_41_13].
Lemma n2we41_13 : StartupHSMach.HSM.warm_list n2en_41_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_41_14 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_41 (fst n2xc_41_0) n2gl_41 (StartupHSMach.HSM.win (s_know n2fs_41) 14 16 (length (s_know n2fs_41))) (StartupHSMach.HSM.win (fst (fst n2sc_41)) 14 16 (length (s_know n2fs_41))).
Local Strategy expand [n2en_41_14].
Lemma n2we41_14 : StartupHSMach.HSM.warm_list n2en_41_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_41_15 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_41 (fst n2xc_41_0) n2gl_41 (StartupHSMach.HSM.win (s_know n2fs_41) 15 16 (length (s_know n2fs_41))) (StartupHSMach.HSM.win (fst (fst n2sc_41)) 15 16 (length (s_know n2fs_41))).
Local Strategy expand [n2en_41_15].
Lemma n2we41_15 : StartupHSMach.HSM.warm_list n2en_41_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_41 : list kentry := concat [n2en_41_0; n2en_41_1; n2en_41_2; n2en_41_3; n2en_41_4; n2en_41_5; n2en_41_6; n2en_41_7; n2en_41_8; n2en_41_9; n2en_41_10; n2en_41_11; n2en_41_12; n2en_41_13; n2en_41_14; n2en_41_15].
Local Strategy expand [n2en_41].
Lemma n2eE41 : AxSymExec3B.AX2B.entriesG n2bc_41 (fst n2xc_41_0) n2gl_41 (s_know n2fs_41) (fst (fst n2sc_41)) = n2en_41.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win n2bc_41 (fst n2xc_41_0) n2gl_41 (s_know n2fs_41) (fst (fst n2sc_41)) 16 eq_refl). reflexivity. Qed.
Definition n2st_41 : acs := StartupHSMach.HSM.cl_mk 207 n2st_40 n2fs_41 (StartupHSMach.HSM.cl_kn n2fs_41 n2lg_41 (StartupHSMach.HSM.cl_sp n2bc_41 n2xc_41_0) n2en_41).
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
Lemma n2cc41 : StartupHSRunCut.RCUT.rcut_close 207 n2bc_41 n2st_40 n2fs_41 = Some n2st_41.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts 207 n2bc_41 n2st_40 n2fs_41). rewrite n2gE41. rewrite n2xF41. rewrite n2eF41. exact eq_refl. Qed.
Lemma n2ra41 : StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_41 n2kx_41 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_40 ++ STOPS ASAN) (150 + (150 + (150 + (150))))%nat (StartupHSRunCut.RCUT.rcut_start n2st_40) = n2l_41_4.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_41_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_41_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_41_3; reflexivity|]. unfold n2l_41_4; reflexivity. Qed.
Lemma n2bk41 : StartupHSRunCut.RCUT.rcut_bc n2st_40 = n2bc_41.
Proof. unfold n2bc_41. reflexivity. Qed.
Lemma n2kk41 : StartupHSRunCut.RCUT.rcut_kx n2st_40 = n2kx_41.
Proof. unfold n2kx_41. reflexivity. Qed.
Lemma n2qr41 : n2q_40 = PRun (AsanStartupCertNCm.NCM.pr_stops n2q_40) (AsanStartupCertNCm.NCM.pr_k n2q_40).
Proof. vm_cast_no_check (@eq_refl plan n2q_40). Qed.
Lemma n2fk41 : fresh_ok 207 n2st_40 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2lq41 : Nat.leb (150 + (150 + (150 + (150))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e41 : CK 2959 n2st_40 n2q_40 = CK 2958 n2st_41 n2q_41.
Proof. pose proof n2cc41 as H0. unfold n2fs_41 in H0. refine (eq_trans (f_equal (fun p => CK 2959 n2st_40 p) n2qr41) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2958 n2st_40 (AsanStartupCertNCm.NCM.pr_stops n2q_40) (AsanStartupCertNCm.NCM.pr_k n2q_40) (150 + (150 + (150 + (150))))%nat n2bc_41 n2kx_41 n2l_41_4 n2st_41 n2bk41 n2kk41 n2fk41 n2lq41 n2ra41 H0) as H. change (AsanStartupCertNCm.NCM.pr_k n2q_40) with n2q_41 in H. exact H. Qed.
Definition n2r_42 : cres := CK 2958 n2st_41 (StartupHSMach.HSM.cutl HZ 1 n2q_41).
Local Strategy expand [n2r_42].
Definition n2st_42 : acs := StartupHSMach.HSM.hole_st n2r_42 n2st_41.
Local Strategy expand [n2st_42].
Definition n2q_42 : plan := StartupHSMach.HSM.rest 1 n2q_41.
Local Strategy expand [n2q_42].
Lemma n2pc42 : n2r_42 = CErr 4 (PHandoff HZ) n2st_42.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_42)). Qed.
Lemma n2ln42 : StartupHSMach.HSM.lin 1 n2q_41 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e42 : CK 2958 n2st_41 n2q_41 = CK 2957 n2st_42 n2q_42.
Proof. pose proof n2pc42 as H0. unfold n2r_42 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2957 2958 None n2st_41 n2q_41 n2st_42 hz2 n2ln42 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_41) with n2q_42 in H. exact H. Qed.
Definition n2r_43 : cres := CK 2957 n2st_42 (StartupHSMach.HSM.cutl HZ 1 n2q_42).
Local Strategy expand [n2r_43].
Definition n2st_43 : acs := StartupHSMach.HSM.hole_st n2r_43 n2st_42.
Local Strategy expand [n2st_43].
Definition n2q_43 : plan := StartupHSMach.HSM.rest 1 n2q_42.
Local Strategy expand [n2q_43].
Lemma n2pc43 : n2r_43 = CErr 4 (PHandoff HZ) n2st_43.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_43)). Qed.
Lemma n2ln43 : StartupHSMach.HSM.lin 1 n2q_42 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e43 : CK 2957 n2st_42 n2q_42 = CK 2956 n2st_43 n2q_43.
Proof. pose proof n2pc43 as H0. unfold n2r_43 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2956 2957 None n2st_42 n2q_42 n2st_43 hz2 n2ln43 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_42) with n2q_43 in H. exact H. Qed.
Definition n2r_44 : cres := CK 2956 n2st_43 (StartupHSMach.HSM.cutl HZ 1 n2q_43).
Local Strategy expand [n2r_44].
Definition n2st_44 : acs := StartupHSMach.HSM.hole_st n2r_44 n2st_43.
Local Strategy expand [n2st_44].
Definition n2q_44 : plan := StartupHSMach.HSM.rest 1 n2q_43.
Local Strategy expand [n2q_44].
Lemma n2pc44 : n2r_44 = CErr 4 (PHandoff HZ) n2st_44.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_44)). Qed.
Lemma n2ln44 : StartupHSMach.HSM.lin 1 n2q_43 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e44 : CK 2956 n2st_43 n2q_43 = CK 2955 n2st_44 n2q_44.
Proof. pose proof n2pc44 as H0. unfold n2r_44 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2955 2956 None n2st_43 n2q_43 n2st_44 hz2 n2ln44 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_43) with n2q_44 in H. exact H. Qed.
Definition n2bc_45 := StartupHSRunCut.RCUT.rcut_bc n2st_44.
Local Strategy expand [n2bc_45].
Definition n2kx_45 := StartupHSRunCut.RCUT.rcut_kx n2st_44.
Local Strategy expand [n2kx_45].
Definition n2l_45_1 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_45 n2kx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_44 ++ STOPS ASAN) 25 (StartupHSRunCut.RCUT.rcut_start n2st_44).
Local Strategy expand [n2l_45_1].
Lemma n2w45_1 : AsanStartupCertNCm.NCM.warm_rcl n2l_45_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_45_2 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_45 n2kx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_44 ++ STOPS ASAN) 25 n2l_45_1.
Local Strategy expand [n2l_45_2].
Lemma n2w45_2 : AsanStartupCertNCm.NCM.warm_rcl n2l_45_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_45_3 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_45 n2kx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_44 ++ STOPS ASAN) 25 n2l_45_2.
Local Strategy expand [n2l_45_3].
Lemma n2w45_3 : AsanStartupCertNCm.NCM.warm_rcl n2l_45_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_45_4 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_45 n2kx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_44 ++ STOPS ASAN) 25 n2l_45_3.
Local Strategy expand [n2l_45_4].
Lemma n2w45_4 : AsanStartupCertNCm.NCM.warm_rcl n2l_45_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_45_5 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_45 n2kx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_44 ++ STOPS ASAN) 25 n2l_45_4.
Local Strategy expand [n2l_45_5].
Lemma n2w45_5 : AsanStartupCertNCm.NCM.warm_rcl n2l_45_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_45_6 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_45 n2kx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_44 ++ STOPS ASAN) 25 n2l_45_5.
Local Strategy expand [n2l_45_6].
Lemma n2w45_6 : AsanStartupCertNCm.NCM.warm_rcl n2l_45_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_45_7 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_45 n2kx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_44 ++ STOPS ASAN) 25 n2l_45_6.
Local Strategy expand [n2l_45_7].
Lemma n2w45_7 : AsanStartupCertNCm.NCM.warm_rcl n2l_45_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_45_8 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_45 n2kx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_44 ++ STOPS ASAN) 25 n2l_45_7.
Local Strategy expand [n2l_45_8].
Lemma n2w45_8 : AsanStartupCertNCm.NCM.warm_rcl n2l_45_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_45_9 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_45 n2kx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_44 ++ STOPS ASAN) 25 n2l_45_8.
Local Strategy expand [n2l_45_9].
Lemma n2w45_9 : AsanStartupCertNCm.NCM.warm_rcl n2l_45_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_45_10 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_45 n2kx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_44 ++ STOPS ASAN) 25 n2l_45_9.
Local Strategy expand [n2l_45_10].
Lemma n2w45_10 : AsanStartupCertNCm.NCM.warm_rcl n2l_45_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_45_11 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_45 n2kx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_44 ++ STOPS ASAN) 25 n2l_45_10.
Local Strategy expand [n2l_45_11].
Lemma n2w45_11 : AsanStartupCertNCm.NCM.warm_rcl n2l_45_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_45_12 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_45 n2kx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_44 ++ STOPS ASAN) 25 n2l_45_11.
Local Strategy expand [n2l_45_12].
Lemma n2w45_12 : AsanStartupCertNCm.NCM.warm_rcl n2l_45_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_45_13 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_45 n2kx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_44 ++ STOPS ASAN) 25 n2l_45_12.
Local Strategy expand [n2l_45_13].
Lemma n2w45_13 : AsanStartupCertNCm.NCM.warm_rcl n2l_45_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_45_14 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_45 n2kx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_44 ++ STOPS ASAN) 25 n2l_45_13.
Local Strategy expand [n2l_45_14].
Lemma n2w45_14 : AsanStartupCertNCm.NCM.warm_rcl n2l_45_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_45_15 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_45 n2kx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_44 ++ STOPS ASAN) 25 n2l_45_14.
Local Strategy expand [n2l_45_15].
Lemma n2w45_15 : AsanStartupCertNCm.NCM.warm_rcl n2l_45_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_45_16 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_45 n2kx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_44 ++ STOPS ASAN) 25 n2l_45_15.
Local Strategy expand [n2l_45_16].
Lemma n2w45_16 : AsanStartupCertNCm.NCM.warm_rcl n2l_45_16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_45_17 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_45 n2kx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_44 ++ STOPS ASAN) 25 n2l_45_16.
Local Strategy expand [n2l_45_17].
Lemma n2w45_17 : AsanStartupCertNCm.NCM.warm_rcl n2l_45_17 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_45_18 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_45 n2kx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_44 ++ STOPS ASAN) 25 n2l_45_17.
Local Strategy expand [n2l_45_18].
Lemma n2w45_18 : AsanStartupCertNCm.NCM.warm_rcl n2l_45_18 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_45_19 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_45 n2kx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_44 ++ STOPS ASAN) 25 n2l_45_18.
Local Strategy expand [n2l_45_19].
Lemma n2w45_19 : AsanStartupCertNCm.NCM.warm_rcl n2l_45_19 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_45_20 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_45 n2kx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_44 ++ STOPS ASAN) 25 n2l_45_19.
Local Strategy expand [n2l_45_20].
Lemma n2w45_20 : AsanStartupCertNCm.NCM.warm_rcl n2l_45_20 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_45_21 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_45 n2kx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_44 ++ STOPS ASAN) 25 n2l_45_20.
Local Strategy expand [n2l_45_21].
Lemma n2w45_21 : AsanStartupCertNCm.NCM.warm_rcl n2l_45_21 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_45_22 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_45 n2kx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_44 ++ STOPS ASAN) 25 n2l_45_21.
Local Strategy expand [n2l_45_22].
Lemma n2w45_22 : AsanStartupCertNCm.NCM.warm_rcl n2l_45_22 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_45_23 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_45 n2kx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_44 ++ STOPS ASAN) 25 n2l_45_22.
Local Strategy expand [n2l_45_23].
Lemma n2w45_23 : AsanStartupCertNCm.NCM.warm_rcl n2l_45_23 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_45_24 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_45 n2kx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_44 ++ STOPS ASAN) 25 n2l_45_23.
Local Strategy expand [n2l_45_24].
Lemma n2w45_24 : AsanStartupCertNCm.NCM.warm_rcl n2l_45_24 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2fs_45 : sym_state := StartupHSRunCut.RCUT.rcut_fin ASEGS n2bc_45 n2kx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_44 ++ STOPS ASAN) (BF - (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25))))))))))))))))))))))))%nat) n2l_45_24.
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
Definition n2en_45_0 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_45 (fst n2xc_45_0) n2gl_45 (StartupHSMach.HSM.win (s_know n2fs_45) 0 16 (length (s_know n2fs_45))) (StartupHSMach.HSM.win (fst (fst n2sc_45)) 0 16 (length (s_know n2fs_45))).
Local Strategy expand [n2en_45_0].
Lemma n2we45_0 : StartupHSMach.HSM.warm_list n2en_45_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_45_1 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_45 (fst n2xc_45_0) n2gl_45 (StartupHSMach.HSM.win (s_know n2fs_45) 1 16 (length (s_know n2fs_45))) (StartupHSMach.HSM.win (fst (fst n2sc_45)) 1 16 (length (s_know n2fs_45))).
Local Strategy expand [n2en_45_1].
Lemma n2we45_1 : StartupHSMach.HSM.warm_list n2en_45_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_45_2 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_45 (fst n2xc_45_0) n2gl_45 (StartupHSMach.HSM.win (s_know n2fs_45) 2 16 (length (s_know n2fs_45))) (StartupHSMach.HSM.win (fst (fst n2sc_45)) 2 16 (length (s_know n2fs_45))).
Local Strategy expand [n2en_45_2].
Lemma n2we45_2 : StartupHSMach.HSM.warm_list n2en_45_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_45_3 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_45 (fst n2xc_45_0) n2gl_45 (StartupHSMach.HSM.win (s_know n2fs_45) 3 16 (length (s_know n2fs_45))) (StartupHSMach.HSM.win (fst (fst n2sc_45)) 3 16 (length (s_know n2fs_45))).
Local Strategy expand [n2en_45_3].
Lemma n2we45_3 : StartupHSMach.HSM.warm_list n2en_45_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_45_4 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_45 (fst n2xc_45_0) n2gl_45 (StartupHSMach.HSM.win (s_know n2fs_45) 4 16 (length (s_know n2fs_45))) (StartupHSMach.HSM.win (fst (fst n2sc_45)) 4 16 (length (s_know n2fs_45))).
Local Strategy expand [n2en_45_4].
Lemma n2we45_4 : StartupHSMach.HSM.warm_list n2en_45_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_45_5 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_45 (fst n2xc_45_0) n2gl_45 (StartupHSMach.HSM.win (s_know n2fs_45) 5 16 (length (s_know n2fs_45))) (StartupHSMach.HSM.win (fst (fst n2sc_45)) 5 16 (length (s_know n2fs_45))).
Local Strategy expand [n2en_45_5].
Lemma n2we45_5 : StartupHSMach.HSM.warm_list n2en_45_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_45_6 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_45 (fst n2xc_45_0) n2gl_45 (StartupHSMach.HSM.win (s_know n2fs_45) 6 16 (length (s_know n2fs_45))) (StartupHSMach.HSM.win (fst (fst n2sc_45)) 6 16 (length (s_know n2fs_45))).
Local Strategy expand [n2en_45_6].
Lemma n2we45_6 : StartupHSMach.HSM.warm_list n2en_45_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_45_7 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_45 (fst n2xc_45_0) n2gl_45 (StartupHSMach.HSM.win (s_know n2fs_45) 7 16 (length (s_know n2fs_45))) (StartupHSMach.HSM.win (fst (fst n2sc_45)) 7 16 (length (s_know n2fs_45))).
Local Strategy expand [n2en_45_7].
Lemma n2we45_7 : StartupHSMach.HSM.warm_list n2en_45_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_45_8 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_45 (fst n2xc_45_0) n2gl_45 (StartupHSMach.HSM.win (s_know n2fs_45) 8 16 (length (s_know n2fs_45))) (StartupHSMach.HSM.win (fst (fst n2sc_45)) 8 16 (length (s_know n2fs_45))).
Local Strategy expand [n2en_45_8].
Lemma n2we45_8 : StartupHSMach.HSM.warm_list n2en_45_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_45_9 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_45 (fst n2xc_45_0) n2gl_45 (StartupHSMach.HSM.win (s_know n2fs_45) 9 16 (length (s_know n2fs_45))) (StartupHSMach.HSM.win (fst (fst n2sc_45)) 9 16 (length (s_know n2fs_45))).
Local Strategy expand [n2en_45_9].
Lemma n2we45_9 : StartupHSMach.HSM.warm_list n2en_45_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_45_10 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_45 (fst n2xc_45_0) n2gl_45 (StartupHSMach.HSM.win (s_know n2fs_45) 10 16 (length (s_know n2fs_45))) (StartupHSMach.HSM.win (fst (fst n2sc_45)) 10 16 (length (s_know n2fs_45))).
Local Strategy expand [n2en_45_10].
Lemma n2we45_10 : StartupHSMach.HSM.warm_list n2en_45_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_45_11 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_45 (fst n2xc_45_0) n2gl_45 (StartupHSMach.HSM.win (s_know n2fs_45) 11 16 (length (s_know n2fs_45))) (StartupHSMach.HSM.win (fst (fst n2sc_45)) 11 16 (length (s_know n2fs_45))).
Local Strategy expand [n2en_45_11].
Lemma n2we45_11 : StartupHSMach.HSM.warm_list n2en_45_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_45_12 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_45 (fst n2xc_45_0) n2gl_45 (StartupHSMach.HSM.win (s_know n2fs_45) 12 16 (length (s_know n2fs_45))) (StartupHSMach.HSM.win (fst (fst n2sc_45)) 12 16 (length (s_know n2fs_45))).
Local Strategy expand [n2en_45_12].
Lemma n2we45_12 : StartupHSMach.HSM.warm_list n2en_45_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_45_13 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_45 (fst n2xc_45_0) n2gl_45 (StartupHSMach.HSM.win (s_know n2fs_45) 13 16 (length (s_know n2fs_45))) (StartupHSMach.HSM.win (fst (fst n2sc_45)) 13 16 (length (s_know n2fs_45))).
Local Strategy expand [n2en_45_13].
Lemma n2we45_13 : StartupHSMach.HSM.warm_list n2en_45_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_45_14 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_45 (fst n2xc_45_0) n2gl_45 (StartupHSMach.HSM.win (s_know n2fs_45) 14 16 (length (s_know n2fs_45))) (StartupHSMach.HSM.win (fst (fst n2sc_45)) 14 16 (length (s_know n2fs_45))).
Local Strategy expand [n2en_45_14].
Lemma n2we45_14 : StartupHSMach.HSM.warm_list n2en_45_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_45_15 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_45 (fst n2xc_45_0) n2gl_45 (StartupHSMach.HSM.win (s_know n2fs_45) 15 16 (length (s_know n2fs_45))) (StartupHSMach.HSM.win (fst (fst n2sc_45)) 15 16 (length (s_know n2fs_45))).
Local Strategy expand [n2en_45_15].
Lemma n2we45_15 : StartupHSMach.HSM.warm_list n2en_45_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_45 : list kentry := concat [n2en_45_0; n2en_45_1; n2en_45_2; n2en_45_3; n2en_45_4; n2en_45_5; n2en_45_6; n2en_45_7; n2en_45_8; n2en_45_9; n2en_45_10; n2en_45_11; n2en_45_12; n2en_45_13; n2en_45_14; n2en_45_15].
Local Strategy expand [n2en_45].
Lemma n2eE45 : AxSymExec3B.AX2B.entriesG n2bc_45 (fst n2xc_45_0) n2gl_45 (s_know n2fs_45) (fst (fst n2sc_45)) = n2en_45.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win n2bc_45 (fst n2xc_45_0) n2gl_45 (s_know n2fs_45) (fst (fst n2sc_45)) 16 eq_refl). reflexivity. Qed.
Definition n2st_45 : acs := StartupHSMach.HSM.cl_mk 207 n2st_44 n2fs_45 (StartupHSMach.HSM.cl_kn n2fs_45 n2lg_45 (StartupHSMach.HSM.cl_sp n2bc_45 n2xc_45_0) n2en_45).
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
Lemma n2cc45 : StartupHSRunCut.RCUT.rcut_close 207 n2bc_45 n2st_44 n2fs_45 = Some n2st_45.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts 207 n2bc_45 n2st_44 n2fs_45). rewrite n2gE45. rewrite n2xF45. rewrite n2eF45. exact eq_refl. Qed.
Lemma n2ra45 : StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_45 n2kx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_44 ++ STOPS ASAN) (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25))))))))))))))))))))))))%nat (StartupHSRunCut.RCUT.rcut_start n2st_44) = n2l_45_24.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_45_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_45_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_45_3; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_45_4; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_45_5; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_45_6; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_45_7; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_45_8; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_45_9; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_45_10; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_45_11; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_45_12; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_45_13; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_45_14; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_45_15; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_45_16; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_45_17; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_45_18; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_45_19; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_45_20; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_45_21; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_45_22; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_45_23; reflexivity|]. unfold n2l_45_24; reflexivity. Qed.
Lemma n2bk45 : StartupHSRunCut.RCUT.rcut_bc n2st_44 = n2bc_45.
Proof. unfold n2bc_45. reflexivity. Qed.
Lemma n2kk45 : StartupHSRunCut.RCUT.rcut_kx n2st_44 = n2kx_45.
Proof. unfold n2kx_45. reflexivity. Qed.
Lemma n2qr45 : n2q_44 = PRun (AsanStartupCertNCm.NCM.pr_stops n2q_44) (AsanStartupCertNCm.NCM.pr_k n2q_44).
Proof. vm_cast_no_check (@eq_refl plan n2q_44). Qed.
Lemma n2fk45 : fresh_ok 207 n2st_44 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2lq45 : Nat.leb (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25))))))))))))))))))))))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e45 : CK 2955 n2st_44 n2q_44 = CK 2954 n2st_45 n2q_45.
Proof. pose proof n2cc45 as H0. unfold n2fs_45 in H0. refine (eq_trans (f_equal (fun p => CK 2955 n2st_44 p) n2qr45) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2954 n2st_44 (AsanStartupCertNCm.NCM.pr_stops n2q_44) (AsanStartupCertNCm.NCM.pr_k n2q_44) (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25))))))))))))))))))))))))%nat n2bc_45 n2kx_45 n2l_45_24 n2st_45 n2bk45 n2kk45 n2fk45 n2lq45 n2ra45 H0) as H. change (AsanStartupCertNCm.NCM.pr_k n2q_44) with n2q_45 in H. exact H. Qed.
Definition n2r_46 : cres := CK 2954 n2st_45 (StartupHSMach.HSM.cutl HZ 1 n2q_45).
Local Strategy expand [n2r_46].
Definition n2st_46 : acs := StartupHSMach.HSM.hole_st n2r_46 n2st_45.
Local Strategy expand [n2st_46].
Definition n2q_46 : plan := StartupHSMach.HSM.rest 1 n2q_45.
Local Strategy expand [n2q_46].
Lemma n2pc46 : n2r_46 = CErr 4 (PHandoff HZ) n2st_46.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_46)). Qed.
Lemma n2ln46 : StartupHSMach.HSM.lin 1 n2q_45 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e46 : CK 2954 n2st_45 n2q_45 = CK 2953 n2st_46 n2q_46.
Proof. pose proof n2pc46 as H0. unfold n2r_46 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2953 2954 None n2st_45 n2q_45 n2st_46 hz2 n2ln46 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_45) with n2q_46 in H. exact H. Qed.
Definition n2r_47 : cres := CK 2953 n2st_46 (StartupHSMach.HSM.cutl HZ 1 n2q_46).
Local Strategy expand [n2r_47].
Definition n2st_47 : acs := StartupHSMach.HSM.hole_st n2r_47 n2st_46.
Local Strategy expand [n2st_47].
Definition n2q_47 : plan := StartupHSMach.HSM.rest 1 n2q_46.
Local Strategy expand [n2q_47].
Lemma n2pc47 : n2r_47 = CErr 4 (PHandoff HZ) n2st_47.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_47)). Qed.
Lemma n2ln47 : StartupHSMach.HSM.lin 1 n2q_46 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e47 : CK 2953 n2st_46 n2q_46 = CK 2952 n2st_47 n2q_47.
Proof. pose proof n2pc47 as H0. unfold n2r_47 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2952 2953 None n2st_46 n2q_46 n2st_47 hz2 n2ln47 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_46) with n2q_47 in H. exact H. Qed.
Definition n2r_48 : cres := CK 2952 n2st_47 (StartupHSMach.HSM.cutl HZ 1 n2q_47).
Local Strategy expand [n2r_48].
Definition n2st_48 : acs := StartupHSMach.HSM.hole_st n2r_48 n2st_47.
Local Strategy expand [n2st_48].
Definition n2q_48 : plan := StartupHSMach.HSM.rest 1 n2q_47.
Local Strategy expand [n2q_48].
Lemma n2pc48 : n2r_48 = CErr 4 (PHandoff HZ) n2st_48.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_48)). Qed.
Lemma n2ln48 : StartupHSMach.HSM.lin 1 n2q_47 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e48 : CK 2952 n2st_47 n2q_47 = CK 2951 n2st_48 n2q_48.
Proof. pose proof n2pc48 as H0. unfold n2r_48 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2951 2952 None n2st_47 n2q_47 n2st_48 hz2 n2ln48 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_47) with n2q_48 in H. exact H. Qed.
Definition n2bc_49 := StartupHSRunCut.RCUT.rcut_bc n2st_48.
Local Strategy expand [n2bc_49].
Definition n2kx_49 := StartupHSRunCut.RCUT.rcut_kx n2st_48.
Local Strategy expand [n2kx_49].
Definition n2l_49_1 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_49 n2kx_49 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_48 ++ STOPS ASAN) 150 (StartupHSRunCut.RCUT.rcut_start n2st_48).
Local Strategy expand [n2l_49_1].
Lemma n2w49_1 : AsanStartupCertNCm.NCM.warm_rcl n2l_49_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_49_2 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_49 n2kx_49 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_48 ++ STOPS ASAN) 150 n2l_49_1.
Local Strategy expand [n2l_49_2].
Lemma n2w49_2 : AsanStartupCertNCm.NCM.warm_rcl n2l_49_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_49_3 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_49 n2kx_49 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_48 ++ STOPS ASAN) 150 n2l_49_2.
Local Strategy expand [n2l_49_3].
Lemma n2w49_3 : AsanStartupCertNCm.NCM.warm_rcl n2l_49_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_49_4 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_49 n2kx_49 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_48 ++ STOPS ASAN) 150 n2l_49_3.
Local Strategy expand [n2l_49_4].
Lemma n2w49_4 : AsanStartupCertNCm.NCM.warm_rcl n2l_49_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2fs_49 : sym_state := StartupHSRunCut.RCUT.rcut_fin ASEGS n2bc_49 n2kx_49 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_48 ++ STOPS ASAN) (BF - (150 + (150 + (150 + (150))))%nat) n2l_49_4.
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
Definition n2en_49_0 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_49 (fst n2xc_49_0) n2gl_49 (StartupHSMach.HSM.win (s_know n2fs_49) 0 16 (length (s_know n2fs_49))) (StartupHSMach.HSM.win (fst (fst n2sc_49)) 0 16 (length (s_know n2fs_49))).
Local Strategy expand [n2en_49_0].
Lemma n2we49_0 : StartupHSMach.HSM.warm_list n2en_49_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_49_1 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_49 (fst n2xc_49_0) n2gl_49 (StartupHSMach.HSM.win (s_know n2fs_49) 1 16 (length (s_know n2fs_49))) (StartupHSMach.HSM.win (fst (fst n2sc_49)) 1 16 (length (s_know n2fs_49))).
Local Strategy expand [n2en_49_1].
Lemma n2we49_1 : StartupHSMach.HSM.warm_list n2en_49_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_49_2 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_49 (fst n2xc_49_0) n2gl_49 (StartupHSMach.HSM.win (s_know n2fs_49) 2 16 (length (s_know n2fs_49))) (StartupHSMach.HSM.win (fst (fst n2sc_49)) 2 16 (length (s_know n2fs_49))).
Local Strategy expand [n2en_49_2].
Lemma n2we49_2 : StartupHSMach.HSM.warm_list n2en_49_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_49_3 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_49 (fst n2xc_49_0) n2gl_49 (StartupHSMach.HSM.win (s_know n2fs_49) 3 16 (length (s_know n2fs_49))) (StartupHSMach.HSM.win (fst (fst n2sc_49)) 3 16 (length (s_know n2fs_49))).
Local Strategy expand [n2en_49_3].
Lemma n2we49_3 : StartupHSMach.HSM.warm_list n2en_49_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_49_4 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_49 (fst n2xc_49_0) n2gl_49 (StartupHSMach.HSM.win (s_know n2fs_49) 4 16 (length (s_know n2fs_49))) (StartupHSMach.HSM.win (fst (fst n2sc_49)) 4 16 (length (s_know n2fs_49))).
Local Strategy expand [n2en_49_4].
Lemma n2we49_4 : StartupHSMach.HSM.warm_list n2en_49_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_49_5 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_49 (fst n2xc_49_0) n2gl_49 (StartupHSMach.HSM.win (s_know n2fs_49) 5 16 (length (s_know n2fs_49))) (StartupHSMach.HSM.win (fst (fst n2sc_49)) 5 16 (length (s_know n2fs_49))).
Local Strategy expand [n2en_49_5].
Lemma n2we49_5 : StartupHSMach.HSM.warm_list n2en_49_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_49_6 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_49 (fst n2xc_49_0) n2gl_49 (StartupHSMach.HSM.win (s_know n2fs_49) 6 16 (length (s_know n2fs_49))) (StartupHSMach.HSM.win (fst (fst n2sc_49)) 6 16 (length (s_know n2fs_49))).
Local Strategy expand [n2en_49_6].
Lemma n2we49_6 : StartupHSMach.HSM.warm_list n2en_49_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_49_7 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_49 (fst n2xc_49_0) n2gl_49 (StartupHSMach.HSM.win (s_know n2fs_49) 7 16 (length (s_know n2fs_49))) (StartupHSMach.HSM.win (fst (fst n2sc_49)) 7 16 (length (s_know n2fs_49))).
Local Strategy expand [n2en_49_7].
Lemma n2we49_7 : StartupHSMach.HSM.warm_list n2en_49_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_49_8 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_49 (fst n2xc_49_0) n2gl_49 (StartupHSMach.HSM.win (s_know n2fs_49) 8 16 (length (s_know n2fs_49))) (StartupHSMach.HSM.win (fst (fst n2sc_49)) 8 16 (length (s_know n2fs_49))).
Local Strategy expand [n2en_49_8].
Lemma n2we49_8 : StartupHSMach.HSM.warm_list n2en_49_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_49_9 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_49 (fst n2xc_49_0) n2gl_49 (StartupHSMach.HSM.win (s_know n2fs_49) 9 16 (length (s_know n2fs_49))) (StartupHSMach.HSM.win (fst (fst n2sc_49)) 9 16 (length (s_know n2fs_49))).
Local Strategy expand [n2en_49_9].
Lemma n2we49_9 : StartupHSMach.HSM.warm_list n2en_49_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_49_10 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_49 (fst n2xc_49_0) n2gl_49 (StartupHSMach.HSM.win (s_know n2fs_49) 10 16 (length (s_know n2fs_49))) (StartupHSMach.HSM.win (fst (fst n2sc_49)) 10 16 (length (s_know n2fs_49))).
Local Strategy expand [n2en_49_10].
Lemma n2we49_10 : StartupHSMach.HSM.warm_list n2en_49_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_49_11 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_49 (fst n2xc_49_0) n2gl_49 (StartupHSMach.HSM.win (s_know n2fs_49) 11 16 (length (s_know n2fs_49))) (StartupHSMach.HSM.win (fst (fst n2sc_49)) 11 16 (length (s_know n2fs_49))).
Local Strategy expand [n2en_49_11].
Lemma n2we49_11 : StartupHSMach.HSM.warm_list n2en_49_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_49_12 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_49 (fst n2xc_49_0) n2gl_49 (StartupHSMach.HSM.win (s_know n2fs_49) 12 16 (length (s_know n2fs_49))) (StartupHSMach.HSM.win (fst (fst n2sc_49)) 12 16 (length (s_know n2fs_49))).
Local Strategy expand [n2en_49_12].
Lemma n2we49_12 : StartupHSMach.HSM.warm_list n2en_49_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_49_13 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_49 (fst n2xc_49_0) n2gl_49 (StartupHSMach.HSM.win (s_know n2fs_49) 13 16 (length (s_know n2fs_49))) (StartupHSMach.HSM.win (fst (fst n2sc_49)) 13 16 (length (s_know n2fs_49))).
Local Strategy expand [n2en_49_13].
Lemma n2we49_13 : StartupHSMach.HSM.warm_list n2en_49_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_49_14 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_49 (fst n2xc_49_0) n2gl_49 (StartupHSMach.HSM.win (s_know n2fs_49) 14 16 (length (s_know n2fs_49))) (StartupHSMach.HSM.win (fst (fst n2sc_49)) 14 16 (length (s_know n2fs_49))).
Local Strategy expand [n2en_49_14].
Lemma n2we49_14 : StartupHSMach.HSM.warm_list n2en_49_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_49_15 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_49 (fst n2xc_49_0) n2gl_49 (StartupHSMach.HSM.win (s_know n2fs_49) 15 16 (length (s_know n2fs_49))) (StartupHSMach.HSM.win (fst (fst n2sc_49)) 15 16 (length (s_know n2fs_49))).
Local Strategy expand [n2en_49_15].
Lemma n2we49_15 : StartupHSMach.HSM.warm_list n2en_49_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_49 : list kentry := concat [n2en_49_0; n2en_49_1; n2en_49_2; n2en_49_3; n2en_49_4; n2en_49_5; n2en_49_6; n2en_49_7; n2en_49_8; n2en_49_9; n2en_49_10; n2en_49_11; n2en_49_12; n2en_49_13; n2en_49_14; n2en_49_15].
Local Strategy expand [n2en_49].
Lemma n2eE49 : AxSymExec3B.AX2B.entriesG n2bc_49 (fst n2xc_49_0) n2gl_49 (s_know n2fs_49) (fst (fst n2sc_49)) = n2en_49.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win n2bc_49 (fst n2xc_49_0) n2gl_49 (s_know n2fs_49) (fst (fst n2sc_49)) 16 eq_refl). reflexivity. Qed.
Definition n2st_49 : acs := StartupHSMach.HSM.cl_mk 207 n2st_48 n2fs_49 (StartupHSMach.HSM.cl_kn n2fs_49 n2lg_49 (StartupHSMach.HSM.cl_sp n2bc_49 n2xc_49_0) n2en_49).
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
Lemma n2cc49 : StartupHSRunCut.RCUT.rcut_close 207 n2bc_49 n2st_48 n2fs_49 = Some n2st_49.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts 207 n2bc_49 n2st_48 n2fs_49). rewrite n2gE49. rewrite n2xF49. rewrite n2eF49. exact eq_refl. Qed.
Lemma n2ra49 : StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_49 n2kx_49 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_48 ++ STOPS ASAN) (150 + (150 + (150 + (150))))%nat (StartupHSRunCut.RCUT.rcut_start n2st_48) = n2l_49_4.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_49_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_49_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_49_3; reflexivity|]. unfold n2l_49_4; reflexivity. Qed.
Lemma n2bk49 : StartupHSRunCut.RCUT.rcut_bc n2st_48 = n2bc_49.
Proof. unfold n2bc_49. reflexivity. Qed.
Lemma n2kk49 : StartupHSRunCut.RCUT.rcut_kx n2st_48 = n2kx_49.
Proof. unfold n2kx_49. reflexivity. Qed.
Lemma n2qr49 : n2q_48 = PRun (AsanStartupCertNCm.NCM.pr_stops n2q_48) (AsanStartupCertNCm.NCM.pr_k n2q_48).
Proof. vm_cast_no_check (@eq_refl plan n2q_48). Qed.
Lemma n2fk49 : fresh_ok 207 n2st_48 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2lq49 : Nat.leb (150 + (150 + (150 + (150))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e49 : CK 2951 n2st_48 n2q_48 = CK 2950 n2st_49 n2q_49.
Proof. pose proof n2cc49 as H0. unfold n2fs_49 in H0. refine (eq_trans (f_equal (fun p => CK 2951 n2st_48 p) n2qr49) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2950 n2st_48 (AsanStartupCertNCm.NCM.pr_stops n2q_48) (AsanStartupCertNCm.NCM.pr_k n2q_48) (150 + (150 + (150 + (150))))%nat n2bc_49 n2kx_49 n2l_49_4 n2st_49 n2bk49 n2kk49 n2fk49 n2lq49 n2ra49 H0) as H. change (AsanStartupCertNCm.NCM.pr_k n2q_48) with n2q_49 in H. exact H. Qed.
Definition n2r_50 : cres := CK 2950 n2st_49 (StartupHSMach.HSM.cutl HZ 1 n2q_49).
Local Strategy expand [n2r_50].
Definition n2st_50 : acs := StartupHSMach.HSM.hole_st n2r_50 n2st_49.
Local Strategy expand [n2st_50].
Definition n2q_50 : plan := StartupHSMach.HSM.rest 1 n2q_49.
Local Strategy expand [n2q_50].
Lemma n2pc50 : n2r_50 = CErr 4 (PHandoff HZ) n2st_50.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_50)). Qed.
Lemma n2ln50 : StartupHSMach.HSM.lin 1 n2q_49 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e50 : CK 2950 n2st_49 n2q_49 = CK 2949 n2st_50 n2q_50.
Proof. pose proof n2pc50 as H0. unfold n2r_50 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2949 2950 None n2st_49 n2q_49 n2st_50 hz2 n2ln50 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_49) with n2q_50 in H. exact H. Qed.
Definition n2r_51 : cres := CK 2949 n2st_50 (StartupHSMach.HSM.cutl HZ 1 n2q_50).
Local Strategy expand [n2r_51].
Definition n2st_51 : acs := StartupHSMach.HSM.hole_st n2r_51 n2st_50.
Local Strategy expand [n2st_51].
Definition n2q_51 : plan := StartupHSMach.HSM.rest 1 n2q_50.
Local Strategy expand [n2q_51].
Lemma n2pc51 : n2r_51 = CErr 4 (PHandoff HZ) n2st_51.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_51)). Qed.
Lemma n2ln51 : StartupHSMach.HSM.lin 1 n2q_50 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e51 : CK 2949 n2st_50 n2q_50 = CK 2948 n2st_51 n2q_51.
Proof. pose proof n2pc51 as H0. unfold n2r_51 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2948 2949 None n2st_50 n2q_50 n2st_51 hz2 n2ln51 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_50) with n2q_51 in H. exact H. Qed.
Definition n2r_52 : cres := CK 2948 n2st_51 (StartupHSMach.HSM.cutl HZ 1 n2q_51).
Local Strategy expand [n2r_52].
Definition n2st_52 : acs := StartupHSMach.HSM.hole_st n2r_52 n2st_51.
Local Strategy expand [n2st_52].
Definition n2q_52 : plan := StartupHSMach.HSM.rest 1 n2q_51.
Local Strategy expand [n2q_52].
Lemma n2pc52 : n2r_52 = CErr 4 (PHandoff HZ) n2st_52.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_52)). Qed.
Lemma n2ln52 : StartupHSMach.HSM.lin 1 n2q_51 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e52 : CK 2948 n2st_51 n2q_51 = CK 2947 n2st_52 n2q_52.
Proof. pose proof n2pc52 as H0. unfold n2r_52 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2947 2948 None n2st_51 n2q_51 n2st_52 hz2 n2ln52 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_51) with n2q_52 in H. exact H. Qed.
Definition n2r_53 : cres := CK 2947 n2st_52 (StartupHSMach.HSM.cutl HZ 1 n2q_52).
Local Strategy expand [n2r_53].
Definition n2st_53 : acs := StartupHSMach.HSM.hole_st n2r_53 n2st_52.
Local Strategy expand [n2st_53].
Definition n2q_53 : plan := StartupHSMach.HSM.rest 1 n2q_52.
Local Strategy expand [n2q_53].
Lemma n2pc53 : n2r_53 = CErr 4 (PHandoff HZ) n2st_53.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_53)). Qed.
Lemma n2ln53 : StartupHSMach.HSM.lin 1 n2q_52 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e53 : CK 2947 n2st_52 n2q_52 = CK 2946 n2st_53 n2q_53.
Proof. pose proof n2pc53 as H0. unfold n2r_53 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2946 2947 None n2st_52 n2q_52 n2st_53 hz2 n2ln53 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_52) with n2q_53 in H. exact H. Qed.
Definition n2r_54 : cres := CK 2946 n2st_53 (StartupHSMach.HSM.cutl HZ 1 n2q_53).
Local Strategy expand [n2r_54].
Definition n2st_54 : acs := StartupHSMach.HSM.hole_st n2r_54 n2st_53.
Local Strategy expand [n2st_54].
Definition n2q_54 : plan := StartupHSMach.HSM.rest 1 n2q_53.
Local Strategy expand [n2q_54].
Lemma n2pc54 : n2r_54 = CErr 4 (PHandoff HZ) n2st_54.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_54)). Qed.
Lemma n2ln54 : StartupHSMach.HSM.lin 1 n2q_53 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e54 : CK 2946 n2st_53 n2q_53 = CK 2945 n2st_54 n2q_54.
Proof. pose proof n2pc54 as H0. unfold n2r_54 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2945 2946 None n2st_53 n2q_53 n2st_54 hz2 n2ln54 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_53) with n2q_54 in H. exact H. Qed.
Definition n2r_55 : cres := CK 2945 n2st_54 (StartupHSMach.HSM.cutl HZ 1 n2q_54).
Local Strategy expand [n2r_55].
Definition n2st_55 : acs := StartupHSMach.HSM.hole_st n2r_55 n2st_54.
Local Strategy expand [n2st_55].
Definition n2q_55 : plan := StartupHSMach.HSM.rest 1 n2q_54.
Local Strategy expand [n2q_55].
Lemma n2pc55 : n2r_55 = CErr 4 (PHandoff HZ) n2st_55.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_55)). Qed.
Lemma n2ln55 : StartupHSMach.HSM.lin 1 n2q_54 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e55 : CK 2945 n2st_54 n2q_54 = CK 2944 n2st_55 n2q_55.
Proof. pose proof n2pc55 as H0. unfold n2r_55 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2944 2945 None n2st_54 n2q_54 n2st_55 hz2 n2ln55 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_54) with n2q_55 in H. exact H. Qed.
Definition n2r_56 : cres := CK 2944 n2st_55 (StartupHSMach.HSM.cutl HZ 1 n2q_55).
Local Strategy expand [n2r_56].
Definition n2st_56 : acs := StartupHSMach.HSM.hole_st n2r_56 n2st_55.
Local Strategy expand [n2st_56].
Definition n2q_56 : plan := StartupHSMach.HSM.rest 1 n2q_55.
Local Strategy expand [n2q_56].
Lemma n2pc56 : n2r_56 = CErr 4 (PHandoff HZ) n2st_56.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_56)). Qed.
Lemma n2ln56 : StartupHSMach.HSM.lin 1 n2q_55 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e56 : CK 2944 n2st_55 n2q_55 = CK 2943 n2st_56 n2q_56.
Proof. pose proof n2pc56 as H0. unfold n2r_56 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2943 2944 None n2st_55 n2q_55 n2st_56 hz2 n2ln56 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_55) with n2q_56 in H. exact H. Qed.
Definition n2r_57 : cres := CK 2943 n2st_56 (StartupHSMach.HSM.cutl HZ 1 n2q_56).
Local Strategy expand [n2r_57].
Definition n2st_57 : acs := StartupHSMach.HSM.hole_st n2r_57 n2st_56.
Local Strategy expand [n2st_57].
Definition n2q_57 : plan := StartupHSMach.HSM.rest 1 n2q_56.
Local Strategy expand [n2q_57].
Lemma n2pc57 : n2r_57 = CErr 4 (PHandoff HZ) n2st_57.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_57)). Qed.
Lemma n2ln57 : StartupHSMach.HSM.lin 1 n2q_56 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e57 : CK 2943 n2st_56 n2q_56 = CK 2942 n2st_57 n2q_57.
Proof. pose proof n2pc57 as H0. unfold n2r_57 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2942 2943 None n2st_56 n2q_56 n2st_57 hz2 n2ln57 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_56) with n2q_57 in H. exact H. Qed.
Definition n2r_58 : cres := CK 2942 n2st_57 (StartupHSMach.HSM.cutl HZ 1 n2q_57).
Local Strategy expand [n2r_58].
Definition n2st_58 : acs := StartupHSMach.HSM.hole_st n2r_58 n2st_57.
Local Strategy expand [n2st_58].
Definition n2q_58 : plan := StartupHSMach.HSM.rest 1 n2q_57.
Local Strategy expand [n2q_58].
Lemma n2pc58 : n2r_58 = CErr 4 (PHandoff HZ) n2st_58.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_58)). Qed.
Lemma n2ln58 : StartupHSMach.HSM.lin 1 n2q_57 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e58 : CK 2942 n2st_57 n2q_57 = CK 2941 n2st_58 n2q_58.
Proof. pose proof n2pc58 as H0. unfold n2r_58 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2941 2942 None n2st_57 n2q_57 n2st_58 hz2 n2ln58 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_57) with n2q_58 in H. exact H. Qed.
Definition n2r_59 : cres := CK 2941 n2st_58 (StartupHSMach.HSM.cutl HZ 1 n2q_58).
Local Strategy expand [n2r_59].
Definition n2st_59 : acs := StartupHSMach.HSM.hole_st n2r_59 n2st_58.
Local Strategy expand [n2st_59].
Definition n2q_59 : plan := StartupHSMach.HSM.rest 1 n2q_58.
Local Strategy expand [n2q_59].
Lemma n2pc59 : n2r_59 = CErr 4 (PHandoff HZ) n2st_59.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_59)). Qed.
Lemma n2ln59 : StartupHSMach.HSM.lin 1 n2q_58 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e59 : CK 2941 n2st_58 n2q_58 = CK 2940 n2st_59 n2q_59.
Proof. pose proof n2pc59 as H0. unfold n2r_59 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2940 2941 None n2st_58 n2q_58 n2st_59 hz2 n2ln59 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_58) with n2q_59 in H. exact H. Qed.
Definition n2r_60 : cres := CK 2940 n2st_59 (StartupHSMach.HSM.cutl HZ 1 n2q_59).
Local Strategy expand [n2r_60].
Definition n2st_60 : acs := StartupHSMach.HSM.hole_st n2r_60 n2st_59.
Local Strategy expand [n2st_60].
Definition n2q_60 : plan := StartupHSMach.HSM.rest 1 n2q_59.
Local Strategy expand [n2q_60].
Lemma n2pc60 : n2r_60 = CErr 4 (PHandoff HZ) n2st_60.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_60)). Qed.
Lemma n2ln60 : StartupHSMach.HSM.lin 1 n2q_59 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e60 : CK 2940 n2st_59 n2q_59 = CK 2939 n2st_60 n2q_60.
Proof. pose proof n2pc60 as H0. unfold n2r_60 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2939 2940 None n2st_59 n2q_59 n2st_60 hz2 n2ln60 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_59) with n2q_60 in H. exact H. Qed.
Definition n2r_61 : cres := CK 2939 n2st_60 (StartupHSMach.HSM.cutl HZ 1 n2q_60).
Local Strategy expand [n2r_61].
Definition n2st_61 : acs := StartupHSMach.HSM.hole_st n2r_61 n2st_60.
Local Strategy expand [n2st_61].
Definition n2q_61 : plan := StartupHSMach.HSM.rest 1 n2q_60.
Local Strategy expand [n2q_61].
Lemma n2pc61 : n2r_61 = CErr 4 (PHandoff HZ) n2st_61.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_61)). Qed.
Lemma n2ln61 : StartupHSMach.HSM.lin 1 n2q_60 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e61 : CK 2939 n2st_60 n2q_60 = CK 2938 n2st_61 n2q_61.
Proof. pose proof n2pc61 as H0. unfold n2r_61 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2938 2939 None n2st_60 n2q_60 n2st_61 hz2 n2ln61 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_60) with n2q_61 in H. exact H. Qed.
Definition n2r_62 : cres := CK 2938 n2st_61 (StartupHSMach.HSM.cutl HZ 1 n2q_61).
Local Strategy expand [n2r_62].
Definition n2st_62 : acs := StartupHSMach.HSM.hole_st n2r_62 n2st_61.
Local Strategy expand [n2st_62].
Definition n2q_62 : plan := StartupHSMach.HSM.rest 1 n2q_61.
Local Strategy expand [n2q_62].
Lemma n2pc62 : n2r_62 = CErr 4 (PHandoff HZ) n2st_62.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_62)). Qed.
Lemma n2ln62 : StartupHSMach.HSM.lin 1 n2q_61 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e62 : CK 2938 n2st_61 n2q_61 = CK 2937 n2st_62 n2q_62.
Proof. pose proof n2pc62 as H0. unfold n2r_62 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2937 2938 None n2st_61 n2q_61 n2st_62 hz2 n2ln62 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_61) with n2q_62 in H. exact H. Qed.
Definition n2r_63 : cres := CK 2937 n2st_62 (StartupHSMach.HSM.cutl HZ 1 n2q_62).
Local Strategy expand [n2r_63].
Definition n2st_63 : acs := StartupHSMach.HSM.hole_st n2r_63 n2st_62.
Local Strategy expand [n2st_63].
Definition n2q_63 : plan := StartupHSMach.HSM.rest 1 n2q_62.
Local Strategy expand [n2q_63].
Lemma n2pc63 : n2r_63 = CErr 4 (PHandoff HZ) n2st_63.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_63)). Qed.
Lemma n2ln63 : StartupHSMach.HSM.lin 1 n2q_62 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e63 : CK 2937 n2st_62 n2q_62 = CK 2936 n2st_63 n2q_63.
Proof. pose proof n2pc63 as H0. unfold n2r_63 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2936 2937 None n2st_62 n2q_62 n2st_63 hz2 n2ln63 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_62) with n2q_63 in H. exact H. Qed.
Definition n2r_64 : cres := CK 2936 n2st_63 (StartupHSMach.HSM.cutl HZ 1 n2q_63).
Local Strategy expand [n2r_64].
Definition n2st_64 : acs := StartupHSMach.HSM.hole_st n2r_64 n2st_63.
Local Strategy expand [n2st_64].
Definition n2q_64 : plan := StartupHSMach.HSM.rest 1 n2q_63.
Local Strategy expand [n2q_64].
Lemma n2pc64 : n2r_64 = CErr 4 (PHandoff HZ) n2st_64.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_64)). Qed.
Lemma n2ln64 : StartupHSMach.HSM.lin 1 n2q_63 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e64 : CK 2936 n2st_63 n2q_63 = CK 2935 n2st_64 n2q_64.
Proof. pose proof n2pc64 as H0. unfold n2r_64 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2935 2936 None n2st_63 n2q_63 n2st_64 hz2 n2ln64 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_63) with n2q_64 in H. exact H. Qed.
Definition n2r_65 : cres := CK 2935 n2st_64 (StartupHSMach.HSM.cutl HZ 1 n2q_64).
Local Strategy expand [n2r_65].
Definition n2st_65 : acs := StartupHSMach.HSM.hole_st n2r_65 n2st_64.
Local Strategy expand [n2st_65].
Definition n2q_65 : plan := StartupHSMach.HSM.rest 1 n2q_64.
Local Strategy expand [n2q_65].
Lemma n2pc65 : n2r_65 = CErr 4 (PHandoff HZ) n2st_65.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_65)). Qed.
Lemma n2ln65 : StartupHSMach.HSM.lin 1 n2q_64 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e65 : CK 2935 n2st_64 n2q_64 = CK 2934 n2st_65 n2q_65.
Proof. pose proof n2pc65 as H0. unfold n2r_65 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2934 2935 None n2st_64 n2q_64 n2st_65 hz2 n2ln65 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_64) with n2q_65 in H. exact H. Qed.
Lemma n2hq1 : n2q_65 = PHandoff (StartupHSMach.HSM.leaf_h n2q_65).
Proof. vm_cast_no_check (@eq_refl plan n2q_65). Qed.
Definition n2ch_1 : acs := StartupHSMach.HSM.opt_st (HSr (StartupHSMach.HSM.leaf_h n2q_65)) n2st_65.
Local Strategy expand [n2ch_1].
Lemma n2hh1 : HSr (StartupHSMach.HSM.leaf_h n2q_65) = Some n2ch_1.
Proof. vm_cast_no_check (@eq_refl (option acs) (Some n2ch_1)). Qed.
Lemma n2hp1 : StartupHSMach.HSM.ent_pre n2st_65 (Some n2ch_1) = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw1_0 : StartupHSMach.HSM.ent_win n2st_65 (Some n2ch_1) 0 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw1_1 : StartupHSMach.HSM.ent_win n2st_65 (Some n2ch_1) 1 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw1_2 : StartupHSMach.HSM.ent_win n2st_65 (Some n2ch_1) 2 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw1_3 : StartupHSMach.HSM.ent_win n2st_65 (Some n2ch_1) 3 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw1_4 : StartupHSMach.HSM.ent_win n2st_65 (Some n2ch_1) 4 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw1_5 : StartupHSMach.HSM.ent_win n2st_65 (Some n2ch_1) 5 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw1_6 : StartupHSMach.HSM.ent_win n2st_65 (Some n2ch_1) 6 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw1_7 : StartupHSMach.HSM.ent_win n2st_65 (Some n2ch_1) 7 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw1_8 : StartupHSMach.HSM.ent_win n2st_65 (Some n2ch_1) 8 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw1_9 : StartupHSMach.HSM.ent_win n2st_65 (Some n2ch_1) 9 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw1_10 : StartupHSMach.HSM.ent_win n2st_65 (Some n2ch_1) 10 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw1_11 : StartupHSMach.HSM.ent_win n2st_65 (Some n2ch_1) 11 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw1_12 : StartupHSMach.HSM.ent_win n2st_65 (Some n2ch_1) 12 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw1_13 : StartupHSMach.HSM.ent_win n2st_65 (Some n2ch_1) 13 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw1_14 : StartupHSMach.HSM.ent_win n2st_65 (Some n2ch_1) 14 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw1_15 : StartupHSMach.HSM.ent_win n2st_65 (Some n2ch_1) 15 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2ha1 : forallb (fun b => b) (map (fun i => StartupHSMach.HSM.ent_win n2st_65 (Some n2ch_1) i 16) (seq 0 16)) = true.
Proof. cbn [seq map forallb]. rewrite n2hw1_0, n2hw1_1, n2hw1_2, n2hw1_3, n2hw1_4, n2hw1_5, n2hw1_6, n2hw1_7, n2hw1_8, n2hw1_9, n2hw1_10, n2hw1_11, n2hw1_12, n2hw1_13, n2hw1_14, n2hw1_15. reflexivity. Qed.
Lemma n2lf1 : CK 2934 n2st_65 n2q_65 = COk (AsanStartupCertNCm.NCM.lf_sh n2q_65).
Proof. refine (eq_trans (f_equal (fun p => CK 2934 n2st_65 p) n2hq1) _). refine (eq_trans (AsanStartupCertN2k.N2K.leaf_ok ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2933 n2st_65 (StartupHSMach.HSM.leaf_h n2q_65) n2ch_1 16 eq_refl n2hh1 n2hp1 n2ha1) _). vm_cast_no_check (@eq_refl cres (COk (AsanStartupCertNCm.NCM.lf_sh n2q_65))). Qed.
Definition n2r_66 : cres := CK 2971 n2c2_1 (StartupHSMach.HSM.cutl HZ 1 n2cb_1).
Local Strategy expand [n2r_66].
Definition n2st_66 : acs := StartupHSMach.HSM.hole_st n2r_66 n2c2_1.
Local Strategy expand [n2st_66].
Definition n2q_66 : plan := StartupHSMach.HSM.rest 1 n2cb_1.
Local Strategy expand [n2q_66].
Lemma n2pc66 : n2r_66 = CErr 4 (PHandoff HZ) n2st_66.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_66)). Qed.
Lemma n2ln66 : StartupHSMach.HSM.lin 1 n2cb_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e66 : CK 2971 n2c2_1 n2cb_1 = CK 2970 n2st_66 n2q_66.
Proof. pose proof n2pc66 as H0. unfold n2r_66 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2970 2971 None n2c2_1 n2cb_1 n2st_66 hz2 n2ln66 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2cb_1) with n2q_66 in H. exact H. Qed.
Definition n2r_67 : cres := CK 2970 n2st_66 (StartupHSMach.HSM.cutl HZ 1 n2q_66).
Local Strategy expand [n2r_67].
Definition n2st_67 : acs := StartupHSMach.HSM.hole_st n2r_67 n2st_66.
Local Strategy expand [n2st_67].
Definition n2q_67 : plan := StartupHSMach.HSM.rest 1 n2q_66.
Local Strategy expand [n2q_67].
Lemma n2pc67 : n2r_67 = CErr 4 (PHandoff HZ) n2st_67.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_67)). Qed.
Lemma n2ln67 : StartupHSMach.HSM.lin 1 n2q_66 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e67 : CK 2970 n2st_66 n2q_66 = CK 2969 n2st_67 n2q_67.
Proof. pose proof n2pc67 as H0. unfold n2r_67 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2969 2970 None n2st_66 n2q_66 n2st_67 hz2 n2ln67 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_66) with n2q_67 in H. exact H. Qed.
Definition n2r_68 : cres := CK 2969 n2st_67 (StartupHSMach.HSM.cutl HZ 1 n2q_67).
Local Strategy expand [n2r_68].
Definition n2st_68 : acs := StartupHSMach.HSM.hole_st n2r_68 n2st_67.
Local Strategy expand [n2st_68].
Definition n2q_68 : plan := StartupHSMach.HSM.rest 1 n2q_67.
Local Strategy expand [n2q_68].
Lemma n2pc68 : n2r_68 = CErr 4 (PHandoff HZ) n2st_68.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_68)). Qed.
Lemma n2ln68 : StartupHSMach.HSM.lin 1 n2q_67 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e68 : CK 2969 n2st_67 n2q_67 = CK 2968 n2st_68 n2q_68.
Proof. pose proof n2pc68 as H0. unfold n2r_68 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2968 2969 None n2st_67 n2q_67 n2st_68 hz2 n2ln68 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_67) with n2q_68 in H. exact H. Qed.
Definition n2r_69 : cres := CK 2968 n2st_68 (StartupHSMach.HSM.cutl HZ 1 n2q_68).
Local Strategy expand [n2r_69].
Definition n2st_69 : acs := StartupHSMach.HSM.hole_st n2r_69 n2st_68.
Local Strategy expand [n2st_69].
Definition n2q_69 : plan := StartupHSMach.HSM.rest 1 n2q_68.
Local Strategy expand [n2q_69].
Lemma n2pc69 : n2r_69 = CErr 4 (PHandoff HZ) n2st_69.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_69)). Qed.
Lemma n2ln69 : StartupHSMach.HSM.lin 1 n2q_68 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e69 : CK 2968 n2st_68 n2q_68 = CK 2967 n2st_69 n2q_69.
Proof. pose proof n2pc69 as H0. unfold n2r_69 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2967 2968 None n2st_68 n2q_68 n2st_69 hz2 n2ln69 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_68) with n2q_69 in H. exact H. Qed.
Definition n2r_70 : cres := CK 2967 n2st_69 (StartupHSMach.HSM.cutl HZ 1 n2q_69).
Local Strategy expand [n2r_70].
Definition n2st_70 : acs := StartupHSMach.HSM.hole_st n2r_70 n2st_69.
Local Strategy expand [n2st_70].
Definition n2q_70 : plan := StartupHSMach.HSM.rest 1 n2q_69.
Local Strategy expand [n2q_70].
Lemma n2pc70 : n2r_70 = CErr 4 (PHandoff HZ) n2st_70.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_70)). Qed.
Lemma n2ln70 : StartupHSMach.HSM.lin 1 n2q_69 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e70 : CK 2967 n2st_69 n2q_69 = CK 2966 n2st_70 n2q_70.
Proof. pose proof n2pc70 as H0. unfold n2r_70 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2966 2967 None n2st_69 n2q_69 n2st_70 hz2 n2ln70 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_69) with n2q_70 in H. exact H. Qed.
Definition n2r_71 : cres := CK 2966 n2st_70 (StartupHSMach.HSM.cutl HZ 1 n2q_70).
Local Strategy expand [n2r_71].
Definition n2st_71 : acs := StartupHSMach.HSM.hole_st n2r_71 n2st_70.
Local Strategy expand [n2st_71].
Definition n2q_71 : plan := StartupHSMach.HSM.rest 1 n2q_70.
Local Strategy expand [n2q_71].
Lemma n2pc71 : n2r_71 = CErr 4 (PHandoff HZ) n2st_71.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_71)). Qed.
Lemma n2ln71 : StartupHSMach.HSM.lin 1 n2q_70 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e71 : CK 2966 n2st_70 n2q_70 = CK 2965 n2st_71 n2q_71.
Proof. pose proof n2pc71 as H0. unfold n2r_71 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2965 2966 None n2st_70 n2q_70 n2st_71 hz2 n2ln71 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_70) with n2q_71 in H. exact H. Qed.
Definition n2r_72 : cres := CK 2965 n2st_71 (StartupHSMach.HSM.cutl HZ 1 n2q_71).
Local Strategy expand [n2r_72].
Definition n2st_72 : acs := StartupHSMach.HSM.hole_st n2r_72 n2st_71.
Local Strategy expand [n2st_72].
Definition n2q_72 : plan := StartupHSMach.HSM.rest 1 n2q_71.
Local Strategy expand [n2q_72].
Lemma n2pc72 : n2r_72 = CErr 4 (PHandoff HZ) n2st_72.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_72)). Qed.
Lemma n2ln72 : StartupHSMach.HSM.lin 1 n2q_71 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e72 : CK 2965 n2st_71 n2q_71 = CK 2964 n2st_72 n2q_72.
Proof. pose proof n2pc72 as H0. unfold n2r_72 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2964 2965 None n2st_71 n2q_71 n2st_72 hz2 n2ln72 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_71) with n2q_72 in H. exact H. Qed.
Definition n2r_73 : cres := CK 2964 n2st_72 (StartupHSMach.HSM.cutl HZ 1 n2q_72).
Local Strategy expand [n2r_73].
Definition n2st_73 : acs := StartupHSMach.HSM.hole_st n2r_73 n2st_72.
Local Strategy expand [n2st_73].
Definition n2q_73 : plan := StartupHSMach.HSM.rest 1 n2q_72.
Local Strategy expand [n2q_73].
Lemma n2pc73 : n2r_73 = CErr 4 (PHandoff HZ) n2st_73.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_73)). Qed.
Lemma n2ln73 : StartupHSMach.HSM.lin 1 n2q_72 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e73 : CK 2964 n2st_72 n2q_72 = CK 2963 n2st_73 n2q_73.
Proof. pose proof n2pc73 as H0. unfold n2r_73 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2963 2964 None n2st_72 n2q_72 n2st_73 hz2 n2ln73 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_72) with n2q_73 in H. exact H. Qed.
Definition n2r_74 : cres := CK 2963 n2st_73 (StartupHSMach.HSM.cutl HZ 1 n2q_73).
Local Strategy expand [n2r_74].
Definition n2st_74 : acs := StartupHSMach.HSM.hole_st n2r_74 n2st_73.
Local Strategy expand [n2st_74].
Definition n2q_74 : plan := StartupHSMach.HSM.rest 1 n2q_73.
Local Strategy expand [n2q_74].
Lemma n2pc74 : n2r_74 = CErr 4 (PHandoff HZ) n2st_74.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_74)). Qed.
Lemma n2ln74 : StartupHSMach.HSM.lin 1 n2q_73 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e74 : CK 2963 n2st_73 n2q_73 = CK 2962 n2st_74 n2q_74.
Proof. pose proof n2pc74 as H0. unfold n2r_74 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2962 2963 None n2st_73 n2q_73 n2st_74 hz2 n2ln74 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_73) with n2q_74 in H. exact H. Qed.
Definition n2r_75 : cres := CK 2962 n2st_74 (StartupHSMach.HSM.cutl HZ 1 n2q_74).
Local Strategy expand [n2r_75].
Definition n2st_75 : acs := StartupHSMach.HSM.hole_st n2r_75 n2st_74.
Local Strategy expand [n2st_75].
Definition n2q_75 : plan := StartupHSMach.HSM.rest 1 n2q_74.
Local Strategy expand [n2q_75].
Lemma n2pc75 : n2r_75 = CErr 4 (PHandoff HZ) n2st_75.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_75)). Qed.
Lemma n2ln75 : StartupHSMach.HSM.lin 1 n2q_74 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e75 : CK 2962 n2st_74 n2q_74 = CK 2961 n2st_75 n2q_75.
Proof. pose proof n2pc75 as H0. unfold n2r_75 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2961 2962 None n2st_74 n2q_74 n2st_75 hz2 n2ln75 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_74) with n2q_75 in H. exact H. Qed.
Definition n2r_76 : cres := CK 2961 n2st_75 (StartupHSMach.HSM.cutl HZ 1 n2q_75).
Local Strategy expand [n2r_76].
Definition n2st_76 : acs := StartupHSMach.HSM.hole_st n2r_76 n2st_75.
Local Strategy expand [n2st_76].
Definition n2q_76 : plan := StartupHSMach.HSM.rest 1 n2q_75.
Local Strategy expand [n2q_76].
Lemma n2pc76 : n2r_76 = CErr 4 (PHandoff HZ) n2st_76.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_76)). Qed.
Lemma n2ln76 : StartupHSMach.HSM.lin 1 n2q_75 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e76 : CK 2961 n2st_75 n2q_75 = CK 2960 n2st_76 n2q_76.
Proof. pose proof n2pc76 as H0. unfold n2r_76 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2960 2961 None n2st_75 n2q_75 n2st_76 hz2 n2ln76 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_75) with n2q_76 in H. exact H. Qed.
Definition n2r_77 : cres := CK 2960 n2st_76 (StartupHSMach.HSM.cutl HZ 1 n2q_76).
Local Strategy expand [n2r_77].
Definition n2st_77 : acs := StartupHSMach.HSM.hole_st n2r_77 n2st_76.
Local Strategy expand [n2st_77].
Definition n2q_77 : plan := StartupHSMach.HSM.rest 1 n2q_76.
Local Strategy expand [n2q_77].
Lemma n2pc77 : n2r_77 = CErr 4 (PHandoff HZ) n2st_77.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_77)). Qed.
Lemma n2ln77 : StartupHSMach.HSM.lin 1 n2q_76 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e77 : CK 2960 n2st_76 n2q_76 = CK 2959 n2st_77 n2q_77.
Proof. pose proof n2pc77 as H0. unfold n2r_77 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2959 2960 None n2st_76 n2q_76 n2st_77 hz2 n2ln77 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_76) with n2q_77 in H. exact H. Qed.
Definition n2r_78 : cres := CK 2959 n2st_77 (StartupHSMach.HSM.cutl HZ 1 n2q_77).
Local Strategy expand [n2r_78].
Definition n2st_78 : acs := StartupHSMach.HSM.hole_st n2r_78 n2st_77.
Local Strategy expand [n2st_78].
Definition n2q_78 : plan := StartupHSMach.HSM.rest 1 n2q_77.
Local Strategy expand [n2q_78].
Lemma n2pc78 : n2r_78 = CErr 4 (PHandoff HZ) n2st_78.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_78)). Qed.
Lemma n2ln78 : StartupHSMach.HSM.lin 1 n2q_77 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e78 : CK 2959 n2st_77 n2q_77 = CK 2958 n2st_78 n2q_78.
Proof. pose proof n2pc78 as H0. unfold n2r_78 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2958 2959 None n2st_77 n2q_77 n2st_78 hz2 n2ln78 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_77) with n2q_78 in H. exact H. Qed.
Definition n2bc_79 := StartupHSRunCut.RCUT.rcut_bc n2st_78.
Local Strategy expand [n2bc_79].
Definition n2kx_79 := StartupHSRunCut.RCUT.rcut_kx n2st_78.
Local Strategy expand [n2kx_79].
Definition n2l_79_1 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_79 n2kx_79 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_78 ++ STOPS ASAN) 150 (StartupHSRunCut.RCUT.rcut_start n2st_78).
Local Strategy expand [n2l_79_1].
Lemma n2w79_1 : AsanStartupCertNCm.NCM.warm_rcl n2l_79_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_79_2 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_79 n2kx_79 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_78 ++ STOPS ASAN) 150 n2l_79_1.
Local Strategy expand [n2l_79_2].
Lemma n2w79_2 : AsanStartupCertNCm.NCM.warm_rcl n2l_79_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_79_3 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_79 n2kx_79 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_78 ++ STOPS ASAN) 150 n2l_79_2.
Local Strategy expand [n2l_79_3].
Lemma n2w79_3 : AsanStartupCertNCm.NCM.warm_rcl n2l_79_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_79_4 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_79 n2kx_79 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_78 ++ STOPS ASAN) 150 n2l_79_3.
Local Strategy expand [n2l_79_4].
Lemma n2w79_4 : AsanStartupCertNCm.NCM.warm_rcl n2l_79_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2fs_79 : sym_state := StartupHSRunCut.RCUT.rcut_fin ASEGS n2bc_79 n2kx_79 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_78 ++ STOPS ASAN) (BF - (150 + (150 + (150 + (150))))%nat) n2l_79_4.
Local Strategy expand [n2fs_79].
Lemma n2wf79 : StartupHSMach.HSM.warm_ss n2fs_79 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2lg_79 : list sentry := StartupHSMach.HSM.cl_log n2fs_79.
Local Strategy expand [n2lg_79].
Lemma n2wg79 : StartupHSMach.HSM.warm_list n2lg_79 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_79_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [n2xc_79_8].
Definition n2xc_79_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_79 (StartupHSMach.HSM.win n2lg_79 7 8 (length n2lg_79)) n2xc_79_8.
Local Strategy expand [n2xc_79_7].
Lemma n2wx79_7 : StartupHSMach.HSM.warm_pair n2xc_79_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_79_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_79 (StartupHSMach.HSM.win n2lg_79 6 8 (length n2lg_79)) n2xc_79_7.
Local Strategy expand [n2xc_79_6].
Lemma n2wx79_6 : StartupHSMach.HSM.warm_pair n2xc_79_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_79_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_79 (StartupHSMach.HSM.win n2lg_79 5 8 (length n2lg_79)) n2xc_79_6.
Local Strategy expand [n2xc_79_5].
Lemma n2wx79_5 : StartupHSMach.HSM.warm_pair n2xc_79_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_79_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_79 (StartupHSMach.HSM.win n2lg_79 4 8 (length n2lg_79)) n2xc_79_5.
Local Strategy expand [n2xc_79_4].
Lemma n2wx79_4 : StartupHSMach.HSM.warm_pair n2xc_79_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_79_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_79 (StartupHSMach.HSM.win n2lg_79 3 8 (length n2lg_79)) n2xc_79_4.
Local Strategy expand [n2xc_79_3].
Lemma n2wx79_3 : StartupHSMach.HSM.warm_pair n2xc_79_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_79_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_79 (StartupHSMach.HSM.win n2lg_79 2 8 (length n2lg_79)) n2xc_79_3.
Local Strategy expand [n2xc_79_2].
Lemma n2wx79_2 : StartupHSMach.HSM.warm_pair n2xc_79_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_79_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_79 (StartupHSMach.HSM.win n2lg_79 1 8 (length n2lg_79)) n2xc_79_2.
Local Strategy expand [n2xc_79_1].
Lemma n2wx79_1 : StartupHSMach.HSM.warm_pair n2xc_79_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_79_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_79 (StartupHSMach.HSM.win n2lg_79 0 8 (length n2lg_79)) n2xc_79_1.
Local Strategy expand [n2xc_79_0].
Lemma n2wx79_0 : StartupHSMach.HSM.warm_pair n2xc_79_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2xE79 : AxSymExec3B.AX2B.mk_stxs n2bc_79 n2lg_79 AxSymExec3B.AX2B.nt_empty = n2xc_79_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win n2bc_79 n2lg_79 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition n2sc_79 := StartupHSMach.HSM.cl_scan n2bc_79 n2fs_79 n2xc_79_0.
Local Strategy expand [n2sc_79].
Lemma n2ws79 : StartupHSMach.HSM.warm_pair n2sc_79 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2gl_79 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_79)) (fst n2xc_79_0).
Local Strategy expand [n2gl_79].
Lemma n2wl79 : AsanStartupCertN2k.N2K.warm_pt n2gl_79 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_79_0 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_79 (fst n2xc_79_0) n2gl_79 (StartupHSMach.HSM.win (s_know n2fs_79) 0 16 (length (s_know n2fs_79))) (StartupHSMach.HSM.win (fst (fst n2sc_79)) 0 16 (length (s_know n2fs_79))).
Local Strategy expand [n2en_79_0].
Lemma n2we79_0 : StartupHSMach.HSM.warm_list n2en_79_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_79_1 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_79 (fst n2xc_79_0) n2gl_79 (StartupHSMach.HSM.win (s_know n2fs_79) 1 16 (length (s_know n2fs_79))) (StartupHSMach.HSM.win (fst (fst n2sc_79)) 1 16 (length (s_know n2fs_79))).
Local Strategy expand [n2en_79_1].
Lemma n2we79_1 : StartupHSMach.HSM.warm_list n2en_79_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_79_2 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_79 (fst n2xc_79_0) n2gl_79 (StartupHSMach.HSM.win (s_know n2fs_79) 2 16 (length (s_know n2fs_79))) (StartupHSMach.HSM.win (fst (fst n2sc_79)) 2 16 (length (s_know n2fs_79))).
Local Strategy expand [n2en_79_2].
Lemma n2we79_2 : StartupHSMach.HSM.warm_list n2en_79_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_79_3 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_79 (fst n2xc_79_0) n2gl_79 (StartupHSMach.HSM.win (s_know n2fs_79) 3 16 (length (s_know n2fs_79))) (StartupHSMach.HSM.win (fst (fst n2sc_79)) 3 16 (length (s_know n2fs_79))).
Local Strategy expand [n2en_79_3].
Lemma n2we79_3 : StartupHSMach.HSM.warm_list n2en_79_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_79_4 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_79 (fst n2xc_79_0) n2gl_79 (StartupHSMach.HSM.win (s_know n2fs_79) 4 16 (length (s_know n2fs_79))) (StartupHSMach.HSM.win (fst (fst n2sc_79)) 4 16 (length (s_know n2fs_79))).
Local Strategy expand [n2en_79_4].
Lemma n2we79_4 : StartupHSMach.HSM.warm_list n2en_79_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_79_5 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_79 (fst n2xc_79_0) n2gl_79 (StartupHSMach.HSM.win (s_know n2fs_79) 5 16 (length (s_know n2fs_79))) (StartupHSMach.HSM.win (fst (fst n2sc_79)) 5 16 (length (s_know n2fs_79))).
Local Strategy expand [n2en_79_5].
Lemma n2we79_5 : StartupHSMach.HSM.warm_list n2en_79_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_79_6 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_79 (fst n2xc_79_0) n2gl_79 (StartupHSMach.HSM.win (s_know n2fs_79) 6 16 (length (s_know n2fs_79))) (StartupHSMach.HSM.win (fst (fst n2sc_79)) 6 16 (length (s_know n2fs_79))).
Local Strategy expand [n2en_79_6].
Lemma n2we79_6 : StartupHSMach.HSM.warm_list n2en_79_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_79_7 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_79 (fst n2xc_79_0) n2gl_79 (StartupHSMach.HSM.win (s_know n2fs_79) 7 16 (length (s_know n2fs_79))) (StartupHSMach.HSM.win (fst (fst n2sc_79)) 7 16 (length (s_know n2fs_79))).
Local Strategy expand [n2en_79_7].
Lemma n2we79_7 : StartupHSMach.HSM.warm_list n2en_79_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_79_8 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_79 (fst n2xc_79_0) n2gl_79 (StartupHSMach.HSM.win (s_know n2fs_79) 8 16 (length (s_know n2fs_79))) (StartupHSMach.HSM.win (fst (fst n2sc_79)) 8 16 (length (s_know n2fs_79))).
Local Strategy expand [n2en_79_8].
Lemma n2we79_8 : StartupHSMach.HSM.warm_list n2en_79_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_79_9 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_79 (fst n2xc_79_0) n2gl_79 (StartupHSMach.HSM.win (s_know n2fs_79) 9 16 (length (s_know n2fs_79))) (StartupHSMach.HSM.win (fst (fst n2sc_79)) 9 16 (length (s_know n2fs_79))).
Local Strategy expand [n2en_79_9].
Lemma n2we79_9 : StartupHSMach.HSM.warm_list n2en_79_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_79_10 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_79 (fst n2xc_79_0) n2gl_79 (StartupHSMach.HSM.win (s_know n2fs_79) 10 16 (length (s_know n2fs_79))) (StartupHSMach.HSM.win (fst (fst n2sc_79)) 10 16 (length (s_know n2fs_79))).
Local Strategy expand [n2en_79_10].
Lemma n2we79_10 : StartupHSMach.HSM.warm_list n2en_79_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_79_11 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_79 (fst n2xc_79_0) n2gl_79 (StartupHSMach.HSM.win (s_know n2fs_79) 11 16 (length (s_know n2fs_79))) (StartupHSMach.HSM.win (fst (fst n2sc_79)) 11 16 (length (s_know n2fs_79))).
Local Strategy expand [n2en_79_11].
Lemma n2we79_11 : StartupHSMach.HSM.warm_list n2en_79_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_79_12 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_79 (fst n2xc_79_0) n2gl_79 (StartupHSMach.HSM.win (s_know n2fs_79) 12 16 (length (s_know n2fs_79))) (StartupHSMach.HSM.win (fst (fst n2sc_79)) 12 16 (length (s_know n2fs_79))).
Local Strategy expand [n2en_79_12].
Lemma n2we79_12 : StartupHSMach.HSM.warm_list n2en_79_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_79_13 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_79 (fst n2xc_79_0) n2gl_79 (StartupHSMach.HSM.win (s_know n2fs_79) 13 16 (length (s_know n2fs_79))) (StartupHSMach.HSM.win (fst (fst n2sc_79)) 13 16 (length (s_know n2fs_79))).
Local Strategy expand [n2en_79_13].
Lemma n2we79_13 : StartupHSMach.HSM.warm_list n2en_79_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_79_14 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_79 (fst n2xc_79_0) n2gl_79 (StartupHSMach.HSM.win (s_know n2fs_79) 14 16 (length (s_know n2fs_79))) (StartupHSMach.HSM.win (fst (fst n2sc_79)) 14 16 (length (s_know n2fs_79))).
Local Strategy expand [n2en_79_14].
Lemma n2we79_14 : StartupHSMach.HSM.warm_list n2en_79_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_79_15 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_79 (fst n2xc_79_0) n2gl_79 (StartupHSMach.HSM.win (s_know n2fs_79) 15 16 (length (s_know n2fs_79))) (StartupHSMach.HSM.win (fst (fst n2sc_79)) 15 16 (length (s_know n2fs_79))).
Local Strategy expand [n2en_79_15].
Lemma n2we79_15 : StartupHSMach.HSM.warm_list n2en_79_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_79 : list kentry := concat [n2en_79_0; n2en_79_1; n2en_79_2; n2en_79_3; n2en_79_4; n2en_79_5; n2en_79_6; n2en_79_7; n2en_79_8; n2en_79_9; n2en_79_10; n2en_79_11; n2en_79_12; n2en_79_13; n2en_79_14; n2en_79_15].
Local Strategy expand [n2en_79].
Lemma n2eE79 : AxSymExec3B.AX2B.entriesG n2bc_79 (fst n2xc_79_0) n2gl_79 (s_know n2fs_79) (fst (fst n2sc_79)) = n2en_79.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win n2bc_79 (fst n2xc_79_0) n2gl_79 (s_know n2fs_79) (fst (fst n2sc_79)) 16 eq_refl). reflexivity. Qed.
Definition n2st_79 : acs := StartupHSMach.HSM.cl_mk 207 n2st_78 n2fs_79 (StartupHSMach.HSM.cl_kn n2fs_79 n2lg_79 (StartupHSMach.HSM.cl_sp n2bc_79 n2xc_79_0) n2en_79).
Local Strategy expand [n2st_79].
Lemma n2wt79 : StartupHSMach.HSM.warm_acs n2st_79 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2q_79 : plan := StartupHSMach.HSM.rest 1 n2q_78.
Local Strategy expand [n2q_79].
Lemma n2gE79 : StartupHSMach.HSM.cl_log n2fs_79 = n2lg_79.
Proof. exact eq_refl. Qed.
Lemma n2xF79 : StartupHSMach.HSM.cl_stx n2bc_79 n2lg_79 = n2xc_79_0.
Proof. exact n2xE79. Qed.
Lemma n2sE79 : StartupHSMach.HSM.cl_scan n2bc_79 n2fs_79 n2xc_79_0 = n2sc_79.
Proof. exact eq_refl. Qed.
Lemma n2lE79 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_79)) (fst n2xc_79_0) = n2gl_79.
Proof. exact eq_refl. Qed.
Lemma n2eF79 : StartupHSMach.HSM.cl_en n2bc_79 n2fs_79 n2xc_79_0 (StartupHSMach.HSM.cl_scan n2bc_79 n2fs_79 n2xc_79_0) = n2en_79.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite n2sE79. rewrite n2lE79. exact n2eE79. Qed.
Lemma n2cc79 : StartupHSRunCut.RCUT.rcut_close 207 n2bc_79 n2st_78 n2fs_79 = Some n2st_79.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts 207 n2bc_79 n2st_78 n2fs_79). rewrite n2gE79. rewrite n2xF79. rewrite n2eF79. exact eq_refl. Qed.
Lemma n2ra79 : StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_79 n2kx_79 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_78 ++ STOPS ASAN) (150 + (150 + (150 + (150))))%nat (StartupHSRunCut.RCUT.rcut_start n2st_78) = n2l_79_4.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_79_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_79_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_79_3; reflexivity|]. unfold n2l_79_4; reflexivity. Qed.
Lemma n2bk79 : StartupHSRunCut.RCUT.rcut_bc n2st_78 = n2bc_79.
Proof. unfold n2bc_79. reflexivity. Qed.
Lemma n2kk79 : StartupHSRunCut.RCUT.rcut_kx n2st_78 = n2kx_79.
Proof. unfold n2kx_79. reflexivity. Qed.
Lemma n2qr79 : n2q_78 = PRun (AsanStartupCertNCm.NCM.pr_stops n2q_78) (AsanStartupCertNCm.NCM.pr_k n2q_78).
Proof. vm_cast_no_check (@eq_refl plan n2q_78). Qed.
Lemma n2fk79 : fresh_ok 207 n2st_78 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2lq79 : Nat.leb (150 + (150 + (150 + (150))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e79 : CK 2958 n2st_78 n2q_78 = CK 2957 n2st_79 n2q_79.
Proof. pose proof n2cc79 as H0. unfold n2fs_79 in H0. refine (eq_trans (f_equal (fun p => CK 2958 n2st_78 p) n2qr79) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2957 n2st_78 (AsanStartupCertNCm.NCM.pr_stops n2q_78) (AsanStartupCertNCm.NCM.pr_k n2q_78) (150 + (150 + (150 + (150))))%nat n2bc_79 n2kx_79 n2l_79_4 n2st_79 n2bk79 n2kk79 n2fk79 n2lq79 n2ra79 H0) as H. change (AsanStartupCertNCm.NCM.pr_k n2q_78) with n2q_79 in H. exact H. Qed.
Definition n2r_80 : cres := CK 2957 n2st_79 (StartupHSMach.HSM.cutl HZ 1 n2q_79).
Local Strategy expand [n2r_80].
Definition n2st_80 : acs := StartupHSMach.HSM.hole_st n2r_80 n2st_79.
Local Strategy expand [n2st_80].
Definition n2q_80 : plan := StartupHSMach.HSM.rest 1 n2q_79.
Local Strategy expand [n2q_80].
Lemma n2pc80 : n2r_80 = CErr 4 (PHandoff HZ) n2st_80.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_80)). Qed.
Lemma n2ln80 : StartupHSMach.HSM.lin 1 n2q_79 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e80 : CK 2957 n2st_79 n2q_79 = CK 2956 n2st_80 n2q_80.
Proof. pose proof n2pc80 as H0. unfold n2r_80 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2956 2957 None n2st_79 n2q_79 n2st_80 hz2 n2ln80 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_79) with n2q_80 in H. exact H. Qed.
Definition n2r_81 : cres := CK 2956 n2st_80 (StartupHSMach.HSM.cutl HZ 1 n2q_80).
Local Strategy expand [n2r_81].
Definition n2st_81 : acs := StartupHSMach.HSM.hole_st n2r_81 n2st_80.
Local Strategy expand [n2st_81].
Definition n2q_81 : plan := StartupHSMach.HSM.rest 1 n2q_80.
Local Strategy expand [n2q_81].
Lemma n2pc81 : n2r_81 = CErr 4 (PHandoff HZ) n2st_81.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_81)). Qed.
Lemma n2ln81 : StartupHSMach.HSM.lin 1 n2q_80 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e81 : CK 2956 n2st_80 n2q_80 = CK 2955 n2st_81 n2q_81.
Proof. pose proof n2pc81 as H0. unfold n2r_81 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2955 2956 None n2st_80 n2q_80 n2st_81 hz2 n2ln81 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_80) with n2q_81 in H. exact H. Qed.
Definition n2r_82 : cres := CK 2955 n2st_81 (StartupHSMach.HSM.cutl HZ 1 n2q_81).
Local Strategy expand [n2r_82].
Definition n2st_82 : acs := StartupHSMach.HSM.hole_st n2r_82 n2st_81.
Local Strategy expand [n2st_82].
Definition n2q_82 : plan := StartupHSMach.HSM.rest 1 n2q_81.
Local Strategy expand [n2q_82].
Lemma n2pc82 : n2r_82 = CErr 4 (PHandoff HZ) n2st_82.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_82)). Qed.
Lemma n2ln82 : StartupHSMach.HSM.lin 1 n2q_81 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e82 : CK 2955 n2st_81 n2q_81 = CK 2954 n2st_82 n2q_82.
Proof. pose proof n2pc82 as H0. unfold n2r_82 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2954 2955 None n2st_81 n2q_81 n2st_82 hz2 n2ln82 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_81) with n2q_82 in H. exact H. Qed.
Definition n2bc_83 := StartupHSRunCut.RCUT.rcut_bc n2st_82.
Local Strategy expand [n2bc_83].
Definition n2kx_83 := StartupHSRunCut.RCUT.rcut_kx n2st_82.
Local Strategy expand [n2kx_83].
Definition n2l_83_1 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_83 n2kx_83 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_82 ++ STOPS ASAN) 25 (StartupHSRunCut.RCUT.rcut_start n2st_82).
Local Strategy expand [n2l_83_1].
Lemma n2w83_1 : AsanStartupCertNCm.NCM.warm_rcl n2l_83_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_83_2 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_83 n2kx_83 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_82 ++ STOPS ASAN) 25 n2l_83_1.
Local Strategy expand [n2l_83_2].
Lemma n2w83_2 : AsanStartupCertNCm.NCM.warm_rcl n2l_83_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_83_3 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_83 n2kx_83 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_82 ++ STOPS ASAN) 25 n2l_83_2.
Local Strategy expand [n2l_83_3].
Lemma n2w83_3 : AsanStartupCertNCm.NCM.warm_rcl n2l_83_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_83_4 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_83 n2kx_83 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_82 ++ STOPS ASAN) 25 n2l_83_3.
Local Strategy expand [n2l_83_4].
Lemma n2w83_4 : AsanStartupCertNCm.NCM.warm_rcl n2l_83_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_83_5 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_83 n2kx_83 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_82 ++ STOPS ASAN) 25 n2l_83_4.
Local Strategy expand [n2l_83_5].
Lemma n2w83_5 : AsanStartupCertNCm.NCM.warm_rcl n2l_83_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_83_6 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_83 n2kx_83 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_82 ++ STOPS ASAN) 25 n2l_83_5.
Local Strategy expand [n2l_83_6].
Lemma n2w83_6 : AsanStartupCertNCm.NCM.warm_rcl n2l_83_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_83_7 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_83 n2kx_83 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_82 ++ STOPS ASAN) 25 n2l_83_6.
Local Strategy expand [n2l_83_7].
Lemma n2w83_7 : AsanStartupCertNCm.NCM.warm_rcl n2l_83_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_83_8 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_83 n2kx_83 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_82 ++ STOPS ASAN) 25 n2l_83_7.
Local Strategy expand [n2l_83_8].
Lemma n2w83_8 : AsanStartupCertNCm.NCM.warm_rcl n2l_83_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_83_9 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_83 n2kx_83 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_82 ++ STOPS ASAN) 25 n2l_83_8.
Local Strategy expand [n2l_83_9].
Lemma n2w83_9 : AsanStartupCertNCm.NCM.warm_rcl n2l_83_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_83_10 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_83 n2kx_83 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_82 ++ STOPS ASAN) 25 n2l_83_9.
Local Strategy expand [n2l_83_10].
Lemma n2w83_10 : AsanStartupCertNCm.NCM.warm_rcl n2l_83_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_83_11 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_83 n2kx_83 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_82 ++ STOPS ASAN) 25 n2l_83_10.
Local Strategy expand [n2l_83_11].
Lemma n2w83_11 : AsanStartupCertNCm.NCM.warm_rcl n2l_83_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_83_12 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_83 n2kx_83 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_82 ++ STOPS ASAN) 25 n2l_83_11.
Local Strategy expand [n2l_83_12].
Lemma n2w83_12 : AsanStartupCertNCm.NCM.warm_rcl n2l_83_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_83_13 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_83 n2kx_83 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_82 ++ STOPS ASAN) 25 n2l_83_12.
Local Strategy expand [n2l_83_13].
Lemma n2w83_13 : AsanStartupCertNCm.NCM.warm_rcl n2l_83_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_83_14 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_83 n2kx_83 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_82 ++ STOPS ASAN) 25 n2l_83_13.
Local Strategy expand [n2l_83_14].
Lemma n2w83_14 : AsanStartupCertNCm.NCM.warm_rcl n2l_83_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_83_15 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_83 n2kx_83 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_82 ++ STOPS ASAN) 25 n2l_83_14.
Local Strategy expand [n2l_83_15].
Lemma n2w83_15 : AsanStartupCertNCm.NCM.warm_rcl n2l_83_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_83_16 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_83 n2kx_83 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_82 ++ STOPS ASAN) 25 n2l_83_15.
Local Strategy expand [n2l_83_16].
Lemma n2w83_16 : AsanStartupCertNCm.NCM.warm_rcl n2l_83_16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_83_17 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_83 n2kx_83 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_82 ++ STOPS ASAN) 25 n2l_83_16.
Local Strategy expand [n2l_83_17].
Lemma n2w83_17 : AsanStartupCertNCm.NCM.warm_rcl n2l_83_17 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_83_18 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_83 n2kx_83 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_82 ++ STOPS ASAN) 25 n2l_83_17.
Local Strategy expand [n2l_83_18].
Lemma n2w83_18 : AsanStartupCertNCm.NCM.warm_rcl n2l_83_18 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_83_19 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_83 n2kx_83 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_82 ++ STOPS ASAN) 25 n2l_83_18.
Local Strategy expand [n2l_83_19].
Lemma n2w83_19 : AsanStartupCertNCm.NCM.warm_rcl n2l_83_19 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_83_20 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_83 n2kx_83 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_82 ++ STOPS ASAN) 25 n2l_83_19.
Local Strategy expand [n2l_83_20].
Lemma n2w83_20 : AsanStartupCertNCm.NCM.warm_rcl n2l_83_20 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_83_21 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_83 n2kx_83 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_82 ++ STOPS ASAN) 25 n2l_83_20.
Local Strategy expand [n2l_83_21].
Lemma n2w83_21 : AsanStartupCertNCm.NCM.warm_rcl n2l_83_21 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_83_22 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_83 n2kx_83 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_82 ++ STOPS ASAN) 25 n2l_83_21.
Local Strategy expand [n2l_83_22].
Lemma n2w83_22 : AsanStartupCertNCm.NCM.warm_rcl n2l_83_22 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_83_23 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_83 n2kx_83 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_82 ++ STOPS ASAN) 25 n2l_83_22.
Local Strategy expand [n2l_83_23].
Lemma n2w83_23 : AsanStartupCertNCm.NCM.warm_rcl n2l_83_23 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_83_24 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_83 n2kx_83 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_82 ++ STOPS ASAN) 25 n2l_83_23.
Local Strategy expand [n2l_83_24].
Lemma n2w83_24 : AsanStartupCertNCm.NCM.warm_rcl n2l_83_24 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2fs_83 : sym_state := StartupHSRunCut.RCUT.rcut_fin ASEGS n2bc_83 n2kx_83 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_82 ++ STOPS ASAN) (BF - (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25))))))))))))))))))))))))%nat) n2l_83_24.
Local Strategy expand [n2fs_83].
Lemma n2wf83 : StartupHSMach.HSM.warm_ss n2fs_83 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2lg_83 : list sentry := StartupHSMach.HSM.cl_log n2fs_83.
Local Strategy expand [n2lg_83].
Lemma n2wg83 : StartupHSMach.HSM.warm_list n2lg_83 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_83_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [n2xc_83_8].
Definition n2xc_83_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_83 (StartupHSMach.HSM.win n2lg_83 7 8 (length n2lg_83)) n2xc_83_8.
Local Strategy expand [n2xc_83_7].
Lemma n2wx83_7 : StartupHSMach.HSM.warm_pair n2xc_83_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_83_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_83 (StartupHSMach.HSM.win n2lg_83 6 8 (length n2lg_83)) n2xc_83_7.
Local Strategy expand [n2xc_83_6].
Lemma n2wx83_6 : StartupHSMach.HSM.warm_pair n2xc_83_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_83_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_83 (StartupHSMach.HSM.win n2lg_83 5 8 (length n2lg_83)) n2xc_83_6.
Local Strategy expand [n2xc_83_5].
Lemma n2wx83_5 : StartupHSMach.HSM.warm_pair n2xc_83_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_83_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_83 (StartupHSMach.HSM.win n2lg_83 4 8 (length n2lg_83)) n2xc_83_5.
Local Strategy expand [n2xc_83_4].
Lemma n2wx83_4 : StartupHSMach.HSM.warm_pair n2xc_83_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_83_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_83 (StartupHSMach.HSM.win n2lg_83 3 8 (length n2lg_83)) n2xc_83_4.
Local Strategy expand [n2xc_83_3].
Lemma n2wx83_3 : StartupHSMach.HSM.warm_pair n2xc_83_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_83_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_83 (StartupHSMach.HSM.win n2lg_83 2 8 (length n2lg_83)) n2xc_83_3.
Local Strategy expand [n2xc_83_2].
Lemma n2wx83_2 : StartupHSMach.HSM.warm_pair n2xc_83_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_83_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_83 (StartupHSMach.HSM.win n2lg_83 1 8 (length n2lg_83)) n2xc_83_2.
Local Strategy expand [n2xc_83_1].
Lemma n2wx83_1 : StartupHSMach.HSM.warm_pair n2xc_83_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_83_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_83 (StartupHSMach.HSM.win n2lg_83 0 8 (length n2lg_83)) n2xc_83_1.
Local Strategy expand [n2xc_83_0].
Lemma n2wx83_0 : StartupHSMach.HSM.warm_pair n2xc_83_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2xE83 : AxSymExec3B.AX2B.mk_stxs n2bc_83 n2lg_83 AxSymExec3B.AX2B.nt_empty = n2xc_83_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win n2bc_83 n2lg_83 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition n2sc_83 := StartupHSMach.HSM.cl_scan n2bc_83 n2fs_83 n2xc_83_0.
Local Strategy expand [n2sc_83].
Lemma n2ws83 : StartupHSMach.HSM.warm_pair n2sc_83 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2gl_83 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_83)) (fst n2xc_83_0).
Local Strategy expand [n2gl_83].
Lemma n2wl83 : AsanStartupCertN2k.N2K.warm_pt n2gl_83 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_83_0 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_83 (fst n2xc_83_0) n2gl_83 (StartupHSMach.HSM.win (s_know n2fs_83) 0 16 (length (s_know n2fs_83))) (StartupHSMach.HSM.win (fst (fst n2sc_83)) 0 16 (length (s_know n2fs_83))).
Local Strategy expand [n2en_83_0].
Lemma n2we83_0 : StartupHSMach.HSM.warm_list n2en_83_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_83_1 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_83 (fst n2xc_83_0) n2gl_83 (StartupHSMach.HSM.win (s_know n2fs_83) 1 16 (length (s_know n2fs_83))) (StartupHSMach.HSM.win (fst (fst n2sc_83)) 1 16 (length (s_know n2fs_83))).
Local Strategy expand [n2en_83_1].
Lemma n2we83_1 : StartupHSMach.HSM.warm_list n2en_83_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_83_2 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_83 (fst n2xc_83_0) n2gl_83 (StartupHSMach.HSM.win (s_know n2fs_83) 2 16 (length (s_know n2fs_83))) (StartupHSMach.HSM.win (fst (fst n2sc_83)) 2 16 (length (s_know n2fs_83))).
Local Strategy expand [n2en_83_2].
Lemma n2we83_2 : StartupHSMach.HSM.warm_list n2en_83_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_83_3 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_83 (fst n2xc_83_0) n2gl_83 (StartupHSMach.HSM.win (s_know n2fs_83) 3 16 (length (s_know n2fs_83))) (StartupHSMach.HSM.win (fst (fst n2sc_83)) 3 16 (length (s_know n2fs_83))).
Local Strategy expand [n2en_83_3].
Lemma n2we83_3 : StartupHSMach.HSM.warm_list n2en_83_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_83_4 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_83 (fst n2xc_83_0) n2gl_83 (StartupHSMach.HSM.win (s_know n2fs_83) 4 16 (length (s_know n2fs_83))) (StartupHSMach.HSM.win (fst (fst n2sc_83)) 4 16 (length (s_know n2fs_83))).
Local Strategy expand [n2en_83_4].
Lemma n2we83_4 : StartupHSMach.HSM.warm_list n2en_83_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_83_5 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_83 (fst n2xc_83_0) n2gl_83 (StartupHSMach.HSM.win (s_know n2fs_83) 5 16 (length (s_know n2fs_83))) (StartupHSMach.HSM.win (fst (fst n2sc_83)) 5 16 (length (s_know n2fs_83))).
Local Strategy expand [n2en_83_5].
Lemma n2we83_5 : StartupHSMach.HSM.warm_list n2en_83_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_83_6 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_83 (fst n2xc_83_0) n2gl_83 (StartupHSMach.HSM.win (s_know n2fs_83) 6 16 (length (s_know n2fs_83))) (StartupHSMach.HSM.win (fst (fst n2sc_83)) 6 16 (length (s_know n2fs_83))).
Local Strategy expand [n2en_83_6].
Lemma n2we83_6 : StartupHSMach.HSM.warm_list n2en_83_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_83_7 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_83 (fst n2xc_83_0) n2gl_83 (StartupHSMach.HSM.win (s_know n2fs_83) 7 16 (length (s_know n2fs_83))) (StartupHSMach.HSM.win (fst (fst n2sc_83)) 7 16 (length (s_know n2fs_83))).
Local Strategy expand [n2en_83_7].
Lemma n2we83_7 : StartupHSMach.HSM.warm_list n2en_83_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_83_8 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_83 (fst n2xc_83_0) n2gl_83 (StartupHSMach.HSM.win (s_know n2fs_83) 8 16 (length (s_know n2fs_83))) (StartupHSMach.HSM.win (fst (fst n2sc_83)) 8 16 (length (s_know n2fs_83))).
Local Strategy expand [n2en_83_8].
Lemma n2we83_8 : StartupHSMach.HSM.warm_list n2en_83_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_83_9 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_83 (fst n2xc_83_0) n2gl_83 (StartupHSMach.HSM.win (s_know n2fs_83) 9 16 (length (s_know n2fs_83))) (StartupHSMach.HSM.win (fst (fst n2sc_83)) 9 16 (length (s_know n2fs_83))).
Local Strategy expand [n2en_83_9].
Lemma n2we83_9 : StartupHSMach.HSM.warm_list n2en_83_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_83_10 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_83 (fst n2xc_83_0) n2gl_83 (StartupHSMach.HSM.win (s_know n2fs_83) 10 16 (length (s_know n2fs_83))) (StartupHSMach.HSM.win (fst (fst n2sc_83)) 10 16 (length (s_know n2fs_83))).
Local Strategy expand [n2en_83_10].
Lemma n2we83_10 : StartupHSMach.HSM.warm_list n2en_83_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_83_11 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_83 (fst n2xc_83_0) n2gl_83 (StartupHSMach.HSM.win (s_know n2fs_83) 11 16 (length (s_know n2fs_83))) (StartupHSMach.HSM.win (fst (fst n2sc_83)) 11 16 (length (s_know n2fs_83))).
Local Strategy expand [n2en_83_11].
Lemma n2we83_11 : StartupHSMach.HSM.warm_list n2en_83_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_83_12 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_83 (fst n2xc_83_0) n2gl_83 (StartupHSMach.HSM.win (s_know n2fs_83) 12 16 (length (s_know n2fs_83))) (StartupHSMach.HSM.win (fst (fst n2sc_83)) 12 16 (length (s_know n2fs_83))).
Local Strategy expand [n2en_83_12].
Lemma n2we83_12 : StartupHSMach.HSM.warm_list n2en_83_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_83_13 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_83 (fst n2xc_83_0) n2gl_83 (StartupHSMach.HSM.win (s_know n2fs_83) 13 16 (length (s_know n2fs_83))) (StartupHSMach.HSM.win (fst (fst n2sc_83)) 13 16 (length (s_know n2fs_83))).
Local Strategy expand [n2en_83_13].
Lemma n2we83_13 : StartupHSMach.HSM.warm_list n2en_83_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_83_14 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_83 (fst n2xc_83_0) n2gl_83 (StartupHSMach.HSM.win (s_know n2fs_83) 14 16 (length (s_know n2fs_83))) (StartupHSMach.HSM.win (fst (fst n2sc_83)) 14 16 (length (s_know n2fs_83))).
Local Strategy expand [n2en_83_14].
Lemma n2we83_14 : StartupHSMach.HSM.warm_list n2en_83_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_83_15 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_83 (fst n2xc_83_0) n2gl_83 (StartupHSMach.HSM.win (s_know n2fs_83) 15 16 (length (s_know n2fs_83))) (StartupHSMach.HSM.win (fst (fst n2sc_83)) 15 16 (length (s_know n2fs_83))).
Local Strategy expand [n2en_83_15].
Lemma n2we83_15 : StartupHSMach.HSM.warm_list n2en_83_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_83 : list kentry := concat [n2en_83_0; n2en_83_1; n2en_83_2; n2en_83_3; n2en_83_4; n2en_83_5; n2en_83_6; n2en_83_7; n2en_83_8; n2en_83_9; n2en_83_10; n2en_83_11; n2en_83_12; n2en_83_13; n2en_83_14; n2en_83_15].
Local Strategy expand [n2en_83].
Lemma n2eE83 : AxSymExec3B.AX2B.entriesG n2bc_83 (fst n2xc_83_0) n2gl_83 (s_know n2fs_83) (fst (fst n2sc_83)) = n2en_83.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win n2bc_83 (fst n2xc_83_0) n2gl_83 (s_know n2fs_83) (fst (fst n2sc_83)) 16 eq_refl). reflexivity. Qed.
Definition n2st_83 : acs := StartupHSMach.HSM.cl_mk 207 n2st_82 n2fs_83 (StartupHSMach.HSM.cl_kn n2fs_83 n2lg_83 (StartupHSMach.HSM.cl_sp n2bc_83 n2xc_83_0) n2en_83).
Local Strategy expand [n2st_83].
Lemma n2wt83 : StartupHSMach.HSM.warm_acs n2st_83 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2q_83 : plan := StartupHSMach.HSM.rest 1 n2q_82.
Local Strategy expand [n2q_83].
Lemma n2gE83 : StartupHSMach.HSM.cl_log n2fs_83 = n2lg_83.
Proof. exact eq_refl. Qed.
Lemma n2xF83 : StartupHSMach.HSM.cl_stx n2bc_83 n2lg_83 = n2xc_83_0.
Proof. exact n2xE83. Qed.
Lemma n2sE83 : StartupHSMach.HSM.cl_scan n2bc_83 n2fs_83 n2xc_83_0 = n2sc_83.
Proof. exact eq_refl. Qed.
Lemma n2lE83 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_83)) (fst n2xc_83_0) = n2gl_83.
Proof. exact eq_refl. Qed.
Lemma n2eF83 : StartupHSMach.HSM.cl_en n2bc_83 n2fs_83 n2xc_83_0 (StartupHSMach.HSM.cl_scan n2bc_83 n2fs_83 n2xc_83_0) = n2en_83.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite n2sE83. rewrite n2lE83. exact n2eE83. Qed.
Lemma n2cc83 : StartupHSRunCut.RCUT.rcut_close 207 n2bc_83 n2st_82 n2fs_83 = Some n2st_83.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts 207 n2bc_83 n2st_82 n2fs_83). rewrite n2gE83. rewrite n2xF83. rewrite n2eF83. exact eq_refl. Qed.
Lemma n2ra83 : StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_83 n2kx_83 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_82 ++ STOPS ASAN) (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25))))))))))))))))))))))))%nat (StartupHSRunCut.RCUT.rcut_start n2st_82) = n2l_83_24.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_83_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_83_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_83_3; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_83_4; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_83_5; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_83_6; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_83_7; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_83_8; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_83_9; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_83_10; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_83_11; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_83_12; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_83_13; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_83_14; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_83_15; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_83_16; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_83_17; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_83_18; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_83_19; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_83_20; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_83_21; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_83_22; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_83_23; reflexivity|]. unfold n2l_83_24; reflexivity. Qed.
Lemma n2bk83 : StartupHSRunCut.RCUT.rcut_bc n2st_82 = n2bc_83.
Proof. unfold n2bc_83. reflexivity. Qed.
Lemma n2kk83 : StartupHSRunCut.RCUT.rcut_kx n2st_82 = n2kx_83.
Proof. unfold n2kx_83. reflexivity. Qed.
Lemma n2qr83 : n2q_82 = PRun (AsanStartupCertNCm.NCM.pr_stops n2q_82) (AsanStartupCertNCm.NCM.pr_k n2q_82).
Proof. vm_cast_no_check (@eq_refl plan n2q_82). Qed.
Lemma n2fk83 : fresh_ok 207 n2st_82 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2lq83 : Nat.leb (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25))))))))))))))))))))))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e83 : CK 2954 n2st_82 n2q_82 = CK 2953 n2st_83 n2q_83.
Proof. pose proof n2cc83 as H0. unfold n2fs_83 in H0. refine (eq_trans (f_equal (fun p => CK 2954 n2st_82 p) n2qr83) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2953 n2st_82 (AsanStartupCertNCm.NCM.pr_stops n2q_82) (AsanStartupCertNCm.NCM.pr_k n2q_82) (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25))))))))))))))))))))))))%nat n2bc_83 n2kx_83 n2l_83_24 n2st_83 n2bk83 n2kk83 n2fk83 n2lq83 n2ra83 H0) as H. change (AsanStartupCertNCm.NCM.pr_k n2q_82) with n2q_83 in H. exact H. Qed.
Definition n2r_84 : cres := CK 2953 n2st_83 (StartupHSMach.HSM.cutl HZ 1 n2q_83).
Local Strategy expand [n2r_84].
Definition n2st_84 : acs := StartupHSMach.HSM.hole_st n2r_84 n2st_83.
Local Strategy expand [n2st_84].
Definition n2q_84 : plan := StartupHSMach.HSM.rest 1 n2q_83.
Local Strategy expand [n2q_84].
Lemma n2pc84 : n2r_84 = CErr 4 (PHandoff HZ) n2st_84.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_84)). Qed.
Lemma n2ln84 : StartupHSMach.HSM.lin 1 n2q_83 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e84 : CK 2953 n2st_83 n2q_83 = CK 2952 n2st_84 n2q_84.
Proof. pose proof n2pc84 as H0. unfold n2r_84 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2952 2953 None n2st_83 n2q_83 n2st_84 hz2 n2ln84 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_83) with n2q_84 in H. exact H. Qed.
Definition n2r_85 : cres := CK 2952 n2st_84 (StartupHSMach.HSM.cutl HZ 1 n2q_84).
Local Strategy expand [n2r_85].
Definition n2st_85 : acs := StartupHSMach.HSM.hole_st n2r_85 n2st_84.
Local Strategy expand [n2st_85].
Definition n2q_85 : plan := StartupHSMach.HSM.rest 1 n2q_84.
Local Strategy expand [n2q_85].
Lemma n2pc85 : n2r_85 = CErr 4 (PHandoff HZ) n2st_85.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_85)). Qed.
Lemma n2ln85 : StartupHSMach.HSM.lin 1 n2q_84 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e85 : CK 2952 n2st_84 n2q_84 = CK 2951 n2st_85 n2q_85.
Proof. pose proof n2pc85 as H0. unfold n2r_85 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2951 2952 None n2st_84 n2q_84 n2st_85 hz2 n2ln85 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_84) with n2q_85 in H. exact H. Qed.
Definition n2r_86 : cres := CK 2951 n2st_85 (StartupHSMach.HSM.cutl HZ 1 n2q_85).
Local Strategy expand [n2r_86].
Definition n2st_86 : acs := StartupHSMach.HSM.hole_st n2r_86 n2st_85.
Local Strategy expand [n2st_86].
Definition n2q_86 : plan := StartupHSMach.HSM.rest 1 n2q_85.
Local Strategy expand [n2q_86].
Lemma n2pc86 : n2r_86 = CErr 4 (PHandoff HZ) n2st_86.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_86)). Qed.
Lemma n2ln86 : StartupHSMach.HSM.lin 1 n2q_85 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e86 : CK 2951 n2st_85 n2q_85 = CK 2950 n2st_86 n2q_86.
Proof. pose proof n2pc86 as H0. unfold n2r_86 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2950 2951 None n2st_85 n2q_85 n2st_86 hz2 n2ln86 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_85) with n2q_86 in H. exact H. Qed.
Definition n2bc_87 := StartupHSRunCut.RCUT.rcut_bc n2st_86.
Local Strategy expand [n2bc_87].
Definition n2kx_87 := StartupHSRunCut.RCUT.rcut_kx n2st_86.
Local Strategy expand [n2kx_87].
Definition n2l_87_1 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_87 n2kx_87 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_86 ++ STOPS ASAN) 150 (StartupHSRunCut.RCUT.rcut_start n2st_86).
Local Strategy expand [n2l_87_1].
Lemma n2w87_1 : AsanStartupCertNCm.NCM.warm_rcl n2l_87_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_87_2 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_87 n2kx_87 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_86 ++ STOPS ASAN) 150 n2l_87_1.
Local Strategy expand [n2l_87_2].
Lemma n2w87_2 : AsanStartupCertNCm.NCM.warm_rcl n2l_87_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_87_3 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_87 n2kx_87 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_86 ++ STOPS ASAN) 150 n2l_87_2.
Local Strategy expand [n2l_87_3].
Lemma n2w87_3 : AsanStartupCertNCm.NCM.warm_rcl n2l_87_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_87_4 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_87 n2kx_87 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_86 ++ STOPS ASAN) 150 n2l_87_3.
Local Strategy expand [n2l_87_4].
Lemma n2w87_4 : AsanStartupCertNCm.NCM.warm_rcl n2l_87_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2fs_87 : sym_state := StartupHSRunCut.RCUT.rcut_fin ASEGS n2bc_87 n2kx_87 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_86 ++ STOPS ASAN) (BF - (150 + (150 + (150 + (150))))%nat) n2l_87_4.
Local Strategy expand [n2fs_87].
Lemma n2wf87 : StartupHSMach.HSM.warm_ss n2fs_87 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2lg_87 : list sentry := StartupHSMach.HSM.cl_log n2fs_87.
Local Strategy expand [n2lg_87].
Lemma n2wg87 : StartupHSMach.HSM.warm_list n2lg_87 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_87_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [n2xc_87_8].
Definition n2xc_87_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_87 (StartupHSMach.HSM.win n2lg_87 7 8 (length n2lg_87)) n2xc_87_8.
Local Strategy expand [n2xc_87_7].
Lemma n2wx87_7 : StartupHSMach.HSM.warm_pair n2xc_87_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_87_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_87 (StartupHSMach.HSM.win n2lg_87 6 8 (length n2lg_87)) n2xc_87_7.
Local Strategy expand [n2xc_87_6].
Lemma n2wx87_6 : StartupHSMach.HSM.warm_pair n2xc_87_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_87_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_87 (StartupHSMach.HSM.win n2lg_87 5 8 (length n2lg_87)) n2xc_87_6.
Local Strategy expand [n2xc_87_5].
Lemma n2wx87_5 : StartupHSMach.HSM.warm_pair n2xc_87_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_87_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_87 (StartupHSMach.HSM.win n2lg_87 4 8 (length n2lg_87)) n2xc_87_5.
Local Strategy expand [n2xc_87_4].
Lemma n2wx87_4 : StartupHSMach.HSM.warm_pair n2xc_87_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_87_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_87 (StartupHSMach.HSM.win n2lg_87 3 8 (length n2lg_87)) n2xc_87_4.
Local Strategy expand [n2xc_87_3].
Lemma n2wx87_3 : StartupHSMach.HSM.warm_pair n2xc_87_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_87_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_87 (StartupHSMach.HSM.win n2lg_87 2 8 (length n2lg_87)) n2xc_87_3.
Local Strategy expand [n2xc_87_2].
Lemma n2wx87_2 : StartupHSMach.HSM.warm_pair n2xc_87_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_87_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_87 (StartupHSMach.HSM.win n2lg_87 1 8 (length n2lg_87)) n2xc_87_2.
Local Strategy expand [n2xc_87_1].
Lemma n2wx87_1 : StartupHSMach.HSM.warm_pair n2xc_87_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_87_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_87 (StartupHSMach.HSM.win n2lg_87 0 8 (length n2lg_87)) n2xc_87_1.
Local Strategy expand [n2xc_87_0].
Lemma n2wx87_0 : StartupHSMach.HSM.warm_pair n2xc_87_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2xE87 : AxSymExec3B.AX2B.mk_stxs n2bc_87 n2lg_87 AxSymExec3B.AX2B.nt_empty = n2xc_87_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win n2bc_87 n2lg_87 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition n2sc_87 := StartupHSMach.HSM.cl_scan n2bc_87 n2fs_87 n2xc_87_0.
Local Strategy expand [n2sc_87].
Lemma n2ws87 : StartupHSMach.HSM.warm_pair n2sc_87 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2gl_87 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_87)) (fst n2xc_87_0).
Local Strategy expand [n2gl_87].
Lemma n2wl87 : AsanStartupCertN2k.N2K.warm_pt n2gl_87 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_87_0 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_87 (fst n2xc_87_0) n2gl_87 (StartupHSMach.HSM.win (s_know n2fs_87) 0 16 (length (s_know n2fs_87))) (StartupHSMach.HSM.win (fst (fst n2sc_87)) 0 16 (length (s_know n2fs_87))).
Local Strategy expand [n2en_87_0].
Lemma n2we87_0 : StartupHSMach.HSM.warm_list n2en_87_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_87_1 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_87 (fst n2xc_87_0) n2gl_87 (StartupHSMach.HSM.win (s_know n2fs_87) 1 16 (length (s_know n2fs_87))) (StartupHSMach.HSM.win (fst (fst n2sc_87)) 1 16 (length (s_know n2fs_87))).
Local Strategy expand [n2en_87_1].
Lemma n2we87_1 : StartupHSMach.HSM.warm_list n2en_87_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_87_2 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_87 (fst n2xc_87_0) n2gl_87 (StartupHSMach.HSM.win (s_know n2fs_87) 2 16 (length (s_know n2fs_87))) (StartupHSMach.HSM.win (fst (fst n2sc_87)) 2 16 (length (s_know n2fs_87))).
Local Strategy expand [n2en_87_2].
Lemma n2we87_2 : StartupHSMach.HSM.warm_list n2en_87_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_87_3 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_87 (fst n2xc_87_0) n2gl_87 (StartupHSMach.HSM.win (s_know n2fs_87) 3 16 (length (s_know n2fs_87))) (StartupHSMach.HSM.win (fst (fst n2sc_87)) 3 16 (length (s_know n2fs_87))).
Local Strategy expand [n2en_87_3].
Lemma n2we87_3 : StartupHSMach.HSM.warm_list n2en_87_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_87_4 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_87 (fst n2xc_87_0) n2gl_87 (StartupHSMach.HSM.win (s_know n2fs_87) 4 16 (length (s_know n2fs_87))) (StartupHSMach.HSM.win (fst (fst n2sc_87)) 4 16 (length (s_know n2fs_87))).
Local Strategy expand [n2en_87_4].
Lemma n2we87_4 : StartupHSMach.HSM.warm_list n2en_87_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_87_5 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_87 (fst n2xc_87_0) n2gl_87 (StartupHSMach.HSM.win (s_know n2fs_87) 5 16 (length (s_know n2fs_87))) (StartupHSMach.HSM.win (fst (fst n2sc_87)) 5 16 (length (s_know n2fs_87))).
Local Strategy expand [n2en_87_5].
Lemma n2we87_5 : StartupHSMach.HSM.warm_list n2en_87_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_87_6 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_87 (fst n2xc_87_0) n2gl_87 (StartupHSMach.HSM.win (s_know n2fs_87) 6 16 (length (s_know n2fs_87))) (StartupHSMach.HSM.win (fst (fst n2sc_87)) 6 16 (length (s_know n2fs_87))).
Local Strategy expand [n2en_87_6].
Lemma n2we87_6 : StartupHSMach.HSM.warm_list n2en_87_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_87_7 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_87 (fst n2xc_87_0) n2gl_87 (StartupHSMach.HSM.win (s_know n2fs_87) 7 16 (length (s_know n2fs_87))) (StartupHSMach.HSM.win (fst (fst n2sc_87)) 7 16 (length (s_know n2fs_87))).
Local Strategy expand [n2en_87_7].
Lemma n2we87_7 : StartupHSMach.HSM.warm_list n2en_87_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_87_8 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_87 (fst n2xc_87_0) n2gl_87 (StartupHSMach.HSM.win (s_know n2fs_87) 8 16 (length (s_know n2fs_87))) (StartupHSMach.HSM.win (fst (fst n2sc_87)) 8 16 (length (s_know n2fs_87))).
Local Strategy expand [n2en_87_8].
Lemma n2we87_8 : StartupHSMach.HSM.warm_list n2en_87_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_87_9 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_87 (fst n2xc_87_0) n2gl_87 (StartupHSMach.HSM.win (s_know n2fs_87) 9 16 (length (s_know n2fs_87))) (StartupHSMach.HSM.win (fst (fst n2sc_87)) 9 16 (length (s_know n2fs_87))).
Local Strategy expand [n2en_87_9].
Lemma n2we87_9 : StartupHSMach.HSM.warm_list n2en_87_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_87_10 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_87 (fst n2xc_87_0) n2gl_87 (StartupHSMach.HSM.win (s_know n2fs_87) 10 16 (length (s_know n2fs_87))) (StartupHSMach.HSM.win (fst (fst n2sc_87)) 10 16 (length (s_know n2fs_87))).
Local Strategy expand [n2en_87_10].
Lemma n2we87_10 : StartupHSMach.HSM.warm_list n2en_87_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_87_11 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_87 (fst n2xc_87_0) n2gl_87 (StartupHSMach.HSM.win (s_know n2fs_87) 11 16 (length (s_know n2fs_87))) (StartupHSMach.HSM.win (fst (fst n2sc_87)) 11 16 (length (s_know n2fs_87))).
Local Strategy expand [n2en_87_11].
Lemma n2we87_11 : StartupHSMach.HSM.warm_list n2en_87_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_87_12 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_87 (fst n2xc_87_0) n2gl_87 (StartupHSMach.HSM.win (s_know n2fs_87) 12 16 (length (s_know n2fs_87))) (StartupHSMach.HSM.win (fst (fst n2sc_87)) 12 16 (length (s_know n2fs_87))).
Local Strategy expand [n2en_87_12].
Lemma n2we87_12 : StartupHSMach.HSM.warm_list n2en_87_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_87_13 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_87 (fst n2xc_87_0) n2gl_87 (StartupHSMach.HSM.win (s_know n2fs_87) 13 16 (length (s_know n2fs_87))) (StartupHSMach.HSM.win (fst (fst n2sc_87)) 13 16 (length (s_know n2fs_87))).
Local Strategy expand [n2en_87_13].
Lemma n2we87_13 : StartupHSMach.HSM.warm_list n2en_87_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_87_14 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_87 (fst n2xc_87_0) n2gl_87 (StartupHSMach.HSM.win (s_know n2fs_87) 14 16 (length (s_know n2fs_87))) (StartupHSMach.HSM.win (fst (fst n2sc_87)) 14 16 (length (s_know n2fs_87))).
Local Strategy expand [n2en_87_14].
Lemma n2we87_14 : StartupHSMach.HSM.warm_list n2en_87_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_87_15 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_87 (fst n2xc_87_0) n2gl_87 (StartupHSMach.HSM.win (s_know n2fs_87) 15 16 (length (s_know n2fs_87))) (StartupHSMach.HSM.win (fst (fst n2sc_87)) 15 16 (length (s_know n2fs_87))).
Local Strategy expand [n2en_87_15].
Lemma n2we87_15 : StartupHSMach.HSM.warm_list n2en_87_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_87 : list kentry := concat [n2en_87_0; n2en_87_1; n2en_87_2; n2en_87_3; n2en_87_4; n2en_87_5; n2en_87_6; n2en_87_7; n2en_87_8; n2en_87_9; n2en_87_10; n2en_87_11; n2en_87_12; n2en_87_13; n2en_87_14; n2en_87_15].
Local Strategy expand [n2en_87].
Lemma n2eE87 : AxSymExec3B.AX2B.entriesG n2bc_87 (fst n2xc_87_0) n2gl_87 (s_know n2fs_87) (fst (fst n2sc_87)) = n2en_87.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win n2bc_87 (fst n2xc_87_0) n2gl_87 (s_know n2fs_87) (fst (fst n2sc_87)) 16 eq_refl). reflexivity. Qed.
Definition n2st_87 : acs := StartupHSMach.HSM.cl_mk 207 n2st_86 n2fs_87 (StartupHSMach.HSM.cl_kn n2fs_87 n2lg_87 (StartupHSMach.HSM.cl_sp n2bc_87 n2xc_87_0) n2en_87).
Local Strategy expand [n2st_87].
Lemma n2wt87 : StartupHSMach.HSM.warm_acs n2st_87 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2q_87 : plan := StartupHSMach.HSM.rest 1 n2q_86.
Local Strategy expand [n2q_87].
Lemma n2gE87 : StartupHSMach.HSM.cl_log n2fs_87 = n2lg_87.
Proof. exact eq_refl. Qed.
Lemma n2xF87 : StartupHSMach.HSM.cl_stx n2bc_87 n2lg_87 = n2xc_87_0.
Proof. exact n2xE87. Qed.
Lemma n2sE87 : StartupHSMach.HSM.cl_scan n2bc_87 n2fs_87 n2xc_87_0 = n2sc_87.
Proof. exact eq_refl. Qed.
Lemma n2lE87 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_87)) (fst n2xc_87_0) = n2gl_87.
Proof. exact eq_refl. Qed.
Lemma n2eF87 : StartupHSMach.HSM.cl_en n2bc_87 n2fs_87 n2xc_87_0 (StartupHSMach.HSM.cl_scan n2bc_87 n2fs_87 n2xc_87_0) = n2en_87.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite n2sE87. rewrite n2lE87. exact n2eE87. Qed.
Lemma n2cc87 : StartupHSRunCut.RCUT.rcut_close 207 n2bc_87 n2st_86 n2fs_87 = Some n2st_87.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts 207 n2bc_87 n2st_86 n2fs_87). rewrite n2gE87. rewrite n2xF87. rewrite n2eF87. exact eq_refl. Qed.
Lemma n2ra87 : StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_87 n2kx_87 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_86 ++ STOPS ASAN) (150 + (150 + (150 + (150))))%nat (StartupHSRunCut.RCUT.rcut_start n2st_86) = n2l_87_4.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_87_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_87_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_87_3; reflexivity|]. unfold n2l_87_4; reflexivity. Qed.
Lemma n2bk87 : StartupHSRunCut.RCUT.rcut_bc n2st_86 = n2bc_87.
Proof. unfold n2bc_87. reflexivity. Qed.
Lemma n2kk87 : StartupHSRunCut.RCUT.rcut_kx n2st_86 = n2kx_87.
Proof. unfold n2kx_87. reflexivity. Qed.
Lemma n2qr87 : n2q_86 = PRun (AsanStartupCertNCm.NCM.pr_stops n2q_86) (AsanStartupCertNCm.NCM.pr_k n2q_86).
Proof. vm_cast_no_check (@eq_refl plan n2q_86). Qed.
Lemma n2fk87 : fresh_ok 207 n2st_86 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2lq87 : Nat.leb (150 + (150 + (150 + (150))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e87 : CK 2950 n2st_86 n2q_86 = CK 2949 n2st_87 n2q_87.
Proof. pose proof n2cc87 as H0. unfold n2fs_87 in H0. refine (eq_trans (f_equal (fun p => CK 2950 n2st_86 p) n2qr87) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2949 n2st_86 (AsanStartupCertNCm.NCM.pr_stops n2q_86) (AsanStartupCertNCm.NCM.pr_k n2q_86) (150 + (150 + (150 + (150))))%nat n2bc_87 n2kx_87 n2l_87_4 n2st_87 n2bk87 n2kk87 n2fk87 n2lq87 n2ra87 H0) as H. change (AsanStartupCertNCm.NCM.pr_k n2q_86) with n2q_87 in H. exact H. Qed.
Definition n2r_88 : cres := CK 2949 n2st_87 (StartupHSMach.HSM.cutl HZ 1 n2q_87).
Local Strategy expand [n2r_88].
Definition n2st_88 : acs := StartupHSMach.HSM.hole_st n2r_88 n2st_87.
Local Strategy expand [n2st_88].
Definition n2q_88 : plan := StartupHSMach.HSM.rest 1 n2q_87.
Local Strategy expand [n2q_88].
Lemma n2pc88 : n2r_88 = CErr 4 (PHandoff HZ) n2st_88.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_88)). Qed.
Lemma n2ln88 : StartupHSMach.HSM.lin 1 n2q_87 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e88 : CK 2949 n2st_87 n2q_87 = CK 2948 n2st_88 n2q_88.
Proof. pose proof n2pc88 as H0. unfold n2r_88 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2948 2949 None n2st_87 n2q_87 n2st_88 hz2 n2ln88 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_87) with n2q_88 in H. exact H. Qed.
Definition n2r_89 : cres := CK 2948 n2st_88 (StartupHSMach.HSM.cutl HZ 1 n2q_88).
Local Strategy expand [n2r_89].
Definition n2st_89 : acs := StartupHSMach.HSM.hole_st n2r_89 n2st_88.
Local Strategy expand [n2st_89].
Definition n2q_89 : plan := StartupHSMach.HSM.rest 1 n2q_88.
Local Strategy expand [n2q_89].
Lemma n2pc89 : n2r_89 = CErr 4 (PHandoff HZ) n2st_89.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_89)). Qed.
Lemma n2ln89 : StartupHSMach.HSM.lin 1 n2q_88 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e89 : CK 2948 n2st_88 n2q_88 = CK 2947 n2st_89 n2q_89.
Proof. pose proof n2pc89 as H0. unfold n2r_89 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2947 2948 None n2st_88 n2q_88 n2st_89 hz2 n2ln89 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_88) with n2q_89 in H. exact H. Qed.
Definition n2r_90 : cres := CK 2947 n2st_89 (StartupHSMach.HSM.cutl HZ 1 n2q_89).
Local Strategy expand [n2r_90].
Definition n2st_90 : acs := StartupHSMach.HSM.hole_st n2r_90 n2st_89.
Local Strategy expand [n2st_90].
Definition n2q_90 : plan := StartupHSMach.HSM.rest 1 n2q_89.
Local Strategy expand [n2q_90].
Lemma n2pc90 : n2r_90 = CErr 4 (PHandoff HZ) n2st_90.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_90)). Qed.
Lemma n2ln90 : StartupHSMach.HSM.lin 1 n2q_89 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e90 : CK 2947 n2st_89 n2q_89 = CK 2946 n2st_90 n2q_90.
Proof. pose proof n2pc90 as H0. unfold n2r_90 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2946 2947 None n2st_89 n2q_89 n2st_90 hz2 n2ln90 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_89) with n2q_90 in H. exact H. Qed.
Definition n2r_91 : cres := CK 2946 n2st_90 (StartupHSMach.HSM.cutl HZ 1 n2q_90).
Local Strategy expand [n2r_91].
Definition n2st_91 : acs := StartupHSMach.HSM.hole_st n2r_91 n2st_90.
Local Strategy expand [n2st_91].
Definition n2q_91 : plan := StartupHSMach.HSM.rest 1 n2q_90.
Local Strategy expand [n2q_91].
Lemma n2pc91 : n2r_91 = CErr 4 (PHandoff HZ) n2st_91.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_91)). Qed.
Lemma n2ln91 : StartupHSMach.HSM.lin 1 n2q_90 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e91 : CK 2946 n2st_90 n2q_90 = CK 2945 n2st_91 n2q_91.
Proof. pose proof n2pc91 as H0. unfold n2r_91 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2945 2946 None n2st_90 n2q_90 n2st_91 hz2 n2ln91 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_90) with n2q_91 in H. exact H. Qed.
Definition n2r_92 : cres := CK 2945 n2st_91 (StartupHSMach.HSM.cutl HZ 1 n2q_91).
Local Strategy expand [n2r_92].
Definition n2st_92 : acs := StartupHSMach.HSM.hole_st n2r_92 n2st_91.
Local Strategy expand [n2st_92].
Definition n2q_92 : plan := StartupHSMach.HSM.rest 1 n2q_91.
Local Strategy expand [n2q_92].
Lemma n2pc92 : n2r_92 = CErr 4 (PHandoff HZ) n2st_92.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_92)). Qed.
Lemma n2ln92 : StartupHSMach.HSM.lin 1 n2q_91 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e92 : CK 2945 n2st_91 n2q_91 = CK 2944 n2st_92 n2q_92.
Proof. pose proof n2pc92 as H0. unfold n2r_92 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2944 2945 None n2st_91 n2q_91 n2st_92 hz2 n2ln92 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_91) with n2q_92 in H. exact H. Qed.
Definition n2r_93 : cres := CK 2944 n2st_92 (StartupHSMach.HSM.cutl HZ 1 n2q_92).
Local Strategy expand [n2r_93].
Definition n2st_93 : acs := StartupHSMach.HSM.hole_st n2r_93 n2st_92.
Local Strategy expand [n2st_93].
Definition n2q_93 : plan := StartupHSMach.HSM.rest 1 n2q_92.
Local Strategy expand [n2q_93].
Lemma n2pc93 : n2r_93 = CErr 4 (PHandoff HZ) n2st_93.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_93)). Qed.
Lemma n2ln93 : StartupHSMach.HSM.lin 1 n2q_92 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e93 : CK 2944 n2st_92 n2q_92 = CK 2943 n2st_93 n2q_93.
Proof. pose proof n2pc93 as H0. unfold n2r_93 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2943 2944 None n2st_92 n2q_92 n2st_93 hz2 n2ln93 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_92) with n2q_93 in H. exact H. Qed.
Definition n2r_94 : cres := CK 2943 n2st_93 (StartupHSMach.HSM.cutl HZ 1 n2q_93).
Local Strategy expand [n2r_94].
Definition n2st_94 : acs := StartupHSMach.HSM.hole_st n2r_94 n2st_93.
Local Strategy expand [n2st_94].
Definition n2q_94 : plan := StartupHSMach.HSM.rest 1 n2q_93.
Local Strategy expand [n2q_94].
Lemma n2pc94 : n2r_94 = CErr 4 (PHandoff HZ) n2st_94.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_94)). Qed.
Lemma n2ln94 : StartupHSMach.HSM.lin 1 n2q_93 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e94 : CK 2943 n2st_93 n2q_93 = CK 2942 n2st_94 n2q_94.
Proof. pose proof n2pc94 as H0. unfold n2r_94 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2942 2943 None n2st_93 n2q_93 n2st_94 hz2 n2ln94 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_93) with n2q_94 in H. exact H. Qed.
Definition n2r_95 : cres := CK 2942 n2st_94 (StartupHSMach.HSM.cutl HZ 1 n2q_94).
Local Strategy expand [n2r_95].
Definition n2st_95 : acs := StartupHSMach.HSM.hole_st n2r_95 n2st_94.
Local Strategy expand [n2st_95].
Definition n2q_95 : plan := StartupHSMach.HSM.rest 1 n2q_94.
Local Strategy expand [n2q_95].
Lemma n2pc95 : n2r_95 = CErr 4 (PHandoff HZ) n2st_95.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_95)). Qed.
Lemma n2ln95 : StartupHSMach.HSM.lin 1 n2q_94 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e95 : CK 2942 n2st_94 n2q_94 = CK 2941 n2st_95 n2q_95.
Proof. pose proof n2pc95 as H0. unfold n2r_95 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2941 2942 None n2st_94 n2q_94 n2st_95 hz2 n2ln95 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_94) with n2q_95 in H. exact H. Qed.
Definition n2r_96 : cres := CK 2941 n2st_95 (StartupHSMach.HSM.cutl HZ 1 n2q_95).
Local Strategy expand [n2r_96].
Definition n2st_96 : acs := StartupHSMach.HSM.hole_st n2r_96 n2st_95.
Local Strategy expand [n2st_96].
Definition n2q_96 : plan := StartupHSMach.HSM.rest 1 n2q_95.
Local Strategy expand [n2q_96].
Lemma n2pc96 : n2r_96 = CErr 4 (PHandoff HZ) n2st_96.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_96)). Qed.
Lemma n2ln96 : StartupHSMach.HSM.lin 1 n2q_95 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e96 : CK 2941 n2st_95 n2q_95 = CK 2940 n2st_96 n2q_96.
Proof. pose proof n2pc96 as H0. unfold n2r_96 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2940 2941 None n2st_95 n2q_95 n2st_96 hz2 n2ln96 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_95) with n2q_96 in H. exact H. Qed.
Definition n2r_97 : cres := CK 2940 n2st_96 (StartupHSMach.HSM.cutl HZ 1 n2q_96).
Local Strategy expand [n2r_97].
Definition n2st_97 : acs := StartupHSMach.HSM.hole_st n2r_97 n2st_96.
Local Strategy expand [n2st_97].
Definition n2q_97 : plan := StartupHSMach.HSM.rest 1 n2q_96.
Local Strategy expand [n2q_97].
Lemma n2pc97 : n2r_97 = CErr 4 (PHandoff HZ) n2st_97.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_97)). Qed.
Lemma n2ln97 : StartupHSMach.HSM.lin 1 n2q_96 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e97 : CK 2940 n2st_96 n2q_96 = CK 2939 n2st_97 n2q_97.
Proof. pose proof n2pc97 as H0. unfold n2r_97 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2939 2940 None n2st_96 n2q_96 n2st_97 hz2 n2ln97 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_96) with n2q_97 in H. exact H. Qed.
Definition n2r_98 : cres := CK 2939 n2st_97 (StartupHSMach.HSM.cutl HZ 1 n2q_97).
Local Strategy expand [n2r_98].
Definition n2st_98 : acs := StartupHSMach.HSM.hole_st n2r_98 n2st_97.
Local Strategy expand [n2st_98].
Definition n2q_98 : plan := StartupHSMach.HSM.rest 1 n2q_97.
Local Strategy expand [n2q_98].
Lemma n2pc98 : n2r_98 = CErr 4 (PHandoff HZ) n2st_98.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_98)). Qed.
Lemma n2ln98 : StartupHSMach.HSM.lin 1 n2q_97 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e98 : CK 2939 n2st_97 n2q_97 = CK 2938 n2st_98 n2q_98.
Proof. pose proof n2pc98 as H0. unfold n2r_98 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2938 2939 None n2st_97 n2q_97 n2st_98 hz2 n2ln98 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_97) with n2q_98 in H. exact H. Qed.
Definition n2r_99 : cres := CK 2938 n2st_98 (StartupHSMach.HSM.cutl HZ 1 n2q_98).
Local Strategy expand [n2r_99].
Definition n2st_99 : acs := StartupHSMach.HSM.hole_st n2r_99 n2st_98.
Local Strategy expand [n2st_99].
Definition n2q_99 : plan := StartupHSMach.HSM.rest 1 n2q_98.
Local Strategy expand [n2q_99].
Lemma n2pc99 : n2r_99 = CErr 4 (PHandoff HZ) n2st_99.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_99)). Qed.
Lemma n2ln99 : StartupHSMach.HSM.lin 1 n2q_98 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e99 : CK 2938 n2st_98 n2q_98 = CK 2937 n2st_99 n2q_99.
Proof. pose proof n2pc99 as H0. unfold n2r_99 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2937 2938 None n2st_98 n2q_98 n2st_99 hz2 n2ln99 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_98) with n2q_99 in H. exact H. Qed.
Definition n2r_100 : cres := CK 2937 n2st_99 (StartupHSMach.HSM.cutl HZ 1 n2q_99).
Local Strategy expand [n2r_100].
Definition n2st_100 : acs := StartupHSMach.HSM.hole_st n2r_100 n2st_99.
Local Strategy expand [n2st_100].
Definition n2q_100 : plan := StartupHSMach.HSM.rest 1 n2q_99.
Local Strategy expand [n2q_100].
Lemma n2pc100 : n2r_100 = CErr 4 (PHandoff HZ) n2st_100.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_100)). Qed.
Lemma n2ln100 : StartupHSMach.HSM.lin 1 n2q_99 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e100 : CK 2937 n2st_99 n2q_99 = CK 2936 n2st_100 n2q_100.
Proof. pose proof n2pc100 as H0. unfold n2r_100 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2936 2937 None n2st_99 n2q_99 n2st_100 hz2 n2ln100 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_99) with n2q_100 in H. exact H. Qed.
Definition n2r_101 : cres := CK 2936 n2st_100 (StartupHSMach.HSM.cutl HZ 1 n2q_100).
Local Strategy expand [n2r_101].
Definition n2st_101 : acs := StartupHSMach.HSM.hole_st n2r_101 n2st_100.
Local Strategy expand [n2st_101].
Definition n2q_101 : plan := StartupHSMach.HSM.rest 1 n2q_100.
Local Strategy expand [n2q_101].
Lemma n2pc101 : n2r_101 = CErr 4 (PHandoff HZ) n2st_101.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_101)). Qed.
Lemma n2ln101 : StartupHSMach.HSM.lin 1 n2q_100 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e101 : CK 2936 n2st_100 n2q_100 = CK 2935 n2st_101 n2q_101.
Proof. pose proof n2pc101 as H0. unfold n2r_101 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2935 2936 None n2st_100 n2q_100 n2st_101 hz2 n2ln101 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_100) with n2q_101 in H. exact H. Qed.
Definition n2r_102 : cres := CK 2935 n2st_101 (StartupHSMach.HSM.cutl HZ 1 n2q_101).
Local Strategy expand [n2r_102].
Definition n2st_102 : acs := StartupHSMach.HSM.hole_st n2r_102 n2st_101.
Local Strategy expand [n2st_102].
Definition n2q_102 : plan := StartupHSMach.HSM.rest 1 n2q_101.
Local Strategy expand [n2q_102].
Lemma n2pc102 : n2r_102 = CErr 4 (PHandoff HZ) n2st_102.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_102)). Qed.
Lemma n2ln102 : StartupHSMach.HSM.lin 1 n2q_101 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e102 : CK 2935 n2st_101 n2q_101 = CK 2934 n2st_102 n2q_102.
Proof. pose proof n2pc102 as H0. unfold n2r_102 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2934 2935 None n2st_101 n2q_101 n2st_102 hz2 n2ln102 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_101) with n2q_102 in H. exact H. Qed.
Definition n2r_103 : cres := CK 2934 n2st_102 (StartupHSMach.HSM.cutl HZ 1 n2q_102).
Local Strategy expand [n2r_103].
Definition n2st_103 : acs := StartupHSMach.HSM.hole_st n2r_103 n2st_102.
Local Strategy expand [n2st_103].
Definition n2q_103 : plan := StartupHSMach.HSM.rest 1 n2q_102.
Local Strategy expand [n2q_103].
Lemma n2pc103 : n2r_103 = CErr 4 (PHandoff HZ) n2st_103.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_103)). Qed.
Lemma n2ln103 : StartupHSMach.HSM.lin 1 n2q_102 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e103 : CK 2934 n2st_102 n2q_102 = CK 2933 n2st_103 n2q_103.
Proof. pose proof n2pc103 as H0. unfold n2r_103 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2933 2934 None n2st_102 n2q_102 n2st_103 hz2 n2ln103 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_102) with n2q_103 in H. exact H. Qed.
Lemma n2hq2 : n2q_103 = PHandoff (StartupHSMach.HSM.leaf_h n2q_103).
Proof. vm_cast_no_check (@eq_refl plan n2q_103). Qed.
Definition n2ch_2 : acs := StartupHSMach.HSM.opt_st (HSr (StartupHSMach.HSM.leaf_h n2q_103)) n2st_103.
Local Strategy expand [n2ch_2].
Lemma n2hh2 : HSr (StartupHSMach.HSM.leaf_h n2q_103) = Some n2ch_2.
Proof. vm_cast_no_check (@eq_refl (option acs) (Some n2ch_2)). Qed.
Lemma n2hp2 : StartupHSMach.HSM.ent_pre n2st_103 (Some n2ch_2) = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw2_0 : StartupHSMach.HSM.ent_win n2st_103 (Some n2ch_2) 0 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw2_1 : StartupHSMach.HSM.ent_win n2st_103 (Some n2ch_2) 1 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw2_2 : StartupHSMach.HSM.ent_win n2st_103 (Some n2ch_2) 2 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw2_3 : StartupHSMach.HSM.ent_win n2st_103 (Some n2ch_2) 3 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw2_4 : StartupHSMach.HSM.ent_win n2st_103 (Some n2ch_2) 4 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw2_5 : StartupHSMach.HSM.ent_win n2st_103 (Some n2ch_2) 5 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw2_6 : StartupHSMach.HSM.ent_win n2st_103 (Some n2ch_2) 6 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw2_7 : StartupHSMach.HSM.ent_win n2st_103 (Some n2ch_2) 7 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw2_8 : StartupHSMach.HSM.ent_win n2st_103 (Some n2ch_2) 8 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw2_9 : StartupHSMach.HSM.ent_win n2st_103 (Some n2ch_2) 9 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw2_10 : StartupHSMach.HSM.ent_win n2st_103 (Some n2ch_2) 10 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw2_11 : StartupHSMach.HSM.ent_win n2st_103 (Some n2ch_2) 11 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw2_12 : StartupHSMach.HSM.ent_win n2st_103 (Some n2ch_2) 12 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw2_13 : StartupHSMach.HSM.ent_win n2st_103 (Some n2ch_2) 13 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw2_14 : StartupHSMach.HSM.ent_win n2st_103 (Some n2ch_2) 14 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw2_15 : StartupHSMach.HSM.ent_win n2st_103 (Some n2ch_2) 15 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2ha2 : forallb (fun b => b) (map (fun i => StartupHSMach.HSM.ent_win n2st_103 (Some n2ch_2) i 16) (seq 0 16)) = true.
Proof. cbn [seq map forallb]. rewrite n2hw2_0, n2hw2_1, n2hw2_2, n2hw2_3, n2hw2_4, n2hw2_5, n2hw2_6, n2hw2_7, n2hw2_8, n2hw2_9, n2hw2_10, n2hw2_11, n2hw2_12, n2hw2_13, n2hw2_14, n2hw2_15. reflexivity. Qed.
Lemma n2lf2 : CK 2933 n2st_103 n2q_103 = COk (AsanStartupCertNCm.NCM.lf_sh n2q_103).
Proof. refine (eq_trans (f_equal (fun p => CK 2933 n2st_103 p) n2hq2) _). refine (eq_trans (AsanStartupCertN2k.N2K.leaf_ok ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2932 n2st_103 (StartupHSMach.HSM.leaf_h n2q_103) n2ch_2 16 eq_refl n2hh2 n2hp2 n2ha2) _). vm_cast_no_check (@eq_refl cres (COk (AsanStartupCertNCm.NCM.lf_sh n2q_103))). Qed.
Lemma n2pt_T_1 : CK 2971 n2c1_1 n2ca_1 = COk (AsanStartupCertNCm.NCM.lf_sh n2q_65).
Proof. exact (eq_trans n2e29 (eq_trans n2e30 (eq_trans n2e31 (eq_trans n2e32 (eq_trans n2e33 (eq_trans n2e34 (eq_trans n2e35 (eq_trans n2e36 (eq_trans n2e37 (eq_trans n2e38 (eq_trans n2e39 (eq_trans n2e40 (eq_trans n2e41 (eq_trans n2e42 (eq_trans n2e43 (eq_trans n2e44 (eq_trans n2e45 (eq_trans n2e46 (eq_trans n2e47 (eq_trans n2e48 (eq_trans n2e49 (eq_trans n2e50 (eq_trans n2e51 (eq_trans n2e52 (eq_trans n2e53 (eq_trans n2e54 (eq_trans n2e55 (eq_trans n2e56 (eq_trans n2e57 (eq_trans n2e58 (eq_trans n2e59 (eq_trans n2e60 (eq_trans n2e61 (eq_trans n2e62 (eq_trans n2e63 (eq_trans n2e64 (eq_trans n2e65 n2lf1))))))))))))))))))))))))))))))))))))). Qed.
Lemma n2pt_T_2 : CK 2971 n2c2_1 n2cb_1 = COk (AsanStartupCertNCm.NCM.lf_sh n2q_103).
Proof. exact (eq_trans n2e66 (eq_trans n2e67 (eq_trans n2e68 (eq_trans n2e69 (eq_trans n2e70 (eq_trans n2e71 (eq_trans n2e72 (eq_trans n2e73 (eq_trans n2e74 (eq_trans n2e75 (eq_trans n2e76 (eq_trans n2e77 (eq_trans n2e78 (eq_trans n2e79 (eq_trans n2e80 (eq_trans n2e81 (eq_trans n2e82 (eq_trans n2e83 (eq_trans n2e84 (eq_trans n2e85 (eq_trans n2e86 (eq_trans n2e87 (eq_trans n2e88 (eq_trans n2e89 (eq_trans n2e90 (eq_trans n2e91 (eq_trans n2e92 (eq_trans n2e93 (eq_trans n2e94 (eq_trans n2e95 (eq_trans n2e96 (eq_trans n2e97 (eq_trans n2e98 (eq_trans n2e99 (eq_trans n2e100 (eq_trans n2e101 (eq_trans n2e102 (eq_trans n2e103 n2lf2)))))))))))))))))))))))))))))))))))))). Qed.
Lemma n2cS1 : shape_eqb (AsanStartupCertNCm.NCM.lf_sh n2q_65) (AsanStartupCertNCm.NCM.lf_sh n2q_103) = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2pt_T : CK 3000 n2st_0 n2q_0 = COk (AsanStartupCertNCm.NCM.lf_sh n2q_65).
Proof. exact (eq_trans n2e1 (eq_trans n2e2 (eq_trans n2e3 (eq_trans n2e4 (eq_trans n2e5 (eq_trans n2e6 (eq_trans n2e7 (eq_trans n2e8 (eq_trans n2e9 (eq_trans n2e10 (eq_trans n2e11 (eq_trans n2e12 (eq_trans n2e13 (eq_trans n2e14 (eq_trans n2e15 (eq_trans n2e16 (eq_trans n2e17 (eq_trans n2e18 (eq_trans n2e19 (eq_trans n2e20 (eq_trans n2e21 (eq_trans n2e22 (eq_trans n2e23 (eq_trans n2e24 (eq_trans n2e25 (eq_trans n2e26 (eq_trans n2e27 (eq_trans n2e28 (eq_trans (f_equal (fun p => CK 2972 n2st_28 p) n2cq1) (AsanStartupCertNAk.NAK.case2_both ASEGS ITv ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2971 n2st_28 n2cE_1 n2cM_1 n2ca_1 n2cb_1 (AsanStartupCertNCm.NCM.lo_of n2cr_1) (AsanStartupCertNCm.NCM.hi_of n2cr_1) (AsanStartupCertNCm.NCM.lf_sh n2q_65) (AsanStartupCertNCm.NCM.lf_sh n2q_103) n2cs1 n2cm1 n2ck1_1 n2ck1_2 n2pt_T_1 n2pt_T_2 n2cS1)))))))))))))))))))))))))))))). Qed.
Definition n2sh_f : shape := (AsanStartupCertNCm.NCM.lf_sh n2q_65).
Local Strategy expand [n2sh_f].
Lemma n2certT_f : check ASEGS AHS.ITBn ASAN 207 LIMIT_T (XNS ASEGS ASAN 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0
  (AHC.HSB false) 0 400048 3000 None (AHC.stB false) startup_plan_segA = COk n2sh_f.
Proof.
  rewrite <- StartupHSTabs.HST.ITBv_eq. change (AHC.stB false) with n2st_0. change startup_plan_segA with n2q_0.
  fold StartupHSMach.HSM.BFUEL. exact n2pt_T.
Qed.
