(* SPDX-License-Identifier: MIT *)
(* Part 1 of 1 of the target-limit twin (LIMIT_T, XNS, the empty extra / block tables) of the start-up run of stage D on the ASan image for CONFIG_RSEQ = false (startup_plan_segC), checked in the kernel piece by
   piece: every piece state is a plain Definition and every piece lemma is about the piece's own constant, so each
   piece is computed once; the pieces are joined by StartupHSMach.cut_step / check_split_*,
   AsanStartupCertNCm.split_both_c, StartupHSRunCut.rcut_prun_step, AsanStartupCertN2k.leaf_ok and the
   AsanStartupCertNAk steps (PDropRange, PCase2, PBrk2). A state that the next part needs is read back once into a
   literal, with its equation. The table StartupHSTabs.HST.ITDv is forced part by part. The last part joins the paths: n2certT_f is the target-limit check statement with the computed shape n2sh_f. *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AS Require AxSymExec3B.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require Import AsanPlanCore AsanPlan AsanPlanImages AsanNodesWJoin StartupPlanAsan AsanHoleStates AsanHSChains AsanLimitT.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require AsanStartup StartupHSMach StartupHSTabs StartupHSRunCut AsanStartupCertNCm AsanStartupCertN2k AsanStartupCertNAk.
Import ListNotations. Import AX2. Import AP. Import AHS.
Open Scope Z_scope.

Local Notation HZ := StartupHSMach.HSM.HZ.
Local Notation ITv := StartupHSTabs.HST.ITDv.
Local Notation HSr := (AHC.HSD false).
(* chk's step budget (AsanHoleStates.chk's bfuel, a nat count, not an address), StartupHSMach's named constant *)
Local Notation BF := StartupHSMach.HSM.BFUEL.
Local Notation CK F cs p := (check ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF F None cs p).

Definition n2wt_0 : bool := Eval vm_compute in StartupHSMach.HSM.warm StartupHSTabs.HST.ITDv.
Lemma hz2 : HSr HZ = None.
Proof. vm_cast_no_check (@eq_refl (option acs) None). Qed.

Definition n2st_0 : acs := AHC.stD false.
Local Strategy expand [n2st_0].
Definition n2q_0 : plan := startup_plan_segC.
Local Strategy expand [n2q_0].
Definition n2E_1 : expr := AsanStartupCertNCm.NCM.sp_e n2q_0.
Local Strategy expand [n2E_1].
Definition n2M_1 : Z := AsanStartupCertNCm.NCM.sp_mid n2q_0.
Local Strategy expand [n2M_1].
Definition n2er_1 : option (Z * Z) := erange (kn n2st_0) n2E_1.
Local Strategy expand [n2er_1].
Definition n2qa_1 : plan := AsanStartupCertNCm.NCM.sp_k1 n2q_0.
Local Strategy expand [n2qa_1].
Definition n2qb_1 : plan := AsanStartupCertNCm.NCM.sp_k2 n2q_0.
Local Strategy expand [n2qb_1].
Lemma n2sq1 : n2q_0 = PSplit n2E_1 n2M_1 n2qa_1 n2qb_1.
Proof. vm_cast_no_check (@eq_refl plan n2q_0). Qed.
Lemma n2sv1 : expr_vars_lt 394 n2E_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2sr1 : erange (kn n2st_0) n2E_1 = Some ((AsanStartupCertNCm.NCM.lo_of n2er_1), (AsanStartupCertNCm.NCM.hi_of n2er_1)).
Proof. vm_cast_no_check (@eq_refl (option (Z * Z)) n2er_1). Qed.
Definition n2sa_1 : acs := set_kn n2st_0 (KRange n2E_1 (AsanStartupCertNCm.NCM.lo_of n2er_1) n2M_1 :: kn n2st_0).
Local Strategy expand [n2sa_1].
Definition n2sb_1 : acs := set_kn n2st_0 (KRange n2E_1 (n2M_1 + 1) (AsanStartupCertNCm.NCM.hi_of n2er_1) :: kn n2st_0).
Local Strategy expand [n2sb_1].
Lemma n2sm1 : (Z.leb (AsanStartupCertNCm.NCM.lo_of n2er_1) n2M_1 && Z.ltb n2M_1 (AsanStartupCertNCm.NCM.hi_of n2er_1))%bool = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2sp1 : CK 3000 n2st_0 n2q_0 = AsanStartupCertNCm.NCM.comb n2E_1 n2M_1 (CK 2999 n2sa_1 n2qa_1) (CK 2999 n2sb_1 n2qb_1).
Proof. refine (eq_trans (f_equal (fun p => CK 3000 n2st_0 p) n2sq1) _). refine (eq_trans (AsanStartupCertNCm.NCM.split_both_c ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2999 None n2st_0 n2E_1 n2M_1 n2qa_1 n2qb_1 (AsanStartupCertNCm.NCM.lo_of n2er_1) (AsanStartupCertNCm.NCM.hi_of n2er_1) eq_refl n2sv1 n2sr1 n2sm1) _). unfold n2sa_1, n2sb_1. reflexivity. Qed.
Definition n2r_1 : cres := CK 2999 n2sa_1 (StartupHSMach.HSM.cutl HZ 1 n2qa_1).
Local Strategy expand [n2r_1].
Definition n2st_1 : acs := StartupHSMach.HSM.hole_st n2r_1 n2sa_1.
Local Strategy expand [n2st_1].
Definition n2q_1 : plan := StartupHSMach.HSM.rest 1 n2qa_1.
Local Strategy expand [n2q_1].
Lemma n2pc1 : n2r_1 = CErr 4 (PHandoff HZ) n2st_1.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1)). Qed.
Lemma n2ln1 : StartupHSMach.HSM.lin 1 n2qa_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1 : CK 2999 n2sa_1 n2qa_1 = CK 2998 n2st_1 n2q_1.
Proof. pose proof n2pc1 as H0. unfold n2r_1 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2998 2999 None n2sa_1 n2qa_1 n2st_1 hz2 n2ln1 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2qa_1) with n2q_1 in H. exact H. Qed.
Definition n2r_2 : cres := CK 2998 n2st_1 (StartupHSMach.HSM.cutl HZ 1 n2q_1).
Local Strategy expand [n2r_2].
Definition n2st_2 : acs := StartupHSMach.HSM.hole_st n2r_2 n2st_1.
Local Strategy expand [n2st_2].
Definition n2q_2 : plan := StartupHSMach.HSM.rest 1 n2q_1.
Local Strategy expand [n2q_2].
Lemma n2pc2 : n2r_2 = CErr 4 (PHandoff HZ) n2st_2.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_2)). Qed.
Lemma n2ln2 : StartupHSMach.HSM.lin 1 n2q_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e2 : CK 2998 n2st_1 n2q_1 = CK 2997 n2st_2 n2q_2.
Proof. pose proof n2pc2 as H0. unfold n2r_2 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2997 2998 None n2st_1 n2q_1 n2st_2 hz2 n2ln2 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1) with n2q_2 in H. exact H. Qed.
Definition n2r_3 : cres := CK 2997 n2st_2 (StartupHSMach.HSM.cutl HZ 1 n2q_2).
Local Strategy expand [n2r_3].
Definition n2st_3 : acs := StartupHSMach.HSM.hole_st n2r_3 n2st_2.
Local Strategy expand [n2st_3].
Definition n2q_3 : plan := StartupHSMach.HSM.rest 1 n2q_2.
Local Strategy expand [n2q_3].
Lemma n2pc3 : n2r_3 = CErr 4 (PHandoff HZ) n2st_3.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_3)). Qed.
Lemma n2ln3 : StartupHSMach.HSM.lin 1 n2q_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e3 : CK 2997 n2st_2 n2q_2 = CK 2996 n2st_3 n2q_3.
Proof. pose proof n2pc3 as H0. unfold n2r_3 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2996 2997 None n2st_2 n2q_2 n2st_3 hz2 n2ln3 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_2) with n2q_3 in H. exact H. Qed.
Definition n2r_4 : cres := CK 2996 n2st_3 (StartupHSMach.HSM.cutl HZ 1 n2q_3).
Local Strategy expand [n2r_4].
Definition n2st_4 : acs := StartupHSMach.HSM.hole_st n2r_4 n2st_3.
Local Strategy expand [n2st_4].
Definition n2q_4 : plan := StartupHSMach.HSM.rest 1 n2q_3.
Local Strategy expand [n2q_4].
Lemma n2pc4 : n2r_4 = CErr 4 (PHandoff HZ) n2st_4.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_4)). Qed.
Lemma n2ln4 : StartupHSMach.HSM.lin 1 n2q_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e4 : CK 2996 n2st_3 n2q_3 = CK 2995 n2st_4 n2q_4.
Proof. pose proof n2pc4 as H0. unfold n2r_4 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2995 2996 None n2st_3 n2q_3 n2st_4 hz2 n2ln4 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_3) with n2q_4 in H. exact H. Qed.
Definition n2r_5 : cres := CK 2995 n2st_4 (StartupHSMach.HSM.cutl HZ 1 n2q_4).
Local Strategy expand [n2r_5].
Definition n2st_5 : acs := StartupHSMach.HSM.hole_st n2r_5 n2st_4.
Local Strategy expand [n2st_5].
Definition n2q_5 : plan := StartupHSMach.HSM.rest 1 n2q_4.
Local Strategy expand [n2q_5].
Lemma n2pc5 : n2r_5 = CErr 4 (PHandoff HZ) n2st_5.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_5)). Qed.
Lemma n2ln5 : StartupHSMach.HSM.lin 1 n2q_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e5 : CK 2995 n2st_4 n2q_4 = CK 2994 n2st_5 n2q_5.
Proof. pose proof n2pc5 as H0. unfold n2r_5 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2994 2995 None n2st_4 n2q_4 n2st_5 hz2 n2ln5 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_4) with n2q_5 in H. exact H. Qed.
Definition n2bk1_2 : plan := AsanStartupCertNAk.NAK.b2_k1 n2q_5.
Local Strategy expand [n2bk1_2].
Definition n2bk2_2 : plan := AsanStartupCertNAk.NAK.b2_k2 n2q_5.
Local Strategy expand [n2bk2_2].
Lemma n2bq2 : n2q_5 = PBrk2 n2bk1_2 n2bk2_2.
Proof. vm_cast_no_check (@eq_refl plan n2q_5). Qed.
Lemma n2be2 : is_ecall_at ASEGS n2st_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2bo_2 : option (acs * acs) := node_brk2 ASAN LIMIT_T n2st_5.
Local Strategy expand [n2bo_2].
Lemma n2bw2 : StartupHSMach.HSM.warm_opt n2bo_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2ba_2 : acs := StartupHSMach.HSM.brk_a n2bo_2 n2st_5.
Local Strategy expand [n2ba_2].
Definition n2bb_2 : acs := StartupHSMach.HSM.brk_b n2bo_2 n2st_5.
Local Strategy expand [n2bb_2].
Lemma n2bn2 : node_brk2 ASAN LIMIT_T n2st_5 = Some (n2ba_2, n2bb_2).
Proof. vm_cast_no_check (@eq_refl (option (acs * acs)) (Some (n2ba_2, n2bb_2))). Qed.
Definition n2r_6 : cres := CK 2993 n2ba_2 (StartupHSMach.HSM.cutl HZ 1 n2bk1_2).
Local Strategy expand [n2r_6].
Definition n2st_6 : acs := StartupHSMach.HSM.hole_st n2r_6 n2ba_2.
Local Strategy expand [n2st_6].
Definition n2q_6 : plan := StartupHSMach.HSM.rest 1 n2bk1_2.
Local Strategy expand [n2q_6].
Lemma n2pc6 : n2r_6 = CErr 4 (PHandoff HZ) n2st_6.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_6)). Qed.
Lemma n2ln6 : StartupHSMach.HSM.lin 1 n2bk1_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e6 : CK 2993 n2ba_2 n2bk1_2 = CK 2992 n2st_6 n2q_6.
Proof. pose proof n2pc6 as H0. unfold n2r_6 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2992 2993 None n2ba_2 n2bk1_2 n2st_6 hz2 n2ln6 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2bk1_2) with n2q_6 in H. exact H. Qed.
Definition n2r_7 : cres := CK 2992 n2st_6 (StartupHSMach.HSM.cutl HZ 1 n2q_6).
Local Strategy expand [n2r_7].
Definition n2st_7 : acs := StartupHSMach.HSM.hole_st n2r_7 n2st_6.
Local Strategy expand [n2st_7].
Definition n2q_7 : plan := StartupHSMach.HSM.rest 1 n2q_6.
Local Strategy expand [n2q_7].
Lemma n2pc7 : n2r_7 = CErr 4 (PHandoff HZ) n2st_7.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_7)). Qed.
Lemma n2ln7 : StartupHSMach.HSM.lin 1 n2q_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e7 : CK 2992 n2st_6 n2q_6 = CK 2991 n2st_7 n2q_7.
Proof. pose proof n2pc7 as H0. unfold n2r_7 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2991 2992 None n2st_6 n2q_6 n2st_7 hz2 n2ln7 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_6) with n2q_7 in H. exact H. Qed.
Definition n2r_8 : cres := CK 2991 n2st_7 (StartupHSMach.HSM.cutl HZ 1 n2q_7).
Local Strategy expand [n2r_8].
Definition n2st_8 : acs := StartupHSMach.HSM.hole_st n2r_8 n2st_7.
Local Strategy expand [n2st_8].
Definition n2q_8 : plan := StartupHSMach.HSM.rest 1 n2q_7.
Local Strategy expand [n2q_8].
Lemma n2pc8 : n2r_8 = CErr 4 (PHandoff HZ) n2st_8.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_8)). Qed.
Lemma n2ln8 : StartupHSMach.HSM.lin 1 n2q_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e8 : CK 2991 n2st_7 n2q_7 = CK 2990 n2st_8 n2q_8.
Proof. pose proof n2pc8 as H0. unfold n2r_8 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2990 2991 None n2st_7 n2q_7 n2st_8 hz2 n2ln8 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_7) with n2q_8 in H. exact H. Qed.
Definition n2r_9 : cres := CK 2990 n2st_8 (StartupHSMach.HSM.cutl HZ 1 n2q_8).
Local Strategy expand [n2r_9].
Definition n2st_9 : acs := StartupHSMach.HSM.hole_st n2r_9 n2st_8.
Local Strategy expand [n2st_9].
Definition n2q_9 : plan := StartupHSMach.HSM.rest 1 n2q_8.
Local Strategy expand [n2q_9].
Lemma n2pc9 : n2r_9 = CErr 4 (PHandoff HZ) n2st_9.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_9)). Qed.
Lemma n2ln9 : StartupHSMach.HSM.lin 1 n2q_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e9 : CK 2990 n2st_8 n2q_8 = CK 2989 n2st_9 n2q_9.
Proof. pose proof n2pc9 as H0. unfold n2r_9 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2989 2990 None n2st_8 n2q_8 n2st_9 hz2 n2ln9 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_8) with n2q_9 in H. exact H. Qed.
Definition n2r_10 : cres := CK 2989 n2st_9 (StartupHSMach.HSM.cutl HZ 1 n2q_9).
Local Strategy expand [n2r_10].
Definition n2st_10 : acs := StartupHSMach.HSM.hole_st n2r_10 n2st_9.
Local Strategy expand [n2st_10].
Definition n2q_10 : plan := StartupHSMach.HSM.rest 1 n2q_9.
Local Strategy expand [n2q_10].
Lemma n2pc10 : n2r_10 = CErr 4 (PHandoff HZ) n2st_10.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_10)). Qed.
Lemma n2ln10 : StartupHSMach.HSM.lin 1 n2q_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e10 : CK 2989 n2st_9 n2q_9 = CK 2988 n2st_10 n2q_10.
Proof. pose proof n2pc10 as H0. unfold n2r_10 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2988 2989 None n2st_9 n2q_9 n2st_10 hz2 n2ln10 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_9) with n2q_10 in H. exact H. Qed.
Definition n2bc_11 := StartupHSRunCut.RCUT.rcut_bc n2st_10.
Local Strategy expand [n2bc_11].
Definition n2kx_11 := StartupHSRunCut.RCUT.rcut_kx n2st_10.
Local Strategy expand [n2kx_11].
Definition n2l_11_1 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_11 n2kx_11 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_10 ++ STOPS ASAN) 200 (StartupHSRunCut.RCUT.rcut_start n2st_10).
Local Strategy expand [n2l_11_1].
Lemma n2w11_1 : AsanStartupCertNCm.NCM.warm_rcl n2l_11_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_11_2 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_11 n2kx_11 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_10 ++ STOPS ASAN) 200 n2l_11_1.
Local Strategy expand [n2l_11_2].
Lemma n2w11_2 : AsanStartupCertNCm.NCM.warm_rcl n2l_11_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_11_3 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_11 n2kx_11 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_10 ++ STOPS ASAN) 200 n2l_11_2.
Local Strategy expand [n2l_11_3].
Lemma n2w11_3 : AsanStartupCertNCm.NCM.warm_rcl n2l_11_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_11_4 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_11 n2kx_11 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_10 ++ STOPS ASAN) 200 n2l_11_3.
Local Strategy expand [n2l_11_4].
Lemma n2w11_4 : AsanStartupCertNCm.NCM.warm_rcl n2l_11_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_11_5 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_11 n2kx_11 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_10 ++ STOPS ASAN) 200 n2l_11_4.
Local Strategy expand [n2l_11_5].
Lemma n2w11_5 : AsanStartupCertNCm.NCM.warm_rcl n2l_11_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2fs_11 : sym_state := StartupHSRunCut.RCUT.rcut_fin ASEGS n2bc_11 n2kx_11 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_10 ++ STOPS ASAN) (BF - (200 + (200 + (200 + (200 + (200)))))%nat) n2l_11_5.
Local Strategy expand [n2fs_11].
Lemma n2wf11 : StartupHSMach.HSM.warm_ss n2fs_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2lg_11 : list sentry := StartupHSMach.HSM.cl_log n2fs_11.
Local Strategy expand [n2lg_11].
Lemma n2wg11 : StartupHSMach.HSM.warm_list n2lg_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_11_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [n2xc_11_8].
Definition n2xc_11_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_11 (StartupHSMach.HSM.win n2lg_11 7 8 (length n2lg_11)) n2xc_11_8.
Local Strategy expand [n2xc_11_7].
Lemma n2wx11_7 : StartupHSMach.HSM.warm_pair n2xc_11_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_11_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_11 (StartupHSMach.HSM.win n2lg_11 6 8 (length n2lg_11)) n2xc_11_7.
Local Strategy expand [n2xc_11_6].
Lemma n2wx11_6 : StartupHSMach.HSM.warm_pair n2xc_11_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_11_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_11 (StartupHSMach.HSM.win n2lg_11 5 8 (length n2lg_11)) n2xc_11_6.
Local Strategy expand [n2xc_11_5].
Lemma n2wx11_5 : StartupHSMach.HSM.warm_pair n2xc_11_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_11_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_11 (StartupHSMach.HSM.win n2lg_11 4 8 (length n2lg_11)) n2xc_11_5.
Local Strategy expand [n2xc_11_4].
Lemma n2wx11_4 : StartupHSMach.HSM.warm_pair n2xc_11_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_11_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_11 (StartupHSMach.HSM.win n2lg_11 3 8 (length n2lg_11)) n2xc_11_4.
Local Strategy expand [n2xc_11_3].
Lemma n2wx11_3 : StartupHSMach.HSM.warm_pair n2xc_11_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_11_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_11 (StartupHSMach.HSM.win n2lg_11 2 8 (length n2lg_11)) n2xc_11_3.
Local Strategy expand [n2xc_11_2].
Lemma n2wx11_2 : StartupHSMach.HSM.warm_pair n2xc_11_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_11_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_11 (StartupHSMach.HSM.win n2lg_11 1 8 (length n2lg_11)) n2xc_11_2.
Local Strategy expand [n2xc_11_1].
Lemma n2wx11_1 : StartupHSMach.HSM.warm_pair n2xc_11_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_11_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_11 (StartupHSMach.HSM.win n2lg_11 0 8 (length n2lg_11)) n2xc_11_1.
Local Strategy expand [n2xc_11_0].
Lemma n2wx11_0 : StartupHSMach.HSM.warm_pair n2xc_11_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2xE11 : AxSymExec3B.AX2B.mk_stxs n2bc_11 n2lg_11 AxSymExec3B.AX2B.nt_empty = n2xc_11_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win n2bc_11 n2lg_11 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition n2sc_11 := StartupHSMach.HSM.cl_scan n2bc_11 n2fs_11 n2xc_11_0.
Local Strategy expand [n2sc_11].
Lemma n2ws11 : StartupHSMach.HSM.warm_pair n2sc_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2gl_11 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_11)) (fst n2xc_11_0).
Local Strategy expand [n2gl_11].
Lemma n2wl11 : AsanStartupCertN2k.N2K.warm_pt n2gl_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_11_0 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_11 (fst n2xc_11_0) n2gl_11 (StartupHSMach.HSM.win (s_know n2fs_11) 0 16 (length (s_know n2fs_11))) (StartupHSMach.HSM.win (fst (fst n2sc_11)) 0 16 (length (s_know n2fs_11))).
Local Strategy expand [n2en_11_0].
Lemma n2we11_0 : StartupHSMach.HSM.warm_list n2en_11_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_11_1 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_11 (fst n2xc_11_0) n2gl_11 (StartupHSMach.HSM.win (s_know n2fs_11) 1 16 (length (s_know n2fs_11))) (StartupHSMach.HSM.win (fst (fst n2sc_11)) 1 16 (length (s_know n2fs_11))).
Local Strategy expand [n2en_11_1].
Lemma n2we11_1 : StartupHSMach.HSM.warm_list n2en_11_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_11_2 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_11 (fst n2xc_11_0) n2gl_11 (StartupHSMach.HSM.win (s_know n2fs_11) 2 16 (length (s_know n2fs_11))) (StartupHSMach.HSM.win (fst (fst n2sc_11)) 2 16 (length (s_know n2fs_11))).
Local Strategy expand [n2en_11_2].
Lemma n2we11_2 : StartupHSMach.HSM.warm_list n2en_11_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_11_3 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_11 (fst n2xc_11_0) n2gl_11 (StartupHSMach.HSM.win (s_know n2fs_11) 3 16 (length (s_know n2fs_11))) (StartupHSMach.HSM.win (fst (fst n2sc_11)) 3 16 (length (s_know n2fs_11))).
Local Strategy expand [n2en_11_3].
Lemma n2we11_3 : StartupHSMach.HSM.warm_list n2en_11_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_11_4 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_11 (fst n2xc_11_0) n2gl_11 (StartupHSMach.HSM.win (s_know n2fs_11) 4 16 (length (s_know n2fs_11))) (StartupHSMach.HSM.win (fst (fst n2sc_11)) 4 16 (length (s_know n2fs_11))).
Local Strategy expand [n2en_11_4].
Lemma n2we11_4 : StartupHSMach.HSM.warm_list n2en_11_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_11_5 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_11 (fst n2xc_11_0) n2gl_11 (StartupHSMach.HSM.win (s_know n2fs_11) 5 16 (length (s_know n2fs_11))) (StartupHSMach.HSM.win (fst (fst n2sc_11)) 5 16 (length (s_know n2fs_11))).
Local Strategy expand [n2en_11_5].
Lemma n2we11_5 : StartupHSMach.HSM.warm_list n2en_11_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_11_6 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_11 (fst n2xc_11_0) n2gl_11 (StartupHSMach.HSM.win (s_know n2fs_11) 6 16 (length (s_know n2fs_11))) (StartupHSMach.HSM.win (fst (fst n2sc_11)) 6 16 (length (s_know n2fs_11))).
Local Strategy expand [n2en_11_6].
Lemma n2we11_6 : StartupHSMach.HSM.warm_list n2en_11_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_11_7 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_11 (fst n2xc_11_0) n2gl_11 (StartupHSMach.HSM.win (s_know n2fs_11) 7 16 (length (s_know n2fs_11))) (StartupHSMach.HSM.win (fst (fst n2sc_11)) 7 16 (length (s_know n2fs_11))).
Local Strategy expand [n2en_11_7].
Lemma n2we11_7 : StartupHSMach.HSM.warm_list n2en_11_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_11_8 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_11 (fst n2xc_11_0) n2gl_11 (StartupHSMach.HSM.win (s_know n2fs_11) 8 16 (length (s_know n2fs_11))) (StartupHSMach.HSM.win (fst (fst n2sc_11)) 8 16 (length (s_know n2fs_11))).
Local Strategy expand [n2en_11_8].
Lemma n2we11_8 : StartupHSMach.HSM.warm_list n2en_11_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_11_9 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_11 (fst n2xc_11_0) n2gl_11 (StartupHSMach.HSM.win (s_know n2fs_11) 9 16 (length (s_know n2fs_11))) (StartupHSMach.HSM.win (fst (fst n2sc_11)) 9 16 (length (s_know n2fs_11))).
Local Strategy expand [n2en_11_9].
Lemma n2we11_9 : StartupHSMach.HSM.warm_list n2en_11_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_11_10 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_11 (fst n2xc_11_0) n2gl_11 (StartupHSMach.HSM.win (s_know n2fs_11) 10 16 (length (s_know n2fs_11))) (StartupHSMach.HSM.win (fst (fst n2sc_11)) 10 16 (length (s_know n2fs_11))).
Local Strategy expand [n2en_11_10].
Lemma n2we11_10 : StartupHSMach.HSM.warm_list n2en_11_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_11_11 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_11 (fst n2xc_11_0) n2gl_11 (StartupHSMach.HSM.win (s_know n2fs_11) 11 16 (length (s_know n2fs_11))) (StartupHSMach.HSM.win (fst (fst n2sc_11)) 11 16 (length (s_know n2fs_11))).
Local Strategy expand [n2en_11_11].
Lemma n2we11_11 : StartupHSMach.HSM.warm_list n2en_11_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_11_12 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_11 (fst n2xc_11_0) n2gl_11 (StartupHSMach.HSM.win (s_know n2fs_11) 12 16 (length (s_know n2fs_11))) (StartupHSMach.HSM.win (fst (fst n2sc_11)) 12 16 (length (s_know n2fs_11))).
Local Strategy expand [n2en_11_12].
Lemma n2we11_12 : StartupHSMach.HSM.warm_list n2en_11_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_11_13 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_11 (fst n2xc_11_0) n2gl_11 (StartupHSMach.HSM.win (s_know n2fs_11) 13 16 (length (s_know n2fs_11))) (StartupHSMach.HSM.win (fst (fst n2sc_11)) 13 16 (length (s_know n2fs_11))).
Local Strategy expand [n2en_11_13].
Lemma n2we11_13 : StartupHSMach.HSM.warm_list n2en_11_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_11_14 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_11 (fst n2xc_11_0) n2gl_11 (StartupHSMach.HSM.win (s_know n2fs_11) 14 16 (length (s_know n2fs_11))) (StartupHSMach.HSM.win (fst (fst n2sc_11)) 14 16 (length (s_know n2fs_11))).
Local Strategy expand [n2en_11_14].
Lemma n2we11_14 : StartupHSMach.HSM.warm_list n2en_11_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_11_15 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_11 (fst n2xc_11_0) n2gl_11 (StartupHSMach.HSM.win (s_know n2fs_11) 15 16 (length (s_know n2fs_11))) (StartupHSMach.HSM.win (fst (fst n2sc_11)) 15 16 (length (s_know n2fs_11))).
Local Strategy expand [n2en_11_15].
Lemma n2we11_15 : StartupHSMach.HSM.warm_list n2en_11_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_11 : list kentry := concat [n2en_11_0; n2en_11_1; n2en_11_2; n2en_11_3; n2en_11_4; n2en_11_5; n2en_11_6; n2en_11_7; n2en_11_8; n2en_11_9; n2en_11_10; n2en_11_11; n2en_11_12; n2en_11_13; n2en_11_14; n2en_11_15].
Local Strategy expand [n2en_11].
Lemma n2eE11 : AxSymExec3B.AX2B.entriesG n2bc_11 (fst n2xc_11_0) n2gl_11 (s_know n2fs_11) (fst (fst n2sc_11)) = n2en_11.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win n2bc_11 (fst n2xc_11_0) n2gl_11 (s_know n2fs_11) (fst (fst n2sc_11)) 16 eq_refl). reflexivity. Qed.
Definition n2st_11 : acs := StartupHSMach.HSM.cl_mk 394 n2st_10 n2fs_11 (StartupHSMach.HSM.cl_kn n2fs_11 n2lg_11 (StartupHSMach.HSM.cl_sp n2bc_11 n2xc_11_0) n2en_11).
Local Strategy expand [n2st_11].
Lemma n2wt11 : StartupHSMach.HSM.warm_acs n2st_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2q_11 : plan := StartupHSMach.HSM.rest 1 n2q_10.
Local Strategy expand [n2q_11].
Lemma n2gE11 : StartupHSMach.HSM.cl_log n2fs_11 = n2lg_11.
Proof. exact eq_refl. Qed.
Lemma n2xF11 : StartupHSMach.HSM.cl_stx n2bc_11 n2lg_11 = n2xc_11_0.
Proof. exact n2xE11. Qed.
Lemma n2sE11 : StartupHSMach.HSM.cl_scan n2bc_11 n2fs_11 n2xc_11_0 = n2sc_11.
Proof. exact eq_refl. Qed.
Lemma n2lE11 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_11)) (fst n2xc_11_0) = n2gl_11.
Proof. exact eq_refl. Qed.
Lemma n2eF11 : StartupHSMach.HSM.cl_en n2bc_11 n2fs_11 n2xc_11_0 (StartupHSMach.HSM.cl_scan n2bc_11 n2fs_11 n2xc_11_0) = n2en_11.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite n2sE11. rewrite n2lE11. exact n2eE11. Qed.
Lemma n2cc11 : StartupHSRunCut.RCUT.rcut_close 394 n2bc_11 n2st_10 n2fs_11 = Some n2st_11.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts 394 n2bc_11 n2st_10 n2fs_11). rewrite n2gE11. rewrite n2xF11. rewrite n2eF11. exact eq_refl. Qed.
Lemma n2ra11 : StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_11 n2kx_11 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_10 ++ STOPS ASAN) (200 + (200 + (200 + (200 + (200)))))%nat (StartupHSRunCut.RCUT.rcut_start n2st_10) = n2l_11_5.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_11_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_11_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_11_3; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_11_4; reflexivity|]. unfold n2l_11_5; reflexivity. Qed.
Lemma n2bk11 : StartupHSRunCut.RCUT.rcut_bc n2st_10 = n2bc_11.
Proof. unfold n2bc_11. reflexivity. Qed.
Lemma n2kk11 : StartupHSRunCut.RCUT.rcut_kx n2st_10 = n2kx_11.
Proof. unfold n2kx_11. reflexivity. Qed.
Lemma n2qr11 : n2q_10 = PRun (AsanStartupCertNCm.NCM.pr_stops n2q_10) (AsanStartupCertNCm.NCM.pr_k n2q_10).
Proof. vm_cast_no_check (@eq_refl plan n2q_10). Qed.
Lemma n2fk11 : fresh_ok 394 n2st_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2lq11 : Nat.leb (200 + (200 + (200 + (200 + (200)))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e11 : CK 2988 n2st_10 n2q_10 = CK 2987 n2st_11 n2q_11.
Proof. pose proof n2cc11 as H0. unfold n2fs_11 in H0. refine (eq_trans (f_equal (fun p => CK 2988 n2st_10 p) n2qr11) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2987 n2st_10 (AsanStartupCertNCm.NCM.pr_stops n2q_10) (AsanStartupCertNCm.NCM.pr_k n2q_10) (200 + (200 + (200 + (200 + (200)))))%nat n2bc_11 n2kx_11 n2l_11_5 n2st_11 n2bk11 n2kk11 n2fk11 n2lq11 n2ra11 H0) as H. change (AsanStartupCertNCm.NCM.pr_k n2q_10) with n2q_11 in H. exact H. Qed.
Definition n2r_12 : cres := CK 2987 n2st_11 (StartupHSMach.HSM.cutl HZ 1 n2q_11).
Local Strategy expand [n2r_12].
Definition n2st_12 : acs := StartupHSMach.HSM.hole_st n2r_12 n2st_11.
Local Strategy expand [n2st_12].
Definition n2q_12 : plan := StartupHSMach.HSM.rest 1 n2q_11.
Local Strategy expand [n2q_12].
Lemma n2pc12 : n2r_12 = CErr 4 (PHandoff HZ) n2st_12.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_12)). Qed.
Lemma n2ln12 : StartupHSMach.HSM.lin 1 n2q_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e12 : CK 2987 n2st_11 n2q_11 = CK 2986 n2st_12 n2q_12.
Proof. pose proof n2pc12 as H0. unfold n2r_12 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2986 2987 None n2st_11 n2q_11 n2st_12 hz2 n2ln12 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_11) with n2q_12 in H. exact H. Qed.
Definition n2r_13 : cres := CK 2986 n2st_12 (StartupHSMach.HSM.cutl HZ 1 n2q_12).
Local Strategy expand [n2r_13].
Definition n2st_13 : acs := StartupHSMach.HSM.hole_st n2r_13 n2st_12.
Local Strategy expand [n2st_13].
Definition n2q_13 : plan := StartupHSMach.HSM.rest 1 n2q_12.
Local Strategy expand [n2q_13].
Lemma n2pc13 : n2r_13 = CErr 4 (PHandoff HZ) n2st_13.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_13)). Qed.
Lemma n2ln13 : StartupHSMach.HSM.lin 1 n2q_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e13 : CK 2986 n2st_12 n2q_12 = CK 2985 n2st_13 n2q_13.
Proof. pose proof n2pc13 as H0. unfold n2r_13 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2985 2986 None n2st_12 n2q_12 n2st_13 hz2 n2ln13 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_12) with n2q_13 in H. exact H. Qed.
Definition n2r_14 : cres := CK 2985 n2st_13 (StartupHSMach.HSM.cutl HZ 1 n2q_13).
Local Strategy expand [n2r_14].
Definition n2st_14 : acs := StartupHSMach.HSM.hole_st n2r_14 n2st_13.
Local Strategy expand [n2st_14].
Definition n2q_14 : plan := StartupHSMach.HSM.rest 1 n2q_13.
Local Strategy expand [n2q_14].
Lemma n2pc14 : n2r_14 = CErr 4 (PHandoff HZ) n2st_14.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_14)). Qed.
Lemma n2ln14 : StartupHSMach.HSM.lin 1 n2q_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e14 : CK 2985 n2st_13 n2q_13 = CK 2984 n2st_14 n2q_14.
Proof. pose proof n2pc14 as H0. unfold n2r_14 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2984 2985 None n2st_13 n2q_13 n2st_14 hz2 n2ln14 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_13) with n2q_14 in H. exact H. Qed.
Definition n2r_15 : cres := CK 2984 n2st_14 (StartupHSMach.HSM.cutl HZ 1 n2q_14).
Local Strategy expand [n2r_15].
Definition n2st_15 : acs := StartupHSMach.HSM.hole_st n2r_15 n2st_14.
Local Strategy expand [n2st_15].
Definition n2q_15 : plan := StartupHSMach.HSM.rest 1 n2q_14.
Local Strategy expand [n2q_15].
Lemma n2pc15 : n2r_15 = CErr 4 (PHandoff HZ) n2st_15.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_15)). Qed.
Lemma n2ln15 : StartupHSMach.HSM.lin 1 n2q_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e15 : CK 2984 n2st_14 n2q_14 = CK 2983 n2st_15 n2q_15.
Proof. pose proof n2pc15 as H0. unfold n2r_15 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2983 2984 None n2st_14 n2q_14 n2st_15 hz2 n2ln15 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_14) with n2q_15 in H. exact H. Qed.
Definition n2bc_16 := StartupHSRunCut.RCUT.rcut_bc n2st_15.
Local Strategy expand [n2bc_16].
Definition n2kx_16 := StartupHSRunCut.RCUT.rcut_kx n2st_15.
Local Strategy expand [n2kx_16].
Definition n2l_16_1 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_16 n2kx_16 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_15 ++ STOPS ASAN) 200 (StartupHSRunCut.RCUT.rcut_start n2st_15).
Local Strategy expand [n2l_16_1].
Lemma n2w16_1 : AsanStartupCertNCm.NCM.warm_rcl n2l_16_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_16_2 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_16 n2kx_16 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_15 ++ STOPS ASAN) 200 n2l_16_1.
Local Strategy expand [n2l_16_2].
Lemma n2w16_2 : AsanStartupCertNCm.NCM.warm_rcl n2l_16_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_16_3 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_16 n2kx_16 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_15 ++ STOPS ASAN) 200 n2l_16_2.
Local Strategy expand [n2l_16_3].
Lemma n2w16_3 : AsanStartupCertNCm.NCM.warm_rcl n2l_16_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_16_4 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_16 n2kx_16 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_15 ++ STOPS ASAN) 200 n2l_16_3.
Local Strategy expand [n2l_16_4].
Lemma n2w16_4 : AsanStartupCertNCm.NCM.warm_rcl n2l_16_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_16_5 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_16 n2kx_16 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_15 ++ STOPS ASAN) 200 n2l_16_4.
Local Strategy expand [n2l_16_5].
Lemma n2w16_5 : AsanStartupCertNCm.NCM.warm_rcl n2l_16_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2fs_16 : sym_state := StartupHSRunCut.RCUT.rcut_fin ASEGS n2bc_16 n2kx_16 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_15 ++ STOPS ASAN) (BF - (200 + (200 + (200 + (200 + (200)))))%nat) n2l_16_5.
Local Strategy expand [n2fs_16].
Lemma n2wf16 : StartupHSMach.HSM.warm_ss n2fs_16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2lg_16 : list sentry := StartupHSMach.HSM.cl_log n2fs_16.
Local Strategy expand [n2lg_16].
Lemma n2wg16 : StartupHSMach.HSM.warm_list n2lg_16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_16_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [n2xc_16_8].
Definition n2xc_16_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_16 (StartupHSMach.HSM.win n2lg_16 7 8 (length n2lg_16)) n2xc_16_8.
Local Strategy expand [n2xc_16_7].
Lemma n2wx16_7 : StartupHSMach.HSM.warm_pair n2xc_16_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_16_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_16 (StartupHSMach.HSM.win n2lg_16 6 8 (length n2lg_16)) n2xc_16_7.
Local Strategy expand [n2xc_16_6].
Lemma n2wx16_6 : StartupHSMach.HSM.warm_pair n2xc_16_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_16_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_16 (StartupHSMach.HSM.win n2lg_16 5 8 (length n2lg_16)) n2xc_16_6.
Local Strategy expand [n2xc_16_5].
Lemma n2wx16_5 : StartupHSMach.HSM.warm_pair n2xc_16_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_16_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_16 (StartupHSMach.HSM.win n2lg_16 4 8 (length n2lg_16)) n2xc_16_5.
Local Strategy expand [n2xc_16_4].
Lemma n2wx16_4 : StartupHSMach.HSM.warm_pair n2xc_16_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_16_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_16 (StartupHSMach.HSM.win n2lg_16 3 8 (length n2lg_16)) n2xc_16_4.
Local Strategy expand [n2xc_16_3].
Lemma n2wx16_3 : StartupHSMach.HSM.warm_pair n2xc_16_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_16_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_16 (StartupHSMach.HSM.win n2lg_16 2 8 (length n2lg_16)) n2xc_16_3.
Local Strategy expand [n2xc_16_2].
Lemma n2wx16_2 : StartupHSMach.HSM.warm_pair n2xc_16_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_16_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_16 (StartupHSMach.HSM.win n2lg_16 1 8 (length n2lg_16)) n2xc_16_2.
Local Strategy expand [n2xc_16_1].
Lemma n2wx16_1 : StartupHSMach.HSM.warm_pair n2xc_16_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_16_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_16 (StartupHSMach.HSM.win n2lg_16 0 8 (length n2lg_16)) n2xc_16_1.
Local Strategy expand [n2xc_16_0].
Lemma n2wx16_0 : StartupHSMach.HSM.warm_pair n2xc_16_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2xE16 : AxSymExec3B.AX2B.mk_stxs n2bc_16 n2lg_16 AxSymExec3B.AX2B.nt_empty = n2xc_16_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win n2bc_16 n2lg_16 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition n2sc_16 := StartupHSMach.HSM.cl_scan n2bc_16 n2fs_16 n2xc_16_0.
Local Strategy expand [n2sc_16].
Lemma n2ws16 : StartupHSMach.HSM.warm_pair n2sc_16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2gl_16 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_16)) (fst n2xc_16_0).
Local Strategy expand [n2gl_16].
Lemma n2wl16 : AsanStartupCertN2k.N2K.warm_pt n2gl_16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_16_0 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_16 (fst n2xc_16_0) n2gl_16 (StartupHSMach.HSM.win (s_know n2fs_16) 0 16 (length (s_know n2fs_16))) (StartupHSMach.HSM.win (fst (fst n2sc_16)) 0 16 (length (s_know n2fs_16))).
Local Strategy expand [n2en_16_0].
Lemma n2we16_0 : StartupHSMach.HSM.warm_list n2en_16_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_16_1 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_16 (fst n2xc_16_0) n2gl_16 (StartupHSMach.HSM.win (s_know n2fs_16) 1 16 (length (s_know n2fs_16))) (StartupHSMach.HSM.win (fst (fst n2sc_16)) 1 16 (length (s_know n2fs_16))).
Local Strategy expand [n2en_16_1].
Lemma n2we16_1 : StartupHSMach.HSM.warm_list n2en_16_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_16_2 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_16 (fst n2xc_16_0) n2gl_16 (StartupHSMach.HSM.win (s_know n2fs_16) 2 16 (length (s_know n2fs_16))) (StartupHSMach.HSM.win (fst (fst n2sc_16)) 2 16 (length (s_know n2fs_16))).
Local Strategy expand [n2en_16_2].
Lemma n2we16_2 : StartupHSMach.HSM.warm_list n2en_16_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_16_3 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_16 (fst n2xc_16_0) n2gl_16 (StartupHSMach.HSM.win (s_know n2fs_16) 3 16 (length (s_know n2fs_16))) (StartupHSMach.HSM.win (fst (fst n2sc_16)) 3 16 (length (s_know n2fs_16))).
Local Strategy expand [n2en_16_3].
Lemma n2we16_3 : StartupHSMach.HSM.warm_list n2en_16_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_16_4 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_16 (fst n2xc_16_0) n2gl_16 (StartupHSMach.HSM.win (s_know n2fs_16) 4 16 (length (s_know n2fs_16))) (StartupHSMach.HSM.win (fst (fst n2sc_16)) 4 16 (length (s_know n2fs_16))).
Local Strategy expand [n2en_16_4].
Lemma n2we16_4 : StartupHSMach.HSM.warm_list n2en_16_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_16_5 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_16 (fst n2xc_16_0) n2gl_16 (StartupHSMach.HSM.win (s_know n2fs_16) 5 16 (length (s_know n2fs_16))) (StartupHSMach.HSM.win (fst (fst n2sc_16)) 5 16 (length (s_know n2fs_16))).
Local Strategy expand [n2en_16_5].
Lemma n2we16_5 : StartupHSMach.HSM.warm_list n2en_16_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_16_6 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_16 (fst n2xc_16_0) n2gl_16 (StartupHSMach.HSM.win (s_know n2fs_16) 6 16 (length (s_know n2fs_16))) (StartupHSMach.HSM.win (fst (fst n2sc_16)) 6 16 (length (s_know n2fs_16))).
Local Strategy expand [n2en_16_6].
Lemma n2we16_6 : StartupHSMach.HSM.warm_list n2en_16_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_16_7 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_16 (fst n2xc_16_0) n2gl_16 (StartupHSMach.HSM.win (s_know n2fs_16) 7 16 (length (s_know n2fs_16))) (StartupHSMach.HSM.win (fst (fst n2sc_16)) 7 16 (length (s_know n2fs_16))).
Local Strategy expand [n2en_16_7].
Lemma n2we16_7 : StartupHSMach.HSM.warm_list n2en_16_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_16_8 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_16 (fst n2xc_16_0) n2gl_16 (StartupHSMach.HSM.win (s_know n2fs_16) 8 16 (length (s_know n2fs_16))) (StartupHSMach.HSM.win (fst (fst n2sc_16)) 8 16 (length (s_know n2fs_16))).
Local Strategy expand [n2en_16_8].
Lemma n2we16_8 : StartupHSMach.HSM.warm_list n2en_16_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_16_9 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_16 (fst n2xc_16_0) n2gl_16 (StartupHSMach.HSM.win (s_know n2fs_16) 9 16 (length (s_know n2fs_16))) (StartupHSMach.HSM.win (fst (fst n2sc_16)) 9 16 (length (s_know n2fs_16))).
Local Strategy expand [n2en_16_9].
Lemma n2we16_9 : StartupHSMach.HSM.warm_list n2en_16_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_16_10 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_16 (fst n2xc_16_0) n2gl_16 (StartupHSMach.HSM.win (s_know n2fs_16) 10 16 (length (s_know n2fs_16))) (StartupHSMach.HSM.win (fst (fst n2sc_16)) 10 16 (length (s_know n2fs_16))).
Local Strategy expand [n2en_16_10].
Lemma n2we16_10 : StartupHSMach.HSM.warm_list n2en_16_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_16_11 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_16 (fst n2xc_16_0) n2gl_16 (StartupHSMach.HSM.win (s_know n2fs_16) 11 16 (length (s_know n2fs_16))) (StartupHSMach.HSM.win (fst (fst n2sc_16)) 11 16 (length (s_know n2fs_16))).
Local Strategy expand [n2en_16_11].
Lemma n2we16_11 : StartupHSMach.HSM.warm_list n2en_16_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_16_12 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_16 (fst n2xc_16_0) n2gl_16 (StartupHSMach.HSM.win (s_know n2fs_16) 12 16 (length (s_know n2fs_16))) (StartupHSMach.HSM.win (fst (fst n2sc_16)) 12 16 (length (s_know n2fs_16))).
Local Strategy expand [n2en_16_12].
Lemma n2we16_12 : StartupHSMach.HSM.warm_list n2en_16_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_16_13 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_16 (fst n2xc_16_0) n2gl_16 (StartupHSMach.HSM.win (s_know n2fs_16) 13 16 (length (s_know n2fs_16))) (StartupHSMach.HSM.win (fst (fst n2sc_16)) 13 16 (length (s_know n2fs_16))).
Local Strategy expand [n2en_16_13].
Lemma n2we16_13 : StartupHSMach.HSM.warm_list n2en_16_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_16_14 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_16 (fst n2xc_16_0) n2gl_16 (StartupHSMach.HSM.win (s_know n2fs_16) 14 16 (length (s_know n2fs_16))) (StartupHSMach.HSM.win (fst (fst n2sc_16)) 14 16 (length (s_know n2fs_16))).
Local Strategy expand [n2en_16_14].
Lemma n2we16_14 : StartupHSMach.HSM.warm_list n2en_16_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_16_15 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_16 (fst n2xc_16_0) n2gl_16 (StartupHSMach.HSM.win (s_know n2fs_16) 15 16 (length (s_know n2fs_16))) (StartupHSMach.HSM.win (fst (fst n2sc_16)) 15 16 (length (s_know n2fs_16))).
Local Strategy expand [n2en_16_15].
Lemma n2we16_15 : StartupHSMach.HSM.warm_list n2en_16_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_16 : list kentry := concat [n2en_16_0; n2en_16_1; n2en_16_2; n2en_16_3; n2en_16_4; n2en_16_5; n2en_16_6; n2en_16_7; n2en_16_8; n2en_16_9; n2en_16_10; n2en_16_11; n2en_16_12; n2en_16_13; n2en_16_14; n2en_16_15].
Local Strategy expand [n2en_16].
Lemma n2eE16 : AxSymExec3B.AX2B.entriesG n2bc_16 (fst n2xc_16_0) n2gl_16 (s_know n2fs_16) (fst (fst n2sc_16)) = n2en_16.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win n2bc_16 (fst n2xc_16_0) n2gl_16 (s_know n2fs_16) (fst (fst n2sc_16)) 16 eq_refl). reflexivity. Qed.
Definition n2st_16 : acs := StartupHSMach.HSM.cl_mk 394 n2st_15 n2fs_16 (StartupHSMach.HSM.cl_kn n2fs_16 n2lg_16 (StartupHSMach.HSM.cl_sp n2bc_16 n2xc_16_0) n2en_16).
Local Strategy expand [n2st_16].
Lemma n2wt16 : StartupHSMach.HSM.warm_acs n2st_16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2q_16 : plan := StartupHSMach.HSM.rest 1 n2q_15.
Local Strategy expand [n2q_16].
Lemma n2gE16 : StartupHSMach.HSM.cl_log n2fs_16 = n2lg_16.
Proof. exact eq_refl. Qed.
Lemma n2xF16 : StartupHSMach.HSM.cl_stx n2bc_16 n2lg_16 = n2xc_16_0.
Proof. exact n2xE16. Qed.
Lemma n2sE16 : StartupHSMach.HSM.cl_scan n2bc_16 n2fs_16 n2xc_16_0 = n2sc_16.
Proof. exact eq_refl. Qed.
Lemma n2lE16 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_16)) (fst n2xc_16_0) = n2gl_16.
Proof. exact eq_refl. Qed.
Lemma n2eF16 : StartupHSMach.HSM.cl_en n2bc_16 n2fs_16 n2xc_16_0 (StartupHSMach.HSM.cl_scan n2bc_16 n2fs_16 n2xc_16_0) = n2en_16.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite n2sE16. rewrite n2lE16. exact n2eE16. Qed.
Lemma n2cc16 : StartupHSRunCut.RCUT.rcut_close 394 n2bc_16 n2st_15 n2fs_16 = Some n2st_16.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts 394 n2bc_16 n2st_15 n2fs_16). rewrite n2gE16. rewrite n2xF16. rewrite n2eF16. exact eq_refl. Qed.
Lemma n2ra16 : StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_16 n2kx_16 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_15 ++ STOPS ASAN) (200 + (200 + (200 + (200 + (200)))))%nat (StartupHSRunCut.RCUT.rcut_start n2st_15) = n2l_16_5.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_16_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_16_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_16_3; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_16_4; reflexivity|]. unfold n2l_16_5; reflexivity. Qed.
Lemma n2bk16 : StartupHSRunCut.RCUT.rcut_bc n2st_15 = n2bc_16.
Proof. unfold n2bc_16. reflexivity. Qed.
Lemma n2kk16 : StartupHSRunCut.RCUT.rcut_kx n2st_15 = n2kx_16.
Proof. unfold n2kx_16. reflexivity. Qed.
Lemma n2qr16 : n2q_15 = PRun (AsanStartupCertNCm.NCM.pr_stops n2q_15) (AsanStartupCertNCm.NCM.pr_k n2q_15).
Proof. vm_cast_no_check (@eq_refl plan n2q_15). Qed.
Lemma n2fk16 : fresh_ok 394 n2st_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2lq16 : Nat.leb (200 + (200 + (200 + (200 + (200)))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e16 : CK 2983 n2st_15 n2q_15 = CK 2982 n2st_16 n2q_16.
Proof. pose proof n2cc16 as H0. unfold n2fs_16 in H0. refine (eq_trans (f_equal (fun p => CK 2983 n2st_15 p) n2qr16) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2982 n2st_15 (AsanStartupCertNCm.NCM.pr_stops n2q_15) (AsanStartupCertNCm.NCM.pr_k n2q_15) (200 + (200 + (200 + (200 + (200)))))%nat n2bc_16 n2kx_16 n2l_16_5 n2st_16 n2bk16 n2kk16 n2fk16 n2lq16 n2ra16 H0) as H. change (AsanStartupCertNCm.NCM.pr_k n2q_15) with n2q_16 in H. exact H. Qed.
Definition n2r_17 : cres := CK 2982 n2st_16 (StartupHSMach.HSM.cutl HZ 1 n2q_16).
Local Strategy expand [n2r_17].
Definition n2st_17 : acs := StartupHSMach.HSM.hole_st n2r_17 n2st_16.
Local Strategy expand [n2st_17].
Definition n2q_17 : plan := StartupHSMach.HSM.rest 1 n2q_16.
Local Strategy expand [n2q_17].
Lemma n2pc17 : n2r_17 = CErr 4 (PHandoff HZ) n2st_17.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_17)). Qed.
Lemma n2ln17 : StartupHSMach.HSM.lin 1 n2q_16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e17 : CK 2982 n2st_16 n2q_16 = CK 2981 n2st_17 n2q_17.
Proof. pose proof n2pc17 as H0. unfold n2r_17 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2981 2982 None n2st_16 n2q_16 n2st_17 hz2 n2ln17 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_16) with n2q_17 in H. exact H. Qed.
Definition n2r_18 : cres := CK 2981 n2st_17 (StartupHSMach.HSM.cutl HZ 1 n2q_17).
Local Strategy expand [n2r_18].
Definition n2st_18 : acs := StartupHSMach.HSM.hole_st n2r_18 n2st_17.
Local Strategy expand [n2st_18].
Definition n2q_18 : plan := StartupHSMach.HSM.rest 1 n2q_17.
Local Strategy expand [n2q_18].
Lemma n2pc18 : n2r_18 = CErr 4 (PHandoff HZ) n2st_18.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_18)). Qed.
Lemma n2ln18 : StartupHSMach.HSM.lin 1 n2q_17 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e18 : CK 2981 n2st_17 n2q_17 = CK 2980 n2st_18 n2q_18.
Proof. pose proof n2pc18 as H0. unfold n2r_18 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2980 2981 None n2st_17 n2q_17 n2st_18 hz2 n2ln18 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_17) with n2q_18 in H. exact H. Qed.
Definition n2r_19 : cres := CK 2980 n2st_18 (StartupHSMach.HSM.cutl HZ 1 n2q_18).
Local Strategy expand [n2r_19].
Definition n2st_19 : acs := StartupHSMach.HSM.hole_st n2r_19 n2st_18.
Local Strategy expand [n2st_19].
Definition n2q_19 : plan := StartupHSMach.HSM.rest 1 n2q_18.
Local Strategy expand [n2q_19].
Lemma n2pc19 : n2r_19 = CErr 4 (PHandoff HZ) n2st_19.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_19)). Qed.
Lemma n2ln19 : StartupHSMach.HSM.lin 1 n2q_18 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e19 : CK 2980 n2st_18 n2q_18 = CK 2979 n2st_19 n2q_19.
Proof. pose proof n2pc19 as H0. unfold n2r_19 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2979 2980 None n2st_18 n2q_18 n2st_19 hz2 n2ln19 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_18) with n2q_19 in H. exact H. Qed.
Definition n2r_20 : cres := CK 2979 n2st_19 (StartupHSMach.HSM.cutl HZ 1 n2q_19).
Local Strategy expand [n2r_20].
Definition n2st_20 : acs := StartupHSMach.HSM.hole_st n2r_20 n2st_19.
Local Strategy expand [n2st_20].
Definition n2q_20 : plan := StartupHSMach.HSM.rest 1 n2q_19.
Local Strategy expand [n2q_20].
Lemma n2pc20 : n2r_20 = CErr 4 (PHandoff HZ) n2st_20.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_20)). Qed.
Lemma n2ln20 : StartupHSMach.HSM.lin 1 n2q_19 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e20 : CK 2979 n2st_19 n2q_19 = CK 2978 n2st_20 n2q_20.
Proof. pose proof n2pc20 as H0. unfold n2r_20 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2978 2979 None n2st_19 n2q_19 n2st_20 hz2 n2ln20 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_19) with n2q_20 in H. exact H. Qed.
Definition n2r_21 : cres := CK 2978 n2st_20 (StartupHSMach.HSM.cutl HZ 1 n2q_20).
Local Strategy expand [n2r_21].
Definition n2st_21 : acs := StartupHSMach.HSM.hole_st n2r_21 n2st_20.
Local Strategy expand [n2st_21].
Definition n2q_21 : plan := StartupHSMach.HSM.rest 1 n2q_20.
Local Strategy expand [n2q_21].
Lemma n2pc21 : n2r_21 = CErr 4 (PHandoff HZ) n2st_21.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_21)). Qed.
Lemma n2ln21 : StartupHSMach.HSM.lin 1 n2q_20 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e21 : CK 2978 n2st_20 n2q_20 = CK 2977 n2st_21 n2q_21.
Proof. pose proof n2pc21 as H0. unfold n2r_21 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2977 2978 None n2st_20 n2q_20 n2st_21 hz2 n2ln21 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_20) with n2q_21 in H. exact H. Qed.
Definition n2r_22 : cres := CK 2977 n2st_21 (StartupHSMach.HSM.cutl HZ 1 n2q_21).
Local Strategy expand [n2r_22].
Definition n2st_22 : acs := StartupHSMach.HSM.hole_st n2r_22 n2st_21.
Local Strategy expand [n2st_22].
Definition n2q_22 : plan := StartupHSMach.HSM.rest 1 n2q_21.
Local Strategy expand [n2q_22].
Lemma n2pc22 : n2r_22 = CErr 4 (PHandoff HZ) n2st_22.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_22)). Qed.
Lemma n2ln22 : StartupHSMach.HSM.lin 1 n2q_21 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e22 : CK 2977 n2st_21 n2q_21 = CK 2976 n2st_22 n2q_22.
Proof. pose proof n2pc22 as H0. unfold n2r_22 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2976 2977 None n2st_21 n2q_21 n2st_22 hz2 n2ln22 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_21) with n2q_22 in H. exact H. Qed.
Definition n2r_23 : cres := CK 2976 n2st_22 (StartupHSMach.HSM.cutl HZ 1 n2q_22).
Local Strategy expand [n2r_23].
Definition n2st_23 : acs := StartupHSMach.HSM.hole_st n2r_23 n2st_22.
Local Strategy expand [n2st_23].
Definition n2q_23 : plan := StartupHSMach.HSM.rest 1 n2q_22.
Local Strategy expand [n2q_23].
Lemma n2pc23 : n2r_23 = CErr 4 (PHandoff HZ) n2st_23.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_23)). Qed.
Lemma n2ln23 : StartupHSMach.HSM.lin 1 n2q_22 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e23 : CK 2976 n2st_22 n2q_22 = CK 2975 n2st_23 n2q_23.
Proof. pose proof n2pc23 as H0. unfold n2r_23 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2975 2976 None n2st_22 n2q_22 n2st_23 hz2 n2ln23 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_22) with n2q_23 in H. exact H. Qed.
Definition n2r_24 : cres := CK 2975 n2st_23 (StartupHSMach.HSM.cutl HZ 1 n2q_23).
Local Strategy expand [n2r_24].
Definition n2st_24 : acs := StartupHSMach.HSM.hole_st n2r_24 n2st_23.
Local Strategy expand [n2st_24].
Definition n2q_24 : plan := StartupHSMach.HSM.rest 1 n2q_23.
Local Strategy expand [n2q_24].
Lemma n2pc24 : n2r_24 = CErr 4 (PHandoff HZ) n2st_24.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_24)). Qed.
Lemma n2ln24 : StartupHSMach.HSM.lin 1 n2q_23 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e24 : CK 2975 n2st_23 n2q_23 = CK 2974 n2st_24 n2q_24.
Proof. pose proof n2pc24 as H0. unfold n2r_24 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2974 2975 None n2st_23 n2q_23 n2st_24 hz2 n2ln24 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_23) with n2q_24 in H. exact H. Qed.
Definition n2r_25 : cres := CK 2974 n2st_24 (StartupHSMach.HSM.cutl HZ 1 n2q_24).
Local Strategy expand [n2r_25].
Definition n2st_25 : acs := StartupHSMach.HSM.hole_st n2r_25 n2st_24.
Local Strategy expand [n2st_25].
Definition n2q_25 : plan := StartupHSMach.HSM.rest 1 n2q_24.
Local Strategy expand [n2q_25].
Lemma n2pc25 : n2r_25 = CErr 4 (PHandoff HZ) n2st_25.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_25)). Qed.
Lemma n2ln25 : StartupHSMach.HSM.lin 1 n2q_24 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e25 : CK 2974 n2st_24 n2q_24 = CK 2973 n2st_25 n2q_25.
Proof. pose proof n2pc25 as H0. unfold n2r_25 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2973 2974 None n2st_24 n2q_24 n2st_25 hz2 n2ln25 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_24) with n2q_25 in H. exact H. Qed.
Definition n2r_26 : cres := CK 2973 n2st_25 (StartupHSMach.HSM.cutl HZ 1 n2q_25).
Local Strategy expand [n2r_26].
Definition n2st_26 : acs := StartupHSMach.HSM.hole_st n2r_26 n2st_25.
Local Strategy expand [n2st_26].
Definition n2q_26 : plan := StartupHSMach.HSM.rest 1 n2q_25.
Local Strategy expand [n2q_26].
Lemma n2pc26 : n2r_26 = CErr 4 (PHandoff HZ) n2st_26.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_26)). Qed.
Lemma n2ln26 : StartupHSMach.HSM.lin 1 n2q_25 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e26 : CK 2973 n2st_25 n2q_25 = CK 2972 n2st_26 n2q_26.
Proof. pose proof n2pc26 as H0. unfold n2r_26 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2972 2973 None n2st_25 n2q_25 n2st_26 hz2 n2ln26 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_25) with n2q_26 in H. exact H. Qed.
Definition n2r_27 : cres := CK 2972 n2st_26 (StartupHSMach.HSM.cutl HZ 1 n2q_26).
Local Strategy expand [n2r_27].
Definition n2st_27 : acs := StartupHSMach.HSM.hole_st n2r_27 n2st_26.
Local Strategy expand [n2st_27].
Definition n2q_27 : plan := StartupHSMach.HSM.rest 1 n2q_26.
Local Strategy expand [n2q_27].
Lemma n2pc27 : n2r_27 = CErr 4 (PHandoff HZ) n2st_27.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_27)). Qed.
Lemma n2ln27 : StartupHSMach.HSM.lin 1 n2q_26 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e27 : CK 2972 n2st_26 n2q_26 = CK 2971 n2st_27 n2q_27.
Proof. pose proof n2pc27 as H0. unfold n2r_27 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2971 2972 None n2st_26 n2q_26 n2st_27 hz2 n2ln27 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_26) with n2q_27 in H. exact H. Qed.
Definition n2r_28 : cres := CK 2971 n2st_27 (StartupHSMach.HSM.cutl HZ 1 n2q_27).
Local Strategy expand [n2r_28].
Definition n2st_28 : acs := StartupHSMach.HSM.hole_st n2r_28 n2st_27.
Local Strategy expand [n2st_28].
Definition n2q_28 : plan := StartupHSMach.HSM.rest 1 n2q_27.
Local Strategy expand [n2q_28].
Lemma n2pc28 : n2r_28 = CErr 4 (PHandoff HZ) n2st_28.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_28)). Qed.
Lemma n2ln28 : StartupHSMach.HSM.lin 1 n2q_27 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e28 : CK 2971 n2st_27 n2q_27 = CK 2970 n2st_28 n2q_28.
Proof. pose proof n2pc28 as H0. unfold n2r_28 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2970 2971 None n2st_27 n2q_27 n2st_28 hz2 n2ln28 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_27) with n2q_28 in H. exact H. Qed.
Definition n2r_29 : cres := CK 2970 n2st_28 (StartupHSMach.HSM.cutl HZ 1 n2q_28).
Local Strategy expand [n2r_29].
Definition n2st_29 : acs := StartupHSMach.HSM.hole_st n2r_29 n2st_28.
Local Strategy expand [n2st_29].
Definition n2q_29 : plan := StartupHSMach.HSM.rest 1 n2q_28.
Local Strategy expand [n2q_29].
Lemma n2pc29 : n2r_29 = CErr 4 (PHandoff HZ) n2st_29.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_29)). Qed.
Lemma n2ln29 : StartupHSMach.HSM.lin 1 n2q_28 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e29 : CK 2970 n2st_28 n2q_28 = CK 2969 n2st_29 n2q_29.
Proof. pose proof n2pc29 as H0. unfold n2r_29 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2969 2970 None n2st_28 n2q_28 n2st_29 hz2 n2ln29 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_28) with n2q_29 in H. exact H. Qed.
Definition n2r_30 : cres := CK 2969 n2st_29 (StartupHSMach.HSM.cutl HZ 1 n2q_29).
Local Strategy expand [n2r_30].
Definition n2st_30 : acs := StartupHSMach.HSM.hole_st n2r_30 n2st_29.
Local Strategy expand [n2st_30].
Definition n2q_30 : plan := StartupHSMach.HSM.rest 1 n2q_29.
Local Strategy expand [n2q_30].
Lemma n2pc30 : n2r_30 = CErr 4 (PHandoff HZ) n2st_30.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_30)). Qed.
Lemma n2ln30 : StartupHSMach.HSM.lin 1 n2q_29 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e30 : CK 2969 n2st_29 n2q_29 = CK 2968 n2st_30 n2q_30.
Proof. pose proof n2pc30 as H0. unfold n2r_30 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2968 2969 None n2st_29 n2q_29 n2st_30 hz2 n2ln30 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_29) with n2q_30 in H. exact H. Qed.
Definition n2r_31 : cres := CK 2968 n2st_30 (StartupHSMach.HSM.cutl HZ 1 n2q_30).
Local Strategy expand [n2r_31].
Definition n2st_31 : acs := StartupHSMach.HSM.hole_st n2r_31 n2st_30.
Local Strategy expand [n2st_31].
Definition n2q_31 : plan := StartupHSMach.HSM.rest 1 n2q_30.
Local Strategy expand [n2q_31].
Lemma n2pc31 : n2r_31 = CErr 4 (PHandoff HZ) n2st_31.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_31)). Qed.
Lemma n2ln31 : StartupHSMach.HSM.lin 1 n2q_30 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e31 : CK 2968 n2st_30 n2q_30 = CK 2967 n2st_31 n2q_31.
Proof. pose proof n2pc31 as H0. unfold n2r_31 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2967 2968 None n2st_30 n2q_30 n2st_31 hz2 n2ln31 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_30) with n2q_31 in H. exact H. Qed.
Definition n2r_32 : cres := CK 2967 n2st_31 (StartupHSMach.HSM.cutl HZ 1 n2q_31).
Local Strategy expand [n2r_32].
Definition n2st_32 : acs := StartupHSMach.HSM.hole_st n2r_32 n2st_31.
Local Strategy expand [n2st_32].
Definition n2q_32 : plan := StartupHSMach.HSM.rest 1 n2q_31.
Local Strategy expand [n2q_32].
Lemma n2pc32 : n2r_32 = CErr 4 (PHandoff HZ) n2st_32.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_32)). Qed.
Lemma n2ln32 : StartupHSMach.HSM.lin 1 n2q_31 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e32 : CK 2967 n2st_31 n2q_31 = CK 2966 n2st_32 n2q_32.
Proof. pose proof n2pc32 as H0. unfold n2r_32 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2966 2967 None n2st_31 n2q_31 n2st_32 hz2 n2ln32 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_31) with n2q_32 in H. exact H. Qed.
Definition n2r_33 : cres := CK 2966 n2st_32 (StartupHSMach.HSM.cutl HZ 1 n2q_32).
Local Strategy expand [n2r_33].
Definition n2st_33 : acs := StartupHSMach.HSM.hole_st n2r_33 n2st_32.
Local Strategy expand [n2st_33].
Definition n2q_33 : plan := StartupHSMach.HSM.rest 1 n2q_32.
Local Strategy expand [n2q_33].
Lemma n2pc33 : n2r_33 = CErr 4 (PHandoff HZ) n2st_33.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_33)). Qed.
Lemma n2ln33 : StartupHSMach.HSM.lin 1 n2q_32 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e33 : CK 2966 n2st_32 n2q_32 = CK 2965 n2st_33 n2q_33.
Proof. pose proof n2pc33 as H0. unfold n2r_33 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2965 2966 None n2st_32 n2q_32 n2st_33 hz2 n2ln33 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_32) with n2q_33 in H. exact H. Qed.
Definition n2r_34 : cres := CK 2965 n2st_33 (StartupHSMach.HSM.cutl HZ 1 n2q_33).
Local Strategy expand [n2r_34].
Definition n2st_34 : acs := StartupHSMach.HSM.hole_st n2r_34 n2st_33.
Local Strategy expand [n2st_34].
Definition n2q_34 : plan := StartupHSMach.HSM.rest 1 n2q_33.
Local Strategy expand [n2q_34].
Lemma n2pc34 : n2r_34 = CErr 4 (PHandoff HZ) n2st_34.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_34)). Qed.
Lemma n2ln34 : StartupHSMach.HSM.lin 1 n2q_33 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e34 : CK 2965 n2st_33 n2q_33 = CK 2964 n2st_34 n2q_34.
Proof. pose proof n2pc34 as H0. unfold n2r_34 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2964 2965 None n2st_33 n2q_33 n2st_34 hz2 n2ln34 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_33) with n2q_34 in H. exact H. Qed.
Definition n2r_35 : cres := CK 2964 n2st_34 (StartupHSMach.HSM.cutl HZ 1 n2q_34).
Local Strategy expand [n2r_35].
Definition n2st_35 : acs := StartupHSMach.HSM.hole_st n2r_35 n2st_34.
Local Strategy expand [n2st_35].
Definition n2q_35 : plan := StartupHSMach.HSM.rest 1 n2q_34.
Local Strategy expand [n2q_35].
Lemma n2pc35 : n2r_35 = CErr 4 (PHandoff HZ) n2st_35.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_35)). Qed.
Lemma n2ln35 : StartupHSMach.HSM.lin 1 n2q_34 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e35 : CK 2964 n2st_34 n2q_34 = CK 2963 n2st_35 n2q_35.
Proof. pose proof n2pc35 as H0. unfold n2r_35 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2963 2964 None n2st_34 n2q_34 n2st_35 hz2 n2ln35 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_34) with n2q_35 in H. exact H. Qed.
Definition n2r_36 : cres := CK 2963 n2st_35 (StartupHSMach.HSM.cutl HZ 1 n2q_35).
Local Strategy expand [n2r_36].
Definition n2st_36 : acs := StartupHSMach.HSM.hole_st n2r_36 n2st_35.
Local Strategy expand [n2st_36].
Definition n2q_36 : plan := StartupHSMach.HSM.rest 1 n2q_35.
Local Strategy expand [n2q_36].
Lemma n2pc36 : n2r_36 = CErr 4 (PHandoff HZ) n2st_36.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_36)). Qed.
Lemma n2ln36 : StartupHSMach.HSM.lin 1 n2q_35 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e36 : CK 2963 n2st_35 n2q_35 = CK 2962 n2st_36 n2q_36.
Proof. pose proof n2pc36 as H0. unfold n2r_36 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2962 2963 None n2st_35 n2q_35 n2st_36 hz2 n2ln36 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_35) with n2q_36 in H. exact H. Qed.
Definition n2r_37 : cres := CK 2962 n2st_36 (StartupHSMach.HSM.cutl HZ 1 n2q_36).
Local Strategy expand [n2r_37].
Definition n2st_37 : acs := StartupHSMach.HSM.hole_st n2r_37 n2st_36.
Local Strategy expand [n2st_37].
Definition n2q_37 : plan := StartupHSMach.HSM.rest 1 n2q_36.
Local Strategy expand [n2q_37].
Lemma n2pc37 : n2r_37 = CErr 4 (PHandoff HZ) n2st_37.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_37)). Qed.
Lemma n2ln37 : StartupHSMach.HSM.lin 1 n2q_36 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e37 : CK 2962 n2st_36 n2q_36 = CK 2961 n2st_37 n2q_37.
Proof. pose proof n2pc37 as H0. unfold n2r_37 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2961 2962 None n2st_36 n2q_36 n2st_37 hz2 n2ln37 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_36) with n2q_37 in H. exact H. Qed.
Definition n2r_38 : cres := CK 2961 n2st_37 (StartupHSMach.HSM.cutl HZ 1 n2q_37).
Local Strategy expand [n2r_38].
Definition n2st_38 : acs := StartupHSMach.HSM.hole_st n2r_38 n2st_37.
Local Strategy expand [n2st_38].
Definition n2q_38 : plan := StartupHSMach.HSM.rest 1 n2q_37.
Local Strategy expand [n2q_38].
Lemma n2pc38 : n2r_38 = CErr 4 (PHandoff HZ) n2st_38.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_38)). Qed.
Lemma n2ln38 : StartupHSMach.HSM.lin 1 n2q_37 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e38 : CK 2961 n2st_37 n2q_37 = CK 2960 n2st_38 n2q_38.
Proof. pose proof n2pc38 as H0. unfold n2r_38 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2960 2961 None n2st_37 n2q_37 n2st_38 hz2 n2ln38 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_37) with n2q_38 in H. exact H. Qed.
Definition n2r_39 : cres := CK 2960 n2st_38 (StartupHSMach.HSM.cutl HZ 1 n2q_38).
Local Strategy expand [n2r_39].
Definition n2st_39 : acs := StartupHSMach.HSM.hole_st n2r_39 n2st_38.
Local Strategy expand [n2st_39].
Definition n2q_39 : plan := StartupHSMach.HSM.rest 1 n2q_38.
Local Strategy expand [n2q_39].
Lemma n2pc39 : n2r_39 = CErr 4 (PHandoff HZ) n2st_39.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_39)). Qed.
Lemma n2ln39 : StartupHSMach.HSM.lin 1 n2q_38 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e39 : CK 2960 n2st_38 n2q_38 = CK 2959 n2st_39 n2q_39.
Proof. pose proof n2pc39 as H0. unfold n2r_39 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2959 2960 None n2st_38 n2q_38 n2st_39 hz2 n2ln39 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_38) with n2q_39 in H. exact H. Qed.
Definition n2r_40 : cres := CK 2959 n2st_39 (StartupHSMach.HSM.cutl HZ 1 n2q_39).
Local Strategy expand [n2r_40].
Definition n2st_40 : acs := StartupHSMach.HSM.hole_st n2r_40 n2st_39.
Local Strategy expand [n2st_40].
Definition n2q_40 : plan := StartupHSMach.HSM.rest 1 n2q_39.
Local Strategy expand [n2q_40].
Lemma n2pc40 : n2r_40 = CErr 4 (PHandoff HZ) n2st_40.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_40)). Qed.
Lemma n2ln40 : StartupHSMach.HSM.lin 1 n2q_39 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e40 : CK 2959 n2st_39 n2q_39 = CK 2958 n2st_40 n2q_40.
Proof. pose proof n2pc40 as H0. unfold n2r_40 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2958 2959 None n2st_39 n2q_39 n2st_40 hz2 n2ln40 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_39) with n2q_40 in H. exact H. Qed.
Definition n2r_41 : cres := CK 2958 n2st_40 (StartupHSMach.HSM.cutl HZ 1 n2q_40).
Local Strategy expand [n2r_41].
Definition n2st_41 : acs := StartupHSMach.HSM.hole_st n2r_41 n2st_40.
Local Strategy expand [n2st_41].
Definition n2q_41 : plan := StartupHSMach.HSM.rest 1 n2q_40.
Local Strategy expand [n2q_41].
Lemma n2pc41 : n2r_41 = CErr 4 (PHandoff HZ) n2st_41.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_41)). Qed.
Lemma n2ln41 : StartupHSMach.HSM.lin 1 n2q_40 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e41 : CK 2958 n2st_40 n2q_40 = CK 2957 n2st_41 n2q_41.
Proof. pose proof n2pc41 as H0. unfold n2r_41 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2957 2958 None n2st_40 n2q_40 n2st_41 hz2 n2ln41 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_40) with n2q_41 in H. exact H. Qed.
Definition n2r_42 : cres := CK 2957 n2st_41 (StartupHSMach.HSM.cutl HZ 1 n2q_41).
Local Strategy expand [n2r_42].
Definition n2st_42 : acs := StartupHSMach.HSM.hole_st n2r_42 n2st_41.
Local Strategy expand [n2st_42].
Definition n2q_42 : plan := StartupHSMach.HSM.rest 1 n2q_41.
Local Strategy expand [n2q_42].
Lemma n2pc42 : n2r_42 = CErr 4 (PHandoff HZ) n2st_42.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_42)). Qed.
Lemma n2ln42 : StartupHSMach.HSM.lin 1 n2q_41 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e42 : CK 2957 n2st_41 n2q_41 = CK 2956 n2st_42 n2q_42.
Proof. pose proof n2pc42 as H0. unfold n2r_42 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2956 2957 None n2st_41 n2q_41 n2st_42 hz2 n2ln42 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_41) with n2q_42 in H. exact H. Qed.
Definition n2r_43 : cres := CK 2956 n2st_42 (StartupHSMach.HSM.cutl HZ 1 n2q_42).
Local Strategy expand [n2r_43].
Definition n2st_43 : acs := StartupHSMach.HSM.hole_st n2r_43 n2st_42.
Local Strategy expand [n2st_43].
Definition n2q_43 : plan := StartupHSMach.HSM.rest 1 n2q_42.
Local Strategy expand [n2q_43].
Lemma n2pc43 : n2r_43 = CErr 4 (PHandoff HZ) n2st_43.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_43)). Qed.
Lemma n2ln43 : StartupHSMach.HSM.lin 1 n2q_42 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e43 : CK 2956 n2st_42 n2q_42 = CK 2955 n2st_43 n2q_43.
Proof. pose proof n2pc43 as H0. unfold n2r_43 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2955 2956 None n2st_42 n2q_42 n2st_43 hz2 n2ln43 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_42) with n2q_43 in H. exact H. Qed.
Definition n2r_44 : cres := CK 2955 n2st_43 (StartupHSMach.HSM.cutl HZ 1 n2q_43).
Local Strategy expand [n2r_44].
Definition n2st_44 : acs := StartupHSMach.HSM.hole_st n2r_44 n2st_43.
Local Strategy expand [n2st_44].
Definition n2q_44 : plan := StartupHSMach.HSM.rest 1 n2q_43.
Local Strategy expand [n2q_44].
Lemma n2pc44 : n2r_44 = CErr 4 (PHandoff HZ) n2st_44.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_44)). Qed.
Lemma n2ln44 : StartupHSMach.HSM.lin 1 n2q_43 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e44 : CK 2955 n2st_43 n2q_43 = CK 2954 n2st_44 n2q_44.
Proof. pose proof n2pc44 as H0. unfold n2r_44 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2954 2955 None n2st_43 n2q_43 n2st_44 hz2 n2ln44 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_43) with n2q_44 in H. exact H. Qed.
Definition n2r_45 : cres := CK 2954 n2st_44 (StartupHSMach.HSM.cutl HZ 1 n2q_44).
Local Strategy expand [n2r_45].
Definition n2st_45 : acs := StartupHSMach.HSM.hole_st n2r_45 n2st_44.
Local Strategy expand [n2st_45].
Definition n2q_45 : plan := StartupHSMach.HSM.rest 1 n2q_44.
Local Strategy expand [n2q_45].
Lemma n2pc45 : n2r_45 = CErr 4 (PHandoff HZ) n2st_45.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_45)). Qed.
Lemma n2ln45 : StartupHSMach.HSM.lin 1 n2q_44 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e45 : CK 2954 n2st_44 n2q_44 = CK 2953 n2st_45 n2q_45.
Proof. pose proof n2pc45 as H0. unfold n2r_45 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2953 2954 None n2st_44 n2q_44 n2st_45 hz2 n2ln45 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_44) with n2q_45 in H. exact H. Qed.
Definition n2r_46 : cres := CK 2953 n2st_45 (StartupHSMach.HSM.cutl HZ 1 n2q_45).
Local Strategy expand [n2r_46].
Definition n2st_46 : acs := StartupHSMach.HSM.hole_st n2r_46 n2st_45.
Local Strategy expand [n2st_46].
Definition n2q_46 : plan := StartupHSMach.HSM.rest 1 n2q_45.
Local Strategy expand [n2q_46].
Lemma n2pc46 : n2r_46 = CErr 4 (PHandoff HZ) n2st_46.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_46)). Qed.
Lemma n2ln46 : StartupHSMach.HSM.lin 1 n2q_45 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e46 : CK 2953 n2st_45 n2q_45 = CK 2952 n2st_46 n2q_46.
Proof. pose proof n2pc46 as H0. unfold n2r_46 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2952 2953 None n2st_45 n2q_45 n2st_46 hz2 n2ln46 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_45) with n2q_46 in H. exact H. Qed.
Definition n2r_47 : cres := CK 2952 n2st_46 (StartupHSMach.HSM.cutl HZ 1 n2q_46).
Local Strategy expand [n2r_47].
Definition n2st_47 : acs := StartupHSMach.HSM.hole_st n2r_47 n2st_46.
Local Strategy expand [n2st_47].
Definition n2q_47 : plan := StartupHSMach.HSM.rest 1 n2q_46.
Local Strategy expand [n2q_47].
Lemma n2pc47 : n2r_47 = CErr 4 (PHandoff HZ) n2st_47.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_47)). Qed.
Lemma n2ln47 : StartupHSMach.HSM.lin 1 n2q_46 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e47 : CK 2952 n2st_46 n2q_46 = CK 2951 n2st_47 n2q_47.
Proof. pose proof n2pc47 as H0. unfold n2r_47 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2951 2952 None n2st_46 n2q_46 n2st_47 hz2 n2ln47 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_46) with n2q_47 in H. exact H. Qed.
Definition n2r_48 : cres := CK 2951 n2st_47 (StartupHSMach.HSM.cutl HZ 1 n2q_47).
Local Strategy expand [n2r_48].
Definition n2st_48 : acs := StartupHSMach.HSM.hole_st n2r_48 n2st_47.
Local Strategy expand [n2st_48].
Definition n2q_48 : plan := StartupHSMach.HSM.rest 1 n2q_47.
Local Strategy expand [n2q_48].
Lemma n2pc48 : n2r_48 = CErr 4 (PHandoff HZ) n2st_48.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_48)). Qed.
Lemma n2ln48 : StartupHSMach.HSM.lin 1 n2q_47 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e48 : CK 2951 n2st_47 n2q_47 = CK 2950 n2st_48 n2q_48.
Proof. pose proof n2pc48 as H0. unfold n2r_48 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2950 2951 None n2st_47 n2q_47 n2st_48 hz2 n2ln48 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_47) with n2q_48 in H. exact H. Qed.
Definition n2r_49 : cres := CK 2950 n2st_48 (StartupHSMach.HSM.cutl HZ 1 n2q_48).
Local Strategy expand [n2r_49].
Definition n2st_49 : acs := StartupHSMach.HSM.hole_st n2r_49 n2st_48.
Local Strategy expand [n2st_49].
Definition n2q_49 : plan := StartupHSMach.HSM.rest 1 n2q_48.
Local Strategy expand [n2q_49].
Lemma n2pc49 : n2r_49 = CErr 4 (PHandoff HZ) n2st_49.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_49)). Qed.
Lemma n2ln49 : StartupHSMach.HSM.lin 1 n2q_48 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e49 : CK 2950 n2st_48 n2q_48 = CK 2949 n2st_49 n2q_49.
Proof. pose proof n2pc49 as H0. unfold n2r_49 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2949 2950 None n2st_48 n2q_48 n2st_49 hz2 n2ln49 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_48) with n2q_49 in H. exact H. Qed.
Definition n2r_50 : cres := CK 2949 n2st_49 (StartupHSMach.HSM.cutl HZ 1 n2q_49).
Local Strategy expand [n2r_50].
Definition n2st_50 : acs := StartupHSMach.HSM.hole_st n2r_50 n2st_49.
Local Strategy expand [n2st_50].
Definition n2q_50 : plan := StartupHSMach.HSM.rest 1 n2q_49.
Local Strategy expand [n2q_50].
Lemma n2pc50 : n2r_50 = CErr 4 (PHandoff HZ) n2st_50.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_50)). Qed.
Lemma n2ln50 : StartupHSMach.HSM.lin 1 n2q_49 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e50 : CK 2949 n2st_49 n2q_49 = CK 2948 n2st_50 n2q_50.
Proof. pose proof n2pc50 as H0. unfold n2r_50 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2948 2949 None n2st_49 n2q_49 n2st_50 hz2 n2ln50 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_49) with n2q_50 in H. exact H. Qed.
Definition n2r_51 : cres := CK 2948 n2st_50 (StartupHSMach.HSM.cutl HZ 1 n2q_50).
Local Strategy expand [n2r_51].
Definition n2st_51 : acs := StartupHSMach.HSM.hole_st n2r_51 n2st_50.
Local Strategy expand [n2st_51].
Definition n2q_51 : plan := StartupHSMach.HSM.rest 1 n2q_50.
Local Strategy expand [n2q_51].
Lemma n2pc51 : n2r_51 = CErr 4 (PHandoff HZ) n2st_51.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_51)). Qed.
Lemma n2ln51 : StartupHSMach.HSM.lin 1 n2q_50 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e51 : CK 2948 n2st_50 n2q_50 = CK 2947 n2st_51 n2q_51.
Proof. pose proof n2pc51 as H0. unfold n2r_51 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2947 2948 None n2st_50 n2q_50 n2st_51 hz2 n2ln51 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_50) with n2q_51 in H. exact H. Qed.
Definition n2r_52 : cres := CK 2947 n2st_51 (StartupHSMach.HSM.cutl HZ 1 n2q_51).
Local Strategy expand [n2r_52].
Definition n2st_52 : acs := StartupHSMach.HSM.hole_st n2r_52 n2st_51.
Local Strategy expand [n2st_52].
Definition n2q_52 : plan := StartupHSMach.HSM.rest 1 n2q_51.
Local Strategy expand [n2q_52].
Lemma n2pc52 : n2r_52 = CErr 4 (PHandoff HZ) n2st_52.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_52)). Qed.
Lemma n2ln52 : StartupHSMach.HSM.lin 1 n2q_51 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e52 : CK 2947 n2st_51 n2q_51 = CK 2946 n2st_52 n2q_52.
Proof. pose proof n2pc52 as H0. unfold n2r_52 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2946 2947 None n2st_51 n2q_51 n2st_52 hz2 n2ln52 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_51) with n2q_52 in H. exact H. Qed.
Definition n2r_53 : cres := CK 2946 n2st_52 (StartupHSMach.HSM.cutl HZ 1 n2q_52).
Local Strategy expand [n2r_53].
Definition n2st_53 : acs := StartupHSMach.HSM.hole_st n2r_53 n2st_52.
Local Strategy expand [n2st_53].
Definition n2q_53 : plan := StartupHSMach.HSM.rest 1 n2q_52.
Local Strategy expand [n2q_53].
Lemma n2pc53 : n2r_53 = CErr 4 (PHandoff HZ) n2st_53.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_53)). Qed.
Lemma n2ln53 : StartupHSMach.HSM.lin 1 n2q_52 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e53 : CK 2946 n2st_52 n2q_52 = CK 2945 n2st_53 n2q_53.
Proof. pose proof n2pc53 as H0. unfold n2r_53 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2945 2946 None n2st_52 n2q_52 n2st_53 hz2 n2ln53 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_52) with n2q_53 in H. exact H. Qed.
Definition n2r_54 : cres := CK 2945 n2st_53 (StartupHSMach.HSM.cutl HZ 1 n2q_53).
Local Strategy expand [n2r_54].
Definition n2st_54 : acs := StartupHSMach.HSM.hole_st n2r_54 n2st_53.
Local Strategy expand [n2st_54].
Definition n2q_54 : plan := StartupHSMach.HSM.rest 1 n2q_53.
Local Strategy expand [n2q_54].
Lemma n2pc54 : n2r_54 = CErr 4 (PHandoff HZ) n2st_54.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_54)). Qed.
Lemma n2ln54 : StartupHSMach.HSM.lin 1 n2q_53 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e54 : CK 2945 n2st_53 n2q_53 = CK 2944 n2st_54 n2q_54.
Proof. pose proof n2pc54 as H0. unfold n2r_54 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2944 2945 None n2st_53 n2q_53 n2st_54 hz2 n2ln54 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_53) with n2q_54 in H. exact H. Qed.
Definition n2r_55 : cres := CK 2944 n2st_54 (StartupHSMach.HSM.cutl HZ 1 n2q_54).
Local Strategy expand [n2r_55].
Definition n2st_55 : acs := StartupHSMach.HSM.hole_st n2r_55 n2st_54.
Local Strategy expand [n2st_55].
Definition n2q_55 : plan := StartupHSMach.HSM.rest 1 n2q_54.
Local Strategy expand [n2q_55].
Lemma n2pc55 : n2r_55 = CErr 4 (PHandoff HZ) n2st_55.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_55)). Qed.
Lemma n2ln55 : StartupHSMach.HSM.lin 1 n2q_54 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e55 : CK 2944 n2st_54 n2q_54 = CK 2943 n2st_55 n2q_55.
Proof. pose proof n2pc55 as H0. unfold n2r_55 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2943 2944 None n2st_54 n2q_54 n2st_55 hz2 n2ln55 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_54) with n2q_55 in H. exact H. Qed.
Definition n2r_56 : cres := CK 2943 n2st_55 (StartupHSMach.HSM.cutl HZ 1 n2q_55).
Local Strategy expand [n2r_56].
Definition n2st_56 : acs := StartupHSMach.HSM.hole_st n2r_56 n2st_55.
Local Strategy expand [n2st_56].
Definition n2q_56 : plan := StartupHSMach.HSM.rest 1 n2q_55.
Local Strategy expand [n2q_56].
Lemma n2pc56 : n2r_56 = CErr 4 (PHandoff HZ) n2st_56.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_56)). Qed.
Lemma n2ln56 : StartupHSMach.HSM.lin 1 n2q_55 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e56 : CK 2943 n2st_55 n2q_55 = CK 2942 n2st_56 n2q_56.
Proof. pose proof n2pc56 as H0. unfold n2r_56 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2942 2943 None n2st_55 n2q_55 n2st_56 hz2 n2ln56 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_55) with n2q_56 in H. exact H. Qed.
Definition n2r_57 : cres := CK 2942 n2st_56 (StartupHSMach.HSM.cutl HZ 1 n2q_56).
Local Strategy expand [n2r_57].
Definition n2st_57 : acs := StartupHSMach.HSM.hole_st n2r_57 n2st_56.
Local Strategy expand [n2st_57].
Definition n2q_57 : plan := StartupHSMach.HSM.rest 1 n2q_56.
Local Strategy expand [n2q_57].
Lemma n2pc57 : n2r_57 = CErr 4 (PHandoff HZ) n2st_57.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_57)). Qed.
Lemma n2ln57 : StartupHSMach.HSM.lin 1 n2q_56 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e57 : CK 2942 n2st_56 n2q_56 = CK 2941 n2st_57 n2q_57.
Proof. pose proof n2pc57 as H0. unfold n2r_57 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2941 2942 None n2st_56 n2q_56 n2st_57 hz2 n2ln57 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_56) with n2q_57 in H. exact H. Qed.
Definition n2r_58 : cres := CK 2941 n2st_57 (StartupHSMach.HSM.cutl HZ 1 n2q_57).
Local Strategy expand [n2r_58].
Definition n2st_58 : acs := StartupHSMach.HSM.hole_st n2r_58 n2st_57.
Local Strategy expand [n2st_58].
Definition n2q_58 : plan := StartupHSMach.HSM.rest 1 n2q_57.
Local Strategy expand [n2q_58].
Lemma n2pc58 : n2r_58 = CErr 4 (PHandoff HZ) n2st_58.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_58)). Qed.
Lemma n2ln58 : StartupHSMach.HSM.lin 1 n2q_57 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e58 : CK 2941 n2st_57 n2q_57 = CK 2940 n2st_58 n2q_58.
Proof. pose proof n2pc58 as H0. unfold n2r_58 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2940 2941 None n2st_57 n2q_57 n2st_58 hz2 n2ln58 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_57) with n2q_58 in H. exact H. Qed.
Definition n2r_59 : cres := CK 2940 n2st_58 (StartupHSMach.HSM.cutl HZ 1 n2q_58).
Local Strategy expand [n2r_59].
Definition n2st_59 : acs := StartupHSMach.HSM.hole_st n2r_59 n2st_58.
Local Strategy expand [n2st_59].
Definition n2q_59 : plan := StartupHSMach.HSM.rest 1 n2q_58.
Local Strategy expand [n2q_59].
Lemma n2pc59 : n2r_59 = CErr 4 (PHandoff HZ) n2st_59.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_59)). Qed.
Lemma n2ln59 : StartupHSMach.HSM.lin 1 n2q_58 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e59 : CK 2940 n2st_58 n2q_58 = CK 2939 n2st_59 n2q_59.
Proof. pose proof n2pc59 as H0. unfold n2r_59 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2939 2940 None n2st_58 n2q_58 n2st_59 hz2 n2ln59 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_58) with n2q_59 in H. exact H. Qed.
Definition n2r_60 : cres := CK 2939 n2st_59 (StartupHSMach.HSM.cutl HZ 1 n2q_59).
Local Strategy expand [n2r_60].
Definition n2st_60 : acs := StartupHSMach.HSM.hole_st n2r_60 n2st_59.
Local Strategy expand [n2st_60].
Definition n2q_60 : plan := StartupHSMach.HSM.rest 1 n2q_59.
Local Strategy expand [n2q_60].
Lemma n2pc60 : n2r_60 = CErr 4 (PHandoff HZ) n2st_60.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_60)). Qed.
Lemma n2ln60 : StartupHSMach.HSM.lin 1 n2q_59 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e60 : CK 2939 n2st_59 n2q_59 = CK 2938 n2st_60 n2q_60.
Proof. pose proof n2pc60 as H0. unfold n2r_60 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2938 2939 None n2st_59 n2q_59 n2st_60 hz2 n2ln60 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_59) with n2q_60 in H. exact H. Qed.
Definition n2r_61 : cres := CK 2938 n2st_60 (StartupHSMach.HSM.cutl HZ 1 n2q_60).
Local Strategy expand [n2r_61].
Definition n2st_61 : acs := StartupHSMach.HSM.hole_st n2r_61 n2st_60.
Local Strategy expand [n2st_61].
Definition n2q_61 : plan := StartupHSMach.HSM.rest 1 n2q_60.
Local Strategy expand [n2q_61].
Lemma n2pc61 : n2r_61 = CErr 4 (PHandoff HZ) n2st_61.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_61)). Qed.
Lemma n2ln61 : StartupHSMach.HSM.lin 1 n2q_60 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e61 : CK 2938 n2st_60 n2q_60 = CK 2937 n2st_61 n2q_61.
Proof. pose proof n2pc61 as H0. unfold n2r_61 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2937 2938 None n2st_60 n2q_60 n2st_61 hz2 n2ln61 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_60) with n2q_61 in H. exact H. Qed.
Definition n2r_62 : cres := CK 2937 n2st_61 (StartupHSMach.HSM.cutl HZ 1 n2q_61).
Local Strategy expand [n2r_62].
Definition n2st_62 : acs := StartupHSMach.HSM.hole_st n2r_62 n2st_61.
Local Strategy expand [n2st_62].
Definition n2q_62 : plan := StartupHSMach.HSM.rest 1 n2q_61.
Local Strategy expand [n2q_62].
Lemma n2pc62 : n2r_62 = CErr 4 (PHandoff HZ) n2st_62.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_62)). Qed.
Lemma n2ln62 : StartupHSMach.HSM.lin 1 n2q_61 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e62 : CK 2937 n2st_61 n2q_61 = CK 2936 n2st_62 n2q_62.
Proof. pose proof n2pc62 as H0. unfold n2r_62 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2936 2937 None n2st_61 n2q_61 n2st_62 hz2 n2ln62 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_61) with n2q_62 in H. exact H. Qed.
Definition n2r_63 : cres := CK 2936 n2st_62 (StartupHSMach.HSM.cutl HZ 1 n2q_62).
Local Strategy expand [n2r_63].
Definition n2st_63 : acs := StartupHSMach.HSM.hole_st n2r_63 n2st_62.
Local Strategy expand [n2st_63].
Definition n2q_63 : plan := StartupHSMach.HSM.rest 1 n2q_62.
Local Strategy expand [n2q_63].
Lemma n2pc63 : n2r_63 = CErr 4 (PHandoff HZ) n2st_63.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_63)). Qed.
Lemma n2ln63 : StartupHSMach.HSM.lin 1 n2q_62 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e63 : CK 2936 n2st_62 n2q_62 = CK 2935 n2st_63 n2q_63.
Proof. pose proof n2pc63 as H0. unfold n2r_63 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2935 2936 None n2st_62 n2q_62 n2st_63 hz2 n2ln63 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_62) with n2q_63 in H. exact H. Qed.
Definition n2r_64 : cres := CK 2935 n2st_63 (StartupHSMach.HSM.cutl HZ 1 n2q_63).
Local Strategy expand [n2r_64].
Definition n2st_64 : acs := StartupHSMach.HSM.hole_st n2r_64 n2st_63.
Local Strategy expand [n2st_64].
Definition n2q_64 : plan := StartupHSMach.HSM.rest 1 n2q_63.
Local Strategy expand [n2q_64].
Lemma n2pc64 : n2r_64 = CErr 4 (PHandoff HZ) n2st_64.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_64)). Qed.
Lemma n2ln64 : StartupHSMach.HSM.lin 1 n2q_63 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e64 : CK 2935 n2st_63 n2q_63 = CK 2934 n2st_64 n2q_64.
Proof. pose proof n2pc64 as H0. unfold n2r_64 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2934 2935 None n2st_63 n2q_63 n2st_64 hz2 n2ln64 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_63) with n2q_64 in H. exact H. Qed.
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
Lemma n2lf1 : CK 2934 n2st_64 n2q_64 = COk (AsanStartupCertNCm.NCM.lf_sh n2q_64).
Proof. refine (eq_trans (f_equal (fun p => CK 2934 n2st_64 p) n2hq1) _). refine (eq_trans (AsanStartupCertN2k.N2K.leaf_ok ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2933 n2st_64 (StartupHSMach.HSM.leaf_h n2q_64) n2ch_1 16 eq_refl n2hh1 n2hp1 n2ha1) _). vm_cast_no_check (@eq_refl cres (COk (AsanStartupCertNCm.NCM.lf_sh n2q_64))). Qed.
Definition n2r_65 : cres := CK 2993 n2bb_2 (StartupHSMach.HSM.cutl HZ 1 n2bk2_2).
Local Strategy expand [n2r_65].
Definition n2st_65 : acs := StartupHSMach.HSM.hole_st n2r_65 n2bb_2.
Local Strategy expand [n2st_65].
Definition n2q_65 : plan := StartupHSMach.HSM.rest 1 n2bk2_2.
Local Strategy expand [n2q_65].
Lemma n2pc65 : n2r_65 = CErr 4 (PHandoff HZ) n2st_65.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_65)). Qed.
Lemma n2ln65 : StartupHSMach.HSM.lin 1 n2bk2_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e65 : CK 2993 n2bb_2 n2bk2_2 = CK 2992 n2st_65 n2q_65.
Proof. pose proof n2pc65 as H0. unfold n2r_65 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2992 2993 None n2bb_2 n2bk2_2 n2st_65 hz2 n2ln65 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2bk2_2) with n2q_65 in H. exact H. Qed.
Definition n2r_66 : cres := CK 2992 n2st_65 (StartupHSMach.HSM.cutl HZ 1 n2q_65).
Local Strategy expand [n2r_66].
Definition n2st_66 : acs := StartupHSMach.HSM.hole_st n2r_66 n2st_65.
Local Strategy expand [n2st_66].
Definition n2q_66 : plan := StartupHSMach.HSM.rest 1 n2q_65.
Local Strategy expand [n2q_66].
Lemma n2pc66 : n2r_66 = CErr 4 (PHandoff HZ) n2st_66.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_66)). Qed.
Lemma n2ln66 : StartupHSMach.HSM.lin 1 n2q_65 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e66 : CK 2992 n2st_65 n2q_65 = CK 2991 n2st_66 n2q_66.
Proof. pose proof n2pc66 as H0. unfold n2r_66 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2991 2992 None n2st_65 n2q_65 n2st_66 hz2 n2ln66 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_65) with n2q_66 in H. exact H. Qed.
Definition n2r_67 : cres := CK 2991 n2st_66 (StartupHSMach.HSM.cutl HZ 1 n2q_66).
Local Strategy expand [n2r_67].
Definition n2st_67 : acs := StartupHSMach.HSM.hole_st n2r_67 n2st_66.
Local Strategy expand [n2st_67].
Definition n2q_67 : plan := StartupHSMach.HSM.rest 1 n2q_66.
Local Strategy expand [n2q_67].
Lemma n2pc67 : n2r_67 = CErr 4 (PHandoff HZ) n2st_67.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_67)). Qed.
Lemma n2ln67 : StartupHSMach.HSM.lin 1 n2q_66 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e67 : CK 2991 n2st_66 n2q_66 = CK 2990 n2st_67 n2q_67.
Proof. pose proof n2pc67 as H0. unfold n2r_67 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2990 2991 None n2st_66 n2q_66 n2st_67 hz2 n2ln67 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_66) with n2q_67 in H. exact H. Qed.
Definition n2r_68 : cres := CK 2990 n2st_67 (StartupHSMach.HSM.cutl HZ 1 n2q_67).
Local Strategy expand [n2r_68].
Definition n2st_68 : acs := StartupHSMach.HSM.hole_st n2r_68 n2st_67.
Local Strategy expand [n2st_68].
Definition n2q_68 : plan := StartupHSMach.HSM.rest 1 n2q_67.
Local Strategy expand [n2q_68].
Lemma n2pc68 : n2r_68 = CErr 4 (PHandoff HZ) n2st_68.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_68)). Qed.
Lemma n2ln68 : StartupHSMach.HSM.lin 1 n2q_67 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e68 : CK 2990 n2st_67 n2q_67 = CK 2989 n2st_68 n2q_68.
Proof. pose proof n2pc68 as H0. unfold n2r_68 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2989 2990 None n2st_67 n2q_67 n2st_68 hz2 n2ln68 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_67) with n2q_68 in H. exact H. Qed.
Definition n2r_69 : cres := CK 2989 n2st_68 (StartupHSMach.HSM.cutl HZ 1 n2q_68).
Local Strategy expand [n2r_69].
Definition n2st_69 : acs := StartupHSMach.HSM.hole_st n2r_69 n2st_68.
Local Strategy expand [n2st_69].
Definition n2q_69 : plan := StartupHSMach.HSM.rest 1 n2q_68.
Local Strategy expand [n2q_69].
Lemma n2pc69 : n2r_69 = CErr 4 (PHandoff HZ) n2st_69.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_69)). Qed.
Lemma n2ln69 : StartupHSMach.HSM.lin 1 n2q_68 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e69 : CK 2989 n2st_68 n2q_68 = CK 2988 n2st_69 n2q_69.
Proof. pose proof n2pc69 as H0. unfold n2r_69 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2988 2989 None n2st_68 n2q_68 n2st_69 hz2 n2ln69 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_68) with n2q_69 in H. exact H. Qed.
Definition n2r_70 : cres := CK 2988 n2st_69 (StartupHSMach.HSM.cutl HZ 1 n2q_69).
Local Strategy expand [n2r_70].
Definition n2st_70 : acs := StartupHSMach.HSM.hole_st n2r_70 n2st_69.
Local Strategy expand [n2st_70].
Definition n2q_70 : plan := StartupHSMach.HSM.rest 1 n2q_69.
Local Strategy expand [n2q_70].
Lemma n2pc70 : n2r_70 = CErr 4 (PHandoff HZ) n2st_70.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_70)). Qed.
Lemma n2ln70 : StartupHSMach.HSM.lin 1 n2q_69 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e70 : CK 2988 n2st_69 n2q_69 = CK 2987 n2st_70 n2q_70.
Proof. pose proof n2pc70 as H0. unfold n2r_70 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2987 2988 None n2st_69 n2q_69 n2st_70 hz2 n2ln70 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_69) with n2q_70 in H. exact H. Qed.
Definition n2bc_71 := StartupHSRunCut.RCUT.rcut_bc n2st_70.
Local Strategy expand [n2bc_71].
Definition n2kx_71 := StartupHSRunCut.RCUT.rcut_kx n2st_70.
Local Strategy expand [n2kx_71].
Definition n2l_71_1 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_71 n2kx_71 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_70 ++ STOPS ASAN) 200 (StartupHSRunCut.RCUT.rcut_start n2st_70).
Local Strategy expand [n2l_71_1].
Lemma n2w71_1 : AsanStartupCertNCm.NCM.warm_rcl n2l_71_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_71_2 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_71 n2kx_71 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_70 ++ STOPS ASAN) 200 n2l_71_1.
Local Strategy expand [n2l_71_2].
Lemma n2w71_2 : AsanStartupCertNCm.NCM.warm_rcl n2l_71_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_71_3 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_71 n2kx_71 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_70 ++ STOPS ASAN) 200 n2l_71_2.
Local Strategy expand [n2l_71_3].
Lemma n2w71_3 : AsanStartupCertNCm.NCM.warm_rcl n2l_71_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_71_4 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_71 n2kx_71 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_70 ++ STOPS ASAN) 200 n2l_71_3.
Local Strategy expand [n2l_71_4].
Lemma n2w71_4 : AsanStartupCertNCm.NCM.warm_rcl n2l_71_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_71_5 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_71 n2kx_71 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_70 ++ STOPS ASAN) 200 n2l_71_4.
Local Strategy expand [n2l_71_5].
Lemma n2w71_5 : AsanStartupCertNCm.NCM.warm_rcl n2l_71_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2fs_71 : sym_state := StartupHSRunCut.RCUT.rcut_fin ASEGS n2bc_71 n2kx_71 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_70 ++ STOPS ASAN) (BF - (200 + (200 + (200 + (200 + (200)))))%nat) n2l_71_5.
Local Strategy expand [n2fs_71].
Lemma n2wf71 : StartupHSMach.HSM.warm_ss n2fs_71 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2lg_71 : list sentry := StartupHSMach.HSM.cl_log n2fs_71.
Local Strategy expand [n2lg_71].
Lemma n2wg71 : StartupHSMach.HSM.warm_list n2lg_71 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_71_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [n2xc_71_8].
Definition n2xc_71_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_71 (StartupHSMach.HSM.win n2lg_71 7 8 (length n2lg_71)) n2xc_71_8.
Local Strategy expand [n2xc_71_7].
Lemma n2wx71_7 : StartupHSMach.HSM.warm_pair n2xc_71_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_71_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_71 (StartupHSMach.HSM.win n2lg_71 6 8 (length n2lg_71)) n2xc_71_7.
Local Strategy expand [n2xc_71_6].
Lemma n2wx71_6 : StartupHSMach.HSM.warm_pair n2xc_71_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_71_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_71 (StartupHSMach.HSM.win n2lg_71 5 8 (length n2lg_71)) n2xc_71_6.
Local Strategy expand [n2xc_71_5].
Lemma n2wx71_5 : StartupHSMach.HSM.warm_pair n2xc_71_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_71_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_71 (StartupHSMach.HSM.win n2lg_71 4 8 (length n2lg_71)) n2xc_71_5.
Local Strategy expand [n2xc_71_4].
Lemma n2wx71_4 : StartupHSMach.HSM.warm_pair n2xc_71_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_71_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_71 (StartupHSMach.HSM.win n2lg_71 3 8 (length n2lg_71)) n2xc_71_4.
Local Strategy expand [n2xc_71_3].
Lemma n2wx71_3 : StartupHSMach.HSM.warm_pair n2xc_71_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_71_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_71 (StartupHSMach.HSM.win n2lg_71 2 8 (length n2lg_71)) n2xc_71_3.
Local Strategy expand [n2xc_71_2].
Lemma n2wx71_2 : StartupHSMach.HSM.warm_pair n2xc_71_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_71_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_71 (StartupHSMach.HSM.win n2lg_71 1 8 (length n2lg_71)) n2xc_71_2.
Local Strategy expand [n2xc_71_1].
Lemma n2wx71_1 : StartupHSMach.HSM.warm_pair n2xc_71_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_71_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_71 (StartupHSMach.HSM.win n2lg_71 0 8 (length n2lg_71)) n2xc_71_1.
Local Strategy expand [n2xc_71_0].
Lemma n2wx71_0 : StartupHSMach.HSM.warm_pair n2xc_71_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2xE71 : AxSymExec3B.AX2B.mk_stxs n2bc_71 n2lg_71 AxSymExec3B.AX2B.nt_empty = n2xc_71_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win n2bc_71 n2lg_71 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition n2sc_71 := StartupHSMach.HSM.cl_scan n2bc_71 n2fs_71 n2xc_71_0.
Local Strategy expand [n2sc_71].
Lemma n2ws71 : StartupHSMach.HSM.warm_pair n2sc_71 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2gl_71 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_71)) (fst n2xc_71_0).
Local Strategy expand [n2gl_71].
Lemma n2wl71 : AsanStartupCertN2k.N2K.warm_pt n2gl_71 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_71_0 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_71 (fst n2xc_71_0) n2gl_71 (StartupHSMach.HSM.win (s_know n2fs_71) 0 16 (length (s_know n2fs_71))) (StartupHSMach.HSM.win (fst (fst n2sc_71)) 0 16 (length (s_know n2fs_71))).
Local Strategy expand [n2en_71_0].
Lemma n2we71_0 : StartupHSMach.HSM.warm_list n2en_71_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_71_1 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_71 (fst n2xc_71_0) n2gl_71 (StartupHSMach.HSM.win (s_know n2fs_71) 1 16 (length (s_know n2fs_71))) (StartupHSMach.HSM.win (fst (fst n2sc_71)) 1 16 (length (s_know n2fs_71))).
Local Strategy expand [n2en_71_1].
Lemma n2we71_1 : StartupHSMach.HSM.warm_list n2en_71_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_71_2 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_71 (fst n2xc_71_0) n2gl_71 (StartupHSMach.HSM.win (s_know n2fs_71) 2 16 (length (s_know n2fs_71))) (StartupHSMach.HSM.win (fst (fst n2sc_71)) 2 16 (length (s_know n2fs_71))).
Local Strategy expand [n2en_71_2].
Lemma n2we71_2 : StartupHSMach.HSM.warm_list n2en_71_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_71_3 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_71 (fst n2xc_71_0) n2gl_71 (StartupHSMach.HSM.win (s_know n2fs_71) 3 16 (length (s_know n2fs_71))) (StartupHSMach.HSM.win (fst (fst n2sc_71)) 3 16 (length (s_know n2fs_71))).
Local Strategy expand [n2en_71_3].
Lemma n2we71_3 : StartupHSMach.HSM.warm_list n2en_71_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_71_4 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_71 (fst n2xc_71_0) n2gl_71 (StartupHSMach.HSM.win (s_know n2fs_71) 4 16 (length (s_know n2fs_71))) (StartupHSMach.HSM.win (fst (fst n2sc_71)) 4 16 (length (s_know n2fs_71))).
Local Strategy expand [n2en_71_4].
Lemma n2we71_4 : StartupHSMach.HSM.warm_list n2en_71_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_71_5 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_71 (fst n2xc_71_0) n2gl_71 (StartupHSMach.HSM.win (s_know n2fs_71) 5 16 (length (s_know n2fs_71))) (StartupHSMach.HSM.win (fst (fst n2sc_71)) 5 16 (length (s_know n2fs_71))).
Local Strategy expand [n2en_71_5].
Lemma n2we71_5 : StartupHSMach.HSM.warm_list n2en_71_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_71_6 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_71 (fst n2xc_71_0) n2gl_71 (StartupHSMach.HSM.win (s_know n2fs_71) 6 16 (length (s_know n2fs_71))) (StartupHSMach.HSM.win (fst (fst n2sc_71)) 6 16 (length (s_know n2fs_71))).
Local Strategy expand [n2en_71_6].
Lemma n2we71_6 : StartupHSMach.HSM.warm_list n2en_71_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_71_7 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_71 (fst n2xc_71_0) n2gl_71 (StartupHSMach.HSM.win (s_know n2fs_71) 7 16 (length (s_know n2fs_71))) (StartupHSMach.HSM.win (fst (fst n2sc_71)) 7 16 (length (s_know n2fs_71))).
Local Strategy expand [n2en_71_7].
Lemma n2we71_7 : StartupHSMach.HSM.warm_list n2en_71_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_71_8 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_71 (fst n2xc_71_0) n2gl_71 (StartupHSMach.HSM.win (s_know n2fs_71) 8 16 (length (s_know n2fs_71))) (StartupHSMach.HSM.win (fst (fst n2sc_71)) 8 16 (length (s_know n2fs_71))).
Local Strategy expand [n2en_71_8].
Lemma n2we71_8 : StartupHSMach.HSM.warm_list n2en_71_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_71_9 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_71 (fst n2xc_71_0) n2gl_71 (StartupHSMach.HSM.win (s_know n2fs_71) 9 16 (length (s_know n2fs_71))) (StartupHSMach.HSM.win (fst (fst n2sc_71)) 9 16 (length (s_know n2fs_71))).
Local Strategy expand [n2en_71_9].
Lemma n2we71_9 : StartupHSMach.HSM.warm_list n2en_71_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_71_10 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_71 (fst n2xc_71_0) n2gl_71 (StartupHSMach.HSM.win (s_know n2fs_71) 10 16 (length (s_know n2fs_71))) (StartupHSMach.HSM.win (fst (fst n2sc_71)) 10 16 (length (s_know n2fs_71))).
Local Strategy expand [n2en_71_10].
Lemma n2we71_10 : StartupHSMach.HSM.warm_list n2en_71_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_71_11 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_71 (fst n2xc_71_0) n2gl_71 (StartupHSMach.HSM.win (s_know n2fs_71) 11 16 (length (s_know n2fs_71))) (StartupHSMach.HSM.win (fst (fst n2sc_71)) 11 16 (length (s_know n2fs_71))).
Local Strategy expand [n2en_71_11].
Lemma n2we71_11 : StartupHSMach.HSM.warm_list n2en_71_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_71_12 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_71 (fst n2xc_71_0) n2gl_71 (StartupHSMach.HSM.win (s_know n2fs_71) 12 16 (length (s_know n2fs_71))) (StartupHSMach.HSM.win (fst (fst n2sc_71)) 12 16 (length (s_know n2fs_71))).
Local Strategy expand [n2en_71_12].
Lemma n2we71_12 : StartupHSMach.HSM.warm_list n2en_71_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_71_13 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_71 (fst n2xc_71_0) n2gl_71 (StartupHSMach.HSM.win (s_know n2fs_71) 13 16 (length (s_know n2fs_71))) (StartupHSMach.HSM.win (fst (fst n2sc_71)) 13 16 (length (s_know n2fs_71))).
Local Strategy expand [n2en_71_13].
Lemma n2we71_13 : StartupHSMach.HSM.warm_list n2en_71_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_71_14 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_71 (fst n2xc_71_0) n2gl_71 (StartupHSMach.HSM.win (s_know n2fs_71) 14 16 (length (s_know n2fs_71))) (StartupHSMach.HSM.win (fst (fst n2sc_71)) 14 16 (length (s_know n2fs_71))).
Local Strategy expand [n2en_71_14].
Lemma n2we71_14 : StartupHSMach.HSM.warm_list n2en_71_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_71_15 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_71 (fst n2xc_71_0) n2gl_71 (StartupHSMach.HSM.win (s_know n2fs_71) 15 16 (length (s_know n2fs_71))) (StartupHSMach.HSM.win (fst (fst n2sc_71)) 15 16 (length (s_know n2fs_71))).
Local Strategy expand [n2en_71_15].
Lemma n2we71_15 : StartupHSMach.HSM.warm_list n2en_71_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_71 : list kentry := concat [n2en_71_0; n2en_71_1; n2en_71_2; n2en_71_3; n2en_71_4; n2en_71_5; n2en_71_6; n2en_71_7; n2en_71_8; n2en_71_9; n2en_71_10; n2en_71_11; n2en_71_12; n2en_71_13; n2en_71_14; n2en_71_15].
Local Strategy expand [n2en_71].
Lemma n2eE71 : AxSymExec3B.AX2B.entriesG n2bc_71 (fst n2xc_71_0) n2gl_71 (s_know n2fs_71) (fst (fst n2sc_71)) = n2en_71.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win n2bc_71 (fst n2xc_71_0) n2gl_71 (s_know n2fs_71) (fst (fst n2sc_71)) 16 eq_refl). reflexivity. Qed.
Definition n2st_71 : acs := StartupHSMach.HSM.cl_mk 394 n2st_70 n2fs_71 (StartupHSMach.HSM.cl_kn n2fs_71 n2lg_71 (StartupHSMach.HSM.cl_sp n2bc_71 n2xc_71_0) n2en_71).
Local Strategy expand [n2st_71].
Lemma n2wt71 : StartupHSMach.HSM.warm_acs n2st_71 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2q_71 : plan := StartupHSMach.HSM.rest 1 n2q_70.
Local Strategy expand [n2q_71].
Lemma n2gE71 : StartupHSMach.HSM.cl_log n2fs_71 = n2lg_71.
Proof. exact eq_refl. Qed.
Lemma n2xF71 : StartupHSMach.HSM.cl_stx n2bc_71 n2lg_71 = n2xc_71_0.
Proof. exact n2xE71. Qed.
Lemma n2sE71 : StartupHSMach.HSM.cl_scan n2bc_71 n2fs_71 n2xc_71_0 = n2sc_71.
Proof. exact eq_refl. Qed.
Lemma n2lE71 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_71)) (fst n2xc_71_0) = n2gl_71.
Proof. exact eq_refl. Qed.
Lemma n2eF71 : StartupHSMach.HSM.cl_en n2bc_71 n2fs_71 n2xc_71_0 (StartupHSMach.HSM.cl_scan n2bc_71 n2fs_71 n2xc_71_0) = n2en_71.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite n2sE71. rewrite n2lE71. exact n2eE71. Qed.
Lemma n2cc71 : StartupHSRunCut.RCUT.rcut_close 394 n2bc_71 n2st_70 n2fs_71 = Some n2st_71.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts 394 n2bc_71 n2st_70 n2fs_71). rewrite n2gE71. rewrite n2xF71. rewrite n2eF71. exact eq_refl. Qed.
Lemma n2ra71 : StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_71 n2kx_71 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_70 ++ STOPS ASAN) (200 + (200 + (200 + (200 + (200)))))%nat (StartupHSRunCut.RCUT.rcut_start n2st_70) = n2l_71_5.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_71_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_71_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_71_3; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_71_4; reflexivity|]. unfold n2l_71_5; reflexivity. Qed.
Lemma n2bk71 : StartupHSRunCut.RCUT.rcut_bc n2st_70 = n2bc_71.
Proof. unfold n2bc_71. reflexivity. Qed.
Lemma n2kk71 : StartupHSRunCut.RCUT.rcut_kx n2st_70 = n2kx_71.
Proof. unfold n2kx_71. reflexivity. Qed.
Lemma n2qr71 : n2q_70 = PRun (AsanStartupCertNCm.NCM.pr_stops n2q_70) (AsanStartupCertNCm.NCM.pr_k n2q_70).
Proof. vm_cast_no_check (@eq_refl plan n2q_70). Qed.
Lemma n2fk71 : fresh_ok 394 n2st_70 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2lq71 : Nat.leb (200 + (200 + (200 + (200 + (200)))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e71 : CK 2987 n2st_70 n2q_70 = CK 2986 n2st_71 n2q_71.
Proof. pose proof n2cc71 as H0. unfold n2fs_71 in H0. refine (eq_trans (f_equal (fun p => CK 2987 n2st_70 p) n2qr71) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2986 n2st_70 (AsanStartupCertNCm.NCM.pr_stops n2q_70) (AsanStartupCertNCm.NCM.pr_k n2q_70) (200 + (200 + (200 + (200 + (200)))))%nat n2bc_71 n2kx_71 n2l_71_5 n2st_71 n2bk71 n2kk71 n2fk71 n2lq71 n2ra71 H0) as H. change (AsanStartupCertNCm.NCM.pr_k n2q_70) with n2q_71 in H. exact H. Qed.
Definition n2r_72 : cres := CK 2986 n2st_71 (StartupHSMach.HSM.cutl HZ 1 n2q_71).
Local Strategy expand [n2r_72].
Definition n2st_72 : acs := StartupHSMach.HSM.hole_st n2r_72 n2st_71.
Local Strategy expand [n2st_72].
Definition n2q_72 : plan := StartupHSMach.HSM.rest 1 n2q_71.
Local Strategy expand [n2q_72].
Lemma n2pc72 : n2r_72 = CErr 4 (PHandoff HZ) n2st_72.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_72)). Qed.
Lemma n2ln72 : StartupHSMach.HSM.lin 1 n2q_71 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e72 : CK 2986 n2st_71 n2q_71 = CK 2985 n2st_72 n2q_72.
Proof. pose proof n2pc72 as H0. unfold n2r_72 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2985 2986 None n2st_71 n2q_71 n2st_72 hz2 n2ln72 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_71) with n2q_72 in H. exact H. Qed.
Definition n2r_73 : cres := CK 2985 n2st_72 (StartupHSMach.HSM.cutl HZ 1 n2q_72).
Local Strategy expand [n2r_73].
Definition n2st_73 : acs := StartupHSMach.HSM.hole_st n2r_73 n2st_72.
Local Strategy expand [n2st_73].
Definition n2q_73 : plan := StartupHSMach.HSM.rest 1 n2q_72.
Local Strategy expand [n2q_73].
Lemma n2pc73 : n2r_73 = CErr 4 (PHandoff HZ) n2st_73.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_73)). Qed.
Lemma n2ln73 : StartupHSMach.HSM.lin 1 n2q_72 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e73 : CK 2985 n2st_72 n2q_72 = CK 2984 n2st_73 n2q_73.
Proof. pose proof n2pc73 as H0. unfold n2r_73 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2984 2985 None n2st_72 n2q_72 n2st_73 hz2 n2ln73 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_72) with n2q_73 in H. exact H. Qed.
Definition n2bc_74 := StartupHSRunCut.RCUT.rcut_bc n2st_73.
Local Strategy expand [n2bc_74].
Definition n2kx_74 := StartupHSRunCut.RCUT.rcut_kx n2st_73.
Local Strategy expand [n2kx_74].
Definition n2l_74_1 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_74 n2kx_74 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_73 ++ STOPS ASAN) 200 (StartupHSRunCut.RCUT.rcut_start n2st_73).
Local Strategy expand [n2l_74_1].
Lemma n2w74_1 : AsanStartupCertNCm.NCM.warm_rcl n2l_74_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_74_2 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_74 n2kx_74 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_73 ++ STOPS ASAN) 200 n2l_74_1.
Local Strategy expand [n2l_74_2].
Lemma n2w74_2 : AsanStartupCertNCm.NCM.warm_rcl n2l_74_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_74_3 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_74 n2kx_74 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_73 ++ STOPS ASAN) 200 n2l_74_2.
Local Strategy expand [n2l_74_3].
Lemma n2w74_3 : AsanStartupCertNCm.NCM.warm_rcl n2l_74_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_74_4 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_74 n2kx_74 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_73 ++ STOPS ASAN) 200 n2l_74_3.
Local Strategy expand [n2l_74_4].
Lemma n2w74_4 : AsanStartupCertNCm.NCM.warm_rcl n2l_74_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_74_5 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_74 n2kx_74 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_73 ++ STOPS ASAN) 200 n2l_74_4.
Local Strategy expand [n2l_74_5].
Lemma n2w74_5 : AsanStartupCertNCm.NCM.warm_rcl n2l_74_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2fs_74 : sym_state := StartupHSRunCut.RCUT.rcut_fin ASEGS n2bc_74 n2kx_74 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_73 ++ STOPS ASAN) (BF - (200 + (200 + (200 + (200 + (200)))))%nat) n2l_74_5.
Local Strategy expand [n2fs_74].
Lemma n2wf74 : StartupHSMach.HSM.warm_ss n2fs_74 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2lg_74 : list sentry := StartupHSMach.HSM.cl_log n2fs_74.
Local Strategy expand [n2lg_74].
Lemma n2wg74 : StartupHSMach.HSM.warm_list n2lg_74 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_74_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [n2xc_74_8].
Definition n2xc_74_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_74 (StartupHSMach.HSM.win n2lg_74 7 8 (length n2lg_74)) n2xc_74_8.
Local Strategy expand [n2xc_74_7].
Lemma n2wx74_7 : StartupHSMach.HSM.warm_pair n2xc_74_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_74_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_74 (StartupHSMach.HSM.win n2lg_74 6 8 (length n2lg_74)) n2xc_74_7.
Local Strategy expand [n2xc_74_6].
Lemma n2wx74_6 : StartupHSMach.HSM.warm_pair n2xc_74_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_74_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_74 (StartupHSMach.HSM.win n2lg_74 5 8 (length n2lg_74)) n2xc_74_6.
Local Strategy expand [n2xc_74_5].
Lemma n2wx74_5 : StartupHSMach.HSM.warm_pair n2xc_74_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_74_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_74 (StartupHSMach.HSM.win n2lg_74 4 8 (length n2lg_74)) n2xc_74_5.
Local Strategy expand [n2xc_74_4].
Lemma n2wx74_4 : StartupHSMach.HSM.warm_pair n2xc_74_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_74_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_74 (StartupHSMach.HSM.win n2lg_74 3 8 (length n2lg_74)) n2xc_74_4.
Local Strategy expand [n2xc_74_3].
Lemma n2wx74_3 : StartupHSMach.HSM.warm_pair n2xc_74_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_74_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_74 (StartupHSMach.HSM.win n2lg_74 2 8 (length n2lg_74)) n2xc_74_3.
Local Strategy expand [n2xc_74_2].
Lemma n2wx74_2 : StartupHSMach.HSM.warm_pair n2xc_74_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_74_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_74 (StartupHSMach.HSM.win n2lg_74 1 8 (length n2lg_74)) n2xc_74_2.
Local Strategy expand [n2xc_74_1].
Lemma n2wx74_1 : StartupHSMach.HSM.warm_pair n2xc_74_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_74_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_74 (StartupHSMach.HSM.win n2lg_74 0 8 (length n2lg_74)) n2xc_74_1.
Local Strategy expand [n2xc_74_0].
Lemma n2wx74_0 : StartupHSMach.HSM.warm_pair n2xc_74_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2xE74 : AxSymExec3B.AX2B.mk_stxs n2bc_74 n2lg_74 AxSymExec3B.AX2B.nt_empty = n2xc_74_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win n2bc_74 n2lg_74 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition n2sc_74 := StartupHSMach.HSM.cl_scan n2bc_74 n2fs_74 n2xc_74_0.
Local Strategy expand [n2sc_74].
Lemma n2ws74 : StartupHSMach.HSM.warm_pair n2sc_74 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2gl_74 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_74)) (fst n2xc_74_0).
Local Strategy expand [n2gl_74].
Lemma n2wl74 : AsanStartupCertN2k.N2K.warm_pt n2gl_74 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_74_0 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_74 (fst n2xc_74_0) n2gl_74 (StartupHSMach.HSM.win (s_know n2fs_74) 0 16 (length (s_know n2fs_74))) (StartupHSMach.HSM.win (fst (fst n2sc_74)) 0 16 (length (s_know n2fs_74))).
Local Strategy expand [n2en_74_0].
Lemma n2we74_0 : StartupHSMach.HSM.warm_list n2en_74_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_74_1 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_74 (fst n2xc_74_0) n2gl_74 (StartupHSMach.HSM.win (s_know n2fs_74) 1 16 (length (s_know n2fs_74))) (StartupHSMach.HSM.win (fst (fst n2sc_74)) 1 16 (length (s_know n2fs_74))).
Local Strategy expand [n2en_74_1].
Lemma n2we74_1 : StartupHSMach.HSM.warm_list n2en_74_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_74_2 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_74 (fst n2xc_74_0) n2gl_74 (StartupHSMach.HSM.win (s_know n2fs_74) 2 16 (length (s_know n2fs_74))) (StartupHSMach.HSM.win (fst (fst n2sc_74)) 2 16 (length (s_know n2fs_74))).
Local Strategy expand [n2en_74_2].
Lemma n2we74_2 : StartupHSMach.HSM.warm_list n2en_74_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_74_3 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_74 (fst n2xc_74_0) n2gl_74 (StartupHSMach.HSM.win (s_know n2fs_74) 3 16 (length (s_know n2fs_74))) (StartupHSMach.HSM.win (fst (fst n2sc_74)) 3 16 (length (s_know n2fs_74))).
Local Strategy expand [n2en_74_3].
Lemma n2we74_3 : StartupHSMach.HSM.warm_list n2en_74_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_74_4 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_74 (fst n2xc_74_0) n2gl_74 (StartupHSMach.HSM.win (s_know n2fs_74) 4 16 (length (s_know n2fs_74))) (StartupHSMach.HSM.win (fst (fst n2sc_74)) 4 16 (length (s_know n2fs_74))).
Local Strategy expand [n2en_74_4].
Lemma n2we74_4 : StartupHSMach.HSM.warm_list n2en_74_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_74_5 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_74 (fst n2xc_74_0) n2gl_74 (StartupHSMach.HSM.win (s_know n2fs_74) 5 16 (length (s_know n2fs_74))) (StartupHSMach.HSM.win (fst (fst n2sc_74)) 5 16 (length (s_know n2fs_74))).
Local Strategy expand [n2en_74_5].
Lemma n2we74_5 : StartupHSMach.HSM.warm_list n2en_74_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_74_6 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_74 (fst n2xc_74_0) n2gl_74 (StartupHSMach.HSM.win (s_know n2fs_74) 6 16 (length (s_know n2fs_74))) (StartupHSMach.HSM.win (fst (fst n2sc_74)) 6 16 (length (s_know n2fs_74))).
Local Strategy expand [n2en_74_6].
Lemma n2we74_6 : StartupHSMach.HSM.warm_list n2en_74_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_74_7 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_74 (fst n2xc_74_0) n2gl_74 (StartupHSMach.HSM.win (s_know n2fs_74) 7 16 (length (s_know n2fs_74))) (StartupHSMach.HSM.win (fst (fst n2sc_74)) 7 16 (length (s_know n2fs_74))).
Local Strategy expand [n2en_74_7].
Lemma n2we74_7 : StartupHSMach.HSM.warm_list n2en_74_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_74_8 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_74 (fst n2xc_74_0) n2gl_74 (StartupHSMach.HSM.win (s_know n2fs_74) 8 16 (length (s_know n2fs_74))) (StartupHSMach.HSM.win (fst (fst n2sc_74)) 8 16 (length (s_know n2fs_74))).
Local Strategy expand [n2en_74_8].
Lemma n2we74_8 : StartupHSMach.HSM.warm_list n2en_74_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_74_9 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_74 (fst n2xc_74_0) n2gl_74 (StartupHSMach.HSM.win (s_know n2fs_74) 9 16 (length (s_know n2fs_74))) (StartupHSMach.HSM.win (fst (fst n2sc_74)) 9 16 (length (s_know n2fs_74))).
Local Strategy expand [n2en_74_9].
Lemma n2we74_9 : StartupHSMach.HSM.warm_list n2en_74_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_74_10 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_74 (fst n2xc_74_0) n2gl_74 (StartupHSMach.HSM.win (s_know n2fs_74) 10 16 (length (s_know n2fs_74))) (StartupHSMach.HSM.win (fst (fst n2sc_74)) 10 16 (length (s_know n2fs_74))).
Local Strategy expand [n2en_74_10].
Lemma n2we74_10 : StartupHSMach.HSM.warm_list n2en_74_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_74_11 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_74 (fst n2xc_74_0) n2gl_74 (StartupHSMach.HSM.win (s_know n2fs_74) 11 16 (length (s_know n2fs_74))) (StartupHSMach.HSM.win (fst (fst n2sc_74)) 11 16 (length (s_know n2fs_74))).
Local Strategy expand [n2en_74_11].
Lemma n2we74_11 : StartupHSMach.HSM.warm_list n2en_74_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_74_12 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_74 (fst n2xc_74_0) n2gl_74 (StartupHSMach.HSM.win (s_know n2fs_74) 12 16 (length (s_know n2fs_74))) (StartupHSMach.HSM.win (fst (fst n2sc_74)) 12 16 (length (s_know n2fs_74))).
Local Strategy expand [n2en_74_12].
Lemma n2we74_12 : StartupHSMach.HSM.warm_list n2en_74_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_74_13 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_74 (fst n2xc_74_0) n2gl_74 (StartupHSMach.HSM.win (s_know n2fs_74) 13 16 (length (s_know n2fs_74))) (StartupHSMach.HSM.win (fst (fst n2sc_74)) 13 16 (length (s_know n2fs_74))).
Local Strategy expand [n2en_74_13].
Lemma n2we74_13 : StartupHSMach.HSM.warm_list n2en_74_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_74_14 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_74 (fst n2xc_74_0) n2gl_74 (StartupHSMach.HSM.win (s_know n2fs_74) 14 16 (length (s_know n2fs_74))) (StartupHSMach.HSM.win (fst (fst n2sc_74)) 14 16 (length (s_know n2fs_74))).
Local Strategy expand [n2en_74_14].
Lemma n2we74_14 : StartupHSMach.HSM.warm_list n2en_74_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_74_15 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_74 (fst n2xc_74_0) n2gl_74 (StartupHSMach.HSM.win (s_know n2fs_74) 15 16 (length (s_know n2fs_74))) (StartupHSMach.HSM.win (fst (fst n2sc_74)) 15 16 (length (s_know n2fs_74))).
Local Strategy expand [n2en_74_15].
Lemma n2we74_15 : StartupHSMach.HSM.warm_list n2en_74_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_74 : list kentry := concat [n2en_74_0; n2en_74_1; n2en_74_2; n2en_74_3; n2en_74_4; n2en_74_5; n2en_74_6; n2en_74_7; n2en_74_8; n2en_74_9; n2en_74_10; n2en_74_11; n2en_74_12; n2en_74_13; n2en_74_14; n2en_74_15].
Local Strategy expand [n2en_74].
Lemma n2eE74 : AxSymExec3B.AX2B.entriesG n2bc_74 (fst n2xc_74_0) n2gl_74 (s_know n2fs_74) (fst (fst n2sc_74)) = n2en_74.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win n2bc_74 (fst n2xc_74_0) n2gl_74 (s_know n2fs_74) (fst (fst n2sc_74)) 16 eq_refl). reflexivity. Qed.
Definition n2st_74 : acs := StartupHSMach.HSM.cl_mk 394 n2st_73 n2fs_74 (StartupHSMach.HSM.cl_kn n2fs_74 n2lg_74 (StartupHSMach.HSM.cl_sp n2bc_74 n2xc_74_0) n2en_74).
Local Strategy expand [n2st_74].
Lemma n2wt74 : StartupHSMach.HSM.warm_acs n2st_74 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2q_74 : plan := StartupHSMach.HSM.rest 1 n2q_73.
Local Strategy expand [n2q_74].
Lemma n2gE74 : StartupHSMach.HSM.cl_log n2fs_74 = n2lg_74.
Proof. exact eq_refl. Qed.
Lemma n2xF74 : StartupHSMach.HSM.cl_stx n2bc_74 n2lg_74 = n2xc_74_0.
Proof. exact n2xE74. Qed.
Lemma n2sE74 : StartupHSMach.HSM.cl_scan n2bc_74 n2fs_74 n2xc_74_0 = n2sc_74.
Proof. exact eq_refl. Qed.
Lemma n2lE74 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_74)) (fst n2xc_74_0) = n2gl_74.
Proof. exact eq_refl. Qed.
Lemma n2eF74 : StartupHSMach.HSM.cl_en n2bc_74 n2fs_74 n2xc_74_0 (StartupHSMach.HSM.cl_scan n2bc_74 n2fs_74 n2xc_74_0) = n2en_74.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite n2sE74. rewrite n2lE74. exact n2eE74. Qed.
Lemma n2cc74 : StartupHSRunCut.RCUT.rcut_close 394 n2bc_74 n2st_73 n2fs_74 = Some n2st_74.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts 394 n2bc_74 n2st_73 n2fs_74). rewrite n2gE74. rewrite n2xF74. rewrite n2eF74. exact eq_refl. Qed.
Lemma n2ra74 : StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_74 n2kx_74 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_73 ++ STOPS ASAN) (200 + (200 + (200 + (200 + (200)))))%nat (StartupHSRunCut.RCUT.rcut_start n2st_73) = n2l_74_5.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_74_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_74_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_74_3; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_74_4; reflexivity|]. unfold n2l_74_5; reflexivity. Qed.
Lemma n2bk74 : StartupHSRunCut.RCUT.rcut_bc n2st_73 = n2bc_74.
Proof. unfold n2bc_74. reflexivity. Qed.
Lemma n2kk74 : StartupHSRunCut.RCUT.rcut_kx n2st_73 = n2kx_74.
Proof. unfold n2kx_74. reflexivity. Qed.
Lemma n2qr74 : n2q_73 = PRun (AsanStartupCertNCm.NCM.pr_stops n2q_73) (AsanStartupCertNCm.NCM.pr_k n2q_73).
Proof. vm_cast_no_check (@eq_refl plan n2q_73). Qed.
Lemma n2fk74 : fresh_ok 394 n2st_73 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2lq74 : Nat.leb (200 + (200 + (200 + (200 + (200)))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e74 : CK 2984 n2st_73 n2q_73 = CK 2983 n2st_74 n2q_74.
Proof. pose proof n2cc74 as H0. unfold n2fs_74 in H0. refine (eq_trans (f_equal (fun p => CK 2984 n2st_73 p) n2qr74) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2983 n2st_73 (AsanStartupCertNCm.NCM.pr_stops n2q_73) (AsanStartupCertNCm.NCM.pr_k n2q_73) (200 + (200 + (200 + (200 + (200)))))%nat n2bc_74 n2kx_74 n2l_74_5 n2st_74 n2bk74 n2kk74 n2fk74 n2lq74 n2ra74 H0) as H. change (AsanStartupCertNCm.NCM.pr_k n2q_73) with n2q_74 in H. exact H. Qed.
Definition n2r_75 : cres := CK 2983 n2st_74 (StartupHSMach.HSM.cutl HZ 1 n2q_74).
Local Strategy expand [n2r_75].
Definition n2st_75 : acs := StartupHSMach.HSM.hole_st n2r_75 n2st_74.
Local Strategy expand [n2st_75].
Definition n2q_75 : plan := StartupHSMach.HSM.rest 1 n2q_74.
Local Strategy expand [n2q_75].
Lemma n2pc75 : n2r_75 = CErr 4 (PHandoff HZ) n2st_75.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_75)). Qed.
Lemma n2ln75 : StartupHSMach.HSM.lin 1 n2q_74 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e75 : CK 2983 n2st_74 n2q_74 = CK 2982 n2st_75 n2q_75.
Proof. pose proof n2pc75 as H0. unfold n2r_75 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2982 2983 None n2st_74 n2q_74 n2st_75 hz2 n2ln75 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_74) with n2q_75 in H. exact H. Qed.
Definition n2r_76 : cres := CK 2982 n2st_75 (StartupHSMach.HSM.cutl HZ 1 n2q_75).
Local Strategy expand [n2r_76].
Definition n2st_76 : acs := StartupHSMach.HSM.hole_st n2r_76 n2st_75.
Local Strategy expand [n2st_76].
Definition n2q_76 : plan := StartupHSMach.HSM.rest 1 n2q_75.
Local Strategy expand [n2q_76].
Lemma n2pc76 : n2r_76 = CErr 4 (PHandoff HZ) n2st_76.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_76)). Qed.
Lemma n2ln76 : StartupHSMach.HSM.lin 1 n2q_75 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e76 : CK 2982 n2st_75 n2q_75 = CK 2981 n2st_76 n2q_76.
Proof. pose proof n2pc76 as H0. unfold n2r_76 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2981 2982 None n2st_75 n2q_75 n2st_76 hz2 n2ln76 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_75) with n2q_76 in H. exact H. Qed.
Definition n2r_77 : cres := CK 2981 n2st_76 (StartupHSMach.HSM.cutl HZ 1 n2q_76).
Local Strategy expand [n2r_77].
Definition n2st_77 : acs := StartupHSMach.HSM.hole_st n2r_77 n2st_76.
Local Strategy expand [n2st_77].
Definition n2q_77 : plan := StartupHSMach.HSM.rest 1 n2q_76.
Local Strategy expand [n2q_77].
Lemma n2pc77 : n2r_77 = CErr 4 (PHandoff HZ) n2st_77.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_77)). Qed.
Lemma n2ln77 : StartupHSMach.HSM.lin 1 n2q_76 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e77 : CK 2981 n2st_76 n2q_76 = CK 2980 n2st_77 n2q_77.
Proof. pose proof n2pc77 as H0. unfold n2r_77 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2980 2981 None n2st_76 n2q_76 n2st_77 hz2 n2ln77 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_76) with n2q_77 in H. exact H. Qed.
Definition n2r_78 : cres := CK 2980 n2st_77 (StartupHSMach.HSM.cutl HZ 1 n2q_77).
Local Strategy expand [n2r_78].
Definition n2st_78 : acs := StartupHSMach.HSM.hole_st n2r_78 n2st_77.
Local Strategy expand [n2st_78].
Definition n2q_78 : plan := StartupHSMach.HSM.rest 1 n2q_77.
Local Strategy expand [n2q_78].
Lemma n2pc78 : n2r_78 = CErr 4 (PHandoff HZ) n2st_78.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_78)). Qed.
Lemma n2ln78 : StartupHSMach.HSM.lin 1 n2q_77 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e78 : CK 2980 n2st_77 n2q_77 = CK 2979 n2st_78 n2q_78.
Proof. pose proof n2pc78 as H0. unfold n2r_78 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2979 2980 None n2st_77 n2q_77 n2st_78 hz2 n2ln78 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_77) with n2q_78 in H. exact H. Qed.
Definition n2r_79 : cres := CK 2979 n2st_78 (StartupHSMach.HSM.cutl HZ 1 n2q_78).
Local Strategy expand [n2r_79].
Definition n2st_79 : acs := StartupHSMach.HSM.hole_st n2r_79 n2st_78.
Local Strategy expand [n2st_79].
Definition n2q_79 : plan := StartupHSMach.HSM.rest 1 n2q_78.
Local Strategy expand [n2q_79].
Lemma n2pc79 : n2r_79 = CErr 4 (PHandoff HZ) n2st_79.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_79)). Qed.
Lemma n2ln79 : StartupHSMach.HSM.lin 1 n2q_78 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e79 : CK 2979 n2st_78 n2q_78 = CK 2978 n2st_79 n2q_79.
Proof. pose proof n2pc79 as H0. unfold n2r_79 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2978 2979 None n2st_78 n2q_78 n2st_79 hz2 n2ln79 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_78) with n2q_79 in H. exact H. Qed.
Definition n2r_80 : cres := CK 2978 n2st_79 (StartupHSMach.HSM.cutl HZ 1 n2q_79).
Local Strategy expand [n2r_80].
Definition n2st_80 : acs := StartupHSMach.HSM.hole_st n2r_80 n2st_79.
Local Strategy expand [n2st_80].
Definition n2q_80 : plan := StartupHSMach.HSM.rest 1 n2q_79.
Local Strategy expand [n2q_80].
Lemma n2pc80 : n2r_80 = CErr 4 (PHandoff HZ) n2st_80.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_80)). Qed.
Lemma n2ln80 : StartupHSMach.HSM.lin 1 n2q_79 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e80 : CK 2978 n2st_79 n2q_79 = CK 2977 n2st_80 n2q_80.
Proof. pose proof n2pc80 as H0. unfold n2r_80 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2977 2978 None n2st_79 n2q_79 n2st_80 hz2 n2ln80 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_79) with n2q_80 in H. exact H. Qed.
Definition n2r_81 : cres := CK 2977 n2st_80 (StartupHSMach.HSM.cutl HZ 1 n2q_80).
Local Strategy expand [n2r_81].
Definition n2st_81 : acs := StartupHSMach.HSM.hole_st n2r_81 n2st_80.
Local Strategy expand [n2st_81].
Definition n2q_81 : plan := StartupHSMach.HSM.rest 1 n2q_80.
Local Strategy expand [n2q_81].
Lemma n2pc81 : n2r_81 = CErr 4 (PHandoff HZ) n2st_81.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_81)). Qed.
Lemma n2ln81 : StartupHSMach.HSM.lin 1 n2q_80 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e81 : CK 2977 n2st_80 n2q_80 = CK 2976 n2st_81 n2q_81.
Proof. pose proof n2pc81 as H0. unfold n2r_81 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2976 2977 None n2st_80 n2q_80 n2st_81 hz2 n2ln81 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_80) with n2q_81 in H. exact H. Qed.
Definition n2r_82 : cres := CK 2976 n2st_81 (StartupHSMach.HSM.cutl HZ 1 n2q_81).
Local Strategy expand [n2r_82].
Definition n2st_82 : acs := StartupHSMach.HSM.hole_st n2r_82 n2st_81.
Local Strategy expand [n2st_82].
Definition n2q_82 : plan := StartupHSMach.HSM.rest 1 n2q_81.
Local Strategy expand [n2q_82].
Lemma n2pc82 : n2r_82 = CErr 4 (PHandoff HZ) n2st_82.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_82)). Qed.
Lemma n2ln82 : StartupHSMach.HSM.lin 1 n2q_81 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e82 : CK 2976 n2st_81 n2q_81 = CK 2975 n2st_82 n2q_82.
Proof. pose proof n2pc82 as H0. unfold n2r_82 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2975 2976 None n2st_81 n2q_81 n2st_82 hz2 n2ln82 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_81) with n2q_82 in H. exact H. Qed.
Definition n2r_83 : cres := CK 2975 n2st_82 (StartupHSMach.HSM.cutl HZ 1 n2q_82).
Local Strategy expand [n2r_83].
Definition n2st_83 : acs := StartupHSMach.HSM.hole_st n2r_83 n2st_82.
Local Strategy expand [n2st_83].
Definition n2q_83 : plan := StartupHSMach.HSM.rest 1 n2q_82.
Local Strategy expand [n2q_83].
Lemma n2pc83 : n2r_83 = CErr 4 (PHandoff HZ) n2st_83.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_83)). Qed.
Lemma n2ln83 : StartupHSMach.HSM.lin 1 n2q_82 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e83 : CK 2975 n2st_82 n2q_82 = CK 2974 n2st_83 n2q_83.
Proof. pose proof n2pc83 as H0. unfold n2r_83 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2974 2975 None n2st_82 n2q_82 n2st_83 hz2 n2ln83 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_82) with n2q_83 in H. exact H. Qed.
Definition n2r_84 : cres := CK 2974 n2st_83 (StartupHSMach.HSM.cutl HZ 1 n2q_83).
Local Strategy expand [n2r_84].
Definition n2st_84 : acs := StartupHSMach.HSM.hole_st n2r_84 n2st_83.
Local Strategy expand [n2st_84].
Definition n2q_84 : plan := StartupHSMach.HSM.rest 1 n2q_83.
Local Strategy expand [n2q_84].
Lemma n2pc84 : n2r_84 = CErr 4 (PHandoff HZ) n2st_84.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_84)). Qed.
Lemma n2ln84 : StartupHSMach.HSM.lin 1 n2q_83 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e84 : CK 2974 n2st_83 n2q_83 = CK 2973 n2st_84 n2q_84.
Proof. pose proof n2pc84 as H0. unfold n2r_84 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2973 2974 None n2st_83 n2q_83 n2st_84 hz2 n2ln84 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_83) with n2q_84 in H. exact H. Qed.
Definition n2r_85 : cres := CK 2973 n2st_84 (StartupHSMach.HSM.cutl HZ 1 n2q_84).
Local Strategy expand [n2r_85].
Definition n2st_85 : acs := StartupHSMach.HSM.hole_st n2r_85 n2st_84.
Local Strategy expand [n2st_85].
Definition n2q_85 : plan := StartupHSMach.HSM.rest 1 n2q_84.
Local Strategy expand [n2q_85].
Lemma n2pc85 : n2r_85 = CErr 4 (PHandoff HZ) n2st_85.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_85)). Qed.
Lemma n2ln85 : StartupHSMach.HSM.lin 1 n2q_84 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e85 : CK 2973 n2st_84 n2q_84 = CK 2972 n2st_85 n2q_85.
Proof. pose proof n2pc85 as H0. unfold n2r_85 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2972 2973 None n2st_84 n2q_84 n2st_85 hz2 n2ln85 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_84) with n2q_85 in H. exact H. Qed.
Definition n2r_86 : cres := CK 2972 n2st_85 (StartupHSMach.HSM.cutl HZ 1 n2q_85).
Local Strategy expand [n2r_86].
Definition n2st_86 : acs := StartupHSMach.HSM.hole_st n2r_86 n2st_85.
Local Strategy expand [n2st_86].
Definition n2q_86 : plan := StartupHSMach.HSM.rest 1 n2q_85.
Local Strategy expand [n2q_86].
Lemma n2pc86 : n2r_86 = CErr 4 (PHandoff HZ) n2st_86.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_86)). Qed.
Lemma n2ln86 : StartupHSMach.HSM.lin 1 n2q_85 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e86 : CK 2972 n2st_85 n2q_85 = CK 2971 n2st_86 n2q_86.
Proof. pose proof n2pc86 as H0. unfold n2r_86 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2971 2972 None n2st_85 n2q_85 n2st_86 hz2 n2ln86 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_85) with n2q_86 in H. exact H. Qed.
Definition n2r_87 : cres := CK 2971 n2st_86 (StartupHSMach.HSM.cutl HZ 1 n2q_86).
Local Strategy expand [n2r_87].
Definition n2st_87 : acs := StartupHSMach.HSM.hole_st n2r_87 n2st_86.
Local Strategy expand [n2st_87].
Definition n2q_87 : plan := StartupHSMach.HSM.rest 1 n2q_86.
Local Strategy expand [n2q_87].
Lemma n2pc87 : n2r_87 = CErr 4 (PHandoff HZ) n2st_87.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_87)). Qed.
Lemma n2ln87 : StartupHSMach.HSM.lin 1 n2q_86 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e87 : CK 2971 n2st_86 n2q_86 = CK 2970 n2st_87 n2q_87.
Proof. pose proof n2pc87 as H0. unfold n2r_87 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2970 2971 None n2st_86 n2q_86 n2st_87 hz2 n2ln87 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_86) with n2q_87 in H. exact H. Qed.
Definition n2r_88 : cres := CK 2970 n2st_87 (StartupHSMach.HSM.cutl HZ 1 n2q_87).
Local Strategy expand [n2r_88].
Definition n2st_88 : acs := StartupHSMach.HSM.hole_st n2r_88 n2st_87.
Local Strategy expand [n2st_88].
Definition n2q_88 : plan := StartupHSMach.HSM.rest 1 n2q_87.
Local Strategy expand [n2q_88].
Lemma n2pc88 : n2r_88 = CErr 4 (PHandoff HZ) n2st_88.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_88)). Qed.
Lemma n2ln88 : StartupHSMach.HSM.lin 1 n2q_87 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e88 : CK 2970 n2st_87 n2q_87 = CK 2969 n2st_88 n2q_88.
Proof. pose proof n2pc88 as H0. unfold n2r_88 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2969 2970 None n2st_87 n2q_87 n2st_88 hz2 n2ln88 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_87) with n2q_88 in H. exact H. Qed.
Definition n2r_89 : cres := CK 2969 n2st_88 (StartupHSMach.HSM.cutl HZ 1 n2q_88).
Local Strategy expand [n2r_89].
Definition n2st_89 : acs := StartupHSMach.HSM.hole_st n2r_89 n2st_88.
Local Strategy expand [n2st_89].
Definition n2q_89 : plan := StartupHSMach.HSM.rest 1 n2q_88.
Local Strategy expand [n2q_89].
Lemma n2pc89 : n2r_89 = CErr 4 (PHandoff HZ) n2st_89.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_89)). Qed.
Lemma n2ln89 : StartupHSMach.HSM.lin 1 n2q_88 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e89 : CK 2969 n2st_88 n2q_88 = CK 2968 n2st_89 n2q_89.
Proof. pose proof n2pc89 as H0. unfold n2r_89 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2968 2969 None n2st_88 n2q_88 n2st_89 hz2 n2ln89 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_88) with n2q_89 in H. exact H. Qed.
Definition n2r_90 : cres := CK 2968 n2st_89 (StartupHSMach.HSM.cutl HZ 1 n2q_89).
Local Strategy expand [n2r_90].
Definition n2st_90 : acs := StartupHSMach.HSM.hole_st n2r_90 n2st_89.
Local Strategy expand [n2st_90].
Definition n2q_90 : plan := StartupHSMach.HSM.rest 1 n2q_89.
Local Strategy expand [n2q_90].
Lemma n2pc90 : n2r_90 = CErr 4 (PHandoff HZ) n2st_90.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_90)). Qed.
Lemma n2ln90 : StartupHSMach.HSM.lin 1 n2q_89 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e90 : CK 2968 n2st_89 n2q_89 = CK 2967 n2st_90 n2q_90.
Proof. pose proof n2pc90 as H0. unfold n2r_90 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2967 2968 None n2st_89 n2q_89 n2st_90 hz2 n2ln90 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_89) with n2q_90 in H. exact H. Qed.
Definition n2r_91 : cres := CK 2967 n2st_90 (StartupHSMach.HSM.cutl HZ 1 n2q_90).
Local Strategy expand [n2r_91].
Definition n2st_91 : acs := StartupHSMach.HSM.hole_st n2r_91 n2st_90.
Local Strategy expand [n2st_91].
Definition n2q_91 : plan := StartupHSMach.HSM.rest 1 n2q_90.
Local Strategy expand [n2q_91].
Lemma n2pc91 : n2r_91 = CErr 4 (PHandoff HZ) n2st_91.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_91)). Qed.
Lemma n2ln91 : StartupHSMach.HSM.lin 1 n2q_90 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e91 : CK 2967 n2st_90 n2q_90 = CK 2966 n2st_91 n2q_91.
Proof. pose proof n2pc91 as H0. unfold n2r_91 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2966 2967 None n2st_90 n2q_90 n2st_91 hz2 n2ln91 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_90) with n2q_91 in H. exact H. Qed.
Definition n2r_92 : cres := CK 2966 n2st_91 (StartupHSMach.HSM.cutl HZ 1 n2q_91).
Local Strategy expand [n2r_92].
Definition n2st_92 : acs := StartupHSMach.HSM.hole_st n2r_92 n2st_91.
Local Strategy expand [n2st_92].
Definition n2q_92 : plan := StartupHSMach.HSM.rest 1 n2q_91.
Local Strategy expand [n2q_92].
Lemma n2pc92 : n2r_92 = CErr 4 (PHandoff HZ) n2st_92.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_92)). Qed.
Lemma n2ln92 : StartupHSMach.HSM.lin 1 n2q_91 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e92 : CK 2966 n2st_91 n2q_91 = CK 2965 n2st_92 n2q_92.
Proof. pose proof n2pc92 as H0. unfold n2r_92 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2965 2966 None n2st_91 n2q_91 n2st_92 hz2 n2ln92 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_91) with n2q_92 in H. exact H. Qed.
Definition n2r_93 : cres := CK 2965 n2st_92 (StartupHSMach.HSM.cutl HZ 1 n2q_92).
Local Strategy expand [n2r_93].
Definition n2st_93 : acs := StartupHSMach.HSM.hole_st n2r_93 n2st_92.
Local Strategy expand [n2st_93].
Definition n2q_93 : plan := StartupHSMach.HSM.rest 1 n2q_92.
Local Strategy expand [n2q_93].
Lemma n2pc93 : n2r_93 = CErr 4 (PHandoff HZ) n2st_93.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_93)). Qed.
Lemma n2ln93 : StartupHSMach.HSM.lin 1 n2q_92 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e93 : CK 2965 n2st_92 n2q_92 = CK 2964 n2st_93 n2q_93.
Proof. pose proof n2pc93 as H0. unfold n2r_93 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2964 2965 None n2st_92 n2q_92 n2st_93 hz2 n2ln93 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_92) with n2q_93 in H. exact H. Qed.
Definition n2r_94 : cres := CK 2964 n2st_93 (StartupHSMach.HSM.cutl HZ 1 n2q_93).
Local Strategy expand [n2r_94].
Definition n2st_94 : acs := StartupHSMach.HSM.hole_st n2r_94 n2st_93.
Local Strategy expand [n2st_94].
Definition n2q_94 : plan := StartupHSMach.HSM.rest 1 n2q_93.
Local Strategy expand [n2q_94].
Lemma n2pc94 : n2r_94 = CErr 4 (PHandoff HZ) n2st_94.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_94)). Qed.
Lemma n2ln94 : StartupHSMach.HSM.lin 1 n2q_93 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e94 : CK 2964 n2st_93 n2q_93 = CK 2963 n2st_94 n2q_94.
Proof. pose proof n2pc94 as H0. unfold n2r_94 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2963 2964 None n2st_93 n2q_93 n2st_94 hz2 n2ln94 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_93) with n2q_94 in H. exact H. Qed.
Definition n2r_95 : cres := CK 2963 n2st_94 (StartupHSMach.HSM.cutl HZ 1 n2q_94).
Local Strategy expand [n2r_95].
Definition n2st_95 : acs := StartupHSMach.HSM.hole_st n2r_95 n2st_94.
Local Strategy expand [n2st_95].
Definition n2q_95 : plan := StartupHSMach.HSM.rest 1 n2q_94.
Local Strategy expand [n2q_95].
Lemma n2pc95 : n2r_95 = CErr 4 (PHandoff HZ) n2st_95.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_95)). Qed.
Lemma n2ln95 : StartupHSMach.HSM.lin 1 n2q_94 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e95 : CK 2963 n2st_94 n2q_94 = CK 2962 n2st_95 n2q_95.
Proof. pose proof n2pc95 as H0. unfold n2r_95 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2962 2963 None n2st_94 n2q_94 n2st_95 hz2 n2ln95 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_94) with n2q_95 in H. exact H. Qed.
Definition n2r_96 : cres := CK 2962 n2st_95 (StartupHSMach.HSM.cutl HZ 1 n2q_95).
Local Strategy expand [n2r_96].
Definition n2st_96 : acs := StartupHSMach.HSM.hole_st n2r_96 n2st_95.
Local Strategy expand [n2st_96].
Definition n2q_96 : plan := StartupHSMach.HSM.rest 1 n2q_95.
Local Strategy expand [n2q_96].
Lemma n2pc96 : n2r_96 = CErr 4 (PHandoff HZ) n2st_96.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_96)). Qed.
Lemma n2ln96 : StartupHSMach.HSM.lin 1 n2q_95 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e96 : CK 2962 n2st_95 n2q_95 = CK 2961 n2st_96 n2q_96.
Proof. pose proof n2pc96 as H0. unfold n2r_96 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2961 2962 None n2st_95 n2q_95 n2st_96 hz2 n2ln96 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_95) with n2q_96 in H. exact H. Qed.
Definition n2r_97 : cres := CK 2961 n2st_96 (StartupHSMach.HSM.cutl HZ 1 n2q_96).
Local Strategy expand [n2r_97].
Definition n2st_97 : acs := StartupHSMach.HSM.hole_st n2r_97 n2st_96.
Local Strategy expand [n2st_97].
Definition n2q_97 : plan := StartupHSMach.HSM.rest 1 n2q_96.
Local Strategy expand [n2q_97].
Lemma n2pc97 : n2r_97 = CErr 4 (PHandoff HZ) n2st_97.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_97)). Qed.
Lemma n2ln97 : StartupHSMach.HSM.lin 1 n2q_96 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e97 : CK 2961 n2st_96 n2q_96 = CK 2960 n2st_97 n2q_97.
Proof. pose proof n2pc97 as H0. unfold n2r_97 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2960 2961 None n2st_96 n2q_96 n2st_97 hz2 n2ln97 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_96) with n2q_97 in H. exact H. Qed.
Definition n2r_98 : cres := CK 2960 n2st_97 (StartupHSMach.HSM.cutl HZ 1 n2q_97).
Local Strategy expand [n2r_98].
Definition n2st_98 : acs := StartupHSMach.HSM.hole_st n2r_98 n2st_97.
Local Strategy expand [n2st_98].
Definition n2q_98 : plan := StartupHSMach.HSM.rest 1 n2q_97.
Local Strategy expand [n2q_98].
Lemma n2pc98 : n2r_98 = CErr 4 (PHandoff HZ) n2st_98.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_98)). Qed.
Lemma n2ln98 : StartupHSMach.HSM.lin 1 n2q_97 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e98 : CK 2960 n2st_97 n2q_97 = CK 2959 n2st_98 n2q_98.
Proof. pose proof n2pc98 as H0. unfold n2r_98 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2959 2960 None n2st_97 n2q_97 n2st_98 hz2 n2ln98 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_97) with n2q_98 in H. exact H. Qed.
Definition n2r_99 : cres := CK 2959 n2st_98 (StartupHSMach.HSM.cutl HZ 1 n2q_98).
Local Strategy expand [n2r_99].
Definition n2st_99 : acs := StartupHSMach.HSM.hole_st n2r_99 n2st_98.
Local Strategy expand [n2st_99].
Definition n2q_99 : plan := StartupHSMach.HSM.rest 1 n2q_98.
Local Strategy expand [n2q_99].
Lemma n2pc99 : n2r_99 = CErr 4 (PHandoff HZ) n2st_99.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_99)). Qed.
Lemma n2ln99 : StartupHSMach.HSM.lin 1 n2q_98 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e99 : CK 2959 n2st_98 n2q_98 = CK 2958 n2st_99 n2q_99.
Proof. pose proof n2pc99 as H0. unfold n2r_99 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2958 2959 None n2st_98 n2q_98 n2st_99 hz2 n2ln99 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_98) with n2q_99 in H. exact H. Qed.
Definition n2r_100 : cres := CK 2958 n2st_99 (StartupHSMach.HSM.cutl HZ 1 n2q_99).
Local Strategy expand [n2r_100].
Definition n2st_100 : acs := StartupHSMach.HSM.hole_st n2r_100 n2st_99.
Local Strategy expand [n2st_100].
Definition n2q_100 : plan := StartupHSMach.HSM.rest 1 n2q_99.
Local Strategy expand [n2q_100].
Lemma n2pc100 : n2r_100 = CErr 4 (PHandoff HZ) n2st_100.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_100)). Qed.
Lemma n2ln100 : StartupHSMach.HSM.lin 1 n2q_99 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e100 : CK 2958 n2st_99 n2q_99 = CK 2957 n2st_100 n2q_100.
Proof. pose proof n2pc100 as H0. unfold n2r_100 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2957 2958 None n2st_99 n2q_99 n2st_100 hz2 n2ln100 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_99) with n2q_100 in H. exact H. Qed.
Definition n2r_101 : cres := CK 2957 n2st_100 (StartupHSMach.HSM.cutl HZ 1 n2q_100).
Local Strategy expand [n2r_101].
Definition n2st_101 : acs := StartupHSMach.HSM.hole_st n2r_101 n2st_100.
Local Strategy expand [n2st_101].
Definition n2q_101 : plan := StartupHSMach.HSM.rest 1 n2q_100.
Local Strategy expand [n2q_101].
Lemma n2pc101 : n2r_101 = CErr 4 (PHandoff HZ) n2st_101.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_101)). Qed.
Lemma n2ln101 : StartupHSMach.HSM.lin 1 n2q_100 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e101 : CK 2957 n2st_100 n2q_100 = CK 2956 n2st_101 n2q_101.
Proof. pose proof n2pc101 as H0. unfold n2r_101 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2956 2957 None n2st_100 n2q_100 n2st_101 hz2 n2ln101 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_100) with n2q_101 in H. exact H. Qed.
Definition n2r_102 : cres := CK 2956 n2st_101 (StartupHSMach.HSM.cutl HZ 1 n2q_101).
Local Strategy expand [n2r_102].
Definition n2st_102 : acs := StartupHSMach.HSM.hole_st n2r_102 n2st_101.
Local Strategy expand [n2st_102].
Definition n2q_102 : plan := StartupHSMach.HSM.rest 1 n2q_101.
Local Strategy expand [n2q_102].
Lemma n2pc102 : n2r_102 = CErr 4 (PHandoff HZ) n2st_102.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_102)). Qed.
Lemma n2ln102 : StartupHSMach.HSM.lin 1 n2q_101 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e102 : CK 2956 n2st_101 n2q_101 = CK 2955 n2st_102 n2q_102.
Proof. pose proof n2pc102 as H0. unfold n2r_102 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2955 2956 None n2st_101 n2q_101 n2st_102 hz2 n2ln102 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_101) with n2q_102 in H. exact H. Qed.
Definition n2r_103 : cres := CK 2955 n2st_102 (StartupHSMach.HSM.cutl HZ 1 n2q_102).
Local Strategy expand [n2r_103].
Definition n2st_103 : acs := StartupHSMach.HSM.hole_st n2r_103 n2st_102.
Local Strategy expand [n2st_103].
Definition n2q_103 : plan := StartupHSMach.HSM.rest 1 n2q_102.
Local Strategy expand [n2q_103].
Lemma n2pc103 : n2r_103 = CErr 4 (PHandoff HZ) n2st_103.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_103)). Qed.
Lemma n2ln103 : StartupHSMach.HSM.lin 1 n2q_102 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e103 : CK 2955 n2st_102 n2q_102 = CK 2954 n2st_103 n2q_103.
Proof. pose proof n2pc103 as H0. unfold n2r_103 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2954 2955 None n2st_102 n2q_102 n2st_103 hz2 n2ln103 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_102) with n2q_103 in H. exact H. Qed.
Definition n2r_104 : cres := CK 2954 n2st_103 (StartupHSMach.HSM.cutl HZ 1 n2q_103).
Local Strategy expand [n2r_104].
Definition n2st_104 : acs := StartupHSMach.HSM.hole_st n2r_104 n2st_103.
Local Strategy expand [n2st_104].
Definition n2q_104 : plan := StartupHSMach.HSM.rest 1 n2q_103.
Local Strategy expand [n2q_104].
Lemma n2pc104 : n2r_104 = CErr 4 (PHandoff HZ) n2st_104.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_104)). Qed.
Lemma n2ln104 : StartupHSMach.HSM.lin 1 n2q_103 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e104 : CK 2954 n2st_103 n2q_103 = CK 2953 n2st_104 n2q_104.
Proof. pose proof n2pc104 as H0. unfold n2r_104 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2953 2954 None n2st_103 n2q_103 n2st_104 hz2 n2ln104 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_103) with n2q_104 in H. exact H. Qed.
Definition n2r_105 : cres := CK 2953 n2st_104 (StartupHSMach.HSM.cutl HZ 1 n2q_104).
Local Strategy expand [n2r_105].
Definition n2st_105 : acs := StartupHSMach.HSM.hole_st n2r_105 n2st_104.
Local Strategy expand [n2st_105].
Definition n2q_105 : plan := StartupHSMach.HSM.rest 1 n2q_104.
Local Strategy expand [n2q_105].
Lemma n2pc105 : n2r_105 = CErr 4 (PHandoff HZ) n2st_105.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_105)). Qed.
Lemma n2ln105 : StartupHSMach.HSM.lin 1 n2q_104 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e105 : CK 2953 n2st_104 n2q_104 = CK 2952 n2st_105 n2q_105.
Proof. pose proof n2pc105 as H0. unfold n2r_105 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2952 2953 None n2st_104 n2q_104 n2st_105 hz2 n2ln105 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_104) with n2q_105 in H. exact H. Qed.
Definition n2r_106 : cres := CK 2952 n2st_105 (StartupHSMach.HSM.cutl HZ 1 n2q_105).
Local Strategy expand [n2r_106].
Definition n2st_106 : acs := StartupHSMach.HSM.hole_st n2r_106 n2st_105.
Local Strategy expand [n2st_106].
Definition n2q_106 : plan := StartupHSMach.HSM.rest 1 n2q_105.
Local Strategy expand [n2q_106].
Lemma n2pc106 : n2r_106 = CErr 4 (PHandoff HZ) n2st_106.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_106)). Qed.
Lemma n2ln106 : StartupHSMach.HSM.lin 1 n2q_105 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e106 : CK 2952 n2st_105 n2q_105 = CK 2951 n2st_106 n2q_106.
Proof. pose proof n2pc106 as H0. unfold n2r_106 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2951 2952 None n2st_105 n2q_105 n2st_106 hz2 n2ln106 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_105) with n2q_106 in H. exact H. Qed.
Definition n2r_107 : cres := CK 2951 n2st_106 (StartupHSMach.HSM.cutl HZ 1 n2q_106).
Local Strategy expand [n2r_107].
Definition n2st_107 : acs := StartupHSMach.HSM.hole_st n2r_107 n2st_106.
Local Strategy expand [n2st_107].
Definition n2q_107 : plan := StartupHSMach.HSM.rest 1 n2q_106.
Local Strategy expand [n2q_107].
Lemma n2pc107 : n2r_107 = CErr 4 (PHandoff HZ) n2st_107.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_107)). Qed.
Lemma n2ln107 : StartupHSMach.HSM.lin 1 n2q_106 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e107 : CK 2951 n2st_106 n2q_106 = CK 2950 n2st_107 n2q_107.
Proof. pose proof n2pc107 as H0. unfold n2r_107 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2950 2951 None n2st_106 n2q_106 n2st_107 hz2 n2ln107 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_106) with n2q_107 in H. exact H. Qed.
Definition n2r_108 : cres := CK 2950 n2st_107 (StartupHSMach.HSM.cutl HZ 1 n2q_107).
Local Strategy expand [n2r_108].
Definition n2st_108 : acs := StartupHSMach.HSM.hole_st n2r_108 n2st_107.
Local Strategy expand [n2st_108].
Definition n2q_108 : plan := StartupHSMach.HSM.rest 1 n2q_107.
Local Strategy expand [n2q_108].
Lemma n2pc108 : n2r_108 = CErr 4 (PHandoff HZ) n2st_108.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_108)). Qed.
Lemma n2ln108 : StartupHSMach.HSM.lin 1 n2q_107 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e108 : CK 2950 n2st_107 n2q_107 = CK 2949 n2st_108 n2q_108.
Proof. pose proof n2pc108 as H0. unfold n2r_108 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2949 2950 None n2st_107 n2q_107 n2st_108 hz2 n2ln108 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_107) with n2q_108 in H. exact H. Qed.
Definition n2r_109 : cres := CK 2949 n2st_108 (StartupHSMach.HSM.cutl HZ 1 n2q_108).
Local Strategy expand [n2r_109].
Definition n2st_109 : acs := StartupHSMach.HSM.hole_st n2r_109 n2st_108.
Local Strategy expand [n2st_109].
Definition n2q_109 : plan := StartupHSMach.HSM.rest 1 n2q_108.
Local Strategy expand [n2q_109].
Lemma n2pc109 : n2r_109 = CErr 4 (PHandoff HZ) n2st_109.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_109)). Qed.
Lemma n2ln109 : StartupHSMach.HSM.lin 1 n2q_108 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e109 : CK 2949 n2st_108 n2q_108 = CK 2948 n2st_109 n2q_109.
Proof. pose proof n2pc109 as H0. unfold n2r_109 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2948 2949 None n2st_108 n2q_108 n2st_109 hz2 n2ln109 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_108) with n2q_109 in H. exact H. Qed.
Definition n2r_110 : cres := CK 2948 n2st_109 (StartupHSMach.HSM.cutl HZ 1 n2q_109).
Local Strategy expand [n2r_110].
Definition n2st_110 : acs := StartupHSMach.HSM.hole_st n2r_110 n2st_109.
Local Strategy expand [n2st_110].
Definition n2q_110 : plan := StartupHSMach.HSM.rest 1 n2q_109.
Local Strategy expand [n2q_110].
Lemma n2pc110 : n2r_110 = CErr 4 (PHandoff HZ) n2st_110.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_110)). Qed.
Lemma n2ln110 : StartupHSMach.HSM.lin 1 n2q_109 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e110 : CK 2948 n2st_109 n2q_109 = CK 2947 n2st_110 n2q_110.
Proof. pose proof n2pc110 as H0. unfold n2r_110 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2947 2948 None n2st_109 n2q_109 n2st_110 hz2 n2ln110 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_109) with n2q_110 in H. exact H. Qed.
Definition n2r_111 : cres := CK 2947 n2st_110 (StartupHSMach.HSM.cutl HZ 1 n2q_110).
Local Strategy expand [n2r_111].
Definition n2st_111 : acs := StartupHSMach.HSM.hole_st n2r_111 n2st_110.
Local Strategy expand [n2st_111].
Definition n2q_111 : plan := StartupHSMach.HSM.rest 1 n2q_110.
Local Strategy expand [n2q_111].
Lemma n2pc111 : n2r_111 = CErr 4 (PHandoff HZ) n2st_111.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_111)). Qed.
Lemma n2ln111 : StartupHSMach.HSM.lin 1 n2q_110 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e111 : CK 2947 n2st_110 n2q_110 = CK 2946 n2st_111 n2q_111.
Proof. pose proof n2pc111 as H0. unfold n2r_111 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2946 2947 None n2st_110 n2q_110 n2st_111 hz2 n2ln111 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_110) with n2q_111 in H. exact H. Qed.
Definition n2r_112 : cres := CK 2946 n2st_111 (StartupHSMach.HSM.cutl HZ 1 n2q_111).
Local Strategy expand [n2r_112].
Definition n2st_112 : acs := StartupHSMach.HSM.hole_st n2r_112 n2st_111.
Local Strategy expand [n2st_112].
Definition n2q_112 : plan := StartupHSMach.HSM.rest 1 n2q_111.
Local Strategy expand [n2q_112].
Lemma n2pc112 : n2r_112 = CErr 4 (PHandoff HZ) n2st_112.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_112)). Qed.
Lemma n2ln112 : StartupHSMach.HSM.lin 1 n2q_111 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e112 : CK 2946 n2st_111 n2q_111 = CK 2945 n2st_112 n2q_112.
Proof. pose proof n2pc112 as H0. unfold n2r_112 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2945 2946 None n2st_111 n2q_111 n2st_112 hz2 n2ln112 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_111) with n2q_112 in H. exact H. Qed.
Definition n2r_113 : cres := CK 2945 n2st_112 (StartupHSMach.HSM.cutl HZ 1 n2q_112).
Local Strategy expand [n2r_113].
Definition n2st_113 : acs := StartupHSMach.HSM.hole_st n2r_113 n2st_112.
Local Strategy expand [n2st_113].
Definition n2q_113 : plan := StartupHSMach.HSM.rest 1 n2q_112.
Local Strategy expand [n2q_113].
Lemma n2pc113 : n2r_113 = CErr 4 (PHandoff HZ) n2st_113.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_113)). Qed.
Lemma n2ln113 : StartupHSMach.HSM.lin 1 n2q_112 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e113 : CK 2945 n2st_112 n2q_112 = CK 2944 n2st_113 n2q_113.
Proof. pose proof n2pc113 as H0. unfold n2r_113 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2944 2945 None n2st_112 n2q_112 n2st_113 hz2 n2ln113 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_112) with n2q_113 in H. exact H. Qed.
Definition n2r_114 : cres := CK 2944 n2st_113 (StartupHSMach.HSM.cutl HZ 1 n2q_113).
Local Strategy expand [n2r_114].
Definition n2st_114 : acs := StartupHSMach.HSM.hole_st n2r_114 n2st_113.
Local Strategy expand [n2st_114].
Definition n2q_114 : plan := StartupHSMach.HSM.rest 1 n2q_113.
Local Strategy expand [n2q_114].
Lemma n2pc114 : n2r_114 = CErr 4 (PHandoff HZ) n2st_114.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_114)). Qed.
Lemma n2ln114 : StartupHSMach.HSM.lin 1 n2q_113 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e114 : CK 2944 n2st_113 n2q_113 = CK 2943 n2st_114 n2q_114.
Proof. pose proof n2pc114 as H0. unfold n2r_114 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2943 2944 None n2st_113 n2q_113 n2st_114 hz2 n2ln114 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_113) with n2q_114 in H. exact H. Qed.
Definition n2r_115 : cres := CK 2943 n2st_114 (StartupHSMach.HSM.cutl HZ 1 n2q_114).
Local Strategy expand [n2r_115].
Definition n2st_115 : acs := StartupHSMach.HSM.hole_st n2r_115 n2st_114.
Local Strategy expand [n2st_115].
Definition n2q_115 : plan := StartupHSMach.HSM.rest 1 n2q_114.
Local Strategy expand [n2q_115].
Lemma n2pc115 : n2r_115 = CErr 4 (PHandoff HZ) n2st_115.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_115)). Qed.
Lemma n2ln115 : StartupHSMach.HSM.lin 1 n2q_114 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e115 : CK 2943 n2st_114 n2q_114 = CK 2942 n2st_115 n2q_115.
Proof. pose proof n2pc115 as H0. unfold n2r_115 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2942 2943 None n2st_114 n2q_114 n2st_115 hz2 n2ln115 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_114) with n2q_115 in H. exact H. Qed.
Definition n2r_116 : cres := CK 2942 n2st_115 (StartupHSMach.HSM.cutl HZ 1 n2q_115).
Local Strategy expand [n2r_116].
Definition n2st_116 : acs := StartupHSMach.HSM.hole_st n2r_116 n2st_115.
Local Strategy expand [n2st_116].
Definition n2q_116 : plan := StartupHSMach.HSM.rest 1 n2q_115.
Local Strategy expand [n2q_116].
Lemma n2pc116 : n2r_116 = CErr 4 (PHandoff HZ) n2st_116.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_116)). Qed.
Lemma n2ln116 : StartupHSMach.HSM.lin 1 n2q_115 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e116 : CK 2942 n2st_115 n2q_115 = CK 2941 n2st_116 n2q_116.
Proof. pose proof n2pc116 as H0. unfold n2r_116 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2941 2942 None n2st_115 n2q_115 n2st_116 hz2 n2ln116 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_115) with n2q_116 in H. exact H. Qed.
Definition n2r_117 : cres := CK 2941 n2st_116 (StartupHSMach.HSM.cutl HZ 1 n2q_116).
Local Strategy expand [n2r_117].
Definition n2st_117 : acs := StartupHSMach.HSM.hole_st n2r_117 n2st_116.
Local Strategy expand [n2st_117].
Definition n2q_117 : plan := StartupHSMach.HSM.rest 1 n2q_116.
Local Strategy expand [n2q_117].
Lemma n2pc117 : n2r_117 = CErr 4 (PHandoff HZ) n2st_117.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_117)). Qed.
Lemma n2ln117 : StartupHSMach.HSM.lin 1 n2q_116 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e117 : CK 2941 n2st_116 n2q_116 = CK 2940 n2st_117 n2q_117.
Proof. pose proof n2pc117 as H0. unfold n2r_117 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2940 2941 None n2st_116 n2q_116 n2st_117 hz2 n2ln117 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_116) with n2q_117 in H. exact H. Qed.
Definition n2r_118 : cres := CK 2940 n2st_117 (StartupHSMach.HSM.cutl HZ 1 n2q_117).
Local Strategy expand [n2r_118].
Definition n2st_118 : acs := StartupHSMach.HSM.hole_st n2r_118 n2st_117.
Local Strategy expand [n2st_118].
Definition n2q_118 : plan := StartupHSMach.HSM.rest 1 n2q_117.
Local Strategy expand [n2q_118].
Lemma n2pc118 : n2r_118 = CErr 4 (PHandoff HZ) n2st_118.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_118)). Qed.
Lemma n2ln118 : StartupHSMach.HSM.lin 1 n2q_117 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e118 : CK 2940 n2st_117 n2q_117 = CK 2939 n2st_118 n2q_118.
Proof. pose proof n2pc118 as H0. unfold n2r_118 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2939 2940 None n2st_117 n2q_117 n2st_118 hz2 n2ln118 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_117) with n2q_118 in H. exact H. Qed.
Definition n2r_119 : cres := CK 2939 n2st_118 (StartupHSMach.HSM.cutl HZ 1 n2q_118).
Local Strategy expand [n2r_119].
Definition n2st_119 : acs := StartupHSMach.HSM.hole_st n2r_119 n2st_118.
Local Strategy expand [n2st_119].
Definition n2q_119 : plan := StartupHSMach.HSM.rest 1 n2q_118.
Local Strategy expand [n2q_119].
Lemma n2pc119 : n2r_119 = CErr 4 (PHandoff HZ) n2st_119.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_119)). Qed.
Lemma n2ln119 : StartupHSMach.HSM.lin 1 n2q_118 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e119 : CK 2939 n2st_118 n2q_118 = CK 2938 n2st_119 n2q_119.
Proof. pose proof n2pc119 as H0. unfold n2r_119 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2938 2939 None n2st_118 n2q_118 n2st_119 hz2 n2ln119 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_118) with n2q_119 in H. exact H. Qed.
Definition n2r_120 : cres := CK 2938 n2st_119 (StartupHSMach.HSM.cutl HZ 1 n2q_119).
Local Strategy expand [n2r_120].
Definition n2st_120 : acs := StartupHSMach.HSM.hole_st n2r_120 n2st_119.
Local Strategy expand [n2st_120].
Definition n2q_120 : plan := StartupHSMach.HSM.rest 1 n2q_119.
Local Strategy expand [n2q_120].
Lemma n2pc120 : n2r_120 = CErr 4 (PHandoff HZ) n2st_120.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_120)). Qed.
Lemma n2ln120 : StartupHSMach.HSM.lin 1 n2q_119 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e120 : CK 2938 n2st_119 n2q_119 = CK 2937 n2st_120 n2q_120.
Proof. pose proof n2pc120 as H0. unfold n2r_120 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2937 2938 None n2st_119 n2q_119 n2st_120 hz2 n2ln120 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_119) with n2q_120 in H. exact H. Qed.
Definition n2r_121 : cres := CK 2937 n2st_120 (StartupHSMach.HSM.cutl HZ 1 n2q_120).
Local Strategy expand [n2r_121].
Definition n2st_121 : acs := StartupHSMach.HSM.hole_st n2r_121 n2st_120.
Local Strategy expand [n2st_121].
Definition n2q_121 : plan := StartupHSMach.HSM.rest 1 n2q_120.
Local Strategy expand [n2q_121].
Lemma n2pc121 : n2r_121 = CErr 4 (PHandoff HZ) n2st_121.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_121)). Qed.
Lemma n2ln121 : StartupHSMach.HSM.lin 1 n2q_120 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e121 : CK 2937 n2st_120 n2q_120 = CK 2936 n2st_121 n2q_121.
Proof. pose proof n2pc121 as H0. unfold n2r_121 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2936 2937 None n2st_120 n2q_120 n2st_121 hz2 n2ln121 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_120) with n2q_121 in H. exact H. Qed.
Definition n2r_122 : cres := CK 2936 n2st_121 (StartupHSMach.HSM.cutl HZ 1 n2q_121).
Local Strategy expand [n2r_122].
Definition n2st_122 : acs := StartupHSMach.HSM.hole_st n2r_122 n2st_121.
Local Strategy expand [n2st_122].
Definition n2q_122 : plan := StartupHSMach.HSM.rest 1 n2q_121.
Local Strategy expand [n2q_122].
Lemma n2pc122 : n2r_122 = CErr 4 (PHandoff HZ) n2st_122.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_122)). Qed.
Lemma n2ln122 : StartupHSMach.HSM.lin 1 n2q_121 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e122 : CK 2936 n2st_121 n2q_121 = CK 2935 n2st_122 n2q_122.
Proof. pose proof n2pc122 as H0. unfold n2r_122 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2935 2936 None n2st_121 n2q_121 n2st_122 hz2 n2ln122 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_121) with n2q_122 in H. exact H. Qed.
Lemma n2hq2 : n2q_122 = PHandoff (StartupHSMach.HSM.leaf_h n2q_122).
Proof. vm_cast_no_check (@eq_refl plan n2q_122). Qed.
Definition n2ch_2 : acs := StartupHSMach.HSM.opt_st (HSr (StartupHSMach.HSM.leaf_h n2q_122)) n2st_122.
Local Strategy expand [n2ch_2].
Lemma n2hh2 : HSr (StartupHSMach.HSM.leaf_h n2q_122) = Some n2ch_2.
Proof. vm_cast_no_check (@eq_refl (option acs) (Some n2ch_2)). Qed.
Lemma n2hp2 : StartupHSMach.HSM.ent_pre n2st_122 (Some n2ch_2) = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw2_0 : StartupHSMach.HSM.ent_win n2st_122 (Some n2ch_2) 0 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw2_1 : StartupHSMach.HSM.ent_win n2st_122 (Some n2ch_2) 1 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw2_2 : StartupHSMach.HSM.ent_win n2st_122 (Some n2ch_2) 2 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw2_3 : StartupHSMach.HSM.ent_win n2st_122 (Some n2ch_2) 3 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw2_4 : StartupHSMach.HSM.ent_win n2st_122 (Some n2ch_2) 4 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw2_5 : StartupHSMach.HSM.ent_win n2st_122 (Some n2ch_2) 5 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw2_6 : StartupHSMach.HSM.ent_win n2st_122 (Some n2ch_2) 6 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw2_7 : StartupHSMach.HSM.ent_win n2st_122 (Some n2ch_2) 7 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw2_8 : StartupHSMach.HSM.ent_win n2st_122 (Some n2ch_2) 8 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw2_9 : StartupHSMach.HSM.ent_win n2st_122 (Some n2ch_2) 9 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw2_10 : StartupHSMach.HSM.ent_win n2st_122 (Some n2ch_2) 10 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw2_11 : StartupHSMach.HSM.ent_win n2st_122 (Some n2ch_2) 11 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw2_12 : StartupHSMach.HSM.ent_win n2st_122 (Some n2ch_2) 12 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw2_13 : StartupHSMach.HSM.ent_win n2st_122 (Some n2ch_2) 13 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw2_14 : StartupHSMach.HSM.ent_win n2st_122 (Some n2ch_2) 14 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw2_15 : StartupHSMach.HSM.ent_win n2st_122 (Some n2ch_2) 15 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2ha2 : forallb (fun b => b) (map (fun i => StartupHSMach.HSM.ent_win n2st_122 (Some n2ch_2) i 16) (seq 0 16)) = true.
Proof. cbn [seq map forallb]. rewrite n2hw2_0, n2hw2_1, n2hw2_2, n2hw2_3, n2hw2_4, n2hw2_5, n2hw2_6, n2hw2_7, n2hw2_8, n2hw2_9, n2hw2_10, n2hw2_11, n2hw2_12, n2hw2_13, n2hw2_14, n2hw2_15. reflexivity. Qed.
Lemma n2lf2 : CK 2935 n2st_122 n2q_122 = COk (AsanStartupCertNCm.NCM.lf_sh n2q_122).
Proof. refine (eq_trans (f_equal (fun p => CK 2935 n2st_122 p) n2hq2) _). refine (eq_trans (AsanStartupCertN2k.N2K.leaf_ok ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2934 n2st_122 (StartupHSMach.HSM.leaf_h n2q_122) n2ch_2 16 eq_refl n2hh2 n2hp2 n2ha2) _). vm_cast_no_check (@eq_refl cres (COk (AsanStartupCertNCm.NCM.lf_sh n2q_122))). Qed.
Definition n2r_123 : cres := CK 2999 n2sb_1 (StartupHSMach.HSM.cutl HZ 1 n2qb_1).
Local Strategy expand [n2r_123].
Definition n2st_123 : acs := StartupHSMach.HSM.hole_st n2r_123 n2sb_1.
Local Strategy expand [n2st_123].
Definition n2q_123 : plan := StartupHSMach.HSM.rest 1 n2qb_1.
Local Strategy expand [n2q_123].
Lemma n2pc123 : n2r_123 = CErr 4 (PHandoff HZ) n2st_123.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_123)). Qed.
Lemma n2ln123 : StartupHSMach.HSM.lin 1 n2qb_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e123 : CK 2999 n2sb_1 n2qb_1 = CK 2998 n2st_123 n2q_123.
Proof. pose proof n2pc123 as H0. unfold n2r_123 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2998 2999 None n2sb_1 n2qb_1 n2st_123 hz2 n2ln123 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2qb_1) with n2q_123 in H. exact H. Qed.
Definition n2r_124 : cres := CK 2998 n2st_123 (StartupHSMach.HSM.cutl HZ 1 n2q_123).
Local Strategy expand [n2r_124].
Definition n2st_124 : acs := StartupHSMach.HSM.hole_st n2r_124 n2st_123.
Local Strategy expand [n2st_124].
Definition n2q_124 : plan := StartupHSMach.HSM.rest 1 n2q_123.
Local Strategy expand [n2q_124].
Lemma n2pc124 : n2r_124 = CErr 4 (PHandoff HZ) n2st_124.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_124)). Qed.
Lemma n2ln124 : StartupHSMach.HSM.lin 1 n2q_123 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e124 : CK 2998 n2st_123 n2q_123 = CK 2997 n2st_124 n2q_124.
Proof. pose proof n2pc124 as H0. unfold n2r_124 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2997 2998 None n2st_123 n2q_123 n2st_124 hz2 n2ln124 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_123) with n2q_124 in H. exact H. Qed.
Definition n2r_125 : cres := CK 2997 n2st_124 (StartupHSMach.HSM.cutl HZ 1 n2q_124).
Local Strategy expand [n2r_125].
Definition n2st_125 : acs := StartupHSMach.HSM.hole_st n2r_125 n2st_124.
Local Strategy expand [n2st_125].
Definition n2q_125 : plan := StartupHSMach.HSM.rest 1 n2q_124.
Local Strategy expand [n2q_125].
Lemma n2pc125 : n2r_125 = CErr 4 (PHandoff HZ) n2st_125.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_125)). Qed.
Lemma n2ln125 : StartupHSMach.HSM.lin 1 n2q_124 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e125 : CK 2997 n2st_124 n2q_124 = CK 2996 n2st_125 n2q_125.
Proof. pose proof n2pc125 as H0. unfold n2r_125 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2996 2997 None n2st_124 n2q_124 n2st_125 hz2 n2ln125 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_124) with n2q_125 in H. exact H. Qed.
Definition n2r_126 : cres := CK 2996 n2st_125 (StartupHSMach.HSM.cutl HZ 1 n2q_125).
Local Strategy expand [n2r_126].
Definition n2st_126 : acs := StartupHSMach.HSM.hole_st n2r_126 n2st_125.
Local Strategy expand [n2st_126].
Definition n2q_126 : plan := StartupHSMach.HSM.rest 1 n2q_125.
Local Strategy expand [n2q_126].
Lemma n2pc126 : n2r_126 = CErr 4 (PHandoff HZ) n2st_126.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_126)). Qed.
Lemma n2ln126 : StartupHSMach.HSM.lin 1 n2q_125 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e126 : CK 2996 n2st_125 n2q_125 = CK 2995 n2st_126 n2q_126.
Proof. pose proof n2pc126 as H0. unfold n2r_126 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2995 2996 None n2st_125 n2q_125 n2st_126 hz2 n2ln126 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_125) with n2q_126 in H. exact H. Qed.
Definition n2r_127 : cres := CK 2995 n2st_126 (StartupHSMach.HSM.cutl HZ 1 n2q_126).
Local Strategy expand [n2r_127].
Definition n2st_127 : acs := StartupHSMach.HSM.hole_st n2r_127 n2st_126.
Local Strategy expand [n2st_127].
Definition n2q_127 : plan := StartupHSMach.HSM.rest 1 n2q_126.
Local Strategy expand [n2q_127].
Lemma n2pc127 : n2r_127 = CErr 4 (PHandoff HZ) n2st_127.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_127)). Qed.
Lemma n2ln127 : StartupHSMach.HSM.lin 1 n2q_126 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e127 : CK 2995 n2st_126 n2q_126 = CK 2994 n2st_127 n2q_127.
Proof. pose proof n2pc127 as H0. unfold n2r_127 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2994 2995 None n2st_126 n2q_126 n2st_127 hz2 n2ln127 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_126) with n2q_127 in H. exact H. Qed.
Definition n2r_128 : cres := CK 2994 n2st_127 (StartupHSMach.HSM.cutl HZ 1 n2q_127).
Local Strategy expand [n2r_128].
Definition n2st_128 : acs := StartupHSMach.HSM.hole_st n2r_128 n2st_127.
Local Strategy expand [n2st_128].
Definition n2q_128 : plan := StartupHSMach.HSM.rest 1 n2q_127.
Local Strategy expand [n2q_128].
Lemma n2pc128 : n2r_128 = CErr 4 (PHandoff HZ) n2st_128.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_128)). Qed.
Lemma n2ln128 : StartupHSMach.HSM.lin 1 n2q_127 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e128 : CK 2994 n2st_127 n2q_127 = CK 2993 n2st_128 n2q_128.
Proof. pose proof n2pc128 as H0. unfold n2r_128 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2993 2994 None n2st_127 n2q_127 n2st_128 hz2 n2ln128 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_127) with n2q_128 in H. exact H. Qed.
Definition n2r_129 : cres := CK 2993 n2st_128 (StartupHSMach.HSM.cutl HZ 1 n2q_128).
Local Strategy expand [n2r_129].
Definition n2st_129 : acs := StartupHSMach.HSM.hole_st n2r_129 n2st_128.
Local Strategy expand [n2st_129].
Definition n2q_129 : plan := StartupHSMach.HSM.rest 1 n2q_128.
Local Strategy expand [n2q_129].
Lemma n2pc129 : n2r_129 = CErr 4 (PHandoff HZ) n2st_129.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_129)). Qed.
Lemma n2ln129 : StartupHSMach.HSM.lin 1 n2q_128 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e129 : CK 2993 n2st_128 n2q_128 = CK 2992 n2st_129 n2q_129.
Proof. pose proof n2pc129 as H0. unfold n2r_129 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2992 2993 None n2st_128 n2q_128 n2st_129 hz2 n2ln129 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_128) with n2q_129 in H. exact H. Qed.
Definition n2r_130 : cres := CK 2992 n2st_129 (StartupHSMach.HSM.cutl HZ 1 n2q_129).
Local Strategy expand [n2r_130].
Definition n2st_130 : acs := StartupHSMach.HSM.hole_st n2r_130 n2st_129.
Local Strategy expand [n2st_130].
Definition n2q_130 : plan := StartupHSMach.HSM.rest 1 n2q_129.
Local Strategy expand [n2q_130].
Lemma n2pc130 : n2r_130 = CErr 4 (PHandoff HZ) n2st_130.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_130)). Qed.
Lemma n2ln130 : StartupHSMach.HSM.lin 1 n2q_129 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e130 : CK 2992 n2st_129 n2q_129 = CK 2991 n2st_130 n2q_130.
Proof. pose proof n2pc130 as H0. unfold n2r_130 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2991 2992 None n2st_129 n2q_129 n2st_130 hz2 n2ln130 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_129) with n2q_130 in H. exact H. Qed.
Definition n2r_131 : cres := CK 2991 n2st_130 (StartupHSMach.HSM.cutl HZ 1 n2q_130).
Local Strategy expand [n2r_131].
Definition n2st_131 : acs := StartupHSMach.HSM.hole_st n2r_131 n2st_130.
Local Strategy expand [n2st_131].
Definition n2q_131 : plan := StartupHSMach.HSM.rest 1 n2q_130.
Local Strategy expand [n2q_131].
Lemma n2pc131 : n2r_131 = CErr 4 (PHandoff HZ) n2st_131.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_131)). Qed.
Lemma n2ln131 : StartupHSMach.HSM.lin 1 n2q_130 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e131 : CK 2991 n2st_130 n2q_130 = CK 2990 n2st_131 n2q_131.
Proof. pose proof n2pc131 as H0. unfold n2r_131 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2990 2991 None n2st_130 n2q_130 n2st_131 hz2 n2ln131 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_130) with n2q_131 in H. exact H. Qed.
Definition n2r_132 : cres := CK 2990 n2st_131 (StartupHSMach.HSM.cutl HZ 1 n2q_131).
Local Strategy expand [n2r_132].
Definition n2st_132 : acs := StartupHSMach.HSM.hole_st n2r_132 n2st_131.
Local Strategy expand [n2st_132].
Definition n2q_132 : plan := StartupHSMach.HSM.rest 1 n2q_131.
Local Strategy expand [n2q_132].
Lemma n2pc132 : n2r_132 = CErr 4 (PHandoff HZ) n2st_132.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_132)). Qed.
Lemma n2ln132 : StartupHSMach.HSM.lin 1 n2q_131 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e132 : CK 2990 n2st_131 n2q_131 = CK 2989 n2st_132 n2q_132.
Proof. pose proof n2pc132 as H0. unfold n2r_132 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2989 2990 None n2st_131 n2q_131 n2st_132 hz2 n2ln132 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_131) with n2q_132 in H. exact H. Qed.
Definition n2r_133 : cres := CK 2989 n2st_132 (StartupHSMach.HSM.cutl HZ 1 n2q_132).
Local Strategy expand [n2r_133].
Definition n2st_133 : acs := StartupHSMach.HSM.hole_st n2r_133 n2st_132.
Local Strategy expand [n2st_133].
Definition n2q_133 : plan := StartupHSMach.HSM.rest 1 n2q_132.
Local Strategy expand [n2q_133].
Lemma n2pc133 : n2r_133 = CErr 4 (PHandoff HZ) n2st_133.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_133)). Qed.
Lemma n2ln133 : StartupHSMach.HSM.lin 1 n2q_132 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e133 : CK 2989 n2st_132 n2q_132 = CK 2988 n2st_133 n2q_133.
Proof. pose proof n2pc133 as H0. unfold n2r_133 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2988 2989 None n2st_132 n2q_132 n2st_133 hz2 n2ln133 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_132) with n2q_133 in H. exact H. Qed.
Definition n2bc_134 := StartupHSRunCut.RCUT.rcut_bc n2st_133.
Local Strategy expand [n2bc_134].
Definition n2kx_134 := StartupHSRunCut.RCUT.rcut_kx n2st_133.
Local Strategy expand [n2kx_134].
Definition n2l_134_1 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_134 n2kx_134 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_133 ++ STOPS ASAN) 200 (StartupHSRunCut.RCUT.rcut_start n2st_133).
Local Strategy expand [n2l_134_1].
Lemma n2w134_1 : AsanStartupCertNCm.NCM.warm_rcl n2l_134_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_134_2 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_134 n2kx_134 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_133 ++ STOPS ASAN) 200 n2l_134_1.
Local Strategy expand [n2l_134_2].
Lemma n2w134_2 : AsanStartupCertNCm.NCM.warm_rcl n2l_134_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_134_3 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_134 n2kx_134 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_133 ++ STOPS ASAN) 200 n2l_134_2.
Local Strategy expand [n2l_134_3].
Lemma n2w134_3 : AsanStartupCertNCm.NCM.warm_rcl n2l_134_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_134_4 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_134 n2kx_134 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_133 ++ STOPS ASAN) 200 n2l_134_3.
Local Strategy expand [n2l_134_4].
Lemma n2w134_4 : AsanStartupCertNCm.NCM.warm_rcl n2l_134_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_134_5 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_134 n2kx_134 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_133 ++ STOPS ASAN) 200 n2l_134_4.
Local Strategy expand [n2l_134_5].
Lemma n2w134_5 : AsanStartupCertNCm.NCM.warm_rcl n2l_134_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2fs_134 : sym_state := StartupHSRunCut.RCUT.rcut_fin ASEGS n2bc_134 n2kx_134 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_133 ++ STOPS ASAN) (BF - (200 + (200 + (200 + (200 + (200)))))%nat) n2l_134_5.
Local Strategy expand [n2fs_134].
Lemma n2wf134 : StartupHSMach.HSM.warm_ss n2fs_134 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2lg_134 : list sentry := StartupHSMach.HSM.cl_log n2fs_134.
Local Strategy expand [n2lg_134].
Lemma n2wg134 : StartupHSMach.HSM.warm_list n2lg_134 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_134_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [n2xc_134_8].
Definition n2xc_134_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_134 (StartupHSMach.HSM.win n2lg_134 7 8 (length n2lg_134)) n2xc_134_8.
Local Strategy expand [n2xc_134_7].
Lemma n2wx134_7 : StartupHSMach.HSM.warm_pair n2xc_134_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_134_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_134 (StartupHSMach.HSM.win n2lg_134 6 8 (length n2lg_134)) n2xc_134_7.
Local Strategy expand [n2xc_134_6].
Lemma n2wx134_6 : StartupHSMach.HSM.warm_pair n2xc_134_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_134_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_134 (StartupHSMach.HSM.win n2lg_134 5 8 (length n2lg_134)) n2xc_134_6.
Local Strategy expand [n2xc_134_5].
Lemma n2wx134_5 : StartupHSMach.HSM.warm_pair n2xc_134_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_134_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_134 (StartupHSMach.HSM.win n2lg_134 4 8 (length n2lg_134)) n2xc_134_5.
Local Strategy expand [n2xc_134_4].
Lemma n2wx134_4 : StartupHSMach.HSM.warm_pair n2xc_134_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_134_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_134 (StartupHSMach.HSM.win n2lg_134 3 8 (length n2lg_134)) n2xc_134_4.
Local Strategy expand [n2xc_134_3].
Lemma n2wx134_3 : StartupHSMach.HSM.warm_pair n2xc_134_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_134_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_134 (StartupHSMach.HSM.win n2lg_134 2 8 (length n2lg_134)) n2xc_134_3.
Local Strategy expand [n2xc_134_2].
Lemma n2wx134_2 : StartupHSMach.HSM.warm_pair n2xc_134_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_134_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_134 (StartupHSMach.HSM.win n2lg_134 1 8 (length n2lg_134)) n2xc_134_2.
Local Strategy expand [n2xc_134_1].
Lemma n2wx134_1 : StartupHSMach.HSM.warm_pair n2xc_134_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_134_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_134 (StartupHSMach.HSM.win n2lg_134 0 8 (length n2lg_134)) n2xc_134_1.
Local Strategy expand [n2xc_134_0].
Lemma n2wx134_0 : StartupHSMach.HSM.warm_pair n2xc_134_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2xE134 : AxSymExec3B.AX2B.mk_stxs n2bc_134 n2lg_134 AxSymExec3B.AX2B.nt_empty = n2xc_134_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win n2bc_134 n2lg_134 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition n2sc_134 := StartupHSMach.HSM.cl_scan n2bc_134 n2fs_134 n2xc_134_0.
Local Strategy expand [n2sc_134].
Lemma n2ws134 : StartupHSMach.HSM.warm_pair n2sc_134 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2gl_134 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_134)) (fst n2xc_134_0).
Local Strategy expand [n2gl_134].
Lemma n2wl134 : AsanStartupCertN2k.N2K.warm_pt n2gl_134 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_134_0 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_134 (fst n2xc_134_0) n2gl_134 (StartupHSMach.HSM.win (s_know n2fs_134) 0 16 (length (s_know n2fs_134))) (StartupHSMach.HSM.win (fst (fst n2sc_134)) 0 16 (length (s_know n2fs_134))).
Local Strategy expand [n2en_134_0].
Lemma n2we134_0 : StartupHSMach.HSM.warm_list n2en_134_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_134_1 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_134 (fst n2xc_134_0) n2gl_134 (StartupHSMach.HSM.win (s_know n2fs_134) 1 16 (length (s_know n2fs_134))) (StartupHSMach.HSM.win (fst (fst n2sc_134)) 1 16 (length (s_know n2fs_134))).
Local Strategy expand [n2en_134_1].
Lemma n2we134_1 : StartupHSMach.HSM.warm_list n2en_134_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_134_2 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_134 (fst n2xc_134_0) n2gl_134 (StartupHSMach.HSM.win (s_know n2fs_134) 2 16 (length (s_know n2fs_134))) (StartupHSMach.HSM.win (fst (fst n2sc_134)) 2 16 (length (s_know n2fs_134))).
Local Strategy expand [n2en_134_2].
Lemma n2we134_2 : StartupHSMach.HSM.warm_list n2en_134_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_134_3 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_134 (fst n2xc_134_0) n2gl_134 (StartupHSMach.HSM.win (s_know n2fs_134) 3 16 (length (s_know n2fs_134))) (StartupHSMach.HSM.win (fst (fst n2sc_134)) 3 16 (length (s_know n2fs_134))).
Local Strategy expand [n2en_134_3].
Lemma n2we134_3 : StartupHSMach.HSM.warm_list n2en_134_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_134_4 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_134 (fst n2xc_134_0) n2gl_134 (StartupHSMach.HSM.win (s_know n2fs_134) 4 16 (length (s_know n2fs_134))) (StartupHSMach.HSM.win (fst (fst n2sc_134)) 4 16 (length (s_know n2fs_134))).
Local Strategy expand [n2en_134_4].
Lemma n2we134_4 : StartupHSMach.HSM.warm_list n2en_134_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_134_5 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_134 (fst n2xc_134_0) n2gl_134 (StartupHSMach.HSM.win (s_know n2fs_134) 5 16 (length (s_know n2fs_134))) (StartupHSMach.HSM.win (fst (fst n2sc_134)) 5 16 (length (s_know n2fs_134))).
Local Strategy expand [n2en_134_5].
Lemma n2we134_5 : StartupHSMach.HSM.warm_list n2en_134_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_134_6 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_134 (fst n2xc_134_0) n2gl_134 (StartupHSMach.HSM.win (s_know n2fs_134) 6 16 (length (s_know n2fs_134))) (StartupHSMach.HSM.win (fst (fst n2sc_134)) 6 16 (length (s_know n2fs_134))).
Local Strategy expand [n2en_134_6].
Lemma n2we134_6 : StartupHSMach.HSM.warm_list n2en_134_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_134_7 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_134 (fst n2xc_134_0) n2gl_134 (StartupHSMach.HSM.win (s_know n2fs_134) 7 16 (length (s_know n2fs_134))) (StartupHSMach.HSM.win (fst (fst n2sc_134)) 7 16 (length (s_know n2fs_134))).
Local Strategy expand [n2en_134_7].
Lemma n2we134_7 : StartupHSMach.HSM.warm_list n2en_134_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_134_8 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_134 (fst n2xc_134_0) n2gl_134 (StartupHSMach.HSM.win (s_know n2fs_134) 8 16 (length (s_know n2fs_134))) (StartupHSMach.HSM.win (fst (fst n2sc_134)) 8 16 (length (s_know n2fs_134))).
Local Strategy expand [n2en_134_8].
Lemma n2we134_8 : StartupHSMach.HSM.warm_list n2en_134_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_134_9 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_134 (fst n2xc_134_0) n2gl_134 (StartupHSMach.HSM.win (s_know n2fs_134) 9 16 (length (s_know n2fs_134))) (StartupHSMach.HSM.win (fst (fst n2sc_134)) 9 16 (length (s_know n2fs_134))).
Local Strategy expand [n2en_134_9].
Lemma n2we134_9 : StartupHSMach.HSM.warm_list n2en_134_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_134_10 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_134 (fst n2xc_134_0) n2gl_134 (StartupHSMach.HSM.win (s_know n2fs_134) 10 16 (length (s_know n2fs_134))) (StartupHSMach.HSM.win (fst (fst n2sc_134)) 10 16 (length (s_know n2fs_134))).
Local Strategy expand [n2en_134_10].
Lemma n2we134_10 : StartupHSMach.HSM.warm_list n2en_134_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_134_11 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_134 (fst n2xc_134_0) n2gl_134 (StartupHSMach.HSM.win (s_know n2fs_134) 11 16 (length (s_know n2fs_134))) (StartupHSMach.HSM.win (fst (fst n2sc_134)) 11 16 (length (s_know n2fs_134))).
Local Strategy expand [n2en_134_11].
Lemma n2we134_11 : StartupHSMach.HSM.warm_list n2en_134_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_134_12 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_134 (fst n2xc_134_0) n2gl_134 (StartupHSMach.HSM.win (s_know n2fs_134) 12 16 (length (s_know n2fs_134))) (StartupHSMach.HSM.win (fst (fst n2sc_134)) 12 16 (length (s_know n2fs_134))).
Local Strategy expand [n2en_134_12].
Lemma n2we134_12 : StartupHSMach.HSM.warm_list n2en_134_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_134_13 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_134 (fst n2xc_134_0) n2gl_134 (StartupHSMach.HSM.win (s_know n2fs_134) 13 16 (length (s_know n2fs_134))) (StartupHSMach.HSM.win (fst (fst n2sc_134)) 13 16 (length (s_know n2fs_134))).
Local Strategy expand [n2en_134_13].
Lemma n2we134_13 : StartupHSMach.HSM.warm_list n2en_134_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_134_14 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_134 (fst n2xc_134_0) n2gl_134 (StartupHSMach.HSM.win (s_know n2fs_134) 14 16 (length (s_know n2fs_134))) (StartupHSMach.HSM.win (fst (fst n2sc_134)) 14 16 (length (s_know n2fs_134))).
Local Strategy expand [n2en_134_14].
Lemma n2we134_14 : StartupHSMach.HSM.warm_list n2en_134_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_134_15 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_134 (fst n2xc_134_0) n2gl_134 (StartupHSMach.HSM.win (s_know n2fs_134) 15 16 (length (s_know n2fs_134))) (StartupHSMach.HSM.win (fst (fst n2sc_134)) 15 16 (length (s_know n2fs_134))).
Local Strategy expand [n2en_134_15].
Lemma n2we134_15 : StartupHSMach.HSM.warm_list n2en_134_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_134 : list kentry := concat [n2en_134_0; n2en_134_1; n2en_134_2; n2en_134_3; n2en_134_4; n2en_134_5; n2en_134_6; n2en_134_7; n2en_134_8; n2en_134_9; n2en_134_10; n2en_134_11; n2en_134_12; n2en_134_13; n2en_134_14; n2en_134_15].
Local Strategy expand [n2en_134].
Lemma n2eE134 : AxSymExec3B.AX2B.entriesG n2bc_134 (fst n2xc_134_0) n2gl_134 (s_know n2fs_134) (fst (fst n2sc_134)) = n2en_134.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win n2bc_134 (fst n2xc_134_0) n2gl_134 (s_know n2fs_134) (fst (fst n2sc_134)) 16 eq_refl). reflexivity. Qed.
Definition n2st_134 : acs := StartupHSMach.HSM.cl_mk 394 n2st_133 n2fs_134 (StartupHSMach.HSM.cl_kn n2fs_134 n2lg_134 (StartupHSMach.HSM.cl_sp n2bc_134 n2xc_134_0) n2en_134).
Local Strategy expand [n2st_134].
Lemma n2wt134 : StartupHSMach.HSM.warm_acs n2st_134 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2q_134 : plan := StartupHSMach.HSM.rest 1 n2q_133.
Local Strategy expand [n2q_134].
Lemma n2gE134 : StartupHSMach.HSM.cl_log n2fs_134 = n2lg_134.
Proof. exact eq_refl. Qed.
Lemma n2xF134 : StartupHSMach.HSM.cl_stx n2bc_134 n2lg_134 = n2xc_134_0.
Proof. exact n2xE134. Qed.
Lemma n2sE134 : StartupHSMach.HSM.cl_scan n2bc_134 n2fs_134 n2xc_134_0 = n2sc_134.
Proof. exact eq_refl. Qed.
Lemma n2lE134 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_134)) (fst n2xc_134_0) = n2gl_134.
Proof. exact eq_refl. Qed.
Lemma n2eF134 : StartupHSMach.HSM.cl_en n2bc_134 n2fs_134 n2xc_134_0 (StartupHSMach.HSM.cl_scan n2bc_134 n2fs_134 n2xc_134_0) = n2en_134.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite n2sE134. rewrite n2lE134. exact n2eE134. Qed.
Lemma n2cc134 : StartupHSRunCut.RCUT.rcut_close 394 n2bc_134 n2st_133 n2fs_134 = Some n2st_134.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts 394 n2bc_134 n2st_133 n2fs_134). rewrite n2gE134. rewrite n2xF134. rewrite n2eF134. exact eq_refl. Qed.
Lemma n2ra134 : StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_134 n2kx_134 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_133 ++ STOPS ASAN) (200 + (200 + (200 + (200 + (200)))))%nat (StartupHSRunCut.RCUT.rcut_start n2st_133) = n2l_134_5.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_134_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_134_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_134_3; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_134_4; reflexivity|]. unfold n2l_134_5; reflexivity. Qed.
Lemma n2bk134 : StartupHSRunCut.RCUT.rcut_bc n2st_133 = n2bc_134.
Proof. unfold n2bc_134. reflexivity. Qed.
Lemma n2kk134 : StartupHSRunCut.RCUT.rcut_kx n2st_133 = n2kx_134.
Proof. unfold n2kx_134. reflexivity. Qed.
Lemma n2qr134 : n2q_133 = PRun (AsanStartupCertNCm.NCM.pr_stops n2q_133) (AsanStartupCertNCm.NCM.pr_k n2q_133).
Proof. vm_cast_no_check (@eq_refl plan n2q_133). Qed.
Lemma n2fk134 : fresh_ok 394 n2st_133 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2lq134 : Nat.leb (200 + (200 + (200 + (200 + (200)))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e134 : CK 2988 n2st_133 n2q_133 = CK 2987 n2st_134 n2q_134.
Proof. pose proof n2cc134 as H0. unfold n2fs_134 in H0. refine (eq_trans (f_equal (fun p => CK 2988 n2st_133 p) n2qr134) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2987 n2st_133 (AsanStartupCertNCm.NCM.pr_stops n2q_133) (AsanStartupCertNCm.NCM.pr_k n2q_133) (200 + (200 + (200 + (200 + (200)))))%nat n2bc_134 n2kx_134 n2l_134_5 n2st_134 n2bk134 n2kk134 n2fk134 n2lq134 n2ra134 H0) as H. change (AsanStartupCertNCm.NCM.pr_k n2q_133) with n2q_134 in H. exact H. Qed.
Definition n2r_135 : cres := CK 2987 n2st_134 (StartupHSMach.HSM.cutl HZ 1 n2q_134).
Local Strategy expand [n2r_135].
Definition n2st_135 : acs := StartupHSMach.HSM.hole_st n2r_135 n2st_134.
Local Strategy expand [n2st_135].
Definition n2q_135 : plan := StartupHSMach.HSM.rest 1 n2q_134.
Local Strategy expand [n2q_135].
Lemma n2pc135 : n2r_135 = CErr 4 (PHandoff HZ) n2st_135.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_135)). Qed.
Lemma n2ln135 : StartupHSMach.HSM.lin 1 n2q_134 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e135 : CK 2987 n2st_134 n2q_134 = CK 2986 n2st_135 n2q_135.
Proof. pose proof n2pc135 as H0. unfold n2r_135 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2986 2987 None n2st_134 n2q_134 n2st_135 hz2 n2ln135 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_134) with n2q_135 in H. exact H. Qed.
Definition n2r_136 : cres := CK 2986 n2st_135 (StartupHSMach.HSM.cutl HZ 1 n2q_135).
Local Strategy expand [n2r_136].
Definition n2st_136 : acs := StartupHSMach.HSM.hole_st n2r_136 n2st_135.
Local Strategy expand [n2st_136].
Definition n2q_136 : plan := StartupHSMach.HSM.rest 1 n2q_135.
Local Strategy expand [n2q_136].
Lemma n2pc136 : n2r_136 = CErr 4 (PHandoff HZ) n2st_136.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_136)). Qed.
Lemma n2ln136 : StartupHSMach.HSM.lin 1 n2q_135 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e136 : CK 2986 n2st_135 n2q_135 = CK 2985 n2st_136 n2q_136.
Proof. pose proof n2pc136 as H0. unfold n2r_136 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2985 2986 None n2st_135 n2q_135 n2st_136 hz2 n2ln136 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_135) with n2q_136 in H. exact H. Qed.
Definition n2r_137 : cres := CK 2985 n2st_136 (StartupHSMach.HSM.cutl HZ 1 n2q_136).
Local Strategy expand [n2r_137].
Definition n2st_137 : acs := StartupHSMach.HSM.hole_st n2r_137 n2st_136.
Local Strategy expand [n2st_137].
Definition n2q_137 : plan := StartupHSMach.HSM.rest 1 n2q_136.
Local Strategy expand [n2q_137].
Lemma n2pc137 : n2r_137 = CErr 4 (PHandoff HZ) n2st_137.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_137)). Qed.
Lemma n2ln137 : StartupHSMach.HSM.lin 1 n2q_136 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e137 : CK 2985 n2st_136 n2q_136 = CK 2984 n2st_137 n2q_137.
Proof. pose proof n2pc137 as H0. unfold n2r_137 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2984 2985 None n2st_136 n2q_136 n2st_137 hz2 n2ln137 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_136) with n2q_137 in H. exact H. Qed.
Definition n2r_138 : cres := CK 2984 n2st_137 (StartupHSMach.HSM.cutl HZ 1 n2q_137).
Local Strategy expand [n2r_138].
Definition n2st_138 : acs := StartupHSMach.HSM.hole_st n2r_138 n2st_137.
Local Strategy expand [n2st_138].
Definition n2q_138 : plan := StartupHSMach.HSM.rest 1 n2q_137.
Local Strategy expand [n2q_138].
Lemma n2pc138 : n2r_138 = CErr 4 (PHandoff HZ) n2st_138.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_138)). Qed.
Lemma n2ln138 : StartupHSMach.HSM.lin 1 n2q_137 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e138 : CK 2984 n2st_137 n2q_137 = CK 2983 n2st_138 n2q_138.
Proof. pose proof n2pc138 as H0. unfold n2r_138 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2983 2984 None n2st_137 n2q_137 n2st_138 hz2 n2ln138 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_137) with n2q_138 in H. exact H. Qed.
Definition n2bc_139 := StartupHSRunCut.RCUT.rcut_bc n2st_138.
Local Strategy expand [n2bc_139].
Definition n2kx_139 := StartupHSRunCut.RCUT.rcut_kx n2st_138.
Local Strategy expand [n2kx_139].
Definition n2l_139_1 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_139 n2kx_139 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_138 ++ STOPS ASAN) 200 (StartupHSRunCut.RCUT.rcut_start n2st_138).
Local Strategy expand [n2l_139_1].
Lemma n2w139_1 : AsanStartupCertNCm.NCM.warm_rcl n2l_139_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_139_2 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_139 n2kx_139 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_138 ++ STOPS ASAN) 200 n2l_139_1.
Local Strategy expand [n2l_139_2].
Lemma n2w139_2 : AsanStartupCertNCm.NCM.warm_rcl n2l_139_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_139_3 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_139 n2kx_139 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_138 ++ STOPS ASAN) 200 n2l_139_2.
Local Strategy expand [n2l_139_3].
Lemma n2w139_3 : AsanStartupCertNCm.NCM.warm_rcl n2l_139_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_139_4 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_139 n2kx_139 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_138 ++ STOPS ASAN) 200 n2l_139_3.
Local Strategy expand [n2l_139_4].
Lemma n2w139_4 : AsanStartupCertNCm.NCM.warm_rcl n2l_139_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_139_5 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_139 n2kx_139 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_138 ++ STOPS ASAN) 200 n2l_139_4.
Local Strategy expand [n2l_139_5].
Lemma n2w139_5 : AsanStartupCertNCm.NCM.warm_rcl n2l_139_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2fs_139 : sym_state := StartupHSRunCut.RCUT.rcut_fin ASEGS n2bc_139 n2kx_139 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_138 ++ STOPS ASAN) (BF - (200 + (200 + (200 + (200 + (200)))))%nat) n2l_139_5.
Local Strategy expand [n2fs_139].
Lemma n2wf139 : StartupHSMach.HSM.warm_ss n2fs_139 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2lg_139 : list sentry := StartupHSMach.HSM.cl_log n2fs_139.
Local Strategy expand [n2lg_139].
Lemma n2wg139 : StartupHSMach.HSM.warm_list n2lg_139 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_139_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [n2xc_139_8].
Definition n2xc_139_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_139 (StartupHSMach.HSM.win n2lg_139 7 8 (length n2lg_139)) n2xc_139_8.
Local Strategy expand [n2xc_139_7].
Lemma n2wx139_7 : StartupHSMach.HSM.warm_pair n2xc_139_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_139_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_139 (StartupHSMach.HSM.win n2lg_139 6 8 (length n2lg_139)) n2xc_139_7.
Local Strategy expand [n2xc_139_6].
Lemma n2wx139_6 : StartupHSMach.HSM.warm_pair n2xc_139_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_139_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_139 (StartupHSMach.HSM.win n2lg_139 5 8 (length n2lg_139)) n2xc_139_6.
Local Strategy expand [n2xc_139_5].
Lemma n2wx139_5 : StartupHSMach.HSM.warm_pair n2xc_139_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_139_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_139 (StartupHSMach.HSM.win n2lg_139 4 8 (length n2lg_139)) n2xc_139_5.
Local Strategy expand [n2xc_139_4].
Lemma n2wx139_4 : StartupHSMach.HSM.warm_pair n2xc_139_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_139_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_139 (StartupHSMach.HSM.win n2lg_139 3 8 (length n2lg_139)) n2xc_139_4.
Local Strategy expand [n2xc_139_3].
Lemma n2wx139_3 : StartupHSMach.HSM.warm_pair n2xc_139_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_139_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_139 (StartupHSMach.HSM.win n2lg_139 2 8 (length n2lg_139)) n2xc_139_3.
Local Strategy expand [n2xc_139_2].
Lemma n2wx139_2 : StartupHSMach.HSM.warm_pair n2xc_139_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_139_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_139 (StartupHSMach.HSM.win n2lg_139 1 8 (length n2lg_139)) n2xc_139_2.
Local Strategy expand [n2xc_139_1].
Lemma n2wx139_1 : StartupHSMach.HSM.warm_pair n2xc_139_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_139_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_139 (StartupHSMach.HSM.win n2lg_139 0 8 (length n2lg_139)) n2xc_139_1.
Local Strategy expand [n2xc_139_0].
Lemma n2wx139_0 : StartupHSMach.HSM.warm_pair n2xc_139_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2xE139 : AxSymExec3B.AX2B.mk_stxs n2bc_139 n2lg_139 AxSymExec3B.AX2B.nt_empty = n2xc_139_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win n2bc_139 n2lg_139 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition n2sc_139 := StartupHSMach.HSM.cl_scan n2bc_139 n2fs_139 n2xc_139_0.
Local Strategy expand [n2sc_139].
Lemma n2ws139 : StartupHSMach.HSM.warm_pair n2sc_139 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2gl_139 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_139)) (fst n2xc_139_0).
Local Strategy expand [n2gl_139].
Lemma n2wl139 : AsanStartupCertN2k.N2K.warm_pt n2gl_139 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_139_0 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_139 (fst n2xc_139_0) n2gl_139 (StartupHSMach.HSM.win (s_know n2fs_139) 0 16 (length (s_know n2fs_139))) (StartupHSMach.HSM.win (fst (fst n2sc_139)) 0 16 (length (s_know n2fs_139))).
Local Strategy expand [n2en_139_0].
Lemma n2we139_0 : StartupHSMach.HSM.warm_list n2en_139_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_139_1 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_139 (fst n2xc_139_0) n2gl_139 (StartupHSMach.HSM.win (s_know n2fs_139) 1 16 (length (s_know n2fs_139))) (StartupHSMach.HSM.win (fst (fst n2sc_139)) 1 16 (length (s_know n2fs_139))).
Local Strategy expand [n2en_139_1].
Lemma n2we139_1 : StartupHSMach.HSM.warm_list n2en_139_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_139_2 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_139 (fst n2xc_139_0) n2gl_139 (StartupHSMach.HSM.win (s_know n2fs_139) 2 16 (length (s_know n2fs_139))) (StartupHSMach.HSM.win (fst (fst n2sc_139)) 2 16 (length (s_know n2fs_139))).
Local Strategy expand [n2en_139_2].
Lemma n2we139_2 : StartupHSMach.HSM.warm_list n2en_139_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_139_3 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_139 (fst n2xc_139_0) n2gl_139 (StartupHSMach.HSM.win (s_know n2fs_139) 3 16 (length (s_know n2fs_139))) (StartupHSMach.HSM.win (fst (fst n2sc_139)) 3 16 (length (s_know n2fs_139))).
Local Strategy expand [n2en_139_3].
Lemma n2we139_3 : StartupHSMach.HSM.warm_list n2en_139_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_139_4 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_139 (fst n2xc_139_0) n2gl_139 (StartupHSMach.HSM.win (s_know n2fs_139) 4 16 (length (s_know n2fs_139))) (StartupHSMach.HSM.win (fst (fst n2sc_139)) 4 16 (length (s_know n2fs_139))).
Local Strategy expand [n2en_139_4].
Lemma n2we139_4 : StartupHSMach.HSM.warm_list n2en_139_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_139_5 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_139 (fst n2xc_139_0) n2gl_139 (StartupHSMach.HSM.win (s_know n2fs_139) 5 16 (length (s_know n2fs_139))) (StartupHSMach.HSM.win (fst (fst n2sc_139)) 5 16 (length (s_know n2fs_139))).
Local Strategy expand [n2en_139_5].
Lemma n2we139_5 : StartupHSMach.HSM.warm_list n2en_139_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_139_6 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_139 (fst n2xc_139_0) n2gl_139 (StartupHSMach.HSM.win (s_know n2fs_139) 6 16 (length (s_know n2fs_139))) (StartupHSMach.HSM.win (fst (fst n2sc_139)) 6 16 (length (s_know n2fs_139))).
Local Strategy expand [n2en_139_6].
Lemma n2we139_6 : StartupHSMach.HSM.warm_list n2en_139_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_139_7 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_139 (fst n2xc_139_0) n2gl_139 (StartupHSMach.HSM.win (s_know n2fs_139) 7 16 (length (s_know n2fs_139))) (StartupHSMach.HSM.win (fst (fst n2sc_139)) 7 16 (length (s_know n2fs_139))).
Local Strategy expand [n2en_139_7].
Lemma n2we139_7 : StartupHSMach.HSM.warm_list n2en_139_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_139_8 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_139 (fst n2xc_139_0) n2gl_139 (StartupHSMach.HSM.win (s_know n2fs_139) 8 16 (length (s_know n2fs_139))) (StartupHSMach.HSM.win (fst (fst n2sc_139)) 8 16 (length (s_know n2fs_139))).
Local Strategy expand [n2en_139_8].
Lemma n2we139_8 : StartupHSMach.HSM.warm_list n2en_139_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_139_9 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_139 (fst n2xc_139_0) n2gl_139 (StartupHSMach.HSM.win (s_know n2fs_139) 9 16 (length (s_know n2fs_139))) (StartupHSMach.HSM.win (fst (fst n2sc_139)) 9 16 (length (s_know n2fs_139))).
Local Strategy expand [n2en_139_9].
Lemma n2we139_9 : StartupHSMach.HSM.warm_list n2en_139_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_139_10 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_139 (fst n2xc_139_0) n2gl_139 (StartupHSMach.HSM.win (s_know n2fs_139) 10 16 (length (s_know n2fs_139))) (StartupHSMach.HSM.win (fst (fst n2sc_139)) 10 16 (length (s_know n2fs_139))).
Local Strategy expand [n2en_139_10].
Lemma n2we139_10 : StartupHSMach.HSM.warm_list n2en_139_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_139_11 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_139 (fst n2xc_139_0) n2gl_139 (StartupHSMach.HSM.win (s_know n2fs_139) 11 16 (length (s_know n2fs_139))) (StartupHSMach.HSM.win (fst (fst n2sc_139)) 11 16 (length (s_know n2fs_139))).
Local Strategy expand [n2en_139_11].
Lemma n2we139_11 : StartupHSMach.HSM.warm_list n2en_139_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_139_12 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_139 (fst n2xc_139_0) n2gl_139 (StartupHSMach.HSM.win (s_know n2fs_139) 12 16 (length (s_know n2fs_139))) (StartupHSMach.HSM.win (fst (fst n2sc_139)) 12 16 (length (s_know n2fs_139))).
Local Strategy expand [n2en_139_12].
Lemma n2we139_12 : StartupHSMach.HSM.warm_list n2en_139_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_139_13 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_139 (fst n2xc_139_0) n2gl_139 (StartupHSMach.HSM.win (s_know n2fs_139) 13 16 (length (s_know n2fs_139))) (StartupHSMach.HSM.win (fst (fst n2sc_139)) 13 16 (length (s_know n2fs_139))).
Local Strategy expand [n2en_139_13].
Lemma n2we139_13 : StartupHSMach.HSM.warm_list n2en_139_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_139_14 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_139 (fst n2xc_139_0) n2gl_139 (StartupHSMach.HSM.win (s_know n2fs_139) 14 16 (length (s_know n2fs_139))) (StartupHSMach.HSM.win (fst (fst n2sc_139)) 14 16 (length (s_know n2fs_139))).
Local Strategy expand [n2en_139_14].
Lemma n2we139_14 : StartupHSMach.HSM.warm_list n2en_139_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_139_15 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_139 (fst n2xc_139_0) n2gl_139 (StartupHSMach.HSM.win (s_know n2fs_139) 15 16 (length (s_know n2fs_139))) (StartupHSMach.HSM.win (fst (fst n2sc_139)) 15 16 (length (s_know n2fs_139))).
Local Strategy expand [n2en_139_15].
Lemma n2we139_15 : StartupHSMach.HSM.warm_list n2en_139_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_139 : list kentry := concat [n2en_139_0; n2en_139_1; n2en_139_2; n2en_139_3; n2en_139_4; n2en_139_5; n2en_139_6; n2en_139_7; n2en_139_8; n2en_139_9; n2en_139_10; n2en_139_11; n2en_139_12; n2en_139_13; n2en_139_14; n2en_139_15].
Local Strategy expand [n2en_139].
Lemma n2eE139 : AxSymExec3B.AX2B.entriesG n2bc_139 (fst n2xc_139_0) n2gl_139 (s_know n2fs_139) (fst (fst n2sc_139)) = n2en_139.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win n2bc_139 (fst n2xc_139_0) n2gl_139 (s_know n2fs_139) (fst (fst n2sc_139)) 16 eq_refl). reflexivity. Qed.
Definition n2st_139 : acs := StartupHSMach.HSM.cl_mk 394 n2st_138 n2fs_139 (StartupHSMach.HSM.cl_kn n2fs_139 n2lg_139 (StartupHSMach.HSM.cl_sp n2bc_139 n2xc_139_0) n2en_139).
Local Strategy expand [n2st_139].
Lemma n2wt139 : StartupHSMach.HSM.warm_acs n2st_139 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2q_139 : plan := StartupHSMach.HSM.rest 1 n2q_138.
Local Strategy expand [n2q_139].
Lemma n2gE139 : StartupHSMach.HSM.cl_log n2fs_139 = n2lg_139.
Proof. exact eq_refl. Qed.
Lemma n2xF139 : StartupHSMach.HSM.cl_stx n2bc_139 n2lg_139 = n2xc_139_0.
Proof. exact n2xE139. Qed.
Lemma n2sE139 : StartupHSMach.HSM.cl_scan n2bc_139 n2fs_139 n2xc_139_0 = n2sc_139.
Proof. exact eq_refl. Qed.
Lemma n2lE139 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_139)) (fst n2xc_139_0) = n2gl_139.
Proof. exact eq_refl. Qed.
Lemma n2eF139 : StartupHSMach.HSM.cl_en n2bc_139 n2fs_139 n2xc_139_0 (StartupHSMach.HSM.cl_scan n2bc_139 n2fs_139 n2xc_139_0) = n2en_139.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite n2sE139. rewrite n2lE139. exact n2eE139. Qed.
Lemma n2cc139 : StartupHSRunCut.RCUT.rcut_close 394 n2bc_139 n2st_138 n2fs_139 = Some n2st_139.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts 394 n2bc_139 n2st_138 n2fs_139). rewrite n2gE139. rewrite n2xF139. rewrite n2eF139. exact eq_refl. Qed.
Lemma n2ra139 : StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_139 n2kx_139 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_138 ++ STOPS ASAN) (200 + (200 + (200 + (200 + (200)))))%nat (StartupHSRunCut.RCUT.rcut_start n2st_138) = n2l_139_5.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_139_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_139_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_139_3; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_139_4; reflexivity|]. unfold n2l_139_5; reflexivity. Qed.
Lemma n2bk139 : StartupHSRunCut.RCUT.rcut_bc n2st_138 = n2bc_139.
Proof. unfold n2bc_139. reflexivity. Qed.
Lemma n2kk139 : StartupHSRunCut.RCUT.rcut_kx n2st_138 = n2kx_139.
Proof. unfold n2kx_139. reflexivity. Qed.
Lemma n2qr139 : n2q_138 = PRun (AsanStartupCertNCm.NCM.pr_stops n2q_138) (AsanStartupCertNCm.NCM.pr_k n2q_138).
Proof. vm_cast_no_check (@eq_refl plan n2q_138). Qed.
Lemma n2fk139 : fresh_ok 394 n2st_138 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2lq139 : Nat.leb (200 + (200 + (200 + (200 + (200)))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e139 : CK 2983 n2st_138 n2q_138 = CK 2982 n2st_139 n2q_139.
Proof. pose proof n2cc139 as H0. unfold n2fs_139 in H0. refine (eq_trans (f_equal (fun p => CK 2983 n2st_138 p) n2qr139) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2982 n2st_138 (AsanStartupCertNCm.NCM.pr_stops n2q_138) (AsanStartupCertNCm.NCM.pr_k n2q_138) (200 + (200 + (200 + (200 + (200)))))%nat n2bc_139 n2kx_139 n2l_139_5 n2st_139 n2bk139 n2kk139 n2fk139 n2lq139 n2ra139 H0) as H. change (AsanStartupCertNCm.NCM.pr_k n2q_138) with n2q_139 in H. exact H. Qed.
Definition n2r_140 : cres := CK 2982 n2st_139 (StartupHSMach.HSM.cutl HZ 1 n2q_139).
Local Strategy expand [n2r_140].
Definition n2st_140 : acs := StartupHSMach.HSM.hole_st n2r_140 n2st_139.
Local Strategy expand [n2st_140].
Definition n2q_140 : plan := StartupHSMach.HSM.rest 1 n2q_139.
Local Strategy expand [n2q_140].
Lemma n2pc140 : n2r_140 = CErr 4 (PHandoff HZ) n2st_140.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_140)). Qed.
Lemma n2ln140 : StartupHSMach.HSM.lin 1 n2q_139 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e140 : CK 2982 n2st_139 n2q_139 = CK 2981 n2st_140 n2q_140.
Proof. pose proof n2pc140 as H0. unfold n2r_140 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2981 2982 None n2st_139 n2q_139 n2st_140 hz2 n2ln140 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_139) with n2q_140 in H. exact H. Qed.
Definition n2r_141 : cres := CK 2981 n2st_140 (StartupHSMach.HSM.cutl HZ 1 n2q_140).
Local Strategy expand [n2r_141].
Definition n2st_141 : acs := StartupHSMach.HSM.hole_st n2r_141 n2st_140.
Local Strategy expand [n2st_141].
Definition n2q_141 : plan := StartupHSMach.HSM.rest 1 n2q_140.
Local Strategy expand [n2q_141].
Lemma n2pc141 : n2r_141 = CErr 4 (PHandoff HZ) n2st_141.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_141)). Qed.
Lemma n2ln141 : StartupHSMach.HSM.lin 1 n2q_140 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e141 : CK 2981 n2st_140 n2q_140 = CK 2980 n2st_141 n2q_141.
Proof. pose proof n2pc141 as H0. unfold n2r_141 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2980 2981 None n2st_140 n2q_140 n2st_141 hz2 n2ln141 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_140) with n2q_141 in H. exact H. Qed.
Definition n2r_142 : cres := CK 2980 n2st_141 (StartupHSMach.HSM.cutl HZ 1 n2q_141).
Local Strategy expand [n2r_142].
Definition n2st_142 : acs := StartupHSMach.HSM.hole_st n2r_142 n2st_141.
Local Strategy expand [n2st_142].
Definition n2q_142 : plan := StartupHSMach.HSM.rest 1 n2q_141.
Local Strategy expand [n2q_142].
Lemma n2pc142 : n2r_142 = CErr 4 (PHandoff HZ) n2st_142.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_142)). Qed.
Lemma n2ln142 : StartupHSMach.HSM.lin 1 n2q_141 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e142 : CK 2980 n2st_141 n2q_141 = CK 2979 n2st_142 n2q_142.
Proof. pose proof n2pc142 as H0. unfold n2r_142 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2979 2980 None n2st_141 n2q_141 n2st_142 hz2 n2ln142 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_141) with n2q_142 in H. exact H. Qed.
Definition n2r_143 : cres := CK 2979 n2st_142 (StartupHSMach.HSM.cutl HZ 1 n2q_142).
Local Strategy expand [n2r_143].
Definition n2st_143 : acs := StartupHSMach.HSM.hole_st n2r_143 n2st_142.
Local Strategy expand [n2st_143].
Definition n2q_143 : plan := StartupHSMach.HSM.rest 1 n2q_142.
Local Strategy expand [n2q_143].
Lemma n2pc143 : n2r_143 = CErr 4 (PHandoff HZ) n2st_143.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_143)). Qed.
Lemma n2ln143 : StartupHSMach.HSM.lin 1 n2q_142 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e143 : CK 2979 n2st_142 n2q_142 = CK 2978 n2st_143 n2q_143.
Proof. pose proof n2pc143 as H0. unfold n2r_143 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2978 2979 None n2st_142 n2q_142 n2st_143 hz2 n2ln143 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_142) with n2q_143 in H. exact H. Qed.
Definition n2r_144 : cres := CK 2978 n2st_143 (StartupHSMach.HSM.cutl HZ 1 n2q_143).
Local Strategy expand [n2r_144].
Definition n2st_144 : acs := StartupHSMach.HSM.hole_st n2r_144 n2st_143.
Local Strategy expand [n2st_144].
Definition n2q_144 : plan := StartupHSMach.HSM.rest 1 n2q_143.
Local Strategy expand [n2q_144].
Lemma n2pc144 : n2r_144 = CErr 4 (PHandoff HZ) n2st_144.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_144)). Qed.
Lemma n2ln144 : StartupHSMach.HSM.lin 1 n2q_143 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e144 : CK 2978 n2st_143 n2q_143 = CK 2977 n2st_144 n2q_144.
Proof. pose proof n2pc144 as H0. unfold n2r_144 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2977 2978 None n2st_143 n2q_143 n2st_144 hz2 n2ln144 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_143) with n2q_144 in H. exact H. Qed.
Definition n2r_145 : cres := CK 2977 n2st_144 (StartupHSMach.HSM.cutl HZ 1 n2q_144).
Local Strategy expand [n2r_145].
Definition n2st_145 : acs := StartupHSMach.HSM.hole_st n2r_145 n2st_144.
Local Strategy expand [n2st_145].
Definition n2q_145 : plan := StartupHSMach.HSM.rest 1 n2q_144.
Local Strategy expand [n2q_145].
Lemma n2pc145 : n2r_145 = CErr 4 (PHandoff HZ) n2st_145.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_145)). Qed.
Lemma n2ln145 : StartupHSMach.HSM.lin 1 n2q_144 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e145 : CK 2977 n2st_144 n2q_144 = CK 2976 n2st_145 n2q_145.
Proof. pose proof n2pc145 as H0. unfold n2r_145 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2976 2977 None n2st_144 n2q_144 n2st_145 hz2 n2ln145 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_144) with n2q_145 in H. exact H. Qed.
Definition n2r_146 : cres := CK 2976 n2st_145 (StartupHSMach.HSM.cutl HZ 1 n2q_145).
Local Strategy expand [n2r_146].
Definition n2st_146 : acs := StartupHSMach.HSM.hole_st n2r_146 n2st_145.
Local Strategy expand [n2st_146].
Definition n2q_146 : plan := StartupHSMach.HSM.rest 1 n2q_145.
Local Strategy expand [n2q_146].
Lemma n2pc146 : n2r_146 = CErr 4 (PHandoff HZ) n2st_146.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_146)). Qed.
Lemma n2ln146 : StartupHSMach.HSM.lin 1 n2q_145 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e146 : CK 2976 n2st_145 n2q_145 = CK 2975 n2st_146 n2q_146.
Proof. pose proof n2pc146 as H0. unfold n2r_146 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2975 2976 None n2st_145 n2q_145 n2st_146 hz2 n2ln146 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_145) with n2q_146 in H. exact H. Qed.
Definition n2r_147 : cres := CK 2975 n2st_146 (StartupHSMach.HSM.cutl HZ 1 n2q_146).
Local Strategy expand [n2r_147].
Definition n2st_147 : acs := StartupHSMach.HSM.hole_st n2r_147 n2st_146.
Local Strategy expand [n2st_147].
Definition n2q_147 : plan := StartupHSMach.HSM.rest 1 n2q_146.
Local Strategy expand [n2q_147].
Lemma n2pc147 : n2r_147 = CErr 4 (PHandoff HZ) n2st_147.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_147)). Qed.
Lemma n2ln147 : StartupHSMach.HSM.lin 1 n2q_146 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e147 : CK 2975 n2st_146 n2q_146 = CK 2974 n2st_147 n2q_147.
Proof. pose proof n2pc147 as H0. unfold n2r_147 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2974 2975 None n2st_146 n2q_146 n2st_147 hz2 n2ln147 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_146) with n2q_147 in H. exact H. Qed.
Definition n2r_148 : cres := CK 2974 n2st_147 (StartupHSMach.HSM.cutl HZ 1 n2q_147).
Local Strategy expand [n2r_148].
Definition n2st_148 : acs := StartupHSMach.HSM.hole_st n2r_148 n2st_147.
Local Strategy expand [n2st_148].
Definition n2q_148 : plan := StartupHSMach.HSM.rest 1 n2q_147.
Local Strategy expand [n2q_148].
Lemma n2pc148 : n2r_148 = CErr 4 (PHandoff HZ) n2st_148.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_148)). Qed.
Lemma n2ln148 : StartupHSMach.HSM.lin 1 n2q_147 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e148 : CK 2974 n2st_147 n2q_147 = CK 2973 n2st_148 n2q_148.
Proof. pose proof n2pc148 as H0. unfold n2r_148 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2973 2974 None n2st_147 n2q_147 n2st_148 hz2 n2ln148 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_147) with n2q_148 in H. exact H. Qed.
Definition n2r_149 : cres := CK 2973 n2st_148 (StartupHSMach.HSM.cutl HZ 1 n2q_148).
Local Strategy expand [n2r_149].
Definition n2st_149 : acs := StartupHSMach.HSM.hole_st n2r_149 n2st_148.
Local Strategy expand [n2st_149].
Definition n2q_149 : plan := StartupHSMach.HSM.rest 1 n2q_148.
Local Strategy expand [n2q_149].
Lemma n2pc149 : n2r_149 = CErr 4 (PHandoff HZ) n2st_149.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_149)). Qed.
Lemma n2ln149 : StartupHSMach.HSM.lin 1 n2q_148 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e149 : CK 2973 n2st_148 n2q_148 = CK 2972 n2st_149 n2q_149.
Proof. pose proof n2pc149 as H0. unfold n2r_149 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2972 2973 None n2st_148 n2q_148 n2st_149 hz2 n2ln149 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_148) with n2q_149 in H. exact H. Qed.
Definition n2r_150 : cres := CK 2972 n2st_149 (StartupHSMach.HSM.cutl HZ 1 n2q_149).
Local Strategy expand [n2r_150].
Definition n2st_150 : acs := StartupHSMach.HSM.hole_st n2r_150 n2st_149.
Local Strategy expand [n2st_150].
Definition n2q_150 : plan := StartupHSMach.HSM.rest 1 n2q_149.
Local Strategy expand [n2q_150].
Lemma n2pc150 : n2r_150 = CErr 4 (PHandoff HZ) n2st_150.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_150)). Qed.
Lemma n2ln150 : StartupHSMach.HSM.lin 1 n2q_149 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e150 : CK 2972 n2st_149 n2q_149 = CK 2971 n2st_150 n2q_150.
Proof. pose proof n2pc150 as H0. unfold n2r_150 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2971 2972 None n2st_149 n2q_149 n2st_150 hz2 n2ln150 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_149) with n2q_150 in H. exact H. Qed.
Definition n2r_151 : cres := CK 2971 n2st_150 (StartupHSMach.HSM.cutl HZ 1 n2q_150).
Local Strategy expand [n2r_151].
Definition n2st_151 : acs := StartupHSMach.HSM.hole_st n2r_151 n2st_150.
Local Strategy expand [n2st_151].
Definition n2q_151 : plan := StartupHSMach.HSM.rest 1 n2q_150.
Local Strategy expand [n2q_151].
Lemma n2pc151 : n2r_151 = CErr 4 (PHandoff HZ) n2st_151.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_151)). Qed.
Lemma n2ln151 : StartupHSMach.HSM.lin 1 n2q_150 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e151 : CK 2971 n2st_150 n2q_150 = CK 2970 n2st_151 n2q_151.
Proof. pose proof n2pc151 as H0. unfold n2r_151 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2970 2971 None n2st_150 n2q_150 n2st_151 hz2 n2ln151 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_150) with n2q_151 in H. exact H. Qed.
Definition n2r_152 : cres := CK 2970 n2st_151 (StartupHSMach.HSM.cutl HZ 1 n2q_151).
Local Strategy expand [n2r_152].
Definition n2st_152 : acs := StartupHSMach.HSM.hole_st n2r_152 n2st_151.
Local Strategy expand [n2st_152].
Definition n2q_152 : plan := StartupHSMach.HSM.rest 1 n2q_151.
Local Strategy expand [n2q_152].
Lemma n2pc152 : n2r_152 = CErr 4 (PHandoff HZ) n2st_152.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_152)). Qed.
Lemma n2ln152 : StartupHSMach.HSM.lin 1 n2q_151 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e152 : CK 2970 n2st_151 n2q_151 = CK 2969 n2st_152 n2q_152.
Proof. pose proof n2pc152 as H0. unfold n2r_152 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2969 2970 None n2st_151 n2q_151 n2st_152 hz2 n2ln152 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_151) with n2q_152 in H. exact H. Qed.
Definition n2r_153 : cres := CK 2969 n2st_152 (StartupHSMach.HSM.cutl HZ 1 n2q_152).
Local Strategy expand [n2r_153].
Definition n2st_153 : acs := StartupHSMach.HSM.hole_st n2r_153 n2st_152.
Local Strategy expand [n2st_153].
Definition n2q_153 : plan := StartupHSMach.HSM.rest 1 n2q_152.
Local Strategy expand [n2q_153].
Lemma n2pc153 : n2r_153 = CErr 4 (PHandoff HZ) n2st_153.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_153)). Qed.
Lemma n2ln153 : StartupHSMach.HSM.lin 1 n2q_152 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e153 : CK 2969 n2st_152 n2q_152 = CK 2968 n2st_153 n2q_153.
Proof. pose proof n2pc153 as H0. unfold n2r_153 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2968 2969 None n2st_152 n2q_152 n2st_153 hz2 n2ln153 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_152) with n2q_153 in H. exact H. Qed.
Definition n2r_154 : cres := CK 2968 n2st_153 (StartupHSMach.HSM.cutl HZ 1 n2q_153).
Local Strategy expand [n2r_154].
Definition n2st_154 : acs := StartupHSMach.HSM.hole_st n2r_154 n2st_153.
Local Strategy expand [n2st_154].
Definition n2q_154 : plan := StartupHSMach.HSM.rest 1 n2q_153.
Local Strategy expand [n2q_154].
Lemma n2pc154 : n2r_154 = CErr 4 (PHandoff HZ) n2st_154.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_154)). Qed.
Lemma n2ln154 : StartupHSMach.HSM.lin 1 n2q_153 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e154 : CK 2968 n2st_153 n2q_153 = CK 2967 n2st_154 n2q_154.
Proof. pose proof n2pc154 as H0. unfold n2r_154 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2967 2968 None n2st_153 n2q_153 n2st_154 hz2 n2ln154 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_153) with n2q_154 in H. exact H. Qed.
Definition n2r_155 : cres := CK 2967 n2st_154 (StartupHSMach.HSM.cutl HZ 1 n2q_154).
Local Strategy expand [n2r_155].
Definition n2st_155 : acs := StartupHSMach.HSM.hole_st n2r_155 n2st_154.
Local Strategy expand [n2st_155].
Definition n2q_155 : plan := StartupHSMach.HSM.rest 1 n2q_154.
Local Strategy expand [n2q_155].
Lemma n2pc155 : n2r_155 = CErr 4 (PHandoff HZ) n2st_155.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_155)). Qed.
Lemma n2ln155 : StartupHSMach.HSM.lin 1 n2q_154 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e155 : CK 2967 n2st_154 n2q_154 = CK 2966 n2st_155 n2q_155.
Proof. pose proof n2pc155 as H0. unfold n2r_155 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2966 2967 None n2st_154 n2q_154 n2st_155 hz2 n2ln155 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_154) with n2q_155 in H. exact H. Qed.
Definition n2r_156 : cres := CK 2966 n2st_155 (StartupHSMach.HSM.cutl HZ 1 n2q_155).
Local Strategy expand [n2r_156].
Definition n2st_156 : acs := StartupHSMach.HSM.hole_st n2r_156 n2st_155.
Local Strategy expand [n2st_156].
Definition n2q_156 : plan := StartupHSMach.HSM.rest 1 n2q_155.
Local Strategy expand [n2q_156].
Lemma n2pc156 : n2r_156 = CErr 4 (PHandoff HZ) n2st_156.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_156)). Qed.
Lemma n2ln156 : StartupHSMach.HSM.lin 1 n2q_155 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e156 : CK 2966 n2st_155 n2q_155 = CK 2965 n2st_156 n2q_156.
Proof. pose proof n2pc156 as H0. unfold n2r_156 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2965 2966 None n2st_155 n2q_155 n2st_156 hz2 n2ln156 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_155) with n2q_156 in H. exact H. Qed.
Definition n2r_157 : cres := CK 2965 n2st_156 (StartupHSMach.HSM.cutl HZ 1 n2q_156).
Local Strategy expand [n2r_157].
Definition n2st_157 : acs := StartupHSMach.HSM.hole_st n2r_157 n2st_156.
Local Strategy expand [n2st_157].
Definition n2q_157 : plan := StartupHSMach.HSM.rest 1 n2q_156.
Local Strategy expand [n2q_157].
Lemma n2pc157 : n2r_157 = CErr 4 (PHandoff HZ) n2st_157.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_157)). Qed.
Lemma n2ln157 : StartupHSMach.HSM.lin 1 n2q_156 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e157 : CK 2965 n2st_156 n2q_156 = CK 2964 n2st_157 n2q_157.
Proof. pose proof n2pc157 as H0. unfold n2r_157 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2964 2965 None n2st_156 n2q_156 n2st_157 hz2 n2ln157 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_156) with n2q_157 in H. exact H. Qed.
Definition n2r_158 : cres := CK 2964 n2st_157 (StartupHSMach.HSM.cutl HZ 1 n2q_157).
Local Strategy expand [n2r_158].
Definition n2st_158 : acs := StartupHSMach.HSM.hole_st n2r_158 n2st_157.
Local Strategy expand [n2st_158].
Definition n2q_158 : plan := StartupHSMach.HSM.rest 1 n2q_157.
Local Strategy expand [n2q_158].
Lemma n2pc158 : n2r_158 = CErr 4 (PHandoff HZ) n2st_158.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_158)). Qed.
Lemma n2ln158 : StartupHSMach.HSM.lin 1 n2q_157 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e158 : CK 2964 n2st_157 n2q_157 = CK 2963 n2st_158 n2q_158.
Proof. pose proof n2pc158 as H0. unfold n2r_158 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2963 2964 None n2st_157 n2q_157 n2st_158 hz2 n2ln158 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_157) with n2q_158 in H. exact H. Qed.
Definition n2r_159 : cres := CK 2963 n2st_158 (StartupHSMach.HSM.cutl HZ 1 n2q_158).
Local Strategy expand [n2r_159].
Definition n2st_159 : acs := StartupHSMach.HSM.hole_st n2r_159 n2st_158.
Local Strategy expand [n2st_159].
Definition n2q_159 : plan := StartupHSMach.HSM.rest 1 n2q_158.
Local Strategy expand [n2q_159].
Lemma n2pc159 : n2r_159 = CErr 4 (PHandoff HZ) n2st_159.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_159)). Qed.
Lemma n2ln159 : StartupHSMach.HSM.lin 1 n2q_158 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e159 : CK 2963 n2st_158 n2q_158 = CK 2962 n2st_159 n2q_159.
Proof. pose proof n2pc159 as H0. unfold n2r_159 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2962 2963 None n2st_158 n2q_158 n2st_159 hz2 n2ln159 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_158) with n2q_159 in H. exact H. Qed.
Definition n2r_160 : cres := CK 2962 n2st_159 (StartupHSMach.HSM.cutl HZ 1 n2q_159).
Local Strategy expand [n2r_160].
Definition n2st_160 : acs := StartupHSMach.HSM.hole_st n2r_160 n2st_159.
Local Strategy expand [n2st_160].
Definition n2q_160 : plan := StartupHSMach.HSM.rest 1 n2q_159.
Local Strategy expand [n2q_160].
Lemma n2pc160 : n2r_160 = CErr 4 (PHandoff HZ) n2st_160.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_160)). Qed.
Lemma n2ln160 : StartupHSMach.HSM.lin 1 n2q_159 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e160 : CK 2962 n2st_159 n2q_159 = CK 2961 n2st_160 n2q_160.
Proof. pose proof n2pc160 as H0. unfold n2r_160 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2961 2962 None n2st_159 n2q_159 n2st_160 hz2 n2ln160 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_159) with n2q_160 in H. exact H. Qed.
Definition n2r_161 : cres := CK 2961 n2st_160 (StartupHSMach.HSM.cutl HZ 1 n2q_160).
Local Strategy expand [n2r_161].
Definition n2st_161 : acs := StartupHSMach.HSM.hole_st n2r_161 n2st_160.
Local Strategy expand [n2st_161].
Definition n2q_161 : plan := StartupHSMach.HSM.rest 1 n2q_160.
Local Strategy expand [n2q_161].
Lemma n2pc161 : n2r_161 = CErr 4 (PHandoff HZ) n2st_161.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_161)). Qed.
Lemma n2ln161 : StartupHSMach.HSM.lin 1 n2q_160 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e161 : CK 2961 n2st_160 n2q_160 = CK 2960 n2st_161 n2q_161.
Proof. pose proof n2pc161 as H0. unfold n2r_161 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2960 2961 None n2st_160 n2q_160 n2st_161 hz2 n2ln161 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_160) with n2q_161 in H. exact H. Qed.
Definition n2r_162 : cres := CK 2960 n2st_161 (StartupHSMach.HSM.cutl HZ 1 n2q_161).
Local Strategy expand [n2r_162].
Definition n2st_162 : acs := StartupHSMach.HSM.hole_st n2r_162 n2st_161.
Local Strategy expand [n2st_162].
Definition n2q_162 : plan := StartupHSMach.HSM.rest 1 n2q_161.
Local Strategy expand [n2q_162].
Lemma n2pc162 : n2r_162 = CErr 4 (PHandoff HZ) n2st_162.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_162)). Qed.
Lemma n2ln162 : StartupHSMach.HSM.lin 1 n2q_161 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e162 : CK 2960 n2st_161 n2q_161 = CK 2959 n2st_162 n2q_162.
Proof. pose proof n2pc162 as H0. unfold n2r_162 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2959 2960 None n2st_161 n2q_161 n2st_162 hz2 n2ln162 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_161) with n2q_162 in H. exact H. Qed.
Definition n2r_163 : cres := CK 2959 n2st_162 (StartupHSMach.HSM.cutl HZ 1 n2q_162).
Local Strategy expand [n2r_163].
Definition n2st_163 : acs := StartupHSMach.HSM.hole_st n2r_163 n2st_162.
Local Strategy expand [n2st_163].
Definition n2q_163 : plan := StartupHSMach.HSM.rest 1 n2q_162.
Local Strategy expand [n2q_163].
Lemma n2pc163 : n2r_163 = CErr 4 (PHandoff HZ) n2st_163.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_163)). Qed.
Lemma n2ln163 : StartupHSMach.HSM.lin 1 n2q_162 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e163 : CK 2959 n2st_162 n2q_162 = CK 2958 n2st_163 n2q_163.
Proof. pose proof n2pc163 as H0. unfold n2r_163 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2958 2959 None n2st_162 n2q_162 n2st_163 hz2 n2ln163 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_162) with n2q_163 in H. exact H. Qed.
Definition n2r_164 : cres := CK 2958 n2st_163 (StartupHSMach.HSM.cutl HZ 1 n2q_163).
Local Strategy expand [n2r_164].
Definition n2st_164 : acs := StartupHSMach.HSM.hole_st n2r_164 n2st_163.
Local Strategy expand [n2st_164].
Definition n2q_164 : plan := StartupHSMach.HSM.rest 1 n2q_163.
Local Strategy expand [n2q_164].
Lemma n2pc164 : n2r_164 = CErr 4 (PHandoff HZ) n2st_164.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_164)). Qed.
Lemma n2ln164 : StartupHSMach.HSM.lin 1 n2q_163 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e164 : CK 2958 n2st_163 n2q_163 = CK 2957 n2st_164 n2q_164.
Proof. pose proof n2pc164 as H0. unfold n2r_164 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2957 2958 None n2st_163 n2q_163 n2st_164 hz2 n2ln164 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_163) with n2q_164 in H. exact H. Qed.
Definition n2r_165 : cres := CK 2957 n2st_164 (StartupHSMach.HSM.cutl HZ 1 n2q_164).
Local Strategy expand [n2r_165].
Definition n2st_165 : acs := StartupHSMach.HSM.hole_st n2r_165 n2st_164.
Local Strategy expand [n2st_165].
Definition n2q_165 : plan := StartupHSMach.HSM.rest 1 n2q_164.
Local Strategy expand [n2q_165].
Lemma n2pc165 : n2r_165 = CErr 4 (PHandoff HZ) n2st_165.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_165)). Qed.
Lemma n2ln165 : StartupHSMach.HSM.lin 1 n2q_164 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e165 : CK 2957 n2st_164 n2q_164 = CK 2956 n2st_165 n2q_165.
Proof. pose proof n2pc165 as H0. unfold n2r_165 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2956 2957 None n2st_164 n2q_164 n2st_165 hz2 n2ln165 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_164) with n2q_165 in H. exact H. Qed.
Definition n2r_166 : cres := CK 2956 n2st_165 (StartupHSMach.HSM.cutl HZ 1 n2q_165).
Local Strategy expand [n2r_166].
Definition n2st_166 : acs := StartupHSMach.HSM.hole_st n2r_166 n2st_165.
Local Strategy expand [n2st_166].
Definition n2q_166 : plan := StartupHSMach.HSM.rest 1 n2q_165.
Local Strategy expand [n2q_166].
Lemma n2pc166 : n2r_166 = CErr 4 (PHandoff HZ) n2st_166.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_166)). Qed.
Lemma n2ln166 : StartupHSMach.HSM.lin 1 n2q_165 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e166 : CK 2956 n2st_165 n2q_165 = CK 2955 n2st_166 n2q_166.
Proof. pose proof n2pc166 as H0. unfold n2r_166 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2955 2956 None n2st_165 n2q_165 n2st_166 hz2 n2ln166 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_165) with n2q_166 in H. exact H. Qed.
Definition n2r_167 : cres := CK 2955 n2st_166 (StartupHSMach.HSM.cutl HZ 1 n2q_166).
Local Strategy expand [n2r_167].
Definition n2st_167 : acs := StartupHSMach.HSM.hole_st n2r_167 n2st_166.
Local Strategy expand [n2st_167].
Definition n2q_167 : plan := StartupHSMach.HSM.rest 1 n2q_166.
Local Strategy expand [n2q_167].
Lemma n2pc167 : n2r_167 = CErr 4 (PHandoff HZ) n2st_167.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_167)). Qed.
Lemma n2ln167 : StartupHSMach.HSM.lin 1 n2q_166 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e167 : CK 2955 n2st_166 n2q_166 = CK 2954 n2st_167 n2q_167.
Proof. pose proof n2pc167 as H0. unfold n2r_167 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2954 2955 None n2st_166 n2q_166 n2st_167 hz2 n2ln167 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_166) with n2q_167 in H. exact H. Qed.
Definition n2r_168 : cres := CK 2954 n2st_167 (StartupHSMach.HSM.cutl HZ 1 n2q_167).
Local Strategy expand [n2r_168].
Definition n2st_168 : acs := StartupHSMach.HSM.hole_st n2r_168 n2st_167.
Local Strategy expand [n2st_168].
Definition n2q_168 : plan := StartupHSMach.HSM.rest 1 n2q_167.
Local Strategy expand [n2q_168].
Lemma n2pc168 : n2r_168 = CErr 4 (PHandoff HZ) n2st_168.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_168)). Qed.
Lemma n2ln168 : StartupHSMach.HSM.lin 1 n2q_167 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e168 : CK 2954 n2st_167 n2q_167 = CK 2953 n2st_168 n2q_168.
Proof. pose proof n2pc168 as H0. unfold n2r_168 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2953 2954 None n2st_167 n2q_167 n2st_168 hz2 n2ln168 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_167) with n2q_168 in H. exact H. Qed.
Definition n2r_169 : cres := CK 2953 n2st_168 (StartupHSMach.HSM.cutl HZ 1 n2q_168).
Local Strategy expand [n2r_169].
Definition n2st_169 : acs := StartupHSMach.HSM.hole_st n2r_169 n2st_168.
Local Strategy expand [n2st_169].
Definition n2q_169 : plan := StartupHSMach.HSM.rest 1 n2q_168.
Local Strategy expand [n2q_169].
Lemma n2pc169 : n2r_169 = CErr 4 (PHandoff HZ) n2st_169.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_169)). Qed.
Lemma n2ln169 : StartupHSMach.HSM.lin 1 n2q_168 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e169 : CK 2953 n2st_168 n2q_168 = CK 2952 n2st_169 n2q_169.
Proof. pose proof n2pc169 as H0. unfold n2r_169 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2952 2953 None n2st_168 n2q_168 n2st_169 hz2 n2ln169 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_168) with n2q_169 in H. exact H. Qed.
Definition n2r_170 : cres := CK 2952 n2st_169 (StartupHSMach.HSM.cutl HZ 1 n2q_169).
Local Strategy expand [n2r_170].
Definition n2st_170 : acs := StartupHSMach.HSM.hole_st n2r_170 n2st_169.
Local Strategy expand [n2st_170].
Definition n2q_170 : plan := StartupHSMach.HSM.rest 1 n2q_169.
Local Strategy expand [n2q_170].
Lemma n2pc170 : n2r_170 = CErr 4 (PHandoff HZ) n2st_170.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_170)). Qed.
Lemma n2ln170 : StartupHSMach.HSM.lin 1 n2q_169 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e170 : CK 2952 n2st_169 n2q_169 = CK 2951 n2st_170 n2q_170.
Proof. pose proof n2pc170 as H0. unfold n2r_170 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2951 2952 None n2st_169 n2q_169 n2st_170 hz2 n2ln170 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_169) with n2q_170 in H. exact H. Qed.
Definition n2r_171 : cres := CK 2951 n2st_170 (StartupHSMach.HSM.cutl HZ 1 n2q_170).
Local Strategy expand [n2r_171].
Definition n2st_171 : acs := StartupHSMach.HSM.hole_st n2r_171 n2st_170.
Local Strategy expand [n2st_171].
Definition n2q_171 : plan := StartupHSMach.HSM.rest 1 n2q_170.
Local Strategy expand [n2q_171].
Lemma n2pc171 : n2r_171 = CErr 4 (PHandoff HZ) n2st_171.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_171)). Qed.
Lemma n2ln171 : StartupHSMach.HSM.lin 1 n2q_170 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e171 : CK 2951 n2st_170 n2q_170 = CK 2950 n2st_171 n2q_171.
Proof. pose proof n2pc171 as H0. unfold n2r_171 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2950 2951 None n2st_170 n2q_170 n2st_171 hz2 n2ln171 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_170) with n2q_171 in H. exact H. Qed.
Definition n2r_172 : cres := CK 2950 n2st_171 (StartupHSMach.HSM.cutl HZ 1 n2q_171).
Local Strategy expand [n2r_172].
Definition n2st_172 : acs := StartupHSMach.HSM.hole_st n2r_172 n2st_171.
Local Strategy expand [n2st_172].
Definition n2q_172 : plan := StartupHSMach.HSM.rest 1 n2q_171.
Local Strategy expand [n2q_172].
Lemma n2pc172 : n2r_172 = CErr 4 (PHandoff HZ) n2st_172.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_172)). Qed.
Lemma n2ln172 : StartupHSMach.HSM.lin 1 n2q_171 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e172 : CK 2950 n2st_171 n2q_171 = CK 2949 n2st_172 n2q_172.
Proof. pose proof n2pc172 as H0. unfold n2r_172 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2949 2950 None n2st_171 n2q_171 n2st_172 hz2 n2ln172 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_171) with n2q_172 in H. exact H. Qed.
Definition n2r_173 : cres := CK 2949 n2st_172 (StartupHSMach.HSM.cutl HZ 1 n2q_172).
Local Strategy expand [n2r_173].
Definition n2st_173 : acs := StartupHSMach.HSM.hole_st n2r_173 n2st_172.
Local Strategy expand [n2st_173].
Definition n2q_173 : plan := StartupHSMach.HSM.rest 1 n2q_172.
Local Strategy expand [n2q_173].
Lemma n2pc173 : n2r_173 = CErr 4 (PHandoff HZ) n2st_173.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_173)). Qed.
Lemma n2ln173 : StartupHSMach.HSM.lin 1 n2q_172 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e173 : CK 2949 n2st_172 n2q_172 = CK 2948 n2st_173 n2q_173.
Proof. pose proof n2pc173 as H0. unfold n2r_173 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2948 2949 None n2st_172 n2q_172 n2st_173 hz2 n2ln173 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_172) with n2q_173 in H. exact H. Qed.
Definition n2r_174 : cres := CK 2948 n2st_173 (StartupHSMach.HSM.cutl HZ 1 n2q_173).
Local Strategy expand [n2r_174].
Definition n2st_174 : acs := StartupHSMach.HSM.hole_st n2r_174 n2st_173.
Local Strategy expand [n2st_174].
Definition n2q_174 : plan := StartupHSMach.HSM.rest 1 n2q_173.
Local Strategy expand [n2q_174].
Lemma n2pc174 : n2r_174 = CErr 4 (PHandoff HZ) n2st_174.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_174)). Qed.
Lemma n2ln174 : StartupHSMach.HSM.lin 1 n2q_173 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e174 : CK 2948 n2st_173 n2q_173 = CK 2947 n2st_174 n2q_174.
Proof. pose proof n2pc174 as H0. unfold n2r_174 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2947 2948 None n2st_173 n2q_173 n2st_174 hz2 n2ln174 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_173) with n2q_174 in H. exact H. Qed.
Definition n2r_175 : cres := CK 2947 n2st_174 (StartupHSMach.HSM.cutl HZ 1 n2q_174).
Local Strategy expand [n2r_175].
Definition n2st_175 : acs := StartupHSMach.HSM.hole_st n2r_175 n2st_174.
Local Strategy expand [n2st_175].
Definition n2q_175 : plan := StartupHSMach.HSM.rest 1 n2q_174.
Local Strategy expand [n2q_175].
Lemma n2pc175 : n2r_175 = CErr 4 (PHandoff HZ) n2st_175.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_175)). Qed.
Lemma n2ln175 : StartupHSMach.HSM.lin 1 n2q_174 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e175 : CK 2947 n2st_174 n2q_174 = CK 2946 n2st_175 n2q_175.
Proof. pose proof n2pc175 as H0. unfold n2r_175 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2946 2947 None n2st_174 n2q_174 n2st_175 hz2 n2ln175 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_174) with n2q_175 in H. exact H. Qed.
Definition n2r_176 : cres := CK 2946 n2st_175 (StartupHSMach.HSM.cutl HZ 1 n2q_175).
Local Strategy expand [n2r_176].
Definition n2st_176 : acs := StartupHSMach.HSM.hole_st n2r_176 n2st_175.
Local Strategy expand [n2st_176].
Definition n2q_176 : plan := StartupHSMach.HSM.rest 1 n2q_175.
Local Strategy expand [n2q_176].
Lemma n2pc176 : n2r_176 = CErr 4 (PHandoff HZ) n2st_176.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_176)). Qed.
Lemma n2ln176 : StartupHSMach.HSM.lin 1 n2q_175 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e176 : CK 2946 n2st_175 n2q_175 = CK 2945 n2st_176 n2q_176.
Proof. pose proof n2pc176 as H0. unfold n2r_176 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2945 2946 None n2st_175 n2q_175 n2st_176 hz2 n2ln176 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_175) with n2q_176 in H. exact H. Qed.
Definition n2r_177 : cres := CK 2945 n2st_176 (StartupHSMach.HSM.cutl HZ 1 n2q_176).
Local Strategy expand [n2r_177].
Definition n2st_177 : acs := StartupHSMach.HSM.hole_st n2r_177 n2st_176.
Local Strategy expand [n2st_177].
Definition n2q_177 : plan := StartupHSMach.HSM.rest 1 n2q_176.
Local Strategy expand [n2q_177].
Lemma n2pc177 : n2r_177 = CErr 4 (PHandoff HZ) n2st_177.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_177)). Qed.
Lemma n2ln177 : StartupHSMach.HSM.lin 1 n2q_176 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e177 : CK 2945 n2st_176 n2q_176 = CK 2944 n2st_177 n2q_177.
Proof. pose proof n2pc177 as H0. unfold n2r_177 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2944 2945 None n2st_176 n2q_176 n2st_177 hz2 n2ln177 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_176) with n2q_177 in H. exact H. Qed.
Definition n2r_178 : cres := CK 2944 n2st_177 (StartupHSMach.HSM.cutl HZ 1 n2q_177).
Local Strategy expand [n2r_178].
Definition n2st_178 : acs := StartupHSMach.HSM.hole_st n2r_178 n2st_177.
Local Strategy expand [n2st_178].
Definition n2q_178 : plan := StartupHSMach.HSM.rest 1 n2q_177.
Local Strategy expand [n2q_178].
Lemma n2pc178 : n2r_178 = CErr 4 (PHandoff HZ) n2st_178.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_178)). Qed.
Lemma n2ln178 : StartupHSMach.HSM.lin 1 n2q_177 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e178 : CK 2944 n2st_177 n2q_177 = CK 2943 n2st_178 n2q_178.
Proof. pose proof n2pc178 as H0. unfold n2r_178 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2943 2944 None n2st_177 n2q_177 n2st_178 hz2 n2ln178 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_177) with n2q_178 in H. exact H. Qed.
Definition n2r_179 : cres := CK 2943 n2st_178 (StartupHSMach.HSM.cutl HZ 1 n2q_178).
Local Strategy expand [n2r_179].
Definition n2st_179 : acs := StartupHSMach.HSM.hole_st n2r_179 n2st_178.
Local Strategy expand [n2st_179].
Definition n2q_179 : plan := StartupHSMach.HSM.rest 1 n2q_178.
Local Strategy expand [n2q_179].
Lemma n2pc179 : n2r_179 = CErr 4 (PHandoff HZ) n2st_179.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_179)). Qed.
Lemma n2ln179 : StartupHSMach.HSM.lin 1 n2q_178 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e179 : CK 2943 n2st_178 n2q_178 = CK 2942 n2st_179 n2q_179.
Proof. pose proof n2pc179 as H0. unfold n2r_179 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2942 2943 None n2st_178 n2q_178 n2st_179 hz2 n2ln179 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_178) with n2q_179 in H. exact H. Qed.
Definition n2r_180 : cres := CK 2942 n2st_179 (StartupHSMach.HSM.cutl HZ 1 n2q_179).
Local Strategy expand [n2r_180].
Definition n2st_180 : acs := StartupHSMach.HSM.hole_st n2r_180 n2st_179.
Local Strategy expand [n2st_180].
Definition n2q_180 : plan := StartupHSMach.HSM.rest 1 n2q_179.
Local Strategy expand [n2q_180].
Lemma n2pc180 : n2r_180 = CErr 4 (PHandoff HZ) n2st_180.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_180)). Qed.
Lemma n2ln180 : StartupHSMach.HSM.lin 1 n2q_179 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e180 : CK 2942 n2st_179 n2q_179 = CK 2941 n2st_180 n2q_180.
Proof. pose proof n2pc180 as H0. unfold n2r_180 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2941 2942 None n2st_179 n2q_179 n2st_180 hz2 n2ln180 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_179) with n2q_180 in H. exact H. Qed.
Definition n2r_181 : cres := CK 2941 n2st_180 (StartupHSMach.HSM.cutl HZ 1 n2q_180).
Local Strategy expand [n2r_181].
Definition n2st_181 : acs := StartupHSMach.HSM.hole_st n2r_181 n2st_180.
Local Strategy expand [n2st_181].
Definition n2q_181 : plan := StartupHSMach.HSM.rest 1 n2q_180.
Local Strategy expand [n2q_181].
Lemma n2pc181 : n2r_181 = CErr 4 (PHandoff HZ) n2st_181.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_181)). Qed.
Lemma n2ln181 : StartupHSMach.HSM.lin 1 n2q_180 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e181 : CK 2941 n2st_180 n2q_180 = CK 2940 n2st_181 n2q_181.
Proof. pose proof n2pc181 as H0. unfold n2r_181 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2940 2941 None n2st_180 n2q_180 n2st_181 hz2 n2ln181 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_180) with n2q_181 in H. exact H. Qed.
Definition n2r_182 : cres := CK 2940 n2st_181 (StartupHSMach.HSM.cutl HZ 1 n2q_181).
Local Strategy expand [n2r_182].
Definition n2st_182 : acs := StartupHSMach.HSM.hole_st n2r_182 n2st_181.
Local Strategy expand [n2st_182].
Definition n2q_182 : plan := StartupHSMach.HSM.rest 1 n2q_181.
Local Strategy expand [n2q_182].
Lemma n2pc182 : n2r_182 = CErr 4 (PHandoff HZ) n2st_182.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_182)). Qed.
Lemma n2ln182 : StartupHSMach.HSM.lin 1 n2q_181 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e182 : CK 2940 n2st_181 n2q_181 = CK 2939 n2st_182 n2q_182.
Proof. pose proof n2pc182 as H0. unfold n2r_182 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2939 2940 None n2st_181 n2q_181 n2st_182 hz2 n2ln182 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_181) with n2q_182 in H. exact H. Qed.
Definition n2r_183 : cres := CK 2939 n2st_182 (StartupHSMach.HSM.cutl HZ 1 n2q_182).
Local Strategy expand [n2r_183].
Definition n2st_183 : acs := StartupHSMach.HSM.hole_st n2r_183 n2st_182.
Local Strategy expand [n2st_183].
Definition n2q_183 : plan := StartupHSMach.HSM.rest 1 n2q_182.
Local Strategy expand [n2q_183].
Lemma n2pc183 : n2r_183 = CErr 4 (PHandoff HZ) n2st_183.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_183)). Qed.
Lemma n2ln183 : StartupHSMach.HSM.lin 1 n2q_182 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e183 : CK 2939 n2st_182 n2q_182 = CK 2938 n2st_183 n2q_183.
Proof. pose proof n2pc183 as H0. unfold n2r_183 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2938 2939 None n2st_182 n2q_182 n2st_183 hz2 n2ln183 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_182) with n2q_183 in H. exact H. Qed.
Definition n2r_184 : cres := CK 2938 n2st_183 (StartupHSMach.HSM.cutl HZ 1 n2q_183).
Local Strategy expand [n2r_184].
Definition n2st_184 : acs := StartupHSMach.HSM.hole_st n2r_184 n2st_183.
Local Strategy expand [n2st_184].
Definition n2q_184 : plan := StartupHSMach.HSM.rest 1 n2q_183.
Local Strategy expand [n2q_184].
Lemma n2pc184 : n2r_184 = CErr 4 (PHandoff HZ) n2st_184.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_184)). Qed.
Lemma n2ln184 : StartupHSMach.HSM.lin 1 n2q_183 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e184 : CK 2938 n2st_183 n2q_183 = CK 2937 n2st_184 n2q_184.
Proof. pose proof n2pc184 as H0. unfold n2r_184 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2937 2938 None n2st_183 n2q_183 n2st_184 hz2 n2ln184 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_183) with n2q_184 in H. exact H. Qed.
Definition n2r_185 : cres := CK 2937 n2st_184 (StartupHSMach.HSM.cutl HZ 1 n2q_184).
Local Strategy expand [n2r_185].
Definition n2st_185 : acs := StartupHSMach.HSM.hole_st n2r_185 n2st_184.
Local Strategy expand [n2st_185].
Definition n2q_185 : plan := StartupHSMach.HSM.rest 1 n2q_184.
Local Strategy expand [n2q_185].
Lemma n2pc185 : n2r_185 = CErr 4 (PHandoff HZ) n2st_185.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_185)). Qed.
Lemma n2ln185 : StartupHSMach.HSM.lin 1 n2q_184 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e185 : CK 2937 n2st_184 n2q_184 = CK 2936 n2st_185 n2q_185.
Proof. pose proof n2pc185 as H0. unfold n2r_185 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2936 2937 None n2st_184 n2q_184 n2st_185 hz2 n2ln185 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_184) with n2q_185 in H. exact H. Qed.
Definition n2r_186 : cres := CK 2936 n2st_185 (StartupHSMach.HSM.cutl HZ 1 n2q_185).
Local Strategy expand [n2r_186].
Definition n2st_186 : acs := StartupHSMach.HSM.hole_st n2r_186 n2st_185.
Local Strategy expand [n2st_186].
Definition n2q_186 : plan := StartupHSMach.HSM.rest 1 n2q_185.
Local Strategy expand [n2q_186].
Lemma n2pc186 : n2r_186 = CErr 4 (PHandoff HZ) n2st_186.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_186)). Qed.
Lemma n2ln186 : StartupHSMach.HSM.lin 1 n2q_185 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e186 : CK 2936 n2st_185 n2q_185 = CK 2935 n2st_186 n2q_186.
Proof. pose proof n2pc186 as H0. unfold n2r_186 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2935 2936 None n2st_185 n2q_185 n2st_186 hz2 n2ln186 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_185) with n2q_186 in H. exact H. Qed.
Definition n2r_187 : cres := CK 2935 n2st_186 (StartupHSMach.HSM.cutl HZ 1 n2q_186).
Local Strategy expand [n2r_187].
Definition n2st_187 : acs := StartupHSMach.HSM.hole_st n2r_187 n2st_186.
Local Strategy expand [n2st_187].
Definition n2q_187 : plan := StartupHSMach.HSM.rest 1 n2q_186.
Local Strategy expand [n2q_187].
Lemma n2pc187 : n2r_187 = CErr 4 (PHandoff HZ) n2st_187.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_187)). Qed.
Lemma n2ln187 : StartupHSMach.HSM.lin 1 n2q_186 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e187 : CK 2935 n2st_186 n2q_186 = CK 2934 n2st_187 n2q_187.
Proof. pose proof n2pc187 as H0. unfold n2r_187 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2934 2935 None n2st_186 n2q_186 n2st_187 hz2 n2ln187 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_186) with n2q_187 in H. exact H. Qed.
Lemma n2hq3 : n2q_187 = PHandoff (StartupHSMach.HSM.leaf_h n2q_187).
Proof. vm_cast_no_check (@eq_refl plan n2q_187). Qed.
Definition n2ch_3 : acs := StartupHSMach.HSM.opt_st (HSr (StartupHSMach.HSM.leaf_h n2q_187)) n2st_187.
Local Strategy expand [n2ch_3].
Lemma n2hh3 : HSr (StartupHSMach.HSM.leaf_h n2q_187) = Some n2ch_3.
Proof. vm_cast_no_check (@eq_refl (option acs) (Some n2ch_3)). Qed.
Lemma n2hp3 : StartupHSMach.HSM.ent_pre n2st_187 (Some n2ch_3) = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw3_0 : StartupHSMach.HSM.ent_win n2st_187 (Some n2ch_3) 0 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw3_1 : StartupHSMach.HSM.ent_win n2st_187 (Some n2ch_3) 1 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw3_2 : StartupHSMach.HSM.ent_win n2st_187 (Some n2ch_3) 2 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw3_3 : StartupHSMach.HSM.ent_win n2st_187 (Some n2ch_3) 3 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw3_4 : StartupHSMach.HSM.ent_win n2st_187 (Some n2ch_3) 4 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw3_5 : StartupHSMach.HSM.ent_win n2st_187 (Some n2ch_3) 5 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw3_6 : StartupHSMach.HSM.ent_win n2st_187 (Some n2ch_3) 6 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw3_7 : StartupHSMach.HSM.ent_win n2st_187 (Some n2ch_3) 7 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw3_8 : StartupHSMach.HSM.ent_win n2st_187 (Some n2ch_3) 8 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw3_9 : StartupHSMach.HSM.ent_win n2st_187 (Some n2ch_3) 9 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw3_10 : StartupHSMach.HSM.ent_win n2st_187 (Some n2ch_3) 10 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw3_11 : StartupHSMach.HSM.ent_win n2st_187 (Some n2ch_3) 11 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw3_12 : StartupHSMach.HSM.ent_win n2st_187 (Some n2ch_3) 12 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw3_13 : StartupHSMach.HSM.ent_win n2st_187 (Some n2ch_3) 13 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw3_14 : StartupHSMach.HSM.ent_win n2st_187 (Some n2ch_3) 14 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw3_15 : StartupHSMach.HSM.ent_win n2st_187 (Some n2ch_3) 15 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2ha3 : forallb (fun b => b) (map (fun i => StartupHSMach.HSM.ent_win n2st_187 (Some n2ch_3) i 16) (seq 0 16)) = true.
Proof. cbn [seq map forallb]. rewrite n2hw3_0, n2hw3_1, n2hw3_2, n2hw3_3, n2hw3_4, n2hw3_5, n2hw3_6, n2hw3_7, n2hw3_8, n2hw3_9, n2hw3_10, n2hw3_11, n2hw3_12, n2hw3_13, n2hw3_14, n2hw3_15. reflexivity. Qed.
Lemma n2lf3 : CK 2934 n2st_187 n2q_187 = COk (AsanStartupCertNCm.NCM.lf_sh n2q_187).
Proof. refine (eq_trans (f_equal (fun p => CK 2934 n2st_187 p) n2hq3) _). refine (eq_trans (AsanStartupCertN2k.N2K.leaf_ok ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2933 n2st_187 (StartupHSMach.HSM.leaf_h n2q_187) n2ch_3 16 eq_refl n2hh3 n2hp3 n2ha3) _). vm_cast_no_check (@eq_refl cres (COk (AsanStartupCertNCm.NCM.lf_sh n2q_187))). Qed.
Lemma n2pt_T_1_1 : CK 2993 n2ba_2 n2bk1_2 = COk (AsanStartupCertNCm.NCM.lf_sh n2q_64).
Proof. exact (eq_trans n2e6 (eq_trans n2e7 (eq_trans n2e8 (eq_trans n2e9 (eq_trans n2e10 (eq_trans n2e11 (eq_trans n2e12 (eq_trans n2e13 (eq_trans n2e14 (eq_trans n2e15 (eq_trans n2e16 (eq_trans n2e17 (eq_trans n2e18 (eq_trans n2e19 (eq_trans n2e20 (eq_trans n2e21 (eq_trans n2e22 (eq_trans n2e23 (eq_trans n2e24 (eq_trans n2e25 (eq_trans n2e26 (eq_trans n2e27 (eq_trans n2e28 (eq_trans n2e29 (eq_trans n2e30 (eq_trans n2e31 (eq_trans n2e32 (eq_trans n2e33 (eq_trans n2e34 (eq_trans n2e35 (eq_trans n2e36 (eq_trans n2e37 (eq_trans n2e38 (eq_trans n2e39 (eq_trans n2e40 (eq_trans n2e41 (eq_trans n2e42 (eq_trans n2e43 (eq_trans n2e44 (eq_trans n2e45 (eq_trans n2e46 (eq_trans n2e47 (eq_trans n2e48 (eq_trans n2e49 (eq_trans n2e50 (eq_trans n2e51 (eq_trans n2e52 (eq_trans n2e53 (eq_trans n2e54 (eq_trans n2e55 (eq_trans n2e56 (eq_trans n2e57 (eq_trans n2e58 (eq_trans n2e59 (eq_trans n2e60 (eq_trans n2e61 (eq_trans n2e62 (eq_trans n2e63 (eq_trans n2e64 n2lf1))))))))))))))))))))))))))))))))))))))))))))))))))))))))))). Qed.
Lemma n2pt_T_1_2 : CK 2993 n2bb_2 n2bk2_2 = COk (AsanStartupCertNCm.NCM.lf_sh n2q_122).
Proof. exact (eq_trans n2e65 (eq_trans n2e66 (eq_trans n2e67 (eq_trans n2e68 (eq_trans n2e69 (eq_trans n2e70 (eq_trans n2e71 (eq_trans n2e72 (eq_trans n2e73 (eq_trans n2e74 (eq_trans n2e75 (eq_trans n2e76 (eq_trans n2e77 (eq_trans n2e78 (eq_trans n2e79 (eq_trans n2e80 (eq_trans n2e81 (eq_trans n2e82 (eq_trans n2e83 (eq_trans n2e84 (eq_trans n2e85 (eq_trans n2e86 (eq_trans n2e87 (eq_trans n2e88 (eq_trans n2e89 (eq_trans n2e90 (eq_trans n2e91 (eq_trans n2e92 (eq_trans n2e93 (eq_trans n2e94 (eq_trans n2e95 (eq_trans n2e96 (eq_trans n2e97 (eq_trans n2e98 (eq_trans n2e99 (eq_trans n2e100 (eq_trans n2e101 (eq_trans n2e102 (eq_trans n2e103 (eq_trans n2e104 (eq_trans n2e105 (eq_trans n2e106 (eq_trans n2e107 (eq_trans n2e108 (eq_trans n2e109 (eq_trans n2e110 (eq_trans n2e111 (eq_trans n2e112 (eq_trans n2e113 (eq_trans n2e114 (eq_trans n2e115 (eq_trans n2e116 (eq_trans n2e117 (eq_trans n2e118 (eq_trans n2e119 (eq_trans n2e120 (eq_trans n2e121 (eq_trans n2e122 n2lf2)))))))))))))))))))))))))))))))))))))))))))))))))))))))))). Qed.
Lemma n2bS2 : shape_eqb (AsanStartupCertNCm.NCM.lf_sh n2q_64) (AsanStartupCertNCm.NCM.lf_sh n2q_122) = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2pt_T_1 : CK 2999 n2sa_1 n2qa_1 = COk (AsanStartupCertNCm.NCM.lf_sh n2q_64).
Proof. exact (eq_trans n2e1 (eq_trans n2e2 (eq_trans n2e3 (eq_trans n2e4 (eq_trans n2e5 (eq_trans (f_equal (fun p => CK 2994 n2st_5 p) n2bq2) (AsanStartupCertNAk.NAK.brk2_ok ASEGS ITv ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2993 n2st_5 n2bk1_2 n2bk2_2 n2ba_2 n2bb_2 (AsanStartupCertNCm.NCM.lf_sh n2q_64) (AsanStartupCertNCm.NCM.lf_sh n2q_122) n2be2 n2bn2 n2pt_T_1_1 n2pt_T_1_2 n2bS2))))))). Qed.
Lemma n2pt_T_2 : CK 2999 n2sb_1 n2qb_1 = COk (AsanStartupCertNCm.NCM.lf_sh n2q_187).
Proof. exact (eq_trans n2e123 (eq_trans n2e124 (eq_trans n2e125 (eq_trans n2e126 (eq_trans n2e127 (eq_trans n2e128 (eq_trans n2e129 (eq_trans n2e130 (eq_trans n2e131 (eq_trans n2e132 (eq_trans n2e133 (eq_trans n2e134 (eq_trans n2e135 (eq_trans n2e136 (eq_trans n2e137 (eq_trans n2e138 (eq_trans n2e139 (eq_trans n2e140 (eq_trans n2e141 (eq_trans n2e142 (eq_trans n2e143 (eq_trans n2e144 (eq_trans n2e145 (eq_trans n2e146 (eq_trans n2e147 (eq_trans n2e148 (eq_trans n2e149 (eq_trans n2e150 (eq_trans n2e151 (eq_trans n2e152 (eq_trans n2e153 (eq_trans n2e154 (eq_trans n2e155 (eq_trans n2e156 (eq_trans n2e157 (eq_trans n2e158 (eq_trans n2e159 (eq_trans n2e160 (eq_trans n2e161 (eq_trans n2e162 (eq_trans n2e163 (eq_trans n2e164 (eq_trans n2e165 (eq_trans n2e166 (eq_trans n2e167 (eq_trans n2e168 (eq_trans n2e169 (eq_trans n2e170 (eq_trans n2e171 (eq_trans n2e172 (eq_trans n2e173 (eq_trans n2e174 (eq_trans n2e175 (eq_trans n2e176 (eq_trans n2e177 (eq_trans n2e178 (eq_trans n2e179 (eq_trans n2e180 (eq_trans n2e181 (eq_trans n2e182 (eq_trans n2e183 (eq_trans n2e184 (eq_trans n2e185 (eq_trans n2e186 (eq_trans n2e187 n2lf3))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))). Qed.
Lemma n2pt_T : CK 3000 n2st_0 n2q_0 = COk (SCase n2E_1 n2M_1 (AsanStartupCertNCm.NCM.lf_sh n2q_64) (AsanStartupCertNCm.NCM.lf_sh n2q_187)).
Proof. exact (eq_trans n2sp1 (eq_trans (f_equal2 (AsanStartupCertNCm.NCM.comb n2E_1 n2M_1) n2pt_T_1 n2pt_T_2) (AsanStartupCertNCm.NCM.comb_ok n2E_1 n2M_1 (AsanStartupCertNCm.NCM.lf_sh n2q_64) (AsanStartupCertNCm.NCM.lf_sh n2q_187)))). Qed.
Definition n2sh_f : shape := (SCase n2E_1 n2M_1 (AsanStartupCertNCm.NCM.lf_sh n2q_64) (AsanStartupCertNCm.NCM.lf_sh n2q_187)).
Local Strategy expand [n2sh_f].
Lemma n2certT_f : check ASEGS AHS.ITDn ASAN 394 LIMIT_T (XNS ASEGS ASAN 394 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0
  (AHC.HSD false) 0 400048 3000 None (AHC.stD false) startup_plan_segC = COk n2sh_f.
Proof.
  rewrite <- StartupHSTabs.HST.ITDv_eq. change (AHC.stD false) with n2st_0. change startup_plan_segC with n2q_0.
  fold StartupHSMach.HSM.BFUEL. exact n2pt_T.
Qed.
