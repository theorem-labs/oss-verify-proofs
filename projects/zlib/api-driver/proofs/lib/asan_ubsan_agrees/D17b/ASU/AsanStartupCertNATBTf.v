(* SPDX-License-Identifier: MIT *)
(* This text of the T-limit start-up certificate of stage B on the ASan+UBSan image for CONFIG_RSEQ = false (startup_plan_segA), checked in the kernel piece by piece:
   every piece state is a plain Definition and every piece lemma is about the piece's own constant, so each piece is
   computed once; the pieces are joined by StartupHSMach.cut_step / check_split_*, AsanStartupCertNCm.split_both_c,
   StartupHSRunCut.rcut_prun_step, AsanStartupCertN2k.leaf_ok and AsanStartupCertNAk's check_drop / drop_ok, case2_both
   and brk2_ok. The table chunks of StartupHSTabs are forced one per sentence. certBT_f joins the paths. *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require AxSymExec3B.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlanCore. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanPlanImages. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanNodesWJoin.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import StartupPlanAsan. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanHoleStates. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanHSChains. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanStartupCertNA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanLimitT.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require AsanStartup.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require StartupHSMach StartupHSRunCut AsanStartupCertNCm AsanStartupCertN2k AsanStartupCertNAk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require StartupHSTabs.
Import ListNotations. Import AX2. Import AP. Import AHS.
Open Scope Z_scope.

Local Notation HZ := StartupHSMach.HSM.HZ.
Local Notation ITv := StartupHSTabs.HST.ITBv.
Local Notation HSr := (AHC.HSB false).
(* chk's step budget (AsanHoleStates.chk's bfuel, a nat count, not an address), StartupHSMach's named constant *)
Local Notation BF := StartupHSMach.HSM.BFUEL.
Local Notation CK F cs p := (check ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF F None cs p).

Definition nawt_0 : bool := Eval vm_compute in StartupHSMach.HSM.warm StartupHSTabs.HST.TB_1.
Definition nawt_1 : bool := Eval vm_compute in StartupHSMach.HSM.warm StartupHSTabs.HST.TB_2a.
Definition nawt_2 : bool := Eval vm_compute in StartupHSMach.HSM.warm StartupHSTabs.HST.TB_2.
Definition nawt_3 : bool := Eval vm_compute in StartupHSMach.HSM.warm StartupHSTabs.HST.ITBv.
Lemma nahz : HSr HZ = None.
Proof. vm_cast_no_check (@eq_refl (option acs) None). Qed.

Definition nast_0 : acs := AHC.stB false.
Local Strategy expand [nast_0].
Definition naq_0 : plan := startup_plan_segA.
Local Strategy expand [naq_0].
Definition nar_1 : cres := CK 3000 nast_0 (StartupHSMach.HSM.cutl HZ 1 naq_0).
Local Strategy expand [nar_1].
Definition nast_1 : acs := StartupHSMach.HSM.hole_st nar_1 nast_0.
Local Strategy expand [nast_1].
Definition naq_1 : plan := StartupHSMach.HSM.rest 1 naq_0.
Local Strategy expand [naq_1].
Lemma napc1 : nar_1 = CErr 4 (PHandoff HZ) nast_1.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_1)). Qed.
Lemma naln1 : StartupHSMach.HSM.lin 1 naq_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae1 : CK 3000 nast_0 naq_0 = CK 2999 nast_1 naq_1.
Proof. pose proof napc1 as H0. unfold nar_1 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2999 3000 None nast_0 naq_0 nast_1 nahz naln1 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_0) with naq_1 in H. exact H. Qed.
Definition nar_2 : cres := CK 2999 nast_1 (StartupHSMach.HSM.cutl HZ 1 naq_1).
Local Strategy expand [nar_2].
Definition nast_2 : acs := StartupHSMach.HSM.hole_st nar_2 nast_1.
Local Strategy expand [nast_2].
Definition naq_2 : plan := StartupHSMach.HSM.rest 1 naq_1.
Local Strategy expand [naq_2].
Lemma napc2 : nar_2 = CErr 4 (PHandoff HZ) nast_2.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_2)). Qed.
Lemma naln2 : StartupHSMach.HSM.lin 1 naq_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae2 : CK 2999 nast_1 naq_1 = CK 2998 nast_2 naq_2.
Proof. pose proof napc2 as H0. unfold nar_2 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2998 2999 None nast_1 naq_1 nast_2 nahz naln2 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_1) with naq_2 in H. exact H. Qed.
Definition nar_3 : cres := CK 2998 nast_2 (StartupHSMach.HSM.cutl HZ 1 naq_2).
Local Strategy expand [nar_3].
Definition nast_3 : acs := StartupHSMach.HSM.hole_st nar_3 nast_2.
Local Strategy expand [nast_3].
Definition naq_3 : plan := StartupHSMach.HSM.rest 1 naq_2.
Local Strategy expand [naq_3].
Lemma napc3 : nar_3 = CErr 4 (PHandoff HZ) nast_3.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_3)). Qed.
Lemma naln3 : StartupHSMach.HSM.lin 1 naq_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae3 : CK 2998 nast_2 naq_2 = CK 2997 nast_3 naq_3.
Proof. pose proof napc3 as H0. unfold nar_3 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2997 2998 None nast_2 naq_2 nast_3 nahz naln3 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_2) with naq_3 in H. exact H. Qed.
Definition nar_4 : cres := CK 2997 nast_3 (StartupHSMach.HSM.cutl HZ 1 naq_3).
Local Strategy expand [nar_4].
Definition nast_4 : acs := StartupHSMach.HSM.hole_st nar_4 nast_3.
Local Strategy expand [nast_4].
Definition naq_4 : plan := StartupHSMach.HSM.rest 1 naq_3.
Local Strategy expand [naq_4].
Lemma napc4 : nar_4 = CErr 4 (PHandoff HZ) nast_4.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_4)). Qed.
Lemma naln4 : StartupHSMach.HSM.lin 1 naq_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae4 : CK 2997 nast_3 naq_3 = CK 2996 nast_4 naq_4.
Proof. pose proof napc4 as H0. unfold nar_4 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2996 2997 None nast_3 naq_3 nast_4 nahz naln4 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_3) with naq_4 in H. exact H. Qed.
Definition nar_5 : cres := CK 2996 nast_4 (StartupHSMach.HSM.cutl HZ 1 naq_4).
Local Strategy expand [nar_5].
Definition nast_5 : acs := StartupHSMach.HSM.hole_st nar_5 nast_4.
Local Strategy expand [nast_5].
Definition naq_5 : plan := StartupHSMach.HSM.rest 1 naq_4.
Local Strategy expand [naq_5].
Lemma napc5 : nar_5 = CErr 4 (PHandoff HZ) nast_5.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_5)). Qed.
Lemma naln5 : StartupHSMach.HSM.lin 1 naq_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae5 : CK 2996 nast_4 naq_4 = CK 2995 nast_5 naq_5.
Proof. pose proof napc5 as H0. unfold nar_5 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2995 2996 None nast_4 naq_4 nast_5 nahz naln5 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_4) with naq_5 in H. exact H. Qed.
Definition nar_6 : cres := CK 2995 nast_5 (StartupHSMach.HSM.cutl HZ 1 naq_5).
Local Strategy expand [nar_6].
Definition nast_6 : acs := StartupHSMach.HSM.hole_st nar_6 nast_5.
Local Strategy expand [nast_6].
Definition naq_6 : plan := StartupHSMach.HSM.rest 1 naq_5.
Local Strategy expand [naq_6].
Lemma napc6 : nar_6 = CErr 4 (PHandoff HZ) nast_6.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_6)). Qed.
Lemma naln6 : StartupHSMach.HSM.lin 1 naq_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae6 : CK 2995 nast_5 naq_5 = CK 2994 nast_6 naq_6.
Proof. pose proof napc6 as H0. unfold nar_6 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2994 2995 None nast_5 naq_5 nast_6 nahz naln6 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_5) with naq_6 in H. exact H. Qed.
Definition naW_7 : nat := 2000.
Definition nabc_7 := StartupHSRunCut.RCUT.rcut_bc nast_6.
Local Strategy expand [nabc_7].
Definition nakx_7 := StartupHSRunCut.RCUT.rcut_kx nast_6.
Local Strategy expand [nakx_7].
Definition nal_7_1 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_7 nakx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_6 ++ STOPS BOTH) naW_7 (StartupHSRunCut.RCUT.rcut_start nast_6).
Local Strategy expand [nal_7_1].
Lemma naw7_1 : AsanStartupCertNCm.NCM.warm_rcl nal_7_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_7_2 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_7 nakx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_6 ++ STOPS BOTH) naW_7 nal_7_1.
Local Strategy expand [nal_7_2].
Lemma naw7_2 : AsanStartupCertNCm.NCM.warm_rcl nal_7_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_7_3 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_7 nakx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_6 ++ STOPS BOTH) naW_7 nal_7_2.
Local Strategy expand [nal_7_3].
Lemma naw7_3 : AsanStartupCertNCm.NCM.warm_rcl nal_7_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_7_4 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_7 nakx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_6 ++ STOPS BOTH) naW_7 nal_7_3.
Local Strategy expand [nal_7_4].
Lemma naw7_4 : AsanStartupCertNCm.NCM.warm_rcl nal_7_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_7_5 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_7 nakx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_6 ++ STOPS BOTH) naW_7 nal_7_4.
Local Strategy expand [nal_7_5].
Lemma naw7_5 : AsanStartupCertNCm.NCM.warm_rcl nal_7_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_7_6 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_7 nakx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_6 ++ STOPS BOTH) naW_7 nal_7_5.
Local Strategy expand [nal_7_6].
Lemma naw7_6 : AsanStartupCertNCm.NCM.warm_rcl nal_7_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_7_7 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_7 nakx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_6 ++ STOPS BOTH) naW_7 nal_7_6.
Local Strategy expand [nal_7_7].
Lemma naw7_7 : AsanStartupCertNCm.NCM.warm_rcl nal_7_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_7_8 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_7 nakx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_6 ++ STOPS BOTH) naW_7 nal_7_7.
Local Strategy expand [nal_7_8].
Lemma naw7_8 : AsanStartupCertNCm.NCM.warm_rcl nal_7_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_7_9 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_7 nakx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_6 ++ STOPS BOTH) naW_7 nal_7_8.
Local Strategy expand [nal_7_9].
Lemma naw7_9 : AsanStartupCertNCm.NCM.warm_rcl nal_7_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_7_10 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_7 nakx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_6 ++ STOPS BOTH) naW_7 nal_7_9.
Local Strategy expand [nal_7_10].
Lemma naw7_10 : AsanStartupCertNCm.NCM.warm_rcl nal_7_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_7_11 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_7 nakx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_6 ++ STOPS BOTH) naW_7 nal_7_10.
Local Strategy expand [nal_7_11].
Lemma naw7_11 : AsanStartupCertNCm.NCM.warm_rcl nal_7_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_7_12 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_7 nakx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_6 ++ STOPS BOTH) naW_7 nal_7_11.
Local Strategy expand [nal_7_12].
Lemma naw7_12 : AsanStartupCertNCm.NCM.warm_rcl nal_7_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_7_13 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_7 nakx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_6 ++ STOPS BOTH) naW_7 nal_7_12.
Local Strategy expand [nal_7_13].
Lemma naw7_13 : AsanStartupCertNCm.NCM.warm_rcl nal_7_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_7_14 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_7 nakx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_6 ++ STOPS BOTH) naW_7 nal_7_13.
Local Strategy expand [nal_7_14].
Lemma naw7_14 : AsanStartupCertNCm.NCM.warm_rcl nal_7_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_7_15 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_7 nakx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_6 ++ STOPS BOTH) naW_7 nal_7_14.
Local Strategy expand [nal_7_15].
Lemma naw7_15 : AsanStartupCertNCm.NCM.warm_rcl nal_7_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_7_16 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_7 nakx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_6 ++ STOPS BOTH) naW_7 nal_7_15.
Local Strategy expand [nal_7_16].
Lemma naw7_16 : AsanStartupCertNCm.NCM.warm_rcl nal_7_16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_7_17 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_7 nakx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_6 ++ STOPS BOTH) naW_7 nal_7_16.
Local Strategy expand [nal_7_17].
Lemma naw7_17 : AsanStartupCertNCm.NCM.warm_rcl nal_7_17 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_7_18 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_7 nakx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_6 ++ STOPS BOTH) naW_7 nal_7_17.
Local Strategy expand [nal_7_18].
Lemma naw7_18 : AsanStartupCertNCm.NCM.warm_rcl nal_7_18 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_7_19 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_7 nakx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_6 ++ STOPS BOTH) naW_7 nal_7_18.
Local Strategy expand [nal_7_19].
Lemma naw7_19 : AsanStartupCertNCm.NCM.warm_rcl nal_7_19 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_7_20 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_7 nakx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_6 ++ STOPS BOTH) naW_7 nal_7_19.
Local Strategy expand [nal_7_20].
Lemma naw7_20 : AsanStartupCertNCm.NCM.warm_rcl nal_7_20 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_7_21 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_7 nakx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_6 ++ STOPS BOTH) naW_7 nal_7_20.
Local Strategy expand [nal_7_21].
Lemma naw7_21 : AsanStartupCertNCm.NCM.warm_rcl nal_7_21 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_7_22 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_7 nakx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_6 ++ STOPS BOTH) naW_7 nal_7_21.
Local Strategy expand [nal_7_22].
Lemma naw7_22 : AsanStartupCertNCm.NCM.warm_rcl nal_7_22 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_7_23 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_7 nakx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_6 ++ STOPS BOTH) naW_7 nal_7_22.
Local Strategy expand [nal_7_23].
Lemma naw7_23 : AsanStartupCertNCm.NCM.warm_rcl nal_7_23 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_7_24 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_7 nakx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_6 ++ STOPS BOTH) naW_7 nal_7_23.
Local Strategy expand [nal_7_24].
Lemma naw7_24 : AsanStartupCertNCm.NCM.warm_rcl nal_7_24 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_7_25 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_7 nakx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_6 ++ STOPS BOTH) naW_7 nal_7_24.
Local Strategy expand [nal_7_25].
Lemma naw7_25 : AsanStartupCertNCm.NCM.warm_rcl nal_7_25 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_7_26 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_7 nakx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_6 ++ STOPS BOTH) naW_7 nal_7_25.
Local Strategy expand [nal_7_26].
Lemma naw7_26 : AsanStartupCertNCm.NCM.warm_rcl nal_7_26 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_7_27 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_7 nakx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_6 ++ STOPS BOTH) naW_7 nal_7_26.
Local Strategy expand [nal_7_27].
Lemma naw7_27 : AsanStartupCertNCm.NCM.warm_rcl nal_7_27 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_7_28 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_7 nakx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_6 ++ STOPS BOTH) naW_7 nal_7_27.
Local Strategy expand [nal_7_28].
Lemma naw7_28 : AsanStartupCertNCm.NCM.warm_rcl nal_7_28 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_7_29 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_7 nakx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_6 ++ STOPS BOTH) naW_7 nal_7_28.
Local Strategy expand [nal_7_29].
Lemma naw7_29 : AsanStartupCertNCm.NCM.warm_rcl nal_7_29 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_7_30 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_7 nakx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_6 ++ STOPS BOTH) naW_7 nal_7_29.
Local Strategy expand [nal_7_30].
Lemma naw7_30 : AsanStartupCertNCm.NCM.warm_rcl nal_7_30 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_7_31 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_7 nakx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_6 ++ STOPS BOTH) naW_7 nal_7_30.
Local Strategy expand [nal_7_31].
Lemma naw7_31 : AsanStartupCertNCm.NCM.warm_rcl nal_7_31 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_7_32 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_7 nakx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_6 ++ STOPS BOTH) naW_7 nal_7_31.
Local Strategy expand [nal_7_32].
Lemma naw7_32 : AsanStartupCertNCm.NCM.warm_rcl nal_7_32 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_7_33 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_7 nakx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_6 ++ STOPS BOTH) naW_7 nal_7_32.
Local Strategy expand [nal_7_33].
Lemma naw7_33 : AsanStartupCertNCm.NCM.warm_rcl nal_7_33 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_7_34 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_7 nakx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_6 ++ STOPS BOTH) naW_7 nal_7_33.
Local Strategy expand [nal_7_34].
Lemma naw7_34 : AsanStartupCertNCm.NCM.warm_rcl nal_7_34 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_7_35 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_7 nakx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_6 ++ STOPS BOTH) naW_7 nal_7_34.
Local Strategy expand [nal_7_35].
Lemma naw7_35 : AsanStartupCertNCm.NCM.warm_rcl nal_7_35 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_7_36 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_7 nakx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_6 ++ STOPS BOTH) naW_7 nal_7_35.
Local Strategy expand [nal_7_36].
Lemma naw7_36 : AsanStartupCertNCm.NCM.warm_rcl nal_7_36 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_7_37 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_7 nakx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_6 ++ STOPS BOTH) naW_7 nal_7_36.
Local Strategy expand [nal_7_37].
Lemma naw7_37 : AsanStartupCertNCm.NCM.warm_rcl nal_7_37 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_7_38 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_7 nakx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_6 ++ STOPS BOTH) naW_7 nal_7_37.
Local Strategy expand [nal_7_38].
Lemma naw7_38 : AsanStartupCertNCm.NCM.warm_rcl nal_7_38 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_7_39 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_7 nakx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_6 ++ STOPS BOTH) naW_7 nal_7_38.
Local Strategy expand [nal_7_39].
Lemma naw7_39 : AsanStartupCertNCm.NCM.warm_rcl nal_7_39 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_7_40 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_7 nakx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_6 ++ STOPS BOTH) naW_7 nal_7_39.
Local Strategy expand [nal_7_40].
Lemma naw7_40 : AsanStartupCertNCm.NCM.warm_rcl nal_7_40 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_7_41 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_7 nakx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_6 ++ STOPS BOTH) naW_7 nal_7_40.
Local Strategy expand [nal_7_41].
Lemma naw7_41 : AsanStartupCertNCm.NCM.warm_rcl nal_7_41 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_7_42 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_7 nakx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_6 ++ STOPS BOTH) naW_7 nal_7_41.
Local Strategy expand [nal_7_42].
Lemma naw7_42 : AsanStartupCertNCm.NCM.warm_rcl nal_7_42 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_7_43 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_7 nakx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_6 ++ STOPS BOTH) naW_7 nal_7_42.
Local Strategy expand [nal_7_43].
Lemma naw7_43 : AsanStartupCertNCm.NCM.warm_rcl nal_7_43 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_7_44 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_7 nakx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_6 ++ STOPS BOTH) naW_7 nal_7_43.
Local Strategy expand [nal_7_44].
Lemma naw7_44 : AsanStartupCertNCm.NCM.warm_rcl nal_7_44 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_7_45 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_7 nakx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_6 ++ STOPS BOTH) naW_7 nal_7_44.
Local Strategy expand [nal_7_45].
Lemma naw7_45 : AsanStartupCertNCm.NCM.warm_rcl nal_7_45 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_7_46 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_7 nakx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_6 ++ STOPS BOTH) naW_7 nal_7_45.
Local Strategy expand [nal_7_46].
Lemma naw7_46 : AsanStartupCertNCm.NCM.warm_rcl nal_7_46 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nafs_7 : sym_state := StartupHSRunCut.RCUT.rcut_fin ASEGS nabc_7 nakx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_6 ++ STOPS BOTH) (BF - (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7))))))))))))))))))))))))))))))))))))))))))))))%nat) nal_7_46.
Local Strategy expand [nafs_7].
Lemma nawf7 : StartupHSMach.HSM.warm_ss nafs_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nalg_7 : list sentry := StartupHSMach.HSM.cl_log nafs_7.
Local Strategy expand [nalg_7].
Lemma nawg7 : StartupHSMach.HSM.warm_list nalg_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_7_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [naxc_7_8].
Definition naxc_7_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_7 (StartupHSMach.HSM.win nalg_7 7 8 (length nalg_7)) naxc_7_8.
Local Strategy expand [naxc_7_7].
Lemma nawx7_7 : StartupHSMach.HSM.warm_pair naxc_7_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_7_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_7 (StartupHSMach.HSM.win nalg_7 6 8 (length nalg_7)) naxc_7_7.
Local Strategy expand [naxc_7_6].
Lemma nawx7_6 : StartupHSMach.HSM.warm_pair naxc_7_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_7_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_7 (StartupHSMach.HSM.win nalg_7 5 8 (length nalg_7)) naxc_7_6.
Local Strategy expand [naxc_7_5].
Lemma nawx7_5 : StartupHSMach.HSM.warm_pair naxc_7_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_7_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_7 (StartupHSMach.HSM.win nalg_7 4 8 (length nalg_7)) naxc_7_5.
Local Strategy expand [naxc_7_4].
Lemma nawx7_4 : StartupHSMach.HSM.warm_pair naxc_7_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_7_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_7 (StartupHSMach.HSM.win nalg_7 3 8 (length nalg_7)) naxc_7_4.
Local Strategy expand [naxc_7_3].
Lemma nawx7_3 : StartupHSMach.HSM.warm_pair naxc_7_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_7_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_7 (StartupHSMach.HSM.win nalg_7 2 8 (length nalg_7)) naxc_7_3.
Local Strategy expand [naxc_7_2].
Lemma nawx7_2 : StartupHSMach.HSM.warm_pair naxc_7_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_7_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_7 (StartupHSMach.HSM.win nalg_7 1 8 (length nalg_7)) naxc_7_2.
Local Strategy expand [naxc_7_1].
Lemma nawx7_1 : StartupHSMach.HSM.warm_pair naxc_7_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_7_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_7 (StartupHSMach.HSM.win nalg_7 0 8 (length nalg_7)) naxc_7_1.
Local Strategy expand [naxc_7_0].
Lemma nawx7_0 : StartupHSMach.HSM.warm_pair naxc_7_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma naxE7 : AxSymExec3B.AX2B.mk_stxs nabc_7 nalg_7 AxSymExec3B.AX2B.nt_empty = naxc_7_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win nabc_7 nalg_7 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition nasc_7 := StartupHSMach.HSM.cl_scan nabc_7 nafs_7 naxc_7_0.
Local Strategy expand [nasc_7].
Lemma naws7 : StartupHSMach.HSM.warm_pair nasc_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nagl_7 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd nasc_7)) (fst naxc_7_0).
Local Strategy expand [nagl_7].
Lemma nawl7 : AsanStartupCertN2k.N2K.warm_pt nagl_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_7_0 : list kentry := AxSymExec3B.AX2B.entriesG nabc_7 (fst naxc_7_0) nagl_7 (StartupHSMach.HSM.win (s_know nafs_7) 0 4 (length (s_know nafs_7))) (StartupHSMach.HSM.win (fst (fst nasc_7)) 0 4 (length (s_know nafs_7))).
Local Strategy expand [naen_7_0].
Lemma nawe7_0 : StartupHSMach.HSM.warm_list naen_7_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_7_1 : list kentry := AxSymExec3B.AX2B.entriesG nabc_7 (fst naxc_7_0) nagl_7 (StartupHSMach.HSM.win (s_know nafs_7) 1 4 (length (s_know nafs_7))) (StartupHSMach.HSM.win (fst (fst nasc_7)) 1 4 (length (s_know nafs_7))).
Local Strategy expand [naen_7_1].
Lemma nawe7_1 : StartupHSMach.HSM.warm_list naen_7_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_7_2 : list kentry := AxSymExec3B.AX2B.entriesG nabc_7 (fst naxc_7_0) nagl_7 (StartupHSMach.HSM.win (s_know nafs_7) 2 4 (length (s_know nafs_7))) (StartupHSMach.HSM.win (fst (fst nasc_7)) 2 4 (length (s_know nafs_7))).
Local Strategy expand [naen_7_2].
Lemma nawe7_2 : StartupHSMach.HSM.warm_list naen_7_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_7_3 : list kentry := AxSymExec3B.AX2B.entriesG nabc_7 (fst naxc_7_0) nagl_7 (StartupHSMach.HSM.win (s_know nafs_7) 3 4 (length (s_know nafs_7))) (StartupHSMach.HSM.win (fst (fst nasc_7)) 3 4 (length (s_know nafs_7))).
Local Strategy expand [naen_7_3].
Lemma nawe7_3 : StartupHSMach.HSM.warm_list naen_7_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_7 : list kentry := concat [naen_7_0; naen_7_1; naen_7_2; naen_7_3].
Local Strategy expand [naen_7].
Lemma naeE7 : AxSymExec3B.AX2B.entriesG nabc_7 (fst naxc_7_0) nagl_7 (s_know nafs_7) (fst (fst nasc_7)) = naen_7.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win nabc_7 (fst naxc_7_0) nagl_7 (s_know nafs_7) (fst (fst nasc_7)) 4 eq_refl). reflexivity. Qed.
Definition nast_7 : acs := StartupHSMach.HSM.cl_mk 207 nast_6 nafs_7 (StartupHSMach.HSM.cl_kn nafs_7 nalg_7 (StartupHSMach.HSM.cl_sp nabc_7 naxc_7_0) naen_7).
Local Strategy expand [nast_7].
Lemma nawa7 : StartupHSMach.HSM.warm_acs nast_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naq_7 : plan := StartupHSMach.HSM.rest 1 naq_6.
Local Strategy expand [naq_7].
Lemma nagE7 : StartupHSMach.HSM.cl_log nafs_7 = nalg_7.
Proof. exact eq_refl. Qed.
Lemma naxF7 : StartupHSMach.HSM.cl_stx nabc_7 nalg_7 = naxc_7_0.
Proof. exact naxE7. Qed.
Lemma nasE7 : StartupHSMach.HSM.cl_scan nabc_7 nafs_7 naxc_7_0 = nasc_7.
Proof. exact eq_refl. Qed.
Lemma nalE7 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd nasc_7)) (fst naxc_7_0) = nagl_7.
Proof. exact eq_refl. Qed.
Lemma naeF7 : StartupHSMach.HSM.cl_en nabc_7 nafs_7 naxc_7_0 (StartupHSMach.HSM.cl_scan nabc_7 nafs_7 naxc_7_0) = naen_7.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite nasE7. rewrite nalE7. exact naeE7. Qed.
Lemma nacc7 : StartupHSRunCut.RCUT.rcut_close 207 nabc_7 nast_6 nafs_7 = Some nast_7.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts 207 nabc_7 nast_6 nafs_7). rewrite nagE7. rewrite naxF7. rewrite naeF7. exact eq_refl. Qed.
Lemma nara7 : StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_7 nakx_7 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_6 ++ STOPS BOTH) (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7))))))))))))))))))))))))))))))))))))))))))))))%nat (StartupHSRunCut.RCUT.rcut_start nast_6) = nal_7_46.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_7_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_7_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_7_3; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_7_4; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_7_5; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_7_6; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_7_7; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_7_8; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_7_9; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_7_10; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_7_11; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_7_12; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_7_13; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_7_14; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_7_15; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_7_16; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_7_17; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_7_18; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_7_19; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_7_20; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_7_21; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_7_22; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_7_23; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_7_24; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_7_25; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_7_26; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_7_27; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_7_28; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_7_29; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_7_30; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_7_31; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_7_32; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_7_33; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_7_34; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_7_35; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_7_36; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_7_37; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_7_38; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_7_39; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_7_40; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_7_41; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_7_42; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_7_43; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_7_44; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_7_45; reflexivity|]. unfold nal_7_46; reflexivity. Qed.
Lemma nabk7 : StartupHSRunCut.RCUT.rcut_bc nast_6 = nabc_7.
Proof. unfold nabc_7. reflexivity. Qed.
Lemma nakk7 : StartupHSRunCut.RCUT.rcut_kx nast_6 = nakx_7.
Proof. unfold nakx_7. reflexivity. Qed.
Lemma naqr7 : naq_6 = PRun (AsanStartupCertNCm.NCM.pr_stops naq_6) (AsanStartupCertNCm.NCM.pr_k naq_6).
Proof. vm_cast_no_check (@eq_refl plan naq_6). Qed.
Lemma nafk7 : fresh_ok 207 nast_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nalq7 : Nat.leb (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7))))))))))))))))))))))))))))))))))))))))))))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae7 : CK 2994 nast_6 naq_6 = CK 2993 nast_7 naq_7.
Proof. pose proof nacc7 as H0. unfold nafs_7 in H0. refine (eq_trans (f_equal (fun p => CK 2994 nast_6 p) naqr7) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2993 nast_6 (AsanStartupCertNCm.NCM.pr_stops naq_6) (AsanStartupCertNCm.NCM.pr_k naq_6) (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7 + (naW_7))))))))))))))))))))))))))))))))))))))))))))))%nat nabc_7 nakx_7 nal_7_46 nast_7 nabk7 nakk7 nafk7 nalq7 nara7 H0) as H. change (AsanStartupCertNCm.NCM.pr_k naq_6) with naq_7 in H. exact H. Qed.
Definition nar_8 : cres := CK 2993 nast_7 (StartupHSMach.HSM.cutl HZ 1 naq_7).
Local Strategy expand [nar_8].
Definition nast_8 : acs := StartupHSMach.HSM.hole_st nar_8 nast_7.
Local Strategy expand [nast_8].
Definition naq_8 : plan := StartupHSMach.HSM.rest 1 naq_7.
Local Strategy expand [naq_8].
Lemma napc8 : nar_8 = CErr 4 (PHandoff HZ) nast_8.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_8)). Qed.
Lemma naln8 : StartupHSMach.HSM.lin 1 naq_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae8 : CK 2993 nast_7 naq_7 = CK 2992 nast_8 naq_8.
Proof. pose proof napc8 as H0. unfold nar_8 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2992 2993 None nast_7 naq_7 nast_8 nahz naln8 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_7) with naq_8 in H. exact H. Qed.
Definition nar_9 : cres := CK 2992 nast_8 (StartupHSMach.HSM.cutl HZ 1 naq_8).
Local Strategy expand [nar_9].
Definition nast_9 : acs := StartupHSMach.HSM.hole_st nar_9 nast_8.
Local Strategy expand [nast_9].
Definition naq_9 : plan := StartupHSMach.HSM.rest 1 naq_8.
Local Strategy expand [naq_9].
Lemma napc9 : nar_9 = CErr 4 (PHandoff HZ) nast_9.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_9)). Qed.
Lemma naln9 : StartupHSMach.HSM.lin 1 naq_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae9 : CK 2992 nast_8 naq_8 = CK 2991 nast_9 naq_9.
Proof. pose proof napc9 as H0. unfold nar_9 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2991 2992 None nast_8 naq_8 nast_9 nahz naln9 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_8) with naq_9 in H. exact H. Qed.
Definition nar_10 : cres := CK 2991 nast_9 (StartupHSMach.HSM.cutl HZ 1 naq_9).
Local Strategy expand [nar_10].
Definition nast_10 : acs := StartupHSMach.HSM.hole_st nar_10 nast_9.
Local Strategy expand [nast_10].
Definition naq_10 : plan := StartupHSMach.HSM.rest 1 naq_9.
Local Strategy expand [naq_10].
Lemma napc10 : nar_10 = CErr 4 (PHandoff HZ) nast_10.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_10)). Qed.
Lemma naln10 : StartupHSMach.HSM.lin 1 naq_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae10 : CK 2991 nast_9 naq_9 = CK 2990 nast_10 naq_10.
Proof. pose proof napc10 as H0. unfold nar_10 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2990 2991 None nast_9 naq_9 nast_10 nahz naln10 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_9) with naq_10 in H. exact H. Qed.
Definition nar_11 : cres := CK 2990 nast_10 (StartupHSMach.HSM.cutl HZ 1 naq_10).
Local Strategy expand [nar_11].
Definition nast_11 : acs := StartupHSMach.HSM.hole_st nar_11 nast_10.
Local Strategy expand [nast_11].
Definition naq_11 : plan := StartupHSMach.HSM.rest 1 naq_10.
Local Strategy expand [naq_11].
Lemma napc11 : nar_11 = CErr 4 (PHandoff HZ) nast_11.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_11)). Qed.
Lemma naln11 : StartupHSMach.HSM.lin 1 naq_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae11 : CK 2990 nast_10 naq_10 = CK 2989 nast_11 naq_11.
Proof. pose proof napc11 as H0. unfold nar_11 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2989 2990 None nast_10 naq_10 nast_11 nahz naln11 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_10) with naq_11 in H. exact H. Qed.
Definition nar_12 : cres := CK 2989 nast_11 (StartupHSMach.HSM.cutl HZ 1 naq_11).
Local Strategy expand [nar_12].
Definition nast_12 : acs := StartupHSMach.HSM.hole_st nar_12 nast_11.
Local Strategy expand [nast_12].
Definition naq_12 : plan := StartupHSMach.HSM.rest 1 naq_11.
Local Strategy expand [naq_12].
Lemma napc12 : nar_12 = CErr 4 (PHandoff HZ) nast_12.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_12)). Qed.
Lemma naln12 : StartupHSMach.HSM.lin 1 naq_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae12 : CK 2989 nast_11 naq_11 = CK 2988 nast_12 naq_12.
Proof. pose proof napc12 as H0. unfold nar_12 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2988 2989 None nast_11 naq_11 nast_12 nahz naln12 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_11) with naq_12 in H. exact H. Qed.
Definition nar_13 : cres := CK 2988 nast_12 (StartupHSMach.HSM.cutl HZ 1 naq_12).
Local Strategy expand [nar_13].
Definition nast_13 : acs := StartupHSMach.HSM.hole_st nar_13 nast_12.
Local Strategy expand [nast_13].
Definition naq_13 : plan := StartupHSMach.HSM.rest 1 naq_12.
Local Strategy expand [naq_13].
Lemma napc13 : nar_13 = CErr 4 (PHandoff HZ) nast_13.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_13)). Qed.
Lemma naln13 : StartupHSMach.HSM.lin 1 naq_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae13 : CK 2988 nast_12 naq_12 = CK 2987 nast_13 naq_13.
Proof. pose proof napc13 as H0. unfold nar_13 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2987 2988 None nast_12 naq_12 nast_13 nahz naln13 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_12) with naq_13 in H. exact H. Qed.
Definition nar_14 : cres := CK 2987 nast_13 (StartupHSMach.HSM.cutl HZ 1 naq_13).
Local Strategy expand [nar_14].
Definition nast_14 : acs := StartupHSMach.HSM.hole_st nar_14 nast_13.
Local Strategy expand [nast_14].
Definition naq_14 : plan := StartupHSMach.HSM.rest 1 naq_13.
Local Strategy expand [naq_14].
Lemma napc14 : nar_14 = CErr 4 (PHandoff HZ) nast_14.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_14)). Qed.
Lemma naln14 : StartupHSMach.HSM.lin 1 naq_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae14 : CK 2987 nast_13 naq_13 = CK 2986 nast_14 naq_14.
Proof. pose proof napc14 as H0. unfold nar_14 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2986 2987 None nast_13 naq_13 nast_14 nahz naln14 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_13) with naq_14 in H. exact H. Qed.
Definition nar_15 : cres := CK 2986 nast_14 (StartupHSMach.HSM.cutl HZ 1 naq_14).
Local Strategy expand [nar_15].
Definition nast_15 : acs := StartupHSMach.HSM.hole_st nar_15 nast_14.
Local Strategy expand [nast_15].
Definition naq_15 : plan := StartupHSMach.HSM.rest 1 naq_14.
Local Strategy expand [naq_15].
Lemma napc15 : nar_15 = CErr 4 (PHandoff HZ) nast_15.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_15)). Qed.
Lemma naln15 : StartupHSMach.HSM.lin 1 naq_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae15 : CK 2986 nast_14 naq_14 = CK 2985 nast_15 naq_15.
Proof. pose proof napc15 as H0. unfold nar_15 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2985 2986 None nast_14 naq_14 nast_15 nahz naln15 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_14) with naq_15 in H. exact H. Qed.
Definition nar_16 : cres := CK 2985 nast_15 (StartupHSMach.HSM.cutl HZ 1 naq_15).
Local Strategy expand [nar_16].
Definition nast_16 : acs := StartupHSMach.HSM.hole_st nar_16 nast_15.
Local Strategy expand [nast_16].
Definition naq_16 : plan := StartupHSMach.HSM.rest 1 naq_15.
Local Strategy expand [naq_16].
Lemma napc16 : nar_16 = CErr 4 (PHandoff HZ) nast_16.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_16)). Qed.
Lemma naln16 : StartupHSMach.HSM.lin 1 naq_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae16 : CK 2985 nast_15 naq_15 = CK 2984 nast_16 naq_16.
Proof. pose proof napc16 as H0. unfold nar_16 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2984 2985 None nast_15 naq_15 nast_16 nahz naln16 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_15) with naq_16 in H. exact H. Qed.
Definition nar_17 : cres := CK 2984 nast_16 (StartupHSMach.HSM.cutl HZ 1 naq_16).
Local Strategy expand [nar_17].
Definition nast_17 : acs := StartupHSMach.HSM.hole_st nar_17 nast_16.
Local Strategy expand [nast_17].
Definition naq_17 : plan := StartupHSMach.HSM.rest 1 naq_16.
Local Strategy expand [naq_17].
Lemma napc17 : nar_17 = CErr 4 (PHandoff HZ) nast_17.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_17)). Qed.
Lemma naln17 : StartupHSMach.HSM.lin 1 naq_16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae17 : CK 2984 nast_16 naq_16 = CK 2983 nast_17 naq_17.
Proof. pose proof napc17 as H0. unfold nar_17 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2983 2984 None nast_16 naq_16 nast_17 nahz naln17 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_16) with naq_17 in H. exact H. Qed.
Definition nar_18 : cres := CK 2983 nast_17 (StartupHSMach.HSM.cutl HZ 1 naq_17).
Local Strategy expand [nar_18].
Definition nast_18 : acs := StartupHSMach.HSM.hole_st nar_18 nast_17.
Local Strategy expand [nast_18].
Definition naq_18 : plan := StartupHSMach.HSM.rest 1 naq_17.
Local Strategy expand [naq_18].
Lemma napc18 : nar_18 = CErr 4 (PHandoff HZ) nast_18.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_18)). Qed.
Lemma naln18 : StartupHSMach.HSM.lin 1 naq_17 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae18 : CK 2983 nast_17 naq_17 = CK 2982 nast_18 naq_18.
Proof. pose proof napc18 as H0. unfold nar_18 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2982 2983 None nast_17 naq_17 nast_18 nahz naln18 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_17) with naq_18 in H. exact H. Qed.
Definition nar_19 : cres := CK 2982 nast_18 (StartupHSMach.HSM.cutl HZ 1 naq_18).
Local Strategy expand [nar_19].
Definition nast_19 : acs := StartupHSMach.HSM.hole_st nar_19 nast_18.
Local Strategy expand [nast_19].
Definition naq_19 : plan := StartupHSMach.HSM.rest 1 naq_18.
Local Strategy expand [naq_19].
Lemma napc19 : nar_19 = CErr 4 (PHandoff HZ) nast_19.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_19)). Qed.
Lemma naln19 : StartupHSMach.HSM.lin 1 naq_18 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae19 : CK 2982 nast_18 naq_18 = CK 2981 nast_19 naq_19.
Proof. pose proof napc19 as H0. unfold nar_19 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2981 2982 None nast_18 naq_18 nast_19 nahz naln19 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_18) with naq_19 in H. exact H. Qed.
Definition nar_20 : cres := CK 2981 nast_19 (StartupHSMach.HSM.cutl HZ 1 naq_19).
Local Strategy expand [nar_20].
Definition nast_20 : acs := StartupHSMach.HSM.hole_st nar_20 nast_19.
Local Strategy expand [nast_20].
Definition naq_20 : plan := StartupHSMach.HSM.rest 1 naq_19.
Local Strategy expand [naq_20].
Lemma napc20 : nar_20 = CErr 4 (PHandoff HZ) nast_20.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_20)). Qed.
Lemma naln20 : StartupHSMach.HSM.lin 1 naq_19 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae20 : CK 2981 nast_19 naq_19 = CK 2980 nast_20 naq_20.
Proof. pose proof napc20 as H0. unfold nar_20 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2980 2981 None nast_19 naq_19 nast_20 nahz naln20 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_19) with naq_20 in H. exact H. Qed.
Definition nar_21 : cres := CK 2980 nast_20 (StartupHSMach.HSM.cutl HZ 1 naq_20).
Local Strategy expand [nar_21].
Definition nast_21 : acs := StartupHSMach.HSM.hole_st nar_21 nast_20.
Local Strategy expand [nast_21].
Definition naq_21 : plan := StartupHSMach.HSM.rest 1 naq_20.
Local Strategy expand [naq_21].
Lemma napc21 : nar_21 = CErr 4 (PHandoff HZ) nast_21.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_21)). Qed.
Lemma naln21 : StartupHSMach.HSM.lin 1 naq_20 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae21 : CK 2980 nast_20 naq_20 = CK 2979 nast_21 naq_21.
Proof. pose proof napc21 as H0. unfold nar_21 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2979 2980 None nast_20 naq_20 nast_21 nahz naln21 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_20) with naq_21 in H. exact H. Qed.
Definition nar_22 : cres := CK 2979 nast_21 (StartupHSMach.HSM.cutl HZ 1 naq_21).
Local Strategy expand [nar_22].
Definition nast_22 : acs := StartupHSMach.HSM.hole_st nar_22 nast_21.
Local Strategy expand [nast_22].
Definition naq_22 : plan := StartupHSMach.HSM.rest 1 naq_21.
Local Strategy expand [naq_22].
Lemma napc22 : nar_22 = CErr 4 (PHandoff HZ) nast_22.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_22)). Qed.
Lemma naln22 : StartupHSMach.HSM.lin 1 naq_21 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae22 : CK 2979 nast_21 naq_21 = CK 2978 nast_22 naq_22.
Proof. pose proof napc22 as H0. unfold nar_22 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2978 2979 None nast_21 naq_21 nast_22 nahz naln22 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_21) with naq_22 in H. exact H. Qed.
Definition nar_23 : cres := CK 2978 nast_22 (StartupHSMach.HSM.cutl HZ 1 naq_22).
Local Strategy expand [nar_23].
Definition nast_23 : acs := StartupHSMach.HSM.hole_st nar_23 nast_22.
Local Strategy expand [nast_23].
Definition naq_23 : plan := StartupHSMach.HSM.rest 1 naq_22.
Local Strategy expand [naq_23].
Lemma napc23 : nar_23 = CErr 4 (PHandoff HZ) nast_23.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_23)). Qed.
Lemma naln23 : StartupHSMach.HSM.lin 1 naq_22 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae23 : CK 2978 nast_22 naq_22 = CK 2977 nast_23 naq_23.
Proof. pose proof napc23 as H0. unfold nar_23 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2977 2978 None nast_22 naq_22 nast_23 nahz naln23 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_22) with naq_23 in H. exact H. Qed.
Definition nar_24 : cres := CK 2977 nast_23 (StartupHSMach.HSM.cutl HZ 1 naq_23).
Local Strategy expand [nar_24].
Definition nast_24 : acs := StartupHSMach.HSM.hole_st nar_24 nast_23.
Local Strategy expand [nast_24].
Definition naq_24 : plan := StartupHSMach.HSM.rest 1 naq_23.
Local Strategy expand [naq_24].
Lemma napc24 : nar_24 = CErr 4 (PHandoff HZ) nast_24.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_24)). Qed.
Lemma naln24 : StartupHSMach.HSM.lin 1 naq_23 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae24 : CK 2977 nast_23 naq_23 = CK 2976 nast_24 naq_24.
Proof. pose proof napc24 as H0. unfold nar_24 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2976 2977 None nast_23 naq_23 nast_24 nahz naln24 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_23) with naq_24 in H. exact H. Qed.
Definition nar_25 : cres := CK 2976 nast_24 (StartupHSMach.HSM.cutl HZ 1 naq_24).
Local Strategy expand [nar_25].
Definition nast_25 : acs := StartupHSMach.HSM.hole_st nar_25 nast_24.
Local Strategy expand [nast_25].
Definition naq_25 : plan := StartupHSMach.HSM.rest 1 naq_24.
Local Strategy expand [naq_25].
Lemma napc25 : nar_25 = CErr 4 (PHandoff HZ) nast_25.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_25)). Qed.
Lemma naln25 : StartupHSMach.HSM.lin 1 naq_24 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae25 : CK 2976 nast_24 naq_24 = CK 2975 nast_25 naq_25.
Proof. pose proof napc25 as H0. unfold nar_25 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2975 2976 None nast_24 naq_24 nast_25 nahz naln25 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_24) with naq_25 in H. exact H. Qed.
Definition nar_26 : cres := CK 2975 nast_25 (StartupHSMach.HSM.cutl HZ 1 naq_25).
Local Strategy expand [nar_26].
Definition nast_26 : acs := StartupHSMach.HSM.hole_st nar_26 nast_25.
Local Strategy expand [nast_26].
Definition naq_26 : plan := StartupHSMach.HSM.rest 1 naq_25.
Local Strategy expand [naq_26].
Lemma napc26 : nar_26 = CErr 4 (PHandoff HZ) nast_26.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_26)). Qed.
Lemma naln26 : StartupHSMach.HSM.lin 1 naq_25 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae26 : CK 2975 nast_25 naq_25 = CK 2974 nast_26 naq_26.
Proof. pose proof napc26 as H0. unfold nar_26 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2974 2975 None nast_25 naq_25 nast_26 nahz naln26 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_25) with naq_26 in H. exact H. Qed.
Definition nar_27 : cres := CK 2974 nast_26 (StartupHSMach.HSM.cutl HZ 1 naq_26).
Local Strategy expand [nar_27].
Definition nast_27 : acs := StartupHSMach.HSM.hole_st nar_27 nast_26.
Local Strategy expand [nast_27].
Definition naq_27 : plan := StartupHSMach.HSM.rest 1 naq_26.
Local Strategy expand [naq_27].
Lemma napc27 : nar_27 = CErr 4 (PHandoff HZ) nast_27.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_27)). Qed.
Lemma naln27 : StartupHSMach.HSM.lin 1 naq_26 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae27 : CK 2974 nast_26 naq_26 = CK 2973 nast_27 naq_27.
Proof. pose proof napc27 as H0. unfold nar_27 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2973 2974 None nast_26 naq_26 nast_27 nahz naln27 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_26) with naq_27 in H. exact H. Qed.
Definition nar_28 : cres := CK 2973 nast_27 (StartupHSMach.HSM.cutl HZ 1 naq_27).
Local Strategy expand [nar_28].
Definition nast_28 : acs := StartupHSMach.HSM.hole_st nar_28 nast_27.
Local Strategy expand [nast_28].
Definition naq_28 : plan := StartupHSMach.HSM.rest 1 naq_27.
Local Strategy expand [naq_28].
Lemma napc28 : nar_28 = CErr 4 (PHandoff HZ) nast_28.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_28)). Qed.
Lemma naln28 : StartupHSMach.HSM.lin 1 naq_27 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae28 : CK 2973 nast_27 naq_27 = CK 2972 nast_28 naq_28.
Proof. pose proof napc28 as H0. unfold nar_28 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2972 2973 None nast_27 naq_27 nast_28 nahz naln28 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_27) with naq_28 in H. exact H. Qed.
Definition nacE_1 : expr := AsanStartupCertNAk.NAK.c2_e naq_28.
Local Strategy expand [nacE_1].
Definition nacM_1 : Z := AsanStartupCertNAk.NAK.c2_mid naq_28.
Local Strategy expand [nacM_1].
Definition nacer_1 : option (Z * Z) := erange (kn nast_28) nacE_1.
Local Strategy expand [nacer_1].
Definition nacqa_1 : plan := AsanStartupCertNAk.NAK.c2_k1 naq_28.
Local Strategy expand [nacqa_1].
Definition nacqb_1 : plan := AsanStartupCertNAk.NAK.c2_k2 naq_28.
Local Strategy expand [nacqb_1].
Definition nacsa_1 : acs := set_kn nast_28 (KRange nacE_1 (AsanStartupCertNCm.NCM.lo_of nacer_1) nacM_1 :: kn nast_28).
Local Strategy expand [nacsa_1].
Definition nacsb_1 : acs := set_kn nast_28 (KRange nacE_1 (nacM_1 + 1) (AsanStartupCertNCm.NCM.hi_of nacer_1) :: kn nast_28).
Local Strategy expand [nacsb_1].
Lemma nacq1 : naq_28 = PCase2 nacE_1 nacM_1 nacqa_1 nacqb_1.
Proof. vm_cast_no_check (@eq_refl plan naq_28). Qed.
Lemma nacr1 : erange (kn nast_28) nacE_1 = Some ((AsanStartupCertNCm.NCM.lo_of nacer_1), (AsanStartupCertNCm.NCM.hi_of nacer_1)).
Proof. vm_cast_no_check (@eq_refl (option (Z * Z)) nacer_1). Qed.
Lemma nacm1 : (Z.leb (AsanStartupCertNCm.NCM.lo_of nacer_1) nacM_1 && Z.ltb nacM_1 (AsanStartupCertNCm.NCM.hi_of nacer_1))%bool = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nack1_1 : kn_contra (kn (set_kn nast_28 (KRange nacE_1 (AsanStartupCertNCm.NCM.lo_of nacer_1) nacM_1 :: kn nast_28))) = false.
Proof. vm_cast_no_check (@eq_refl bool false). Qed.
Lemma nack2_1 : kn_contra (kn (set_kn nast_28 (KRange nacE_1 (nacM_1 + 1) (AsanStartupCertNCm.NCM.hi_of nacer_1) :: kn nast_28))) = false.
Proof. vm_cast_no_check (@eq_refl bool false). Qed.
Definition nar_29 : cres := CK 2971 nacsa_1 (StartupHSMach.HSM.cutl HZ 1 nacqa_1).
Local Strategy expand [nar_29].
Definition nast_29 : acs := StartupHSMach.HSM.hole_st nar_29 nacsa_1.
Local Strategy expand [nast_29].
Definition naq_29 : plan := StartupHSMach.HSM.rest 1 nacqa_1.
Local Strategy expand [naq_29].
Lemma napc29 : nar_29 = CErr 4 (PHandoff HZ) nast_29.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_29)). Qed.
Lemma naln29 : StartupHSMach.HSM.lin 1 nacqa_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae29 : CK 2971 nacsa_1 nacqa_1 = CK 2970 nast_29 naq_29.
Proof. pose proof napc29 as H0. unfold nar_29 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2970 2971 None nacsa_1 nacqa_1 nast_29 nahz naln29 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 nacqa_1) with naq_29 in H. exact H. Qed.
Definition nar_30 : cres := CK 2970 nast_29 (StartupHSMach.HSM.cutl HZ 1 naq_29).
Local Strategy expand [nar_30].
Definition nast_30 : acs := StartupHSMach.HSM.hole_st nar_30 nast_29.
Local Strategy expand [nast_30].
Definition naq_30 : plan := StartupHSMach.HSM.rest 1 naq_29.
Local Strategy expand [naq_30].
Lemma napc30 : nar_30 = CErr 4 (PHandoff HZ) nast_30.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_30)). Qed.
Lemma naln30 : StartupHSMach.HSM.lin 1 naq_29 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae30 : CK 2970 nast_29 naq_29 = CK 2969 nast_30 naq_30.
Proof. pose proof napc30 as H0. unfold nar_30 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2969 2970 None nast_29 naq_29 nast_30 nahz naln30 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_29) with naq_30 in H. exact H. Qed.
Definition nar_31 : cres := CK 2969 nast_30 (StartupHSMach.HSM.cutl HZ 1 naq_30).
Local Strategy expand [nar_31].
Definition nast_31 : acs := StartupHSMach.HSM.hole_st nar_31 nast_30.
Local Strategy expand [nast_31].
Definition naq_31 : plan := StartupHSMach.HSM.rest 1 naq_30.
Local Strategy expand [naq_31].
Lemma napc31 : nar_31 = CErr 4 (PHandoff HZ) nast_31.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_31)). Qed.
Lemma naln31 : StartupHSMach.HSM.lin 1 naq_30 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae31 : CK 2969 nast_30 naq_30 = CK 2968 nast_31 naq_31.
Proof. pose proof napc31 as H0. unfold nar_31 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2968 2969 None nast_30 naq_30 nast_31 nahz naln31 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_30) with naq_31 in H. exact H. Qed.
Definition nar_32 : cres := CK 2968 nast_31 (StartupHSMach.HSM.cutl HZ 1 naq_31).
Local Strategy expand [nar_32].
Definition nast_32 : acs := StartupHSMach.HSM.hole_st nar_32 nast_31.
Local Strategy expand [nast_32].
Definition naq_32 : plan := StartupHSMach.HSM.rest 1 naq_31.
Local Strategy expand [naq_32].
Lemma napc32 : nar_32 = CErr 4 (PHandoff HZ) nast_32.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_32)). Qed.
Lemma naln32 : StartupHSMach.HSM.lin 1 naq_31 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae32 : CK 2968 nast_31 naq_31 = CK 2967 nast_32 naq_32.
Proof. pose proof napc32 as H0. unfold nar_32 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2967 2968 None nast_31 naq_31 nast_32 nahz naln32 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_31) with naq_32 in H. exact H. Qed.
Definition nar_33 : cres := CK 2967 nast_32 (StartupHSMach.HSM.cutl HZ 1 naq_32).
Local Strategy expand [nar_33].
Definition nast_33 : acs := StartupHSMach.HSM.hole_st nar_33 nast_32.
Local Strategy expand [nast_33].
Definition naq_33 : plan := StartupHSMach.HSM.rest 1 naq_32.
Local Strategy expand [naq_33].
Lemma napc33 : nar_33 = CErr 4 (PHandoff HZ) nast_33.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_33)). Qed.
Lemma naln33 : StartupHSMach.HSM.lin 1 naq_32 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae33 : CK 2967 nast_32 naq_32 = CK 2966 nast_33 naq_33.
Proof. pose proof napc33 as H0. unfold nar_33 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2966 2967 None nast_32 naq_32 nast_33 nahz naln33 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_32) with naq_33 in H. exact H. Qed.
Definition nar_34 : cres := CK 2966 nast_33 (StartupHSMach.HSM.cutl HZ 1 naq_33).
Local Strategy expand [nar_34].
Definition nast_34 : acs := StartupHSMach.HSM.hole_st nar_34 nast_33.
Local Strategy expand [nast_34].
Definition naq_34 : plan := StartupHSMach.HSM.rest 1 naq_33.
Local Strategy expand [naq_34].
Lemma napc34 : nar_34 = CErr 4 (PHandoff HZ) nast_34.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_34)). Qed.
Lemma naln34 : StartupHSMach.HSM.lin 1 naq_33 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae34 : CK 2966 nast_33 naq_33 = CK 2965 nast_34 naq_34.
Proof. pose proof napc34 as H0. unfold nar_34 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2965 2966 None nast_33 naq_33 nast_34 nahz naln34 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_33) with naq_34 in H. exact H. Qed.
Definition nar_35 : cres := CK 2965 nast_34 (StartupHSMach.HSM.cutl HZ 1 naq_34).
Local Strategy expand [nar_35].
Definition nast_35 : acs := StartupHSMach.HSM.hole_st nar_35 nast_34.
Local Strategy expand [nast_35].
Definition naq_35 : plan := StartupHSMach.HSM.rest 1 naq_34.
Local Strategy expand [naq_35].
Lemma napc35 : nar_35 = CErr 4 (PHandoff HZ) nast_35.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_35)). Qed.
Lemma naln35 : StartupHSMach.HSM.lin 1 naq_34 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae35 : CK 2965 nast_34 naq_34 = CK 2964 nast_35 naq_35.
Proof. pose proof napc35 as H0. unfold nar_35 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2964 2965 None nast_34 naq_34 nast_35 nahz naln35 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_34) with naq_35 in H. exact H. Qed.
Definition nar_36 : cres := CK 2964 nast_35 (StartupHSMach.HSM.cutl HZ 1 naq_35).
Local Strategy expand [nar_36].
Definition nast_36 : acs := StartupHSMach.HSM.hole_st nar_36 nast_35.
Local Strategy expand [nast_36].
Definition naq_36 : plan := StartupHSMach.HSM.rest 1 naq_35.
Local Strategy expand [naq_36].
Lemma napc36 : nar_36 = CErr 4 (PHandoff HZ) nast_36.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_36)). Qed.
Lemma naln36 : StartupHSMach.HSM.lin 1 naq_35 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae36 : CK 2964 nast_35 naq_35 = CK 2963 nast_36 naq_36.
Proof. pose proof napc36 as H0. unfold nar_36 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2963 2964 None nast_35 naq_35 nast_36 nahz naln36 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_35) with naq_36 in H. exact H. Qed.
Definition nar_37 : cres := CK 2963 nast_36 (StartupHSMach.HSM.cutl HZ 1 naq_36).
Local Strategy expand [nar_37].
Definition nast_37 : acs := StartupHSMach.HSM.hole_st nar_37 nast_36.
Local Strategy expand [nast_37].
Definition naq_37 : plan := StartupHSMach.HSM.rest 1 naq_36.
Local Strategy expand [naq_37].
Lemma napc37 : nar_37 = CErr 4 (PHandoff HZ) nast_37.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_37)). Qed.
Lemma naln37 : StartupHSMach.HSM.lin 1 naq_36 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae37 : CK 2963 nast_36 naq_36 = CK 2962 nast_37 naq_37.
Proof. pose proof napc37 as H0. unfold nar_37 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2962 2963 None nast_36 naq_36 nast_37 nahz naln37 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_36) with naq_37 in H. exact H. Qed.
Definition nar_38 : cres := CK 2962 nast_37 (StartupHSMach.HSM.cutl HZ 1 naq_37).
Local Strategy expand [nar_38].
Definition nast_38 : acs := StartupHSMach.HSM.hole_st nar_38 nast_37.
Local Strategy expand [nast_38].
Definition naq_38 : plan := StartupHSMach.HSM.rest 1 naq_37.
Local Strategy expand [naq_38].
Lemma napc38 : nar_38 = CErr 4 (PHandoff HZ) nast_38.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_38)). Qed.
Lemma naln38 : StartupHSMach.HSM.lin 1 naq_37 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae38 : CK 2962 nast_37 naq_37 = CK 2961 nast_38 naq_38.
Proof. pose proof napc38 as H0. unfold nar_38 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2961 2962 None nast_37 naq_37 nast_38 nahz naln38 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_37) with naq_38 in H. exact H. Qed.
Definition nar_39 : cres := CK 2961 nast_38 (StartupHSMach.HSM.cutl HZ 1 naq_38).
Local Strategy expand [nar_39].
Definition nast_39 : acs := StartupHSMach.HSM.hole_st nar_39 nast_38.
Local Strategy expand [nast_39].
Definition naq_39 : plan := StartupHSMach.HSM.rest 1 naq_38.
Local Strategy expand [naq_39].
Lemma napc39 : nar_39 = CErr 4 (PHandoff HZ) nast_39.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_39)). Qed.
Lemma naln39 : StartupHSMach.HSM.lin 1 naq_38 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae39 : CK 2961 nast_38 naq_38 = CK 2960 nast_39 naq_39.
Proof. pose proof napc39 as H0. unfold nar_39 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2960 2961 None nast_38 naq_38 nast_39 nahz naln39 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_38) with naq_39 in H. exact H. Qed.
Definition nar_40 : cres := CK 2960 nast_39 (StartupHSMach.HSM.cutl HZ 1 naq_39).
Local Strategy expand [nar_40].
Definition nast_40 : acs := StartupHSMach.HSM.hole_st nar_40 nast_39.
Local Strategy expand [nast_40].
Definition naq_40 : plan := StartupHSMach.HSM.rest 1 naq_39.
Local Strategy expand [naq_40].
Lemma napc40 : nar_40 = CErr 4 (PHandoff HZ) nast_40.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_40)). Qed.
Lemma naln40 : StartupHSMach.HSM.lin 1 naq_39 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae40 : CK 2960 nast_39 naq_39 = CK 2959 nast_40 naq_40.
Proof. pose proof napc40 as H0. unfold nar_40 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2959 2960 None nast_39 naq_39 nast_40 nahz naln40 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_39) with naq_40 in H. exact H. Qed.
Definition nabc_41 := StartupHSRunCut.RCUT.rcut_bc nast_40.
Local Strategy expand [nabc_41].
Definition nakx_41 := StartupHSRunCut.RCUT.rcut_kx nast_40.
Local Strategy expand [nakx_41].
Definition nal_41_1 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_41 nakx_41 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_40 ++ STOPS BOTH) 150 (StartupHSRunCut.RCUT.rcut_start nast_40).
Local Strategy expand [nal_41_1].
Lemma naw41_1 : AsanStartupCertNCm.NCM.warm_rcl nal_41_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_41_2 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_41 nakx_41 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_40 ++ STOPS BOTH) 150 nal_41_1.
Local Strategy expand [nal_41_2].
Lemma naw41_2 : AsanStartupCertNCm.NCM.warm_rcl nal_41_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_41_3 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_41 nakx_41 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_40 ++ STOPS BOTH) 150 nal_41_2.
Local Strategy expand [nal_41_3].
Lemma naw41_3 : AsanStartupCertNCm.NCM.warm_rcl nal_41_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_41_4 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_41 nakx_41 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_40 ++ STOPS BOTH) 150 nal_41_3.
Local Strategy expand [nal_41_4].
Lemma naw41_4 : AsanStartupCertNCm.NCM.warm_rcl nal_41_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nafs_41 : sym_state := StartupHSRunCut.RCUT.rcut_fin ASEGS nabc_41 nakx_41 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_40 ++ STOPS BOTH) (BF - (150 + (150 + (150 + (150))))%nat) nal_41_4.
Local Strategy expand [nafs_41].
Lemma nawf41 : StartupHSMach.HSM.warm_ss nafs_41 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nalg_41 : list sentry := StartupHSMach.HSM.cl_log nafs_41.
Local Strategy expand [nalg_41].
Lemma nawg41 : StartupHSMach.HSM.warm_list nalg_41 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_41_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [naxc_41_8].
Definition naxc_41_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_41 (StartupHSMach.HSM.win nalg_41 7 8 (length nalg_41)) naxc_41_8.
Local Strategy expand [naxc_41_7].
Lemma nawx41_7 : StartupHSMach.HSM.warm_pair naxc_41_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_41_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_41 (StartupHSMach.HSM.win nalg_41 6 8 (length nalg_41)) naxc_41_7.
Local Strategy expand [naxc_41_6].
Lemma nawx41_6 : StartupHSMach.HSM.warm_pair naxc_41_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_41_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_41 (StartupHSMach.HSM.win nalg_41 5 8 (length nalg_41)) naxc_41_6.
Local Strategy expand [naxc_41_5].
Lemma nawx41_5 : StartupHSMach.HSM.warm_pair naxc_41_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_41_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_41 (StartupHSMach.HSM.win nalg_41 4 8 (length nalg_41)) naxc_41_5.
Local Strategy expand [naxc_41_4].
Lemma nawx41_4 : StartupHSMach.HSM.warm_pair naxc_41_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_41_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_41 (StartupHSMach.HSM.win nalg_41 3 8 (length nalg_41)) naxc_41_4.
Local Strategy expand [naxc_41_3].
Lemma nawx41_3 : StartupHSMach.HSM.warm_pair naxc_41_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_41_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_41 (StartupHSMach.HSM.win nalg_41 2 8 (length nalg_41)) naxc_41_3.
Local Strategy expand [naxc_41_2].
Lemma nawx41_2 : StartupHSMach.HSM.warm_pair naxc_41_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_41_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_41 (StartupHSMach.HSM.win nalg_41 1 8 (length nalg_41)) naxc_41_2.
Local Strategy expand [naxc_41_1].
Lemma nawx41_1 : StartupHSMach.HSM.warm_pair naxc_41_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_41_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_41 (StartupHSMach.HSM.win nalg_41 0 8 (length nalg_41)) naxc_41_1.
Local Strategy expand [naxc_41_0].
Lemma nawx41_0 : StartupHSMach.HSM.warm_pair naxc_41_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma naxE41 : AxSymExec3B.AX2B.mk_stxs nabc_41 nalg_41 AxSymExec3B.AX2B.nt_empty = naxc_41_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win nabc_41 nalg_41 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition nasc_41 := StartupHSMach.HSM.cl_scan nabc_41 nafs_41 naxc_41_0.
Local Strategy expand [nasc_41].
Lemma naws41 : StartupHSMach.HSM.warm_pair nasc_41 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nagl_41 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd nasc_41)) (fst naxc_41_0).
Local Strategy expand [nagl_41].
Lemma nawl41 : AsanStartupCertN2k.N2K.warm_pt nagl_41 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_41_0 : list kentry := AxSymExec3B.AX2B.entriesG nabc_41 (fst naxc_41_0) nagl_41 (StartupHSMach.HSM.win (s_know nafs_41) 0 4 (length (s_know nafs_41))) (StartupHSMach.HSM.win (fst (fst nasc_41)) 0 4 (length (s_know nafs_41))).
Local Strategy expand [naen_41_0].
Lemma nawe41_0 : StartupHSMach.HSM.warm_list naen_41_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_41_1 : list kentry := AxSymExec3B.AX2B.entriesG nabc_41 (fst naxc_41_0) nagl_41 (StartupHSMach.HSM.win (s_know nafs_41) 1 4 (length (s_know nafs_41))) (StartupHSMach.HSM.win (fst (fst nasc_41)) 1 4 (length (s_know nafs_41))).
Local Strategy expand [naen_41_1].
Lemma nawe41_1 : StartupHSMach.HSM.warm_list naen_41_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_41_2 : list kentry := AxSymExec3B.AX2B.entriesG nabc_41 (fst naxc_41_0) nagl_41 (StartupHSMach.HSM.win (s_know nafs_41) 2 4 (length (s_know nafs_41))) (StartupHSMach.HSM.win (fst (fst nasc_41)) 2 4 (length (s_know nafs_41))).
Local Strategy expand [naen_41_2].
Lemma nawe41_2 : StartupHSMach.HSM.warm_list naen_41_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_41_3 : list kentry := AxSymExec3B.AX2B.entriesG nabc_41 (fst naxc_41_0) nagl_41 (StartupHSMach.HSM.win (s_know nafs_41) 3 4 (length (s_know nafs_41))) (StartupHSMach.HSM.win (fst (fst nasc_41)) 3 4 (length (s_know nafs_41))).
Local Strategy expand [naen_41_3].
Lemma nawe41_3 : StartupHSMach.HSM.warm_list naen_41_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_41 : list kentry := concat [naen_41_0; naen_41_1; naen_41_2; naen_41_3].
Local Strategy expand [naen_41].
Lemma naeE41 : AxSymExec3B.AX2B.entriesG nabc_41 (fst naxc_41_0) nagl_41 (s_know nafs_41) (fst (fst nasc_41)) = naen_41.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win nabc_41 (fst naxc_41_0) nagl_41 (s_know nafs_41) (fst (fst nasc_41)) 4 eq_refl). reflexivity. Qed.
Definition nast_41 : acs := StartupHSMach.HSM.cl_mk 207 nast_40 nafs_41 (StartupHSMach.HSM.cl_kn nafs_41 nalg_41 (StartupHSMach.HSM.cl_sp nabc_41 naxc_41_0) naen_41).
Local Strategy expand [nast_41].
Lemma nawa41 : StartupHSMach.HSM.warm_acs nast_41 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naq_41 : plan := StartupHSMach.HSM.rest 1 naq_40.
Local Strategy expand [naq_41].
Lemma nagE41 : StartupHSMach.HSM.cl_log nafs_41 = nalg_41.
Proof. exact eq_refl. Qed.
Lemma naxF41 : StartupHSMach.HSM.cl_stx nabc_41 nalg_41 = naxc_41_0.
Proof. exact naxE41. Qed.
Lemma nasE41 : StartupHSMach.HSM.cl_scan nabc_41 nafs_41 naxc_41_0 = nasc_41.
Proof. exact eq_refl. Qed.
Lemma nalE41 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd nasc_41)) (fst naxc_41_0) = nagl_41.
Proof. exact eq_refl. Qed.
Lemma naeF41 : StartupHSMach.HSM.cl_en nabc_41 nafs_41 naxc_41_0 (StartupHSMach.HSM.cl_scan nabc_41 nafs_41 naxc_41_0) = naen_41.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite nasE41. rewrite nalE41. exact naeE41. Qed.
Lemma nacc41 : StartupHSRunCut.RCUT.rcut_close 207 nabc_41 nast_40 nafs_41 = Some nast_41.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts 207 nabc_41 nast_40 nafs_41). rewrite nagE41. rewrite naxF41. rewrite naeF41. exact eq_refl. Qed.
Lemma nara41 : StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_41 nakx_41 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_40 ++ STOPS BOTH) (150 + (150 + (150 + (150))))%nat (StartupHSRunCut.RCUT.rcut_start nast_40) = nal_41_4.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_41_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_41_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_41_3; reflexivity|]. unfold nal_41_4; reflexivity. Qed.
Lemma nabk41 : StartupHSRunCut.RCUT.rcut_bc nast_40 = nabc_41.
Proof. unfold nabc_41. reflexivity. Qed.
Lemma nakk41 : StartupHSRunCut.RCUT.rcut_kx nast_40 = nakx_41.
Proof. unfold nakx_41. reflexivity. Qed.
Lemma naqr41 : naq_40 = PRun (AsanStartupCertNCm.NCM.pr_stops naq_40) (AsanStartupCertNCm.NCM.pr_k naq_40).
Proof. vm_cast_no_check (@eq_refl plan naq_40). Qed.
Lemma nafk41 : fresh_ok 207 nast_40 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nalq41 : Nat.leb (150 + (150 + (150 + (150))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae41 : CK 2959 nast_40 naq_40 = CK 2958 nast_41 naq_41.
Proof. pose proof nacc41 as H0. unfold nafs_41 in H0. refine (eq_trans (f_equal (fun p => CK 2959 nast_40 p) naqr41) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2958 nast_40 (AsanStartupCertNCm.NCM.pr_stops naq_40) (AsanStartupCertNCm.NCM.pr_k naq_40) (150 + (150 + (150 + (150))))%nat nabc_41 nakx_41 nal_41_4 nast_41 nabk41 nakk41 nafk41 nalq41 nara41 H0) as H. change (AsanStartupCertNCm.NCM.pr_k naq_40) with naq_41 in H. exact H. Qed.
Definition nar_42 : cres := CK 2958 nast_41 (StartupHSMach.HSM.cutl HZ 1 naq_41).
Local Strategy expand [nar_42].
Definition nast_42 : acs := StartupHSMach.HSM.hole_st nar_42 nast_41.
Local Strategy expand [nast_42].
Definition naq_42 : plan := StartupHSMach.HSM.rest 1 naq_41.
Local Strategy expand [naq_42].
Lemma napc42 : nar_42 = CErr 4 (PHandoff HZ) nast_42.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_42)). Qed.
Lemma naln42 : StartupHSMach.HSM.lin 1 naq_41 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae42 : CK 2958 nast_41 naq_41 = CK 2957 nast_42 naq_42.
Proof. pose proof napc42 as H0. unfold nar_42 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2957 2958 None nast_41 naq_41 nast_42 nahz naln42 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_41) with naq_42 in H. exact H. Qed.
Definition nar_43 : cres := CK 2957 nast_42 (StartupHSMach.HSM.cutl HZ 1 naq_42).
Local Strategy expand [nar_43].
Definition nast_43 : acs := StartupHSMach.HSM.hole_st nar_43 nast_42.
Local Strategy expand [nast_43].
Definition naq_43 : plan := StartupHSMach.HSM.rest 1 naq_42.
Local Strategy expand [naq_43].
Lemma napc43 : nar_43 = CErr 4 (PHandoff HZ) nast_43.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_43)). Qed.
Lemma naln43 : StartupHSMach.HSM.lin 1 naq_42 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae43 : CK 2957 nast_42 naq_42 = CK 2956 nast_43 naq_43.
Proof. pose proof napc43 as H0. unfold nar_43 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2956 2957 None nast_42 naq_42 nast_43 nahz naln43 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_42) with naq_43 in H. exact H. Qed.
Definition nar_44 : cres := CK 2956 nast_43 (StartupHSMach.HSM.cutl HZ 1 naq_43).
Local Strategy expand [nar_44].
Definition nast_44 : acs := StartupHSMach.HSM.hole_st nar_44 nast_43.
Local Strategy expand [nast_44].
Definition naq_44 : plan := StartupHSMach.HSM.rest 1 naq_43.
Local Strategy expand [naq_44].
Lemma napc44 : nar_44 = CErr 4 (PHandoff HZ) nast_44.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_44)). Qed.
Lemma naln44 : StartupHSMach.HSM.lin 1 naq_43 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae44 : CK 2956 nast_43 naq_43 = CK 2955 nast_44 naq_44.
Proof. pose proof napc44 as H0. unfold nar_44 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2955 2956 None nast_43 naq_43 nast_44 nahz naln44 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_43) with naq_44 in H. exact H. Qed.
Definition naW_45 : nat := 25.
Definition nabc_45 := StartupHSRunCut.RCUT.rcut_bc nast_44.
Local Strategy expand [nabc_45].
Definition nakx_45 := StartupHSRunCut.RCUT.rcut_kx nast_44.
Local Strategy expand [nakx_45].
Definition nal_45_1 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_45 nakx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_44 ++ STOPS BOTH) naW_45 (StartupHSRunCut.RCUT.rcut_start nast_44).
Local Strategy expand [nal_45_1].
Lemma naw45_1 : AsanStartupCertNCm.NCM.warm_rcl nal_45_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_45_2 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_45 nakx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_44 ++ STOPS BOTH) naW_45 nal_45_1.
Local Strategy expand [nal_45_2].
Lemma naw45_2 : AsanStartupCertNCm.NCM.warm_rcl nal_45_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_45_3 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_45 nakx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_44 ++ STOPS BOTH) naW_45 nal_45_2.
Local Strategy expand [nal_45_3].
Lemma naw45_3 : AsanStartupCertNCm.NCM.warm_rcl nal_45_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_45_4 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_45 nakx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_44 ++ STOPS BOTH) naW_45 nal_45_3.
Local Strategy expand [nal_45_4].
Lemma naw45_4 : AsanStartupCertNCm.NCM.warm_rcl nal_45_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_45_5 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_45 nakx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_44 ++ STOPS BOTH) naW_45 nal_45_4.
Local Strategy expand [nal_45_5].
Lemma naw45_5 : AsanStartupCertNCm.NCM.warm_rcl nal_45_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_45_6 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_45 nakx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_44 ++ STOPS BOTH) naW_45 nal_45_5.
Local Strategy expand [nal_45_6].
Lemma naw45_6 : AsanStartupCertNCm.NCM.warm_rcl nal_45_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_45_7 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_45 nakx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_44 ++ STOPS BOTH) naW_45 nal_45_6.
Local Strategy expand [nal_45_7].
Lemma naw45_7 : AsanStartupCertNCm.NCM.warm_rcl nal_45_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_45_8 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_45 nakx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_44 ++ STOPS BOTH) naW_45 nal_45_7.
Local Strategy expand [nal_45_8].
Lemma naw45_8 : AsanStartupCertNCm.NCM.warm_rcl nal_45_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_45_9 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_45 nakx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_44 ++ STOPS BOTH) naW_45 nal_45_8.
Local Strategy expand [nal_45_9].
Lemma naw45_9 : AsanStartupCertNCm.NCM.warm_rcl nal_45_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_45_10 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_45 nakx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_44 ++ STOPS BOTH) naW_45 nal_45_9.
Local Strategy expand [nal_45_10].
Lemma naw45_10 : AsanStartupCertNCm.NCM.warm_rcl nal_45_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_45_11 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_45 nakx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_44 ++ STOPS BOTH) naW_45 nal_45_10.
Local Strategy expand [nal_45_11].
Lemma naw45_11 : AsanStartupCertNCm.NCM.warm_rcl nal_45_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_45_12 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_45 nakx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_44 ++ STOPS BOTH) naW_45 nal_45_11.
Local Strategy expand [nal_45_12].
Lemma naw45_12 : AsanStartupCertNCm.NCM.warm_rcl nal_45_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_45_13 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_45 nakx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_44 ++ STOPS BOTH) naW_45 nal_45_12.
Local Strategy expand [nal_45_13].
Lemma naw45_13 : AsanStartupCertNCm.NCM.warm_rcl nal_45_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_45_14 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_45 nakx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_44 ++ STOPS BOTH) naW_45 nal_45_13.
Local Strategy expand [nal_45_14].
Lemma naw45_14 : AsanStartupCertNCm.NCM.warm_rcl nal_45_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_45_15 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_45 nakx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_44 ++ STOPS BOTH) naW_45 nal_45_14.
Local Strategy expand [nal_45_15].
Lemma naw45_15 : AsanStartupCertNCm.NCM.warm_rcl nal_45_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_45_16 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_45 nakx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_44 ++ STOPS BOTH) naW_45 nal_45_15.
Local Strategy expand [nal_45_16].
Lemma naw45_16 : AsanStartupCertNCm.NCM.warm_rcl nal_45_16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_45_17 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_45 nakx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_44 ++ STOPS BOTH) naW_45 nal_45_16.
Local Strategy expand [nal_45_17].
Lemma naw45_17 : AsanStartupCertNCm.NCM.warm_rcl nal_45_17 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_45_18 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_45 nakx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_44 ++ STOPS BOTH) naW_45 nal_45_17.
Local Strategy expand [nal_45_18].
Lemma naw45_18 : AsanStartupCertNCm.NCM.warm_rcl nal_45_18 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_45_19 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_45 nakx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_44 ++ STOPS BOTH) naW_45 nal_45_18.
Local Strategy expand [nal_45_19].
Lemma naw45_19 : AsanStartupCertNCm.NCM.warm_rcl nal_45_19 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_45_20 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_45 nakx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_44 ++ STOPS BOTH) naW_45 nal_45_19.
Local Strategy expand [nal_45_20].
Lemma naw45_20 : AsanStartupCertNCm.NCM.warm_rcl nal_45_20 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_45_21 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_45 nakx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_44 ++ STOPS BOTH) naW_45 nal_45_20.
Local Strategy expand [nal_45_21].
Lemma naw45_21 : AsanStartupCertNCm.NCM.warm_rcl nal_45_21 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_45_22 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_45 nakx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_44 ++ STOPS BOTH) naW_45 nal_45_21.
Local Strategy expand [nal_45_22].
Lemma naw45_22 : AsanStartupCertNCm.NCM.warm_rcl nal_45_22 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_45_23 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_45 nakx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_44 ++ STOPS BOTH) naW_45 nal_45_22.
Local Strategy expand [nal_45_23].
Lemma naw45_23 : AsanStartupCertNCm.NCM.warm_rcl nal_45_23 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_45_24 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_45 nakx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_44 ++ STOPS BOTH) naW_45 nal_45_23.
Local Strategy expand [nal_45_24].
Lemma naw45_24 : AsanStartupCertNCm.NCM.warm_rcl nal_45_24 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nafs_45 : sym_state := StartupHSRunCut.RCUT.rcut_fin ASEGS nabc_45 nakx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_44 ++ STOPS BOTH) (BF - (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45))))))))))))))))))))))))%nat) nal_45_24.
Local Strategy expand [nafs_45].
Lemma nawf45 : StartupHSMach.HSM.warm_ss nafs_45 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nalg_45 : list sentry := StartupHSMach.HSM.cl_log nafs_45.
Local Strategy expand [nalg_45].
Lemma nawg45 : StartupHSMach.HSM.warm_list nalg_45 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_45_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [naxc_45_8].
Definition naxc_45_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_45 (StartupHSMach.HSM.win nalg_45 7 8 (length nalg_45)) naxc_45_8.
Local Strategy expand [naxc_45_7].
Lemma nawx45_7 : StartupHSMach.HSM.warm_pair naxc_45_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_45_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_45 (StartupHSMach.HSM.win nalg_45 6 8 (length nalg_45)) naxc_45_7.
Local Strategy expand [naxc_45_6].
Lemma nawx45_6 : StartupHSMach.HSM.warm_pair naxc_45_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_45_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_45 (StartupHSMach.HSM.win nalg_45 5 8 (length nalg_45)) naxc_45_6.
Local Strategy expand [naxc_45_5].
Lemma nawx45_5 : StartupHSMach.HSM.warm_pair naxc_45_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_45_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_45 (StartupHSMach.HSM.win nalg_45 4 8 (length nalg_45)) naxc_45_5.
Local Strategy expand [naxc_45_4].
Lemma nawx45_4 : StartupHSMach.HSM.warm_pair naxc_45_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_45_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_45 (StartupHSMach.HSM.win nalg_45 3 8 (length nalg_45)) naxc_45_4.
Local Strategy expand [naxc_45_3].
Lemma nawx45_3 : StartupHSMach.HSM.warm_pair naxc_45_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_45_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_45 (StartupHSMach.HSM.win nalg_45 2 8 (length nalg_45)) naxc_45_3.
Local Strategy expand [naxc_45_2].
Lemma nawx45_2 : StartupHSMach.HSM.warm_pair naxc_45_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_45_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_45 (StartupHSMach.HSM.win nalg_45 1 8 (length nalg_45)) naxc_45_2.
Local Strategy expand [naxc_45_1].
Lemma nawx45_1 : StartupHSMach.HSM.warm_pair naxc_45_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_45_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_45 (StartupHSMach.HSM.win nalg_45 0 8 (length nalg_45)) naxc_45_1.
Local Strategy expand [naxc_45_0].
Lemma nawx45_0 : StartupHSMach.HSM.warm_pair naxc_45_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma naxE45 : AxSymExec3B.AX2B.mk_stxs nabc_45 nalg_45 AxSymExec3B.AX2B.nt_empty = naxc_45_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win nabc_45 nalg_45 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition nasc_45 := StartupHSMach.HSM.cl_scan nabc_45 nafs_45 naxc_45_0.
Local Strategy expand [nasc_45].
Lemma naws45 : StartupHSMach.HSM.warm_pair nasc_45 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nagl_45 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd nasc_45)) (fst naxc_45_0).
Local Strategy expand [nagl_45].
Lemma nawl45 : AsanStartupCertN2k.N2K.warm_pt nagl_45 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_45_0 : list kentry := AxSymExec3B.AX2B.entriesG nabc_45 (fst naxc_45_0) nagl_45 (StartupHSMach.HSM.win (s_know nafs_45) 0 4 (length (s_know nafs_45))) (StartupHSMach.HSM.win (fst (fst nasc_45)) 0 4 (length (s_know nafs_45))).
Local Strategy expand [naen_45_0].
Lemma nawe45_0 : StartupHSMach.HSM.warm_list naen_45_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_45_1 : list kentry := AxSymExec3B.AX2B.entriesG nabc_45 (fst naxc_45_0) nagl_45 (StartupHSMach.HSM.win (s_know nafs_45) 1 4 (length (s_know nafs_45))) (StartupHSMach.HSM.win (fst (fst nasc_45)) 1 4 (length (s_know nafs_45))).
Local Strategy expand [naen_45_1].
Lemma nawe45_1 : StartupHSMach.HSM.warm_list naen_45_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_45_2 : list kentry := AxSymExec3B.AX2B.entriesG nabc_45 (fst naxc_45_0) nagl_45 (StartupHSMach.HSM.win (s_know nafs_45) 2 4 (length (s_know nafs_45))) (StartupHSMach.HSM.win (fst (fst nasc_45)) 2 4 (length (s_know nafs_45))).
Local Strategy expand [naen_45_2].
Lemma nawe45_2 : StartupHSMach.HSM.warm_list naen_45_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_45_3 : list kentry := AxSymExec3B.AX2B.entriesG nabc_45 (fst naxc_45_0) nagl_45 (StartupHSMach.HSM.win (s_know nafs_45) 3 4 (length (s_know nafs_45))) (StartupHSMach.HSM.win (fst (fst nasc_45)) 3 4 (length (s_know nafs_45))).
Local Strategy expand [naen_45_3].
Lemma nawe45_3 : StartupHSMach.HSM.warm_list naen_45_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_45 : list kentry := concat [naen_45_0; naen_45_1; naen_45_2; naen_45_3].
Local Strategy expand [naen_45].
Lemma naeE45 : AxSymExec3B.AX2B.entriesG nabc_45 (fst naxc_45_0) nagl_45 (s_know nafs_45) (fst (fst nasc_45)) = naen_45.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win nabc_45 (fst naxc_45_0) nagl_45 (s_know nafs_45) (fst (fst nasc_45)) 4 eq_refl). reflexivity. Qed.
Definition nast_45 : acs := StartupHSMach.HSM.cl_mk 207 nast_44 nafs_45 (StartupHSMach.HSM.cl_kn nafs_45 nalg_45 (StartupHSMach.HSM.cl_sp nabc_45 naxc_45_0) naen_45).
Local Strategy expand [nast_45].
Lemma nawa45 : StartupHSMach.HSM.warm_acs nast_45 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naq_45 : plan := StartupHSMach.HSM.rest 1 naq_44.
Local Strategy expand [naq_45].
Lemma nagE45 : StartupHSMach.HSM.cl_log nafs_45 = nalg_45.
Proof. exact eq_refl. Qed.
Lemma naxF45 : StartupHSMach.HSM.cl_stx nabc_45 nalg_45 = naxc_45_0.
Proof. exact naxE45. Qed.
Lemma nasE45 : StartupHSMach.HSM.cl_scan nabc_45 nafs_45 naxc_45_0 = nasc_45.
Proof. exact eq_refl. Qed.
Lemma nalE45 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd nasc_45)) (fst naxc_45_0) = nagl_45.
Proof. exact eq_refl. Qed.
Lemma naeF45 : StartupHSMach.HSM.cl_en nabc_45 nafs_45 naxc_45_0 (StartupHSMach.HSM.cl_scan nabc_45 nafs_45 naxc_45_0) = naen_45.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite nasE45. rewrite nalE45. exact naeE45. Qed.
Lemma nacc45 : StartupHSRunCut.RCUT.rcut_close 207 nabc_45 nast_44 nafs_45 = Some nast_45.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts 207 nabc_45 nast_44 nafs_45). rewrite nagE45. rewrite naxF45. rewrite naeF45. exact eq_refl. Qed.
Lemma nara45 : StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_45 nakx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_44 ++ STOPS BOTH) (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45))))))))))))))))))))))))%nat (StartupHSRunCut.RCUT.rcut_start nast_44) = nal_45_24.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_45_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_45_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_45_3; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_45_4; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_45_5; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_45_6; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_45_7; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_45_8; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_45_9; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_45_10; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_45_11; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_45_12; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_45_13; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_45_14; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_45_15; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_45_16; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_45_17; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_45_18; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_45_19; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_45_20; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_45_21; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_45_22; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_45_23; reflexivity|]. unfold nal_45_24; reflexivity. Qed.
Lemma nabk45 : StartupHSRunCut.RCUT.rcut_bc nast_44 = nabc_45.
Proof. unfold nabc_45. reflexivity. Qed.
Lemma nakk45 : StartupHSRunCut.RCUT.rcut_kx nast_44 = nakx_45.
Proof. unfold nakx_45. reflexivity. Qed.
Lemma naqr45 : naq_44 = PRun (AsanStartupCertNCm.NCM.pr_stops naq_44) (AsanStartupCertNCm.NCM.pr_k naq_44).
Proof. vm_cast_no_check (@eq_refl plan naq_44). Qed.
Lemma nafk45 : fresh_ok 207 nast_44 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nalq45 : Nat.leb (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45))))))))))))))))))))))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae45 : CK 2955 nast_44 naq_44 = CK 2954 nast_45 naq_45.
Proof. pose proof nacc45 as H0. unfold nafs_45 in H0. refine (eq_trans (f_equal (fun p => CK 2955 nast_44 p) naqr45) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2954 nast_44 (AsanStartupCertNCm.NCM.pr_stops naq_44) (AsanStartupCertNCm.NCM.pr_k naq_44) (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45 + (naW_45))))))))))))))))))))))))%nat nabc_45 nakx_45 nal_45_24 nast_45 nabk45 nakk45 nafk45 nalq45 nara45 H0) as H. change (AsanStartupCertNCm.NCM.pr_k naq_44) with naq_45 in H. exact H. Qed.
Definition nar_46 : cres := CK 2954 nast_45 (StartupHSMach.HSM.cutl HZ 1 naq_45).
Local Strategy expand [nar_46].
Definition nast_46 : acs := StartupHSMach.HSM.hole_st nar_46 nast_45.
Local Strategy expand [nast_46].
Definition naq_46 : plan := StartupHSMach.HSM.rest 1 naq_45.
Local Strategy expand [naq_46].
Lemma napc46 : nar_46 = CErr 4 (PHandoff HZ) nast_46.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_46)). Qed.
Lemma naln46 : StartupHSMach.HSM.lin 1 naq_45 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae46 : CK 2954 nast_45 naq_45 = CK 2953 nast_46 naq_46.
Proof. pose proof napc46 as H0. unfold nar_46 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2953 2954 None nast_45 naq_45 nast_46 nahz naln46 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_45) with naq_46 in H. exact H. Qed.
Definition nar_47 : cres := CK 2953 nast_46 (StartupHSMach.HSM.cutl HZ 1 naq_46).
Local Strategy expand [nar_47].
Definition nast_47 : acs := StartupHSMach.HSM.hole_st nar_47 nast_46.
Local Strategy expand [nast_47].
Definition naq_47 : plan := StartupHSMach.HSM.rest 1 naq_46.
Local Strategy expand [naq_47].
Lemma napc47 : nar_47 = CErr 4 (PHandoff HZ) nast_47.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_47)). Qed.
Lemma naln47 : StartupHSMach.HSM.lin 1 naq_46 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae47 : CK 2953 nast_46 naq_46 = CK 2952 nast_47 naq_47.
Proof. pose proof napc47 as H0. unfold nar_47 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2952 2953 None nast_46 naq_46 nast_47 nahz naln47 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_46) with naq_47 in H. exact H. Qed.
Definition nar_48 : cres := CK 2952 nast_47 (StartupHSMach.HSM.cutl HZ 1 naq_47).
Local Strategy expand [nar_48].
Definition nast_48 : acs := StartupHSMach.HSM.hole_st nar_48 nast_47.
Local Strategy expand [nast_48].
Definition naq_48 : plan := StartupHSMach.HSM.rest 1 naq_47.
Local Strategy expand [naq_48].
Lemma napc48 : nar_48 = CErr 4 (PHandoff HZ) nast_48.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_48)). Qed.
Lemma naln48 : StartupHSMach.HSM.lin 1 naq_47 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae48 : CK 2952 nast_47 naq_47 = CK 2951 nast_48 naq_48.
Proof. pose proof napc48 as H0. unfold nar_48 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2951 2952 None nast_47 naq_47 nast_48 nahz naln48 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_47) with naq_48 in H. exact H. Qed.
Definition nabc_49 := StartupHSRunCut.RCUT.rcut_bc nast_48.
Local Strategy expand [nabc_49].
Definition nakx_49 := StartupHSRunCut.RCUT.rcut_kx nast_48.
Local Strategy expand [nakx_49].
Definition nal_49_1 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_49 nakx_49 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_48 ++ STOPS BOTH) 150 (StartupHSRunCut.RCUT.rcut_start nast_48).
Local Strategy expand [nal_49_1].
Lemma naw49_1 : AsanStartupCertNCm.NCM.warm_rcl nal_49_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_49_2 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_49 nakx_49 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_48 ++ STOPS BOTH) 150 nal_49_1.
Local Strategy expand [nal_49_2].
Lemma naw49_2 : AsanStartupCertNCm.NCM.warm_rcl nal_49_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_49_3 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_49 nakx_49 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_48 ++ STOPS BOTH) 150 nal_49_2.
Local Strategy expand [nal_49_3].
Lemma naw49_3 : AsanStartupCertNCm.NCM.warm_rcl nal_49_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_49_4 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_49 nakx_49 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_48 ++ STOPS BOTH) 150 nal_49_3.
Local Strategy expand [nal_49_4].
Lemma naw49_4 : AsanStartupCertNCm.NCM.warm_rcl nal_49_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nafs_49 : sym_state := StartupHSRunCut.RCUT.rcut_fin ASEGS nabc_49 nakx_49 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_48 ++ STOPS BOTH) (BF - (150 + (150 + (150 + (150))))%nat) nal_49_4.
Local Strategy expand [nafs_49].
Lemma nawf49 : StartupHSMach.HSM.warm_ss nafs_49 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nalg_49 : list sentry := StartupHSMach.HSM.cl_log nafs_49.
Local Strategy expand [nalg_49].
Lemma nawg49 : StartupHSMach.HSM.warm_list nalg_49 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_49_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [naxc_49_8].
Definition naxc_49_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_49 (StartupHSMach.HSM.win nalg_49 7 8 (length nalg_49)) naxc_49_8.
Local Strategy expand [naxc_49_7].
Lemma nawx49_7 : StartupHSMach.HSM.warm_pair naxc_49_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_49_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_49 (StartupHSMach.HSM.win nalg_49 6 8 (length nalg_49)) naxc_49_7.
Local Strategy expand [naxc_49_6].
Lemma nawx49_6 : StartupHSMach.HSM.warm_pair naxc_49_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_49_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_49 (StartupHSMach.HSM.win nalg_49 5 8 (length nalg_49)) naxc_49_6.
Local Strategy expand [naxc_49_5].
Lemma nawx49_5 : StartupHSMach.HSM.warm_pair naxc_49_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_49_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_49 (StartupHSMach.HSM.win nalg_49 4 8 (length nalg_49)) naxc_49_5.
Local Strategy expand [naxc_49_4].
Lemma nawx49_4 : StartupHSMach.HSM.warm_pair naxc_49_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_49_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_49 (StartupHSMach.HSM.win nalg_49 3 8 (length nalg_49)) naxc_49_4.
Local Strategy expand [naxc_49_3].
Lemma nawx49_3 : StartupHSMach.HSM.warm_pair naxc_49_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_49_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_49 (StartupHSMach.HSM.win nalg_49 2 8 (length nalg_49)) naxc_49_3.
Local Strategy expand [naxc_49_2].
Lemma nawx49_2 : StartupHSMach.HSM.warm_pair naxc_49_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_49_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_49 (StartupHSMach.HSM.win nalg_49 1 8 (length nalg_49)) naxc_49_2.
Local Strategy expand [naxc_49_1].
Lemma nawx49_1 : StartupHSMach.HSM.warm_pair naxc_49_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_49_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_49 (StartupHSMach.HSM.win nalg_49 0 8 (length nalg_49)) naxc_49_1.
Local Strategy expand [naxc_49_0].
Lemma nawx49_0 : StartupHSMach.HSM.warm_pair naxc_49_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma naxE49 : AxSymExec3B.AX2B.mk_stxs nabc_49 nalg_49 AxSymExec3B.AX2B.nt_empty = naxc_49_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win nabc_49 nalg_49 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition nasc_49 := StartupHSMach.HSM.cl_scan nabc_49 nafs_49 naxc_49_0.
Local Strategy expand [nasc_49].
Lemma naws49 : StartupHSMach.HSM.warm_pair nasc_49 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nagl_49 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd nasc_49)) (fst naxc_49_0).
Local Strategy expand [nagl_49].
Lemma nawl49 : AsanStartupCertN2k.N2K.warm_pt nagl_49 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_49_0 : list kentry := AxSymExec3B.AX2B.entriesG nabc_49 (fst naxc_49_0) nagl_49 (StartupHSMach.HSM.win (s_know nafs_49) 0 4 (length (s_know nafs_49))) (StartupHSMach.HSM.win (fst (fst nasc_49)) 0 4 (length (s_know nafs_49))).
Local Strategy expand [naen_49_0].
Lemma nawe49_0 : StartupHSMach.HSM.warm_list naen_49_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_49_1 : list kentry := AxSymExec3B.AX2B.entriesG nabc_49 (fst naxc_49_0) nagl_49 (StartupHSMach.HSM.win (s_know nafs_49) 1 4 (length (s_know nafs_49))) (StartupHSMach.HSM.win (fst (fst nasc_49)) 1 4 (length (s_know nafs_49))).
Local Strategy expand [naen_49_1].
Lemma nawe49_1 : StartupHSMach.HSM.warm_list naen_49_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_49_2 : list kentry := AxSymExec3B.AX2B.entriesG nabc_49 (fst naxc_49_0) nagl_49 (StartupHSMach.HSM.win (s_know nafs_49) 2 4 (length (s_know nafs_49))) (StartupHSMach.HSM.win (fst (fst nasc_49)) 2 4 (length (s_know nafs_49))).
Local Strategy expand [naen_49_2].
Lemma nawe49_2 : StartupHSMach.HSM.warm_list naen_49_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_49_3 : list kentry := AxSymExec3B.AX2B.entriesG nabc_49 (fst naxc_49_0) nagl_49 (StartupHSMach.HSM.win (s_know nafs_49) 3 4 (length (s_know nafs_49))) (StartupHSMach.HSM.win (fst (fst nasc_49)) 3 4 (length (s_know nafs_49))).
Local Strategy expand [naen_49_3].
Lemma nawe49_3 : StartupHSMach.HSM.warm_list naen_49_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_49 : list kentry := concat [naen_49_0; naen_49_1; naen_49_2; naen_49_3].
Local Strategy expand [naen_49].
Lemma naeE49 : AxSymExec3B.AX2B.entriesG nabc_49 (fst naxc_49_0) nagl_49 (s_know nafs_49) (fst (fst nasc_49)) = naen_49.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win nabc_49 (fst naxc_49_0) nagl_49 (s_know nafs_49) (fst (fst nasc_49)) 4 eq_refl). reflexivity. Qed.
Definition nast_49 : acs := StartupHSMach.HSM.cl_mk 207 nast_48 nafs_49 (StartupHSMach.HSM.cl_kn nafs_49 nalg_49 (StartupHSMach.HSM.cl_sp nabc_49 naxc_49_0) naen_49).
Local Strategy expand [nast_49].
Lemma nawa49 : StartupHSMach.HSM.warm_acs nast_49 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naq_49 : plan := StartupHSMach.HSM.rest 1 naq_48.
Local Strategy expand [naq_49].
Lemma nagE49 : StartupHSMach.HSM.cl_log nafs_49 = nalg_49.
Proof. exact eq_refl. Qed.
Lemma naxF49 : StartupHSMach.HSM.cl_stx nabc_49 nalg_49 = naxc_49_0.
Proof. exact naxE49. Qed.
Lemma nasE49 : StartupHSMach.HSM.cl_scan nabc_49 nafs_49 naxc_49_0 = nasc_49.
Proof. exact eq_refl. Qed.
Lemma nalE49 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd nasc_49)) (fst naxc_49_0) = nagl_49.
Proof. exact eq_refl. Qed.
Lemma naeF49 : StartupHSMach.HSM.cl_en nabc_49 nafs_49 naxc_49_0 (StartupHSMach.HSM.cl_scan nabc_49 nafs_49 naxc_49_0) = naen_49.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite nasE49. rewrite nalE49. exact naeE49. Qed.
Lemma nacc49 : StartupHSRunCut.RCUT.rcut_close 207 nabc_49 nast_48 nafs_49 = Some nast_49.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts 207 nabc_49 nast_48 nafs_49). rewrite nagE49. rewrite naxF49. rewrite naeF49. exact eq_refl. Qed.
Lemma nara49 : StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_49 nakx_49 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_48 ++ STOPS BOTH) (150 + (150 + (150 + (150))))%nat (StartupHSRunCut.RCUT.rcut_start nast_48) = nal_49_4.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_49_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_49_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_49_3; reflexivity|]. unfold nal_49_4; reflexivity. Qed.
Lemma nabk49 : StartupHSRunCut.RCUT.rcut_bc nast_48 = nabc_49.
Proof. unfold nabc_49. reflexivity. Qed.
Lemma nakk49 : StartupHSRunCut.RCUT.rcut_kx nast_48 = nakx_49.
Proof. unfold nakx_49. reflexivity. Qed.
Lemma naqr49 : naq_48 = PRun (AsanStartupCertNCm.NCM.pr_stops naq_48) (AsanStartupCertNCm.NCM.pr_k naq_48).
Proof. vm_cast_no_check (@eq_refl plan naq_48). Qed.
Lemma nafk49 : fresh_ok 207 nast_48 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nalq49 : Nat.leb (150 + (150 + (150 + (150))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae49 : CK 2951 nast_48 naq_48 = CK 2950 nast_49 naq_49.
Proof. pose proof nacc49 as H0. unfold nafs_49 in H0. refine (eq_trans (f_equal (fun p => CK 2951 nast_48 p) naqr49) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2950 nast_48 (AsanStartupCertNCm.NCM.pr_stops naq_48) (AsanStartupCertNCm.NCM.pr_k naq_48) (150 + (150 + (150 + (150))))%nat nabc_49 nakx_49 nal_49_4 nast_49 nabk49 nakk49 nafk49 nalq49 nara49 H0) as H. change (AsanStartupCertNCm.NCM.pr_k naq_48) with naq_49 in H. exact H. Qed.
Definition nar_50 : cres := CK 2950 nast_49 (StartupHSMach.HSM.cutl HZ 1 naq_49).
Local Strategy expand [nar_50].
Definition nast_50 : acs := StartupHSMach.HSM.hole_st nar_50 nast_49.
Local Strategy expand [nast_50].
Definition naq_50 : plan := StartupHSMach.HSM.rest 1 naq_49.
Local Strategy expand [naq_50].
Lemma napc50 : nar_50 = CErr 4 (PHandoff HZ) nast_50.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_50)). Qed.
Lemma naln50 : StartupHSMach.HSM.lin 1 naq_49 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae50 : CK 2950 nast_49 naq_49 = CK 2949 nast_50 naq_50.
Proof. pose proof napc50 as H0. unfold nar_50 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2949 2950 None nast_49 naq_49 nast_50 nahz naln50 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_49) with naq_50 in H. exact H. Qed.
Definition nar_51 : cres := CK 2949 nast_50 (StartupHSMach.HSM.cutl HZ 1 naq_50).
Local Strategy expand [nar_51].
Definition nast_51 : acs := StartupHSMach.HSM.hole_st nar_51 nast_50.
Local Strategy expand [nast_51].
Definition naq_51 : plan := StartupHSMach.HSM.rest 1 naq_50.
Local Strategy expand [naq_51].
Lemma napc51 : nar_51 = CErr 4 (PHandoff HZ) nast_51.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_51)). Qed.
Lemma naln51 : StartupHSMach.HSM.lin 1 naq_50 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae51 : CK 2949 nast_50 naq_50 = CK 2948 nast_51 naq_51.
Proof. pose proof napc51 as H0. unfold nar_51 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2948 2949 None nast_50 naq_50 nast_51 nahz naln51 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_50) with naq_51 in H. exact H. Qed.
Definition nar_52 : cres := CK 2948 nast_51 (StartupHSMach.HSM.cutl HZ 1 naq_51).
Local Strategy expand [nar_52].
Definition nast_52 : acs := StartupHSMach.HSM.hole_st nar_52 nast_51.
Local Strategy expand [nast_52].
Definition naq_52 : plan := StartupHSMach.HSM.rest 1 naq_51.
Local Strategy expand [naq_52].
Lemma napc52 : nar_52 = CErr 4 (PHandoff HZ) nast_52.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_52)). Qed.
Lemma naln52 : StartupHSMach.HSM.lin 1 naq_51 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae52 : CK 2948 nast_51 naq_51 = CK 2947 nast_52 naq_52.
Proof. pose proof napc52 as H0. unfold nar_52 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2947 2948 None nast_51 naq_51 nast_52 nahz naln52 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_51) with naq_52 in H. exact H. Qed.
Definition nar_53 : cres := CK 2947 nast_52 (StartupHSMach.HSM.cutl HZ 1 naq_52).
Local Strategy expand [nar_53].
Definition nast_53 : acs := StartupHSMach.HSM.hole_st nar_53 nast_52.
Local Strategy expand [nast_53].
Definition naq_53 : plan := StartupHSMach.HSM.rest 1 naq_52.
Local Strategy expand [naq_53].
Lemma napc53 : nar_53 = CErr 4 (PHandoff HZ) nast_53.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_53)). Qed.
Lemma naln53 : StartupHSMach.HSM.lin 1 naq_52 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae53 : CK 2947 nast_52 naq_52 = CK 2946 nast_53 naq_53.
Proof. pose proof napc53 as H0. unfold nar_53 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2946 2947 None nast_52 naq_52 nast_53 nahz naln53 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_52) with naq_53 in H. exact H. Qed.
Definition nar_54 : cres := CK 2946 nast_53 (StartupHSMach.HSM.cutl HZ 1 naq_53).
Local Strategy expand [nar_54].
Definition nast_54 : acs := StartupHSMach.HSM.hole_st nar_54 nast_53.
Local Strategy expand [nast_54].
Definition naq_54 : plan := StartupHSMach.HSM.rest 1 naq_53.
Local Strategy expand [naq_54].
Lemma napc54 : nar_54 = CErr 4 (PHandoff HZ) nast_54.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_54)). Qed.
Lemma naln54 : StartupHSMach.HSM.lin 1 naq_53 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae54 : CK 2946 nast_53 naq_53 = CK 2945 nast_54 naq_54.
Proof. pose proof napc54 as H0. unfold nar_54 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2945 2946 None nast_53 naq_53 nast_54 nahz naln54 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_53) with naq_54 in H. exact H. Qed.
Definition nar_55 : cres := CK 2945 nast_54 (StartupHSMach.HSM.cutl HZ 1 naq_54).
Local Strategy expand [nar_55].
Definition nast_55 : acs := StartupHSMach.HSM.hole_st nar_55 nast_54.
Local Strategy expand [nast_55].
Definition naq_55 : plan := StartupHSMach.HSM.rest 1 naq_54.
Local Strategy expand [naq_55].
Lemma napc55 : nar_55 = CErr 4 (PHandoff HZ) nast_55.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_55)). Qed.
Lemma naln55 : StartupHSMach.HSM.lin 1 naq_54 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae55 : CK 2945 nast_54 naq_54 = CK 2944 nast_55 naq_55.
Proof. pose proof napc55 as H0. unfold nar_55 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2944 2945 None nast_54 naq_54 nast_55 nahz naln55 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_54) with naq_55 in H. exact H. Qed.
Definition nar_56 : cres := CK 2944 nast_55 (StartupHSMach.HSM.cutl HZ 1 naq_55).
Local Strategy expand [nar_56].
Definition nast_56 : acs := StartupHSMach.HSM.hole_st nar_56 nast_55.
Local Strategy expand [nast_56].
Definition naq_56 : plan := StartupHSMach.HSM.rest 1 naq_55.
Local Strategy expand [naq_56].
Lemma napc56 : nar_56 = CErr 4 (PHandoff HZ) nast_56.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_56)). Qed.
Lemma naln56 : StartupHSMach.HSM.lin 1 naq_55 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae56 : CK 2944 nast_55 naq_55 = CK 2943 nast_56 naq_56.
Proof. pose proof napc56 as H0. unfold nar_56 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2943 2944 None nast_55 naq_55 nast_56 nahz naln56 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_55) with naq_56 in H. exact H. Qed.
Definition nar_57 : cres := CK 2943 nast_56 (StartupHSMach.HSM.cutl HZ 1 naq_56).
Local Strategy expand [nar_57].
Definition nast_57 : acs := StartupHSMach.HSM.hole_st nar_57 nast_56.
Local Strategy expand [nast_57].
Definition naq_57 : plan := StartupHSMach.HSM.rest 1 naq_56.
Local Strategy expand [naq_57].
Lemma napc57 : nar_57 = CErr 4 (PHandoff HZ) nast_57.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_57)). Qed.
Lemma naln57 : StartupHSMach.HSM.lin 1 naq_56 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae57 : CK 2943 nast_56 naq_56 = CK 2942 nast_57 naq_57.
Proof. pose proof napc57 as H0. unfold nar_57 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2942 2943 None nast_56 naq_56 nast_57 nahz naln57 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_56) with naq_57 in H. exact H. Qed.
Definition nar_58 : cres := CK 2942 nast_57 (StartupHSMach.HSM.cutl HZ 1 naq_57).
Local Strategy expand [nar_58].
Definition nast_58 : acs := StartupHSMach.HSM.hole_st nar_58 nast_57.
Local Strategy expand [nast_58].
Definition naq_58 : plan := StartupHSMach.HSM.rest 1 naq_57.
Local Strategy expand [naq_58].
Lemma napc58 : nar_58 = CErr 4 (PHandoff HZ) nast_58.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_58)). Qed.
Lemma naln58 : StartupHSMach.HSM.lin 1 naq_57 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae58 : CK 2942 nast_57 naq_57 = CK 2941 nast_58 naq_58.
Proof. pose proof napc58 as H0. unfold nar_58 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2941 2942 None nast_57 naq_57 nast_58 nahz naln58 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_57) with naq_58 in H. exact H. Qed.
Definition nar_59 : cres := CK 2941 nast_58 (StartupHSMach.HSM.cutl HZ 1 naq_58).
Local Strategy expand [nar_59].
Definition nast_59 : acs := StartupHSMach.HSM.hole_st nar_59 nast_58.
Local Strategy expand [nast_59].
Definition naq_59 : plan := StartupHSMach.HSM.rest 1 naq_58.
Local Strategy expand [naq_59].
Lemma napc59 : nar_59 = CErr 4 (PHandoff HZ) nast_59.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_59)). Qed.
Lemma naln59 : StartupHSMach.HSM.lin 1 naq_58 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae59 : CK 2941 nast_58 naq_58 = CK 2940 nast_59 naq_59.
Proof. pose proof napc59 as H0. unfold nar_59 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2940 2941 None nast_58 naq_58 nast_59 nahz naln59 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_58) with naq_59 in H. exact H. Qed.
Definition nar_60 : cres := CK 2940 nast_59 (StartupHSMach.HSM.cutl HZ 1 naq_59).
Local Strategy expand [nar_60].
Definition nast_60 : acs := StartupHSMach.HSM.hole_st nar_60 nast_59.
Local Strategy expand [nast_60].
Definition naq_60 : plan := StartupHSMach.HSM.rest 1 naq_59.
Local Strategy expand [naq_60].
Lemma napc60 : nar_60 = CErr 4 (PHandoff HZ) nast_60.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_60)). Qed.
Lemma naln60 : StartupHSMach.HSM.lin 1 naq_59 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae60 : CK 2940 nast_59 naq_59 = CK 2939 nast_60 naq_60.
Proof. pose proof napc60 as H0. unfold nar_60 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2939 2940 None nast_59 naq_59 nast_60 nahz naln60 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_59) with naq_60 in H. exact H. Qed.
Definition nar_61 : cres := CK 2939 nast_60 (StartupHSMach.HSM.cutl HZ 1 naq_60).
Local Strategy expand [nar_61].
Definition nast_61 : acs := StartupHSMach.HSM.hole_st nar_61 nast_60.
Local Strategy expand [nast_61].
Definition naq_61 : plan := StartupHSMach.HSM.rest 1 naq_60.
Local Strategy expand [naq_61].
Lemma napc61 : nar_61 = CErr 4 (PHandoff HZ) nast_61.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_61)). Qed.
Lemma naln61 : StartupHSMach.HSM.lin 1 naq_60 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae61 : CK 2939 nast_60 naq_60 = CK 2938 nast_61 naq_61.
Proof. pose proof napc61 as H0. unfold nar_61 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2938 2939 None nast_60 naq_60 nast_61 nahz naln61 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_60) with naq_61 in H. exact H. Qed.
Definition nar_62 : cres := CK 2938 nast_61 (StartupHSMach.HSM.cutl HZ 1 naq_61).
Local Strategy expand [nar_62].
Definition nast_62 : acs := StartupHSMach.HSM.hole_st nar_62 nast_61.
Local Strategy expand [nast_62].
Definition naq_62 : plan := StartupHSMach.HSM.rest 1 naq_61.
Local Strategy expand [naq_62].
Lemma napc62 : nar_62 = CErr 4 (PHandoff HZ) nast_62.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_62)). Qed.
Lemma naln62 : StartupHSMach.HSM.lin 1 naq_61 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae62 : CK 2938 nast_61 naq_61 = CK 2937 nast_62 naq_62.
Proof. pose proof napc62 as H0. unfold nar_62 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2937 2938 None nast_61 naq_61 nast_62 nahz naln62 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_61) with naq_62 in H. exact H. Qed.
Definition nar_63 : cres := CK 2937 nast_62 (StartupHSMach.HSM.cutl HZ 1 naq_62).
Local Strategy expand [nar_63].
Definition nast_63 : acs := StartupHSMach.HSM.hole_st nar_63 nast_62.
Local Strategy expand [nast_63].
Definition naq_63 : plan := StartupHSMach.HSM.rest 1 naq_62.
Local Strategy expand [naq_63].
Lemma napc63 : nar_63 = CErr 4 (PHandoff HZ) nast_63.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_63)). Qed.
Lemma naln63 : StartupHSMach.HSM.lin 1 naq_62 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae63 : CK 2937 nast_62 naq_62 = CK 2936 nast_63 naq_63.
Proof. pose proof napc63 as H0. unfold nar_63 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2936 2937 None nast_62 naq_62 nast_63 nahz naln63 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_62) with naq_63 in H. exact H. Qed.
Definition nar_64 : cres := CK 2936 nast_63 (StartupHSMach.HSM.cutl HZ 1 naq_63).
Local Strategy expand [nar_64].
Definition nast_64 : acs := StartupHSMach.HSM.hole_st nar_64 nast_63.
Local Strategy expand [nast_64].
Definition naq_64 : plan := StartupHSMach.HSM.rest 1 naq_63.
Local Strategy expand [naq_64].
Lemma napc64 : nar_64 = CErr 4 (PHandoff HZ) nast_64.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_64)). Qed.
Lemma naln64 : StartupHSMach.HSM.lin 1 naq_63 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae64 : CK 2936 nast_63 naq_63 = CK 2935 nast_64 naq_64.
Proof. pose proof napc64 as H0. unfold nar_64 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2935 2936 None nast_63 naq_63 nast_64 nahz naln64 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_63) with naq_64 in H. exact H. Qed.
Definition nar_65 : cres := CK 2935 nast_64 (StartupHSMach.HSM.cutl HZ 1 naq_64).
Local Strategy expand [nar_65].
Definition nast_65 : acs := StartupHSMach.HSM.hole_st nar_65 nast_64.
Local Strategy expand [nast_65].
Definition naq_65 : plan := StartupHSMach.HSM.rest 1 naq_64.
Local Strategy expand [naq_65].
Lemma napc65 : nar_65 = CErr 4 (PHandoff HZ) nast_65.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_65)). Qed.
Lemma naln65 : StartupHSMach.HSM.lin 1 naq_64 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae65 : CK 2935 nast_64 naq_64 = CK 2934 nast_65 naq_65.
Proof. pose proof napc65 as H0. unfold nar_65 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2934 2935 None nast_64 naq_64 nast_65 nahz naln65 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_64) with naq_65 in H. exact H. Qed.
Lemma nahq1 : naq_65 = PHandoff (StartupHSMach.HSM.leaf_h naq_65).
Proof. vm_cast_no_check (@eq_refl plan naq_65). Qed.
Definition nach_1 : acs := StartupHSMach.HSM.opt_st (HSr (StartupHSMach.HSM.leaf_h naq_65)) nast_65.
Local Strategy expand [nach_1].
Lemma nahh1 : HSr (StartupHSMach.HSM.leaf_h naq_65) = Some nach_1.
Proof. vm_cast_no_check (@eq_refl (option acs) (Some nach_1)). Qed.
Lemma nahp1 : StartupHSMach.HSM.ent_pre nast_65 (Some nach_1) = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw1_0 : StartupHSMach.HSM.ent_win nast_65 (Some nach_1) 0 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw1_1 : StartupHSMach.HSM.ent_win nast_65 (Some nach_1) 1 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw1_2 : StartupHSMach.HSM.ent_win nast_65 (Some nach_1) 2 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw1_3 : StartupHSMach.HSM.ent_win nast_65 (Some nach_1) 3 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw1_4 : StartupHSMach.HSM.ent_win nast_65 (Some nach_1) 4 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw1_5 : StartupHSMach.HSM.ent_win nast_65 (Some nach_1) 5 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw1_6 : StartupHSMach.HSM.ent_win nast_65 (Some nach_1) 6 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw1_7 : StartupHSMach.HSM.ent_win nast_65 (Some nach_1) 7 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw1_8 : StartupHSMach.HSM.ent_win nast_65 (Some nach_1) 8 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw1_9 : StartupHSMach.HSM.ent_win nast_65 (Some nach_1) 9 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw1_10 : StartupHSMach.HSM.ent_win nast_65 (Some nach_1) 10 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw1_11 : StartupHSMach.HSM.ent_win nast_65 (Some nach_1) 11 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw1_12 : StartupHSMach.HSM.ent_win nast_65 (Some nach_1) 12 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw1_13 : StartupHSMach.HSM.ent_win nast_65 (Some nach_1) 13 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw1_14 : StartupHSMach.HSM.ent_win nast_65 (Some nach_1) 14 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw1_15 : StartupHSMach.HSM.ent_win nast_65 (Some nach_1) 15 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma naha1 : forallb (fun b => b) (map (fun i => StartupHSMach.HSM.ent_win nast_65 (Some nach_1) i 16) (seq 0 16)) = true.
Proof. cbn [seq map forallb]. rewrite nahw1_0, nahw1_1, nahw1_2, nahw1_3, nahw1_4, nahw1_5, nahw1_6, nahw1_7, nahw1_8, nahw1_9, nahw1_10, nahw1_11, nahw1_12, nahw1_13, nahw1_14, nahw1_15. reflexivity. Qed.
Lemma nalf1 : CK 2934 nast_65 naq_65 = COk (AsanStartupCertNCm.NCM.lf_sh naq_65).
Proof. refine (eq_trans (f_equal (fun p => CK 2934 nast_65 p) nahq1) _). refine (eq_trans (AsanStartupCertN2k.N2K.leaf_ok ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2933 nast_65 (StartupHSMach.HSM.leaf_h naq_65) nach_1 16 eq_refl nahh1 nahp1 naha1) _). vm_cast_no_check (@eq_refl cres (COk (AsanStartupCertNCm.NCM.lf_sh naq_65))). Qed.
Definition nar_66 : cres := CK 2971 nacsb_1 (StartupHSMach.HSM.cutl HZ 1 nacqb_1).
Local Strategy expand [nar_66].
Definition nast_66 : acs := StartupHSMach.HSM.hole_st nar_66 nacsb_1.
Local Strategy expand [nast_66].
Definition naq_66 : plan := StartupHSMach.HSM.rest 1 nacqb_1.
Local Strategy expand [naq_66].
Lemma napc66 : nar_66 = CErr 4 (PHandoff HZ) nast_66.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_66)). Qed.
Lemma naln66 : StartupHSMach.HSM.lin 1 nacqb_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae66 : CK 2971 nacsb_1 nacqb_1 = CK 2970 nast_66 naq_66.
Proof. pose proof napc66 as H0. unfold nar_66 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2970 2971 None nacsb_1 nacqb_1 nast_66 nahz naln66 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 nacqb_1) with naq_66 in H. exact H. Qed.
Definition nar_67 : cres := CK 2970 nast_66 (StartupHSMach.HSM.cutl HZ 1 naq_66).
Local Strategy expand [nar_67].
Definition nast_67 : acs := StartupHSMach.HSM.hole_st nar_67 nast_66.
Local Strategy expand [nast_67].
Definition naq_67 : plan := StartupHSMach.HSM.rest 1 naq_66.
Local Strategy expand [naq_67].
Lemma napc67 : nar_67 = CErr 4 (PHandoff HZ) nast_67.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_67)). Qed.
Lemma naln67 : StartupHSMach.HSM.lin 1 naq_66 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae67 : CK 2970 nast_66 naq_66 = CK 2969 nast_67 naq_67.
Proof. pose proof napc67 as H0. unfold nar_67 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2969 2970 None nast_66 naq_66 nast_67 nahz naln67 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_66) with naq_67 in H. exact H. Qed.
Definition nar_68 : cres := CK 2969 nast_67 (StartupHSMach.HSM.cutl HZ 1 naq_67).
Local Strategy expand [nar_68].
Definition nast_68 : acs := StartupHSMach.HSM.hole_st nar_68 nast_67.
Local Strategy expand [nast_68].
Definition naq_68 : plan := StartupHSMach.HSM.rest 1 naq_67.
Local Strategy expand [naq_68].
Lemma napc68 : nar_68 = CErr 4 (PHandoff HZ) nast_68.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_68)). Qed.
Lemma naln68 : StartupHSMach.HSM.lin 1 naq_67 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae68 : CK 2969 nast_67 naq_67 = CK 2968 nast_68 naq_68.
Proof. pose proof napc68 as H0. unfold nar_68 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2968 2969 None nast_67 naq_67 nast_68 nahz naln68 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_67) with naq_68 in H. exact H. Qed.
Definition nar_69 : cres := CK 2968 nast_68 (StartupHSMach.HSM.cutl HZ 1 naq_68).
Local Strategy expand [nar_69].
Definition nast_69 : acs := StartupHSMach.HSM.hole_st nar_69 nast_68.
Local Strategy expand [nast_69].
Definition naq_69 : plan := StartupHSMach.HSM.rest 1 naq_68.
Local Strategy expand [naq_69].
Lemma napc69 : nar_69 = CErr 4 (PHandoff HZ) nast_69.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_69)). Qed.
Lemma naln69 : StartupHSMach.HSM.lin 1 naq_68 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae69 : CK 2968 nast_68 naq_68 = CK 2967 nast_69 naq_69.
Proof. pose proof napc69 as H0. unfold nar_69 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2967 2968 None nast_68 naq_68 nast_69 nahz naln69 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_68) with naq_69 in H. exact H. Qed.
Definition nar_70 : cres := CK 2967 nast_69 (StartupHSMach.HSM.cutl HZ 1 naq_69).
Local Strategy expand [nar_70].
Definition nast_70 : acs := StartupHSMach.HSM.hole_st nar_70 nast_69.
Local Strategy expand [nast_70].
Definition naq_70 : plan := StartupHSMach.HSM.rest 1 naq_69.
Local Strategy expand [naq_70].
Lemma napc70 : nar_70 = CErr 4 (PHandoff HZ) nast_70.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_70)). Qed.
Lemma naln70 : StartupHSMach.HSM.lin 1 naq_69 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae70 : CK 2967 nast_69 naq_69 = CK 2966 nast_70 naq_70.
Proof. pose proof napc70 as H0. unfold nar_70 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2966 2967 None nast_69 naq_69 nast_70 nahz naln70 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_69) with naq_70 in H. exact H. Qed.
Definition nar_71 : cres := CK 2966 nast_70 (StartupHSMach.HSM.cutl HZ 1 naq_70).
Local Strategy expand [nar_71].
Definition nast_71 : acs := StartupHSMach.HSM.hole_st nar_71 nast_70.
Local Strategy expand [nast_71].
Definition naq_71 : plan := StartupHSMach.HSM.rest 1 naq_70.
Local Strategy expand [naq_71].
Lemma napc71 : nar_71 = CErr 4 (PHandoff HZ) nast_71.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_71)). Qed.
Lemma naln71 : StartupHSMach.HSM.lin 1 naq_70 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae71 : CK 2966 nast_70 naq_70 = CK 2965 nast_71 naq_71.
Proof. pose proof napc71 as H0. unfold nar_71 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2965 2966 None nast_70 naq_70 nast_71 nahz naln71 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_70) with naq_71 in H. exact H. Qed.
Definition nar_72 : cres := CK 2965 nast_71 (StartupHSMach.HSM.cutl HZ 1 naq_71).
Local Strategy expand [nar_72].
Definition nast_72 : acs := StartupHSMach.HSM.hole_st nar_72 nast_71.
Local Strategy expand [nast_72].
Definition naq_72 : plan := StartupHSMach.HSM.rest 1 naq_71.
Local Strategy expand [naq_72].
Lemma napc72 : nar_72 = CErr 4 (PHandoff HZ) nast_72.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_72)). Qed.
Lemma naln72 : StartupHSMach.HSM.lin 1 naq_71 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae72 : CK 2965 nast_71 naq_71 = CK 2964 nast_72 naq_72.
Proof. pose proof napc72 as H0. unfold nar_72 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2964 2965 None nast_71 naq_71 nast_72 nahz naln72 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_71) with naq_72 in H. exact H. Qed.
Definition nar_73 : cres := CK 2964 nast_72 (StartupHSMach.HSM.cutl HZ 1 naq_72).
Local Strategy expand [nar_73].
Definition nast_73 : acs := StartupHSMach.HSM.hole_st nar_73 nast_72.
Local Strategy expand [nast_73].
Definition naq_73 : plan := StartupHSMach.HSM.rest 1 naq_72.
Local Strategy expand [naq_73].
Lemma napc73 : nar_73 = CErr 4 (PHandoff HZ) nast_73.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_73)). Qed.
Lemma naln73 : StartupHSMach.HSM.lin 1 naq_72 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae73 : CK 2964 nast_72 naq_72 = CK 2963 nast_73 naq_73.
Proof. pose proof napc73 as H0. unfold nar_73 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2963 2964 None nast_72 naq_72 nast_73 nahz naln73 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_72) with naq_73 in H. exact H. Qed.
Definition nar_74 : cres := CK 2963 nast_73 (StartupHSMach.HSM.cutl HZ 1 naq_73).
Local Strategy expand [nar_74].
Definition nast_74 : acs := StartupHSMach.HSM.hole_st nar_74 nast_73.
Local Strategy expand [nast_74].
Definition naq_74 : plan := StartupHSMach.HSM.rest 1 naq_73.
Local Strategy expand [naq_74].
Lemma napc74 : nar_74 = CErr 4 (PHandoff HZ) nast_74.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_74)). Qed.
Lemma naln74 : StartupHSMach.HSM.lin 1 naq_73 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae74 : CK 2963 nast_73 naq_73 = CK 2962 nast_74 naq_74.
Proof. pose proof napc74 as H0. unfold nar_74 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2962 2963 None nast_73 naq_73 nast_74 nahz naln74 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_73) with naq_74 in H. exact H. Qed.
Definition nar_75 : cres := CK 2962 nast_74 (StartupHSMach.HSM.cutl HZ 1 naq_74).
Local Strategy expand [nar_75].
Definition nast_75 : acs := StartupHSMach.HSM.hole_st nar_75 nast_74.
Local Strategy expand [nast_75].
Definition naq_75 : plan := StartupHSMach.HSM.rest 1 naq_74.
Local Strategy expand [naq_75].
Lemma napc75 : nar_75 = CErr 4 (PHandoff HZ) nast_75.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_75)). Qed.
Lemma naln75 : StartupHSMach.HSM.lin 1 naq_74 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae75 : CK 2962 nast_74 naq_74 = CK 2961 nast_75 naq_75.
Proof. pose proof napc75 as H0. unfold nar_75 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2961 2962 None nast_74 naq_74 nast_75 nahz naln75 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_74) with naq_75 in H. exact H. Qed.
Definition nar_76 : cres := CK 2961 nast_75 (StartupHSMach.HSM.cutl HZ 1 naq_75).
Local Strategy expand [nar_76].
Definition nast_76 : acs := StartupHSMach.HSM.hole_st nar_76 nast_75.
Local Strategy expand [nast_76].
Definition naq_76 : plan := StartupHSMach.HSM.rest 1 naq_75.
Local Strategy expand [naq_76].
Lemma napc76 : nar_76 = CErr 4 (PHandoff HZ) nast_76.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_76)). Qed.
Lemma naln76 : StartupHSMach.HSM.lin 1 naq_75 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae76 : CK 2961 nast_75 naq_75 = CK 2960 nast_76 naq_76.
Proof. pose proof napc76 as H0. unfold nar_76 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2960 2961 None nast_75 naq_75 nast_76 nahz naln76 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_75) with naq_76 in H. exact H. Qed.
Definition nar_77 : cres := CK 2960 nast_76 (StartupHSMach.HSM.cutl HZ 1 naq_76).
Local Strategy expand [nar_77].
Definition nast_77 : acs := StartupHSMach.HSM.hole_st nar_77 nast_76.
Local Strategy expand [nast_77].
Definition naq_77 : plan := StartupHSMach.HSM.rest 1 naq_76.
Local Strategy expand [naq_77].
Lemma napc77 : nar_77 = CErr 4 (PHandoff HZ) nast_77.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_77)). Qed.
Lemma naln77 : StartupHSMach.HSM.lin 1 naq_76 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae77 : CK 2960 nast_76 naq_76 = CK 2959 nast_77 naq_77.
Proof. pose proof napc77 as H0. unfold nar_77 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2959 2960 None nast_76 naq_76 nast_77 nahz naln77 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_76) with naq_77 in H. exact H. Qed.
Definition nar_78 : cres := CK 2959 nast_77 (StartupHSMach.HSM.cutl HZ 1 naq_77).
Local Strategy expand [nar_78].
Definition nast_78 : acs := StartupHSMach.HSM.hole_st nar_78 nast_77.
Local Strategy expand [nast_78].
Definition naq_78 : plan := StartupHSMach.HSM.rest 1 naq_77.
Local Strategy expand [naq_78].
Lemma napc78 : nar_78 = CErr 4 (PHandoff HZ) nast_78.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_78)). Qed.
Lemma naln78 : StartupHSMach.HSM.lin 1 naq_77 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae78 : CK 2959 nast_77 naq_77 = CK 2958 nast_78 naq_78.
Proof. pose proof napc78 as H0. unfold nar_78 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2958 2959 None nast_77 naq_77 nast_78 nahz naln78 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_77) with naq_78 in H. exact H. Qed.
Definition nabc_79 := StartupHSRunCut.RCUT.rcut_bc nast_78.
Local Strategy expand [nabc_79].
Definition nakx_79 := StartupHSRunCut.RCUT.rcut_kx nast_78.
Local Strategy expand [nakx_79].
Definition nal_79_1 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_79 nakx_79 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_78 ++ STOPS BOTH) 150 (StartupHSRunCut.RCUT.rcut_start nast_78).
Local Strategy expand [nal_79_1].
Lemma naw79_1 : AsanStartupCertNCm.NCM.warm_rcl nal_79_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_79_2 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_79 nakx_79 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_78 ++ STOPS BOTH) 150 nal_79_1.
Local Strategy expand [nal_79_2].
Lemma naw79_2 : AsanStartupCertNCm.NCM.warm_rcl nal_79_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_79_3 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_79 nakx_79 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_78 ++ STOPS BOTH) 150 nal_79_2.
Local Strategy expand [nal_79_3].
Lemma naw79_3 : AsanStartupCertNCm.NCM.warm_rcl nal_79_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_79_4 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_79 nakx_79 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_78 ++ STOPS BOTH) 150 nal_79_3.
Local Strategy expand [nal_79_4].
Lemma naw79_4 : AsanStartupCertNCm.NCM.warm_rcl nal_79_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nafs_79 : sym_state := StartupHSRunCut.RCUT.rcut_fin ASEGS nabc_79 nakx_79 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_78 ++ STOPS BOTH) (BF - (150 + (150 + (150 + (150))))%nat) nal_79_4.
Local Strategy expand [nafs_79].
Lemma nawf79 : StartupHSMach.HSM.warm_ss nafs_79 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nalg_79 : list sentry := StartupHSMach.HSM.cl_log nafs_79.
Local Strategy expand [nalg_79].
Lemma nawg79 : StartupHSMach.HSM.warm_list nalg_79 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_79_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [naxc_79_8].
Definition naxc_79_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_79 (StartupHSMach.HSM.win nalg_79 7 8 (length nalg_79)) naxc_79_8.
Local Strategy expand [naxc_79_7].
Lemma nawx79_7 : StartupHSMach.HSM.warm_pair naxc_79_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_79_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_79 (StartupHSMach.HSM.win nalg_79 6 8 (length nalg_79)) naxc_79_7.
Local Strategy expand [naxc_79_6].
Lemma nawx79_6 : StartupHSMach.HSM.warm_pair naxc_79_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_79_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_79 (StartupHSMach.HSM.win nalg_79 5 8 (length nalg_79)) naxc_79_6.
Local Strategy expand [naxc_79_5].
Lemma nawx79_5 : StartupHSMach.HSM.warm_pair naxc_79_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_79_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_79 (StartupHSMach.HSM.win nalg_79 4 8 (length nalg_79)) naxc_79_5.
Local Strategy expand [naxc_79_4].
Lemma nawx79_4 : StartupHSMach.HSM.warm_pair naxc_79_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_79_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_79 (StartupHSMach.HSM.win nalg_79 3 8 (length nalg_79)) naxc_79_4.
Local Strategy expand [naxc_79_3].
Lemma nawx79_3 : StartupHSMach.HSM.warm_pair naxc_79_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_79_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_79 (StartupHSMach.HSM.win nalg_79 2 8 (length nalg_79)) naxc_79_3.
Local Strategy expand [naxc_79_2].
Lemma nawx79_2 : StartupHSMach.HSM.warm_pair naxc_79_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_79_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_79 (StartupHSMach.HSM.win nalg_79 1 8 (length nalg_79)) naxc_79_2.
Local Strategy expand [naxc_79_1].
Lemma nawx79_1 : StartupHSMach.HSM.warm_pair naxc_79_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_79_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_79 (StartupHSMach.HSM.win nalg_79 0 8 (length nalg_79)) naxc_79_1.
Local Strategy expand [naxc_79_0].
Lemma nawx79_0 : StartupHSMach.HSM.warm_pair naxc_79_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma naxE79 : AxSymExec3B.AX2B.mk_stxs nabc_79 nalg_79 AxSymExec3B.AX2B.nt_empty = naxc_79_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win nabc_79 nalg_79 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition nasc_79 := StartupHSMach.HSM.cl_scan nabc_79 nafs_79 naxc_79_0.
Local Strategy expand [nasc_79].
Lemma naws79 : StartupHSMach.HSM.warm_pair nasc_79 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nagl_79 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd nasc_79)) (fst naxc_79_0).
Local Strategy expand [nagl_79].
Lemma nawl79 : AsanStartupCertN2k.N2K.warm_pt nagl_79 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_79_0 : list kentry := AxSymExec3B.AX2B.entriesG nabc_79 (fst naxc_79_0) nagl_79 (StartupHSMach.HSM.win (s_know nafs_79) 0 4 (length (s_know nafs_79))) (StartupHSMach.HSM.win (fst (fst nasc_79)) 0 4 (length (s_know nafs_79))).
Local Strategy expand [naen_79_0].
Lemma nawe79_0 : StartupHSMach.HSM.warm_list naen_79_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_79_1 : list kentry := AxSymExec3B.AX2B.entriesG nabc_79 (fst naxc_79_0) nagl_79 (StartupHSMach.HSM.win (s_know nafs_79) 1 4 (length (s_know nafs_79))) (StartupHSMach.HSM.win (fst (fst nasc_79)) 1 4 (length (s_know nafs_79))).
Local Strategy expand [naen_79_1].
Lemma nawe79_1 : StartupHSMach.HSM.warm_list naen_79_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_79_2 : list kentry := AxSymExec3B.AX2B.entriesG nabc_79 (fst naxc_79_0) nagl_79 (StartupHSMach.HSM.win (s_know nafs_79) 2 4 (length (s_know nafs_79))) (StartupHSMach.HSM.win (fst (fst nasc_79)) 2 4 (length (s_know nafs_79))).
Local Strategy expand [naen_79_2].
Lemma nawe79_2 : StartupHSMach.HSM.warm_list naen_79_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_79_3 : list kentry := AxSymExec3B.AX2B.entriesG nabc_79 (fst naxc_79_0) nagl_79 (StartupHSMach.HSM.win (s_know nafs_79) 3 4 (length (s_know nafs_79))) (StartupHSMach.HSM.win (fst (fst nasc_79)) 3 4 (length (s_know nafs_79))).
Local Strategy expand [naen_79_3].
Lemma nawe79_3 : StartupHSMach.HSM.warm_list naen_79_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_79 : list kentry := concat [naen_79_0; naen_79_1; naen_79_2; naen_79_3].
Local Strategy expand [naen_79].
Lemma naeE79 : AxSymExec3B.AX2B.entriesG nabc_79 (fst naxc_79_0) nagl_79 (s_know nafs_79) (fst (fst nasc_79)) = naen_79.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win nabc_79 (fst naxc_79_0) nagl_79 (s_know nafs_79) (fst (fst nasc_79)) 4 eq_refl). reflexivity. Qed.
Definition nast_79 : acs := StartupHSMach.HSM.cl_mk 207 nast_78 nafs_79 (StartupHSMach.HSM.cl_kn nafs_79 nalg_79 (StartupHSMach.HSM.cl_sp nabc_79 naxc_79_0) naen_79).
Local Strategy expand [nast_79].
Lemma nawa79 : StartupHSMach.HSM.warm_acs nast_79 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naq_79 : plan := StartupHSMach.HSM.rest 1 naq_78.
Local Strategy expand [naq_79].
Lemma nagE79 : StartupHSMach.HSM.cl_log nafs_79 = nalg_79.
Proof. exact eq_refl. Qed.
Lemma naxF79 : StartupHSMach.HSM.cl_stx nabc_79 nalg_79 = naxc_79_0.
Proof. exact naxE79. Qed.
Lemma nasE79 : StartupHSMach.HSM.cl_scan nabc_79 nafs_79 naxc_79_0 = nasc_79.
Proof. exact eq_refl. Qed.
Lemma nalE79 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd nasc_79)) (fst naxc_79_0) = nagl_79.
Proof. exact eq_refl. Qed.
Lemma naeF79 : StartupHSMach.HSM.cl_en nabc_79 nafs_79 naxc_79_0 (StartupHSMach.HSM.cl_scan nabc_79 nafs_79 naxc_79_0) = naen_79.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite nasE79. rewrite nalE79. exact naeE79. Qed.
Lemma nacc79 : StartupHSRunCut.RCUT.rcut_close 207 nabc_79 nast_78 nafs_79 = Some nast_79.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts 207 nabc_79 nast_78 nafs_79). rewrite nagE79. rewrite naxF79. rewrite naeF79. exact eq_refl. Qed.
Lemma nara79 : StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_79 nakx_79 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_78 ++ STOPS BOTH) (150 + (150 + (150 + (150))))%nat (StartupHSRunCut.RCUT.rcut_start nast_78) = nal_79_4.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_79_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_79_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_79_3; reflexivity|]. unfold nal_79_4; reflexivity. Qed.
Lemma nabk79 : StartupHSRunCut.RCUT.rcut_bc nast_78 = nabc_79.
Proof. unfold nabc_79. reflexivity. Qed.
Lemma nakk79 : StartupHSRunCut.RCUT.rcut_kx nast_78 = nakx_79.
Proof. unfold nakx_79. reflexivity. Qed.
Lemma naqr79 : naq_78 = PRun (AsanStartupCertNCm.NCM.pr_stops naq_78) (AsanStartupCertNCm.NCM.pr_k naq_78).
Proof. vm_cast_no_check (@eq_refl plan naq_78). Qed.
Lemma nafk79 : fresh_ok 207 nast_78 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nalq79 : Nat.leb (150 + (150 + (150 + (150))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae79 : CK 2958 nast_78 naq_78 = CK 2957 nast_79 naq_79.
Proof. pose proof nacc79 as H0. unfold nafs_79 in H0. refine (eq_trans (f_equal (fun p => CK 2958 nast_78 p) naqr79) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2957 nast_78 (AsanStartupCertNCm.NCM.pr_stops naq_78) (AsanStartupCertNCm.NCM.pr_k naq_78) (150 + (150 + (150 + (150))))%nat nabc_79 nakx_79 nal_79_4 nast_79 nabk79 nakk79 nafk79 nalq79 nara79 H0) as H. change (AsanStartupCertNCm.NCM.pr_k naq_78) with naq_79 in H. exact H. Qed.
Definition nar_80 : cres := CK 2957 nast_79 (StartupHSMach.HSM.cutl HZ 1 naq_79).
Local Strategy expand [nar_80].
Definition nast_80 : acs := StartupHSMach.HSM.hole_st nar_80 nast_79.
Local Strategy expand [nast_80].
Definition naq_80 : plan := StartupHSMach.HSM.rest 1 naq_79.
Local Strategy expand [naq_80].
Lemma napc80 : nar_80 = CErr 4 (PHandoff HZ) nast_80.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_80)). Qed.
Lemma naln80 : StartupHSMach.HSM.lin 1 naq_79 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae80 : CK 2957 nast_79 naq_79 = CK 2956 nast_80 naq_80.
Proof. pose proof napc80 as H0. unfold nar_80 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2956 2957 None nast_79 naq_79 nast_80 nahz naln80 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_79) with naq_80 in H. exact H. Qed.
Definition nar_81 : cres := CK 2956 nast_80 (StartupHSMach.HSM.cutl HZ 1 naq_80).
Local Strategy expand [nar_81].
Definition nast_81 : acs := StartupHSMach.HSM.hole_st nar_81 nast_80.
Local Strategy expand [nast_81].
Definition naq_81 : plan := StartupHSMach.HSM.rest 1 naq_80.
Local Strategy expand [naq_81].
Lemma napc81 : nar_81 = CErr 4 (PHandoff HZ) nast_81.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_81)). Qed.
Lemma naln81 : StartupHSMach.HSM.lin 1 naq_80 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae81 : CK 2956 nast_80 naq_80 = CK 2955 nast_81 naq_81.
Proof. pose proof napc81 as H0. unfold nar_81 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2955 2956 None nast_80 naq_80 nast_81 nahz naln81 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_80) with naq_81 in H. exact H. Qed.
Definition nar_82 : cres := CK 2955 nast_81 (StartupHSMach.HSM.cutl HZ 1 naq_81).
Local Strategy expand [nar_82].
Definition nast_82 : acs := StartupHSMach.HSM.hole_st nar_82 nast_81.
Local Strategy expand [nast_82].
Definition naq_82 : plan := StartupHSMach.HSM.rest 1 naq_81.
Local Strategy expand [naq_82].
Lemma napc82 : nar_82 = CErr 4 (PHandoff HZ) nast_82.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_82)). Qed.
Lemma naln82 : StartupHSMach.HSM.lin 1 naq_81 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae82 : CK 2955 nast_81 naq_81 = CK 2954 nast_82 naq_82.
Proof. pose proof napc82 as H0. unfold nar_82 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2954 2955 None nast_81 naq_81 nast_82 nahz naln82 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_81) with naq_82 in H. exact H. Qed.
Definition naW_83 : nat := 25.
Definition nabc_83 := StartupHSRunCut.RCUT.rcut_bc nast_82.
Local Strategy expand [nabc_83].
Definition nakx_83 := StartupHSRunCut.RCUT.rcut_kx nast_82.
Local Strategy expand [nakx_83].
Definition nal_83_1 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_83 nakx_83 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_82 ++ STOPS BOTH) naW_83 (StartupHSRunCut.RCUT.rcut_start nast_82).
Local Strategy expand [nal_83_1].
Lemma naw83_1 : AsanStartupCertNCm.NCM.warm_rcl nal_83_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_83_2 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_83 nakx_83 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_82 ++ STOPS BOTH) naW_83 nal_83_1.
Local Strategy expand [nal_83_2].
Lemma naw83_2 : AsanStartupCertNCm.NCM.warm_rcl nal_83_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_83_3 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_83 nakx_83 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_82 ++ STOPS BOTH) naW_83 nal_83_2.
Local Strategy expand [nal_83_3].
Lemma naw83_3 : AsanStartupCertNCm.NCM.warm_rcl nal_83_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_83_4 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_83 nakx_83 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_82 ++ STOPS BOTH) naW_83 nal_83_3.
Local Strategy expand [nal_83_4].
Lemma naw83_4 : AsanStartupCertNCm.NCM.warm_rcl nal_83_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_83_5 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_83 nakx_83 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_82 ++ STOPS BOTH) naW_83 nal_83_4.
Local Strategy expand [nal_83_5].
Lemma naw83_5 : AsanStartupCertNCm.NCM.warm_rcl nal_83_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_83_6 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_83 nakx_83 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_82 ++ STOPS BOTH) naW_83 nal_83_5.
Local Strategy expand [nal_83_6].
Lemma naw83_6 : AsanStartupCertNCm.NCM.warm_rcl nal_83_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_83_7 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_83 nakx_83 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_82 ++ STOPS BOTH) naW_83 nal_83_6.
Local Strategy expand [nal_83_7].
Lemma naw83_7 : AsanStartupCertNCm.NCM.warm_rcl nal_83_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_83_8 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_83 nakx_83 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_82 ++ STOPS BOTH) naW_83 nal_83_7.
Local Strategy expand [nal_83_8].
Lemma naw83_8 : AsanStartupCertNCm.NCM.warm_rcl nal_83_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_83_9 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_83 nakx_83 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_82 ++ STOPS BOTH) naW_83 nal_83_8.
Local Strategy expand [nal_83_9].
Lemma naw83_9 : AsanStartupCertNCm.NCM.warm_rcl nal_83_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_83_10 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_83 nakx_83 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_82 ++ STOPS BOTH) naW_83 nal_83_9.
Local Strategy expand [nal_83_10].
Lemma naw83_10 : AsanStartupCertNCm.NCM.warm_rcl nal_83_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_83_11 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_83 nakx_83 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_82 ++ STOPS BOTH) naW_83 nal_83_10.
Local Strategy expand [nal_83_11].
Lemma naw83_11 : AsanStartupCertNCm.NCM.warm_rcl nal_83_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_83_12 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_83 nakx_83 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_82 ++ STOPS BOTH) naW_83 nal_83_11.
Local Strategy expand [nal_83_12].
Lemma naw83_12 : AsanStartupCertNCm.NCM.warm_rcl nal_83_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_83_13 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_83 nakx_83 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_82 ++ STOPS BOTH) naW_83 nal_83_12.
Local Strategy expand [nal_83_13].
Lemma naw83_13 : AsanStartupCertNCm.NCM.warm_rcl nal_83_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_83_14 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_83 nakx_83 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_82 ++ STOPS BOTH) naW_83 nal_83_13.
Local Strategy expand [nal_83_14].
Lemma naw83_14 : AsanStartupCertNCm.NCM.warm_rcl nal_83_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_83_15 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_83 nakx_83 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_82 ++ STOPS BOTH) naW_83 nal_83_14.
Local Strategy expand [nal_83_15].
Lemma naw83_15 : AsanStartupCertNCm.NCM.warm_rcl nal_83_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_83_16 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_83 nakx_83 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_82 ++ STOPS BOTH) naW_83 nal_83_15.
Local Strategy expand [nal_83_16].
Lemma naw83_16 : AsanStartupCertNCm.NCM.warm_rcl nal_83_16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_83_17 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_83 nakx_83 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_82 ++ STOPS BOTH) naW_83 nal_83_16.
Local Strategy expand [nal_83_17].
Lemma naw83_17 : AsanStartupCertNCm.NCM.warm_rcl nal_83_17 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_83_18 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_83 nakx_83 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_82 ++ STOPS BOTH) naW_83 nal_83_17.
Local Strategy expand [nal_83_18].
Lemma naw83_18 : AsanStartupCertNCm.NCM.warm_rcl nal_83_18 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_83_19 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_83 nakx_83 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_82 ++ STOPS BOTH) naW_83 nal_83_18.
Local Strategy expand [nal_83_19].
Lemma naw83_19 : AsanStartupCertNCm.NCM.warm_rcl nal_83_19 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_83_20 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_83 nakx_83 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_82 ++ STOPS BOTH) naW_83 nal_83_19.
Local Strategy expand [nal_83_20].
Lemma naw83_20 : AsanStartupCertNCm.NCM.warm_rcl nal_83_20 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_83_21 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_83 nakx_83 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_82 ++ STOPS BOTH) naW_83 nal_83_20.
Local Strategy expand [nal_83_21].
Lemma naw83_21 : AsanStartupCertNCm.NCM.warm_rcl nal_83_21 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_83_22 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_83 nakx_83 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_82 ++ STOPS BOTH) naW_83 nal_83_21.
Local Strategy expand [nal_83_22].
Lemma naw83_22 : AsanStartupCertNCm.NCM.warm_rcl nal_83_22 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_83_23 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_83 nakx_83 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_82 ++ STOPS BOTH) naW_83 nal_83_22.
Local Strategy expand [nal_83_23].
Lemma naw83_23 : AsanStartupCertNCm.NCM.warm_rcl nal_83_23 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_83_24 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_83 nakx_83 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_82 ++ STOPS BOTH) naW_83 nal_83_23.
Local Strategy expand [nal_83_24].
Lemma naw83_24 : AsanStartupCertNCm.NCM.warm_rcl nal_83_24 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nafs_83 : sym_state := StartupHSRunCut.RCUT.rcut_fin ASEGS nabc_83 nakx_83 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_82 ++ STOPS BOTH) (BF - (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83))))))))))))))))))))))))%nat) nal_83_24.
Local Strategy expand [nafs_83].
Lemma nawf83 : StartupHSMach.HSM.warm_ss nafs_83 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nalg_83 : list sentry := StartupHSMach.HSM.cl_log nafs_83.
Local Strategy expand [nalg_83].
Lemma nawg83 : StartupHSMach.HSM.warm_list nalg_83 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_83_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [naxc_83_8].
Definition naxc_83_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_83 (StartupHSMach.HSM.win nalg_83 7 8 (length nalg_83)) naxc_83_8.
Local Strategy expand [naxc_83_7].
Lemma nawx83_7 : StartupHSMach.HSM.warm_pair naxc_83_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_83_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_83 (StartupHSMach.HSM.win nalg_83 6 8 (length nalg_83)) naxc_83_7.
Local Strategy expand [naxc_83_6].
Lemma nawx83_6 : StartupHSMach.HSM.warm_pair naxc_83_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_83_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_83 (StartupHSMach.HSM.win nalg_83 5 8 (length nalg_83)) naxc_83_6.
Local Strategy expand [naxc_83_5].
Lemma nawx83_5 : StartupHSMach.HSM.warm_pair naxc_83_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_83_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_83 (StartupHSMach.HSM.win nalg_83 4 8 (length nalg_83)) naxc_83_5.
Local Strategy expand [naxc_83_4].
Lemma nawx83_4 : StartupHSMach.HSM.warm_pair naxc_83_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_83_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_83 (StartupHSMach.HSM.win nalg_83 3 8 (length nalg_83)) naxc_83_4.
Local Strategy expand [naxc_83_3].
Lemma nawx83_3 : StartupHSMach.HSM.warm_pair naxc_83_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_83_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_83 (StartupHSMach.HSM.win nalg_83 2 8 (length nalg_83)) naxc_83_3.
Local Strategy expand [naxc_83_2].
Lemma nawx83_2 : StartupHSMach.HSM.warm_pair naxc_83_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_83_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_83 (StartupHSMach.HSM.win nalg_83 1 8 (length nalg_83)) naxc_83_2.
Local Strategy expand [naxc_83_1].
Lemma nawx83_1 : StartupHSMach.HSM.warm_pair naxc_83_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_83_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_83 (StartupHSMach.HSM.win nalg_83 0 8 (length nalg_83)) naxc_83_1.
Local Strategy expand [naxc_83_0].
Lemma nawx83_0 : StartupHSMach.HSM.warm_pair naxc_83_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma naxE83 : AxSymExec3B.AX2B.mk_stxs nabc_83 nalg_83 AxSymExec3B.AX2B.nt_empty = naxc_83_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win nabc_83 nalg_83 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition nasc_83 := StartupHSMach.HSM.cl_scan nabc_83 nafs_83 naxc_83_0.
Local Strategy expand [nasc_83].
Lemma naws83 : StartupHSMach.HSM.warm_pair nasc_83 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nagl_83 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd nasc_83)) (fst naxc_83_0).
Local Strategy expand [nagl_83].
Lemma nawl83 : AsanStartupCertN2k.N2K.warm_pt nagl_83 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_83_0 : list kentry := AxSymExec3B.AX2B.entriesG nabc_83 (fst naxc_83_0) nagl_83 (StartupHSMach.HSM.win (s_know nafs_83) 0 4 (length (s_know nafs_83))) (StartupHSMach.HSM.win (fst (fst nasc_83)) 0 4 (length (s_know nafs_83))).
Local Strategy expand [naen_83_0].
Lemma nawe83_0 : StartupHSMach.HSM.warm_list naen_83_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_83_1 : list kentry := AxSymExec3B.AX2B.entriesG nabc_83 (fst naxc_83_0) nagl_83 (StartupHSMach.HSM.win (s_know nafs_83) 1 4 (length (s_know nafs_83))) (StartupHSMach.HSM.win (fst (fst nasc_83)) 1 4 (length (s_know nafs_83))).
Local Strategy expand [naen_83_1].
Lemma nawe83_1 : StartupHSMach.HSM.warm_list naen_83_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_83_2 : list kentry := AxSymExec3B.AX2B.entriesG nabc_83 (fst naxc_83_0) nagl_83 (StartupHSMach.HSM.win (s_know nafs_83) 2 4 (length (s_know nafs_83))) (StartupHSMach.HSM.win (fst (fst nasc_83)) 2 4 (length (s_know nafs_83))).
Local Strategy expand [naen_83_2].
Lemma nawe83_2 : StartupHSMach.HSM.warm_list naen_83_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_83_3 : list kentry := AxSymExec3B.AX2B.entriesG nabc_83 (fst naxc_83_0) nagl_83 (StartupHSMach.HSM.win (s_know nafs_83) 3 4 (length (s_know nafs_83))) (StartupHSMach.HSM.win (fst (fst nasc_83)) 3 4 (length (s_know nafs_83))).
Local Strategy expand [naen_83_3].
Lemma nawe83_3 : StartupHSMach.HSM.warm_list naen_83_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_83 : list kentry := concat [naen_83_0; naen_83_1; naen_83_2; naen_83_3].
Local Strategy expand [naen_83].
Lemma naeE83 : AxSymExec3B.AX2B.entriesG nabc_83 (fst naxc_83_0) nagl_83 (s_know nafs_83) (fst (fst nasc_83)) = naen_83.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win nabc_83 (fst naxc_83_0) nagl_83 (s_know nafs_83) (fst (fst nasc_83)) 4 eq_refl). reflexivity. Qed.
Definition nast_83 : acs := StartupHSMach.HSM.cl_mk 207 nast_82 nafs_83 (StartupHSMach.HSM.cl_kn nafs_83 nalg_83 (StartupHSMach.HSM.cl_sp nabc_83 naxc_83_0) naen_83).
Local Strategy expand [nast_83].
Lemma nawa83 : StartupHSMach.HSM.warm_acs nast_83 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naq_83 : plan := StartupHSMach.HSM.rest 1 naq_82.
Local Strategy expand [naq_83].
Lemma nagE83 : StartupHSMach.HSM.cl_log nafs_83 = nalg_83.
Proof. exact eq_refl. Qed.
Lemma naxF83 : StartupHSMach.HSM.cl_stx nabc_83 nalg_83 = naxc_83_0.
Proof. exact naxE83. Qed.
Lemma nasE83 : StartupHSMach.HSM.cl_scan nabc_83 nafs_83 naxc_83_0 = nasc_83.
Proof. exact eq_refl. Qed.
Lemma nalE83 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd nasc_83)) (fst naxc_83_0) = nagl_83.
Proof. exact eq_refl. Qed.
Lemma naeF83 : StartupHSMach.HSM.cl_en nabc_83 nafs_83 naxc_83_0 (StartupHSMach.HSM.cl_scan nabc_83 nafs_83 naxc_83_0) = naen_83.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite nasE83. rewrite nalE83. exact naeE83. Qed.
Lemma nacc83 : StartupHSRunCut.RCUT.rcut_close 207 nabc_83 nast_82 nafs_83 = Some nast_83.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts 207 nabc_83 nast_82 nafs_83). rewrite nagE83. rewrite naxF83. rewrite naeF83. exact eq_refl. Qed.
Lemma nara83 : StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_83 nakx_83 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_82 ++ STOPS BOTH) (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83))))))))))))))))))))))))%nat (StartupHSRunCut.RCUT.rcut_start nast_82) = nal_83_24.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_83_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_83_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_83_3; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_83_4; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_83_5; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_83_6; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_83_7; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_83_8; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_83_9; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_83_10; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_83_11; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_83_12; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_83_13; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_83_14; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_83_15; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_83_16; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_83_17; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_83_18; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_83_19; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_83_20; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_83_21; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_83_22; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_83_23; reflexivity|]. unfold nal_83_24; reflexivity. Qed.
Lemma nabk83 : StartupHSRunCut.RCUT.rcut_bc nast_82 = nabc_83.
Proof. unfold nabc_83. reflexivity. Qed.
Lemma nakk83 : StartupHSRunCut.RCUT.rcut_kx nast_82 = nakx_83.
Proof. unfold nakx_83. reflexivity. Qed.
Lemma naqr83 : naq_82 = PRun (AsanStartupCertNCm.NCM.pr_stops naq_82) (AsanStartupCertNCm.NCM.pr_k naq_82).
Proof. vm_cast_no_check (@eq_refl plan naq_82). Qed.
Lemma nafk83 : fresh_ok 207 nast_82 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nalq83 : Nat.leb (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83))))))))))))))))))))))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae83 : CK 2954 nast_82 naq_82 = CK 2953 nast_83 naq_83.
Proof. pose proof nacc83 as H0. unfold nafs_83 in H0. refine (eq_trans (f_equal (fun p => CK 2954 nast_82 p) naqr83) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2953 nast_82 (AsanStartupCertNCm.NCM.pr_stops naq_82) (AsanStartupCertNCm.NCM.pr_k naq_82) (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83 + (naW_83))))))))))))))))))))))))%nat nabc_83 nakx_83 nal_83_24 nast_83 nabk83 nakk83 nafk83 nalq83 nara83 H0) as H. change (AsanStartupCertNCm.NCM.pr_k naq_82) with naq_83 in H. exact H. Qed.
Definition nar_84 : cres := CK 2953 nast_83 (StartupHSMach.HSM.cutl HZ 1 naq_83).
Local Strategy expand [nar_84].
Definition nast_84 : acs := StartupHSMach.HSM.hole_st nar_84 nast_83.
Local Strategy expand [nast_84].
Definition naq_84 : plan := StartupHSMach.HSM.rest 1 naq_83.
Local Strategy expand [naq_84].
Lemma napc84 : nar_84 = CErr 4 (PHandoff HZ) nast_84.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_84)). Qed.
Lemma naln84 : StartupHSMach.HSM.lin 1 naq_83 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae84 : CK 2953 nast_83 naq_83 = CK 2952 nast_84 naq_84.
Proof. pose proof napc84 as H0. unfold nar_84 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2952 2953 None nast_83 naq_83 nast_84 nahz naln84 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_83) with naq_84 in H. exact H. Qed.
Definition nar_85 : cres := CK 2952 nast_84 (StartupHSMach.HSM.cutl HZ 1 naq_84).
Local Strategy expand [nar_85].
Definition nast_85 : acs := StartupHSMach.HSM.hole_st nar_85 nast_84.
Local Strategy expand [nast_85].
Definition naq_85 : plan := StartupHSMach.HSM.rest 1 naq_84.
Local Strategy expand [naq_85].
Lemma napc85 : nar_85 = CErr 4 (PHandoff HZ) nast_85.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_85)). Qed.
Lemma naln85 : StartupHSMach.HSM.lin 1 naq_84 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae85 : CK 2952 nast_84 naq_84 = CK 2951 nast_85 naq_85.
Proof. pose proof napc85 as H0. unfold nar_85 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2951 2952 None nast_84 naq_84 nast_85 nahz naln85 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_84) with naq_85 in H. exact H. Qed.
Definition nar_86 : cres := CK 2951 nast_85 (StartupHSMach.HSM.cutl HZ 1 naq_85).
Local Strategy expand [nar_86].
Definition nast_86 : acs := StartupHSMach.HSM.hole_st nar_86 nast_85.
Local Strategy expand [nast_86].
Definition naq_86 : plan := StartupHSMach.HSM.rest 1 naq_85.
Local Strategy expand [naq_86].
Lemma napc86 : nar_86 = CErr 4 (PHandoff HZ) nast_86.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_86)). Qed.
Lemma naln86 : StartupHSMach.HSM.lin 1 naq_85 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae86 : CK 2951 nast_85 naq_85 = CK 2950 nast_86 naq_86.
Proof. pose proof napc86 as H0. unfold nar_86 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2950 2951 None nast_85 naq_85 nast_86 nahz naln86 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_85) with naq_86 in H. exact H. Qed.
Definition nabc_87 := StartupHSRunCut.RCUT.rcut_bc nast_86.
Local Strategy expand [nabc_87].
Definition nakx_87 := StartupHSRunCut.RCUT.rcut_kx nast_86.
Local Strategy expand [nakx_87].
Definition nal_87_1 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_87 nakx_87 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_86 ++ STOPS BOTH) 150 (StartupHSRunCut.RCUT.rcut_start nast_86).
Local Strategy expand [nal_87_1].
Lemma naw87_1 : AsanStartupCertNCm.NCM.warm_rcl nal_87_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_87_2 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_87 nakx_87 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_86 ++ STOPS BOTH) 150 nal_87_1.
Local Strategy expand [nal_87_2].
Lemma naw87_2 : AsanStartupCertNCm.NCM.warm_rcl nal_87_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_87_3 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_87 nakx_87 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_86 ++ STOPS BOTH) 150 nal_87_2.
Local Strategy expand [nal_87_3].
Lemma naw87_3 : AsanStartupCertNCm.NCM.warm_rcl nal_87_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_87_4 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_87 nakx_87 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_86 ++ STOPS BOTH) 150 nal_87_3.
Local Strategy expand [nal_87_4].
Lemma naw87_4 : AsanStartupCertNCm.NCM.warm_rcl nal_87_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nafs_87 : sym_state := StartupHSRunCut.RCUT.rcut_fin ASEGS nabc_87 nakx_87 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_86 ++ STOPS BOTH) (BF - (150 + (150 + (150 + (150))))%nat) nal_87_4.
Local Strategy expand [nafs_87].
Lemma nawf87 : StartupHSMach.HSM.warm_ss nafs_87 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nalg_87 : list sentry := StartupHSMach.HSM.cl_log nafs_87.
Local Strategy expand [nalg_87].
Lemma nawg87 : StartupHSMach.HSM.warm_list nalg_87 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_87_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [naxc_87_8].
Definition naxc_87_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_87 (StartupHSMach.HSM.win nalg_87 7 8 (length nalg_87)) naxc_87_8.
Local Strategy expand [naxc_87_7].
Lemma nawx87_7 : StartupHSMach.HSM.warm_pair naxc_87_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_87_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_87 (StartupHSMach.HSM.win nalg_87 6 8 (length nalg_87)) naxc_87_7.
Local Strategy expand [naxc_87_6].
Lemma nawx87_6 : StartupHSMach.HSM.warm_pair naxc_87_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_87_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_87 (StartupHSMach.HSM.win nalg_87 5 8 (length nalg_87)) naxc_87_6.
Local Strategy expand [naxc_87_5].
Lemma nawx87_5 : StartupHSMach.HSM.warm_pair naxc_87_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_87_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_87 (StartupHSMach.HSM.win nalg_87 4 8 (length nalg_87)) naxc_87_5.
Local Strategy expand [naxc_87_4].
Lemma nawx87_4 : StartupHSMach.HSM.warm_pair naxc_87_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_87_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_87 (StartupHSMach.HSM.win nalg_87 3 8 (length nalg_87)) naxc_87_4.
Local Strategy expand [naxc_87_3].
Lemma nawx87_3 : StartupHSMach.HSM.warm_pair naxc_87_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_87_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_87 (StartupHSMach.HSM.win nalg_87 2 8 (length nalg_87)) naxc_87_3.
Local Strategy expand [naxc_87_2].
Lemma nawx87_2 : StartupHSMach.HSM.warm_pair naxc_87_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_87_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_87 (StartupHSMach.HSM.win nalg_87 1 8 (length nalg_87)) naxc_87_2.
Local Strategy expand [naxc_87_1].
Lemma nawx87_1 : StartupHSMach.HSM.warm_pair naxc_87_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_87_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_87 (StartupHSMach.HSM.win nalg_87 0 8 (length nalg_87)) naxc_87_1.
Local Strategy expand [naxc_87_0].
Lemma nawx87_0 : StartupHSMach.HSM.warm_pair naxc_87_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma naxE87 : AxSymExec3B.AX2B.mk_stxs nabc_87 nalg_87 AxSymExec3B.AX2B.nt_empty = naxc_87_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win nabc_87 nalg_87 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition nasc_87 := StartupHSMach.HSM.cl_scan nabc_87 nafs_87 naxc_87_0.
Local Strategy expand [nasc_87].
Lemma naws87 : StartupHSMach.HSM.warm_pair nasc_87 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nagl_87 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd nasc_87)) (fst naxc_87_0).
Local Strategy expand [nagl_87].
Lemma nawl87 : AsanStartupCertN2k.N2K.warm_pt nagl_87 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_87_0 : list kentry := AxSymExec3B.AX2B.entriesG nabc_87 (fst naxc_87_0) nagl_87 (StartupHSMach.HSM.win (s_know nafs_87) 0 4 (length (s_know nafs_87))) (StartupHSMach.HSM.win (fst (fst nasc_87)) 0 4 (length (s_know nafs_87))).
Local Strategy expand [naen_87_0].
Lemma nawe87_0 : StartupHSMach.HSM.warm_list naen_87_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_87_1 : list kentry := AxSymExec3B.AX2B.entriesG nabc_87 (fst naxc_87_0) nagl_87 (StartupHSMach.HSM.win (s_know nafs_87) 1 4 (length (s_know nafs_87))) (StartupHSMach.HSM.win (fst (fst nasc_87)) 1 4 (length (s_know nafs_87))).
Local Strategy expand [naen_87_1].
Lemma nawe87_1 : StartupHSMach.HSM.warm_list naen_87_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_87_2 : list kentry := AxSymExec3B.AX2B.entriesG nabc_87 (fst naxc_87_0) nagl_87 (StartupHSMach.HSM.win (s_know nafs_87) 2 4 (length (s_know nafs_87))) (StartupHSMach.HSM.win (fst (fst nasc_87)) 2 4 (length (s_know nafs_87))).
Local Strategy expand [naen_87_2].
Lemma nawe87_2 : StartupHSMach.HSM.warm_list naen_87_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_87_3 : list kentry := AxSymExec3B.AX2B.entriesG nabc_87 (fst naxc_87_0) nagl_87 (StartupHSMach.HSM.win (s_know nafs_87) 3 4 (length (s_know nafs_87))) (StartupHSMach.HSM.win (fst (fst nasc_87)) 3 4 (length (s_know nafs_87))).
Local Strategy expand [naen_87_3].
Lemma nawe87_3 : StartupHSMach.HSM.warm_list naen_87_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_87 : list kentry := concat [naen_87_0; naen_87_1; naen_87_2; naen_87_3].
Local Strategy expand [naen_87].
Lemma naeE87 : AxSymExec3B.AX2B.entriesG nabc_87 (fst naxc_87_0) nagl_87 (s_know nafs_87) (fst (fst nasc_87)) = naen_87.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win nabc_87 (fst naxc_87_0) nagl_87 (s_know nafs_87) (fst (fst nasc_87)) 4 eq_refl). reflexivity. Qed.
Definition nast_87 : acs := StartupHSMach.HSM.cl_mk 207 nast_86 nafs_87 (StartupHSMach.HSM.cl_kn nafs_87 nalg_87 (StartupHSMach.HSM.cl_sp nabc_87 naxc_87_0) naen_87).
Local Strategy expand [nast_87].
Lemma nawa87 : StartupHSMach.HSM.warm_acs nast_87 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naq_87 : plan := StartupHSMach.HSM.rest 1 naq_86.
Local Strategy expand [naq_87].
Lemma nagE87 : StartupHSMach.HSM.cl_log nafs_87 = nalg_87.
Proof. exact eq_refl. Qed.
Lemma naxF87 : StartupHSMach.HSM.cl_stx nabc_87 nalg_87 = naxc_87_0.
Proof. exact naxE87. Qed.
Lemma nasE87 : StartupHSMach.HSM.cl_scan nabc_87 nafs_87 naxc_87_0 = nasc_87.
Proof. exact eq_refl. Qed.
Lemma nalE87 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd nasc_87)) (fst naxc_87_0) = nagl_87.
Proof. exact eq_refl. Qed.
Lemma naeF87 : StartupHSMach.HSM.cl_en nabc_87 nafs_87 naxc_87_0 (StartupHSMach.HSM.cl_scan nabc_87 nafs_87 naxc_87_0) = naen_87.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite nasE87. rewrite nalE87. exact naeE87. Qed.
Lemma nacc87 : StartupHSRunCut.RCUT.rcut_close 207 nabc_87 nast_86 nafs_87 = Some nast_87.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts 207 nabc_87 nast_86 nafs_87). rewrite nagE87. rewrite naxF87. rewrite naeF87. exact eq_refl. Qed.
Lemma nara87 : StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_87 nakx_87 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_86 ++ STOPS BOTH) (150 + (150 + (150 + (150))))%nat (StartupHSRunCut.RCUT.rcut_start nast_86) = nal_87_4.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_87_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_87_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_87_3; reflexivity|]. unfold nal_87_4; reflexivity. Qed.
Lemma nabk87 : StartupHSRunCut.RCUT.rcut_bc nast_86 = nabc_87.
Proof. unfold nabc_87. reflexivity. Qed.
Lemma nakk87 : StartupHSRunCut.RCUT.rcut_kx nast_86 = nakx_87.
Proof. unfold nakx_87. reflexivity. Qed.
Lemma naqr87 : naq_86 = PRun (AsanStartupCertNCm.NCM.pr_stops naq_86) (AsanStartupCertNCm.NCM.pr_k naq_86).
Proof. vm_cast_no_check (@eq_refl plan naq_86). Qed.
Lemma nafk87 : fresh_ok 207 nast_86 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nalq87 : Nat.leb (150 + (150 + (150 + (150))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae87 : CK 2950 nast_86 naq_86 = CK 2949 nast_87 naq_87.
Proof. pose proof nacc87 as H0. unfold nafs_87 in H0. refine (eq_trans (f_equal (fun p => CK 2950 nast_86 p) naqr87) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2949 nast_86 (AsanStartupCertNCm.NCM.pr_stops naq_86) (AsanStartupCertNCm.NCM.pr_k naq_86) (150 + (150 + (150 + (150))))%nat nabc_87 nakx_87 nal_87_4 nast_87 nabk87 nakk87 nafk87 nalq87 nara87 H0) as H. change (AsanStartupCertNCm.NCM.pr_k naq_86) with naq_87 in H. exact H. Qed.
Definition nar_88 : cres := CK 2949 nast_87 (StartupHSMach.HSM.cutl HZ 1 naq_87).
Local Strategy expand [nar_88].
Definition nast_88 : acs := StartupHSMach.HSM.hole_st nar_88 nast_87.
Local Strategy expand [nast_88].
Definition naq_88 : plan := StartupHSMach.HSM.rest 1 naq_87.
Local Strategy expand [naq_88].
Lemma napc88 : nar_88 = CErr 4 (PHandoff HZ) nast_88.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_88)). Qed.
Lemma naln88 : StartupHSMach.HSM.lin 1 naq_87 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae88 : CK 2949 nast_87 naq_87 = CK 2948 nast_88 naq_88.
Proof. pose proof napc88 as H0. unfold nar_88 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2948 2949 None nast_87 naq_87 nast_88 nahz naln88 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_87) with naq_88 in H. exact H. Qed.
Definition nar_89 : cres := CK 2948 nast_88 (StartupHSMach.HSM.cutl HZ 1 naq_88).
Local Strategy expand [nar_89].
Definition nast_89 : acs := StartupHSMach.HSM.hole_st nar_89 nast_88.
Local Strategy expand [nast_89].
Definition naq_89 : plan := StartupHSMach.HSM.rest 1 naq_88.
Local Strategy expand [naq_89].
Lemma napc89 : nar_89 = CErr 4 (PHandoff HZ) nast_89.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_89)). Qed.
Lemma naln89 : StartupHSMach.HSM.lin 1 naq_88 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae89 : CK 2948 nast_88 naq_88 = CK 2947 nast_89 naq_89.
Proof. pose proof napc89 as H0. unfold nar_89 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2947 2948 None nast_88 naq_88 nast_89 nahz naln89 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_88) with naq_89 in H. exact H. Qed.
Definition nar_90 : cres := CK 2947 nast_89 (StartupHSMach.HSM.cutl HZ 1 naq_89).
Local Strategy expand [nar_90].
Definition nast_90 : acs := StartupHSMach.HSM.hole_st nar_90 nast_89.
Local Strategy expand [nast_90].
Definition naq_90 : plan := StartupHSMach.HSM.rest 1 naq_89.
Local Strategy expand [naq_90].
Lemma napc90 : nar_90 = CErr 4 (PHandoff HZ) nast_90.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_90)). Qed.
Lemma naln90 : StartupHSMach.HSM.lin 1 naq_89 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae90 : CK 2947 nast_89 naq_89 = CK 2946 nast_90 naq_90.
Proof. pose proof napc90 as H0. unfold nar_90 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2946 2947 None nast_89 naq_89 nast_90 nahz naln90 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_89) with naq_90 in H. exact H. Qed.
Definition nar_91 : cres := CK 2946 nast_90 (StartupHSMach.HSM.cutl HZ 1 naq_90).
Local Strategy expand [nar_91].
Definition nast_91 : acs := StartupHSMach.HSM.hole_st nar_91 nast_90.
Local Strategy expand [nast_91].
Definition naq_91 : plan := StartupHSMach.HSM.rest 1 naq_90.
Local Strategy expand [naq_91].
Lemma napc91 : nar_91 = CErr 4 (PHandoff HZ) nast_91.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_91)). Qed.
Lemma naln91 : StartupHSMach.HSM.lin 1 naq_90 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae91 : CK 2946 nast_90 naq_90 = CK 2945 nast_91 naq_91.
Proof. pose proof napc91 as H0. unfold nar_91 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2945 2946 None nast_90 naq_90 nast_91 nahz naln91 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_90) with naq_91 in H. exact H. Qed.
Definition nar_92 : cres := CK 2945 nast_91 (StartupHSMach.HSM.cutl HZ 1 naq_91).
Local Strategy expand [nar_92].
Definition nast_92 : acs := StartupHSMach.HSM.hole_st nar_92 nast_91.
Local Strategy expand [nast_92].
Definition naq_92 : plan := StartupHSMach.HSM.rest 1 naq_91.
Local Strategy expand [naq_92].
Lemma napc92 : nar_92 = CErr 4 (PHandoff HZ) nast_92.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_92)). Qed.
Lemma naln92 : StartupHSMach.HSM.lin 1 naq_91 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae92 : CK 2945 nast_91 naq_91 = CK 2944 nast_92 naq_92.
Proof. pose proof napc92 as H0. unfold nar_92 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2944 2945 None nast_91 naq_91 nast_92 nahz naln92 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_91) with naq_92 in H. exact H. Qed.
Definition nar_93 : cres := CK 2944 nast_92 (StartupHSMach.HSM.cutl HZ 1 naq_92).
Local Strategy expand [nar_93].
Definition nast_93 : acs := StartupHSMach.HSM.hole_st nar_93 nast_92.
Local Strategy expand [nast_93].
Definition naq_93 : plan := StartupHSMach.HSM.rest 1 naq_92.
Local Strategy expand [naq_93].
Lemma napc93 : nar_93 = CErr 4 (PHandoff HZ) nast_93.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_93)). Qed.
Lemma naln93 : StartupHSMach.HSM.lin 1 naq_92 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae93 : CK 2944 nast_92 naq_92 = CK 2943 nast_93 naq_93.
Proof. pose proof napc93 as H0. unfold nar_93 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2943 2944 None nast_92 naq_92 nast_93 nahz naln93 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_92) with naq_93 in H. exact H. Qed.
Definition nar_94 : cres := CK 2943 nast_93 (StartupHSMach.HSM.cutl HZ 1 naq_93).
Local Strategy expand [nar_94].
Definition nast_94 : acs := StartupHSMach.HSM.hole_st nar_94 nast_93.
Local Strategy expand [nast_94].
Definition naq_94 : plan := StartupHSMach.HSM.rest 1 naq_93.
Local Strategy expand [naq_94].
Lemma napc94 : nar_94 = CErr 4 (PHandoff HZ) nast_94.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_94)). Qed.
Lemma naln94 : StartupHSMach.HSM.lin 1 naq_93 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae94 : CK 2943 nast_93 naq_93 = CK 2942 nast_94 naq_94.
Proof. pose proof napc94 as H0. unfold nar_94 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2942 2943 None nast_93 naq_93 nast_94 nahz naln94 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_93) with naq_94 in H. exact H. Qed.
Definition nar_95 : cres := CK 2942 nast_94 (StartupHSMach.HSM.cutl HZ 1 naq_94).
Local Strategy expand [nar_95].
Definition nast_95 : acs := StartupHSMach.HSM.hole_st nar_95 nast_94.
Local Strategy expand [nast_95].
Definition naq_95 : plan := StartupHSMach.HSM.rest 1 naq_94.
Local Strategy expand [naq_95].
Lemma napc95 : nar_95 = CErr 4 (PHandoff HZ) nast_95.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_95)). Qed.
Lemma naln95 : StartupHSMach.HSM.lin 1 naq_94 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae95 : CK 2942 nast_94 naq_94 = CK 2941 nast_95 naq_95.
Proof. pose proof napc95 as H0. unfold nar_95 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2941 2942 None nast_94 naq_94 nast_95 nahz naln95 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_94) with naq_95 in H. exact H. Qed.
Definition nar_96 : cres := CK 2941 nast_95 (StartupHSMach.HSM.cutl HZ 1 naq_95).
Local Strategy expand [nar_96].
Definition nast_96 : acs := StartupHSMach.HSM.hole_st nar_96 nast_95.
Local Strategy expand [nast_96].
Definition naq_96 : plan := StartupHSMach.HSM.rest 1 naq_95.
Local Strategy expand [naq_96].
Lemma napc96 : nar_96 = CErr 4 (PHandoff HZ) nast_96.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_96)). Qed.
Lemma naln96 : StartupHSMach.HSM.lin 1 naq_95 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae96 : CK 2941 nast_95 naq_95 = CK 2940 nast_96 naq_96.
Proof. pose proof napc96 as H0. unfold nar_96 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2940 2941 None nast_95 naq_95 nast_96 nahz naln96 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_95) with naq_96 in H. exact H. Qed.
Definition nar_97 : cres := CK 2940 nast_96 (StartupHSMach.HSM.cutl HZ 1 naq_96).
Local Strategy expand [nar_97].
Definition nast_97 : acs := StartupHSMach.HSM.hole_st nar_97 nast_96.
Local Strategy expand [nast_97].
Definition naq_97 : plan := StartupHSMach.HSM.rest 1 naq_96.
Local Strategy expand [naq_97].
Lemma napc97 : nar_97 = CErr 4 (PHandoff HZ) nast_97.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_97)). Qed.
Lemma naln97 : StartupHSMach.HSM.lin 1 naq_96 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae97 : CK 2940 nast_96 naq_96 = CK 2939 nast_97 naq_97.
Proof. pose proof napc97 as H0. unfold nar_97 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2939 2940 None nast_96 naq_96 nast_97 nahz naln97 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_96) with naq_97 in H. exact H. Qed.
Definition nar_98 : cres := CK 2939 nast_97 (StartupHSMach.HSM.cutl HZ 1 naq_97).
Local Strategy expand [nar_98].
Definition nast_98 : acs := StartupHSMach.HSM.hole_st nar_98 nast_97.
Local Strategy expand [nast_98].
Definition naq_98 : plan := StartupHSMach.HSM.rest 1 naq_97.
Local Strategy expand [naq_98].
Lemma napc98 : nar_98 = CErr 4 (PHandoff HZ) nast_98.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_98)). Qed.
Lemma naln98 : StartupHSMach.HSM.lin 1 naq_97 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae98 : CK 2939 nast_97 naq_97 = CK 2938 nast_98 naq_98.
Proof. pose proof napc98 as H0. unfold nar_98 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2938 2939 None nast_97 naq_97 nast_98 nahz naln98 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_97) with naq_98 in H. exact H. Qed.
Definition nar_99 : cres := CK 2938 nast_98 (StartupHSMach.HSM.cutl HZ 1 naq_98).
Local Strategy expand [nar_99].
Definition nast_99 : acs := StartupHSMach.HSM.hole_st nar_99 nast_98.
Local Strategy expand [nast_99].
Definition naq_99 : plan := StartupHSMach.HSM.rest 1 naq_98.
Local Strategy expand [naq_99].
Lemma napc99 : nar_99 = CErr 4 (PHandoff HZ) nast_99.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_99)). Qed.
Lemma naln99 : StartupHSMach.HSM.lin 1 naq_98 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae99 : CK 2938 nast_98 naq_98 = CK 2937 nast_99 naq_99.
Proof. pose proof napc99 as H0. unfold nar_99 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2937 2938 None nast_98 naq_98 nast_99 nahz naln99 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_98) with naq_99 in H. exact H. Qed.
Definition nar_100 : cres := CK 2937 nast_99 (StartupHSMach.HSM.cutl HZ 1 naq_99).
Local Strategy expand [nar_100].
Definition nast_100 : acs := StartupHSMach.HSM.hole_st nar_100 nast_99.
Local Strategy expand [nast_100].
Definition naq_100 : plan := StartupHSMach.HSM.rest 1 naq_99.
Local Strategy expand [naq_100].
Lemma napc100 : nar_100 = CErr 4 (PHandoff HZ) nast_100.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_100)). Qed.
Lemma naln100 : StartupHSMach.HSM.lin 1 naq_99 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae100 : CK 2937 nast_99 naq_99 = CK 2936 nast_100 naq_100.
Proof. pose proof napc100 as H0. unfold nar_100 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2936 2937 None nast_99 naq_99 nast_100 nahz naln100 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_99) with naq_100 in H. exact H. Qed.
Definition nar_101 : cres := CK 2936 nast_100 (StartupHSMach.HSM.cutl HZ 1 naq_100).
Local Strategy expand [nar_101].
Definition nast_101 : acs := StartupHSMach.HSM.hole_st nar_101 nast_100.
Local Strategy expand [nast_101].
Definition naq_101 : plan := StartupHSMach.HSM.rest 1 naq_100.
Local Strategy expand [naq_101].
Lemma napc101 : nar_101 = CErr 4 (PHandoff HZ) nast_101.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_101)). Qed.
Lemma naln101 : StartupHSMach.HSM.lin 1 naq_100 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae101 : CK 2936 nast_100 naq_100 = CK 2935 nast_101 naq_101.
Proof. pose proof napc101 as H0. unfold nar_101 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2935 2936 None nast_100 naq_100 nast_101 nahz naln101 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_100) with naq_101 in H. exact H. Qed.
Definition nar_102 : cres := CK 2935 nast_101 (StartupHSMach.HSM.cutl HZ 1 naq_101).
Local Strategy expand [nar_102].
Definition nast_102 : acs := StartupHSMach.HSM.hole_st nar_102 nast_101.
Local Strategy expand [nast_102].
Definition naq_102 : plan := StartupHSMach.HSM.rest 1 naq_101.
Local Strategy expand [naq_102].
Lemma napc102 : nar_102 = CErr 4 (PHandoff HZ) nast_102.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_102)). Qed.
Lemma naln102 : StartupHSMach.HSM.lin 1 naq_101 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae102 : CK 2935 nast_101 naq_101 = CK 2934 nast_102 naq_102.
Proof. pose proof napc102 as H0. unfold nar_102 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2934 2935 None nast_101 naq_101 nast_102 nahz naln102 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_101) with naq_102 in H. exact H. Qed.
Definition nar_103 : cres := CK 2934 nast_102 (StartupHSMach.HSM.cutl HZ 1 naq_102).
Local Strategy expand [nar_103].
Definition nast_103 : acs := StartupHSMach.HSM.hole_st nar_103 nast_102.
Local Strategy expand [nast_103].
Definition naq_103 : plan := StartupHSMach.HSM.rest 1 naq_102.
Local Strategy expand [naq_103].
Lemma napc103 : nar_103 = CErr 4 (PHandoff HZ) nast_103.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_103)). Qed.
Lemma naln103 : StartupHSMach.HSM.lin 1 naq_102 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae103 : CK 2934 nast_102 naq_102 = CK 2933 nast_103 naq_103.
Proof. pose proof napc103 as H0. unfold nar_103 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2933 2934 None nast_102 naq_102 nast_103 nahz naln103 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_102) with naq_103 in H. exact H. Qed.
Lemma nahq2 : naq_103 = PHandoff (StartupHSMach.HSM.leaf_h naq_103).
Proof. vm_cast_no_check (@eq_refl plan naq_103). Qed.
Definition nach_2 : acs := StartupHSMach.HSM.opt_st (HSr (StartupHSMach.HSM.leaf_h naq_103)) nast_103.
Local Strategy expand [nach_2].
Lemma nahh2 : HSr (StartupHSMach.HSM.leaf_h naq_103) = Some nach_2.
Proof. vm_cast_no_check (@eq_refl (option acs) (Some nach_2)). Qed.
Lemma nahp2 : StartupHSMach.HSM.ent_pre nast_103 (Some nach_2) = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw2_0 : StartupHSMach.HSM.ent_win nast_103 (Some nach_2) 0 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw2_1 : StartupHSMach.HSM.ent_win nast_103 (Some nach_2) 1 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw2_2 : StartupHSMach.HSM.ent_win nast_103 (Some nach_2) 2 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw2_3 : StartupHSMach.HSM.ent_win nast_103 (Some nach_2) 3 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw2_4 : StartupHSMach.HSM.ent_win nast_103 (Some nach_2) 4 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw2_5 : StartupHSMach.HSM.ent_win nast_103 (Some nach_2) 5 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw2_6 : StartupHSMach.HSM.ent_win nast_103 (Some nach_2) 6 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw2_7 : StartupHSMach.HSM.ent_win nast_103 (Some nach_2) 7 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw2_8 : StartupHSMach.HSM.ent_win nast_103 (Some nach_2) 8 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw2_9 : StartupHSMach.HSM.ent_win nast_103 (Some nach_2) 9 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw2_10 : StartupHSMach.HSM.ent_win nast_103 (Some nach_2) 10 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw2_11 : StartupHSMach.HSM.ent_win nast_103 (Some nach_2) 11 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw2_12 : StartupHSMach.HSM.ent_win nast_103 (Some nach_2) 12 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw2_13 : StartupHSMach.HSM.ent_win nast_103 (Some nach_2) 13 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw2_14 : StartupHSMach.HSM.ent_win nast_103 (Some nach_2) 14 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw2_15 : StartupHSMach.HSM.ent_win nast_103 (Some nach_2) 15 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma naha2 : forallb (fun b => b) (map (fun i => StartupHSMach.HSM.ent_win nast_103 (Some nach_2) i 16) (seq 0 16)) = true.
Proof. cbn [seq map forallb]. rewrite nahw2_0, nahw2_1, nahw2_2, nahw2_3, nahw2_4, nahw2_5, nahw2_6, nahw2_7, nahw2_8, nahw2_9, nahw2_10, nahw2_11, nahw2_12, nahw2_13, nahw2_14, nahw2_15. reflexivity. Qed.
Lemma nalf2 : CK 2933 nast_103 naq_103 = COk (AsanStartupCertNCm.NCM.lf_sh naq_103).
Proof. refine (eq_trans (f_equal (fun p => CK 2933 nast_103 p) nahq2) _). refine (eq_trans (AsanStartupCertN2k.N2K.leaf_ok ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2932 nast_103 (StartupHSMach.HSM.leaf_h naq_103) nach_2 16 eq_refl nahh2 nahp2 naha2) _). vm_cast_no_check (@eq_refl cres (COk (AsanStartupCertNCm.NCM.lf_sh naq_103))). Qed.
Lemma napt_T_1 : CK 2971 nacsa_1 nacqa_1 = COk (AsanStartupCertNCm.NCM.lf_sh naq_65).
Proof. exact (eq_trans nae29 (eq_trans nae30 (eq_trans nae31 (eq_trans nae32 (eq_trans nae33 (eq_trans nae34 (eq_trans nae35 (eq_trans nae36 (eq_trans nae37 (eq_trans nae38 (eq_trans nae39 (eq_trans nae40 (eq_trans nae41 (eq_trans nae42 (eq_trans nae43 (eq_trans nae44 (eq_trans nae45 (eq_trans nae46 (eq_trans nae47 (eq_trans nae48 (eq_trans nae49 (eq_trans nae50 (eq_trans nae51 (eq_trans nae52 (eq_trans nae53 (eq_trans nae54 (eq_trans nae55 (eq_trans nae56 (eq_trans nae57 (eq_trans nae58 (eq_trans nae59 (eq_trans nae60 (eq_trans nae61 (eq_trans nae62 (eq_trans nae63 (eq_trans nae64 (eq_trans nae65 nalf1))))))))))))))))))))))))))))))))))))). Qed.
Lemma napt_T_2 : CK 2971 nacsb_1 nacqb_1 = COk (AsanStartupCertNCm.NCM.lf_sh naq_103).
Proof. exact (eq_trans nae66 (eq_trans nae67 (eq_trans nae68 (eq_trans nae69 (eq_trans nae70 (eq_trans nae71 (eq_trans nae72 (eq_trans nae73 (eq_trans nae74 (eq_trans nae75 (eq_trans nae76 (eq_trans nae77 (eq_trans nae78 (eq_trans nae79 (eq_trans nae80 (eq_trans nae81 (eq_trans nae82 (eq_trans nae83 (eq_trans nae84 (eq_trans nae85 (eq_trans nae86 (eq_trans nae87 (eq_trans nae88 (eq_trans nae89 (eq_trans nae90 (eq_trans nae91 (eq_trans nae92 (eq_trans nae93 (eq_trans nae94 (eq_trans nae95 (eq_trans nae96 (eq_trans nae97 (eq_trans nae98 (eq_trans nae99 (eq_trans nae100 (eq_trans nae101 (eq_trans nae102 (eq_trans nae103 nalf2)))))))))))))))))))))))))))))))))))))). Qed.
Lemma nacs1 : shape_eqb (AsanStartupCertNCm.NCM.lf_sh naq_65) (AsanStartupCertNCm.NCM.lf_sh naq_103) = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma napt_T : CK 3000 nast_0 naq_0 = COk (AsanStartupCertNCm.NCM.lf_sh naq_65).
Proof. exact (eq_trans nae1 (eq_trans nae2 (eq_trans nae3 (eq_trans nae4 (eq_trans nae5 (eq_trans nae6 (eq_trans nae7 (eq_trans nae8 (eq_trans nae9 (eq_trans nae10 (eq_trans nae11 (eq_trans nae12 (eq_trans nae13 (eq_trans nae14 (eq_trans nae15 (eq_trans nae16 (eq_trans nae17 (eq_trans nae18 (eq_trans nae19 (eq_trans nae20 (eq_trans nae21 (eq_trans nae22 (eq_trans nae23 (eq_trans nae24 (eq_trans nae25 (eq_trans nae26 (eq_trans nae27 (eq_trans nae28 (eq_trans (f_equal (fun p => CK 2972 nast_28 p) nacq1) (AsanStartupCertNAk.NAK.case2_both ASEGS ITv BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2971 nast_28 nacE_1 nacM_1 nacqa_1 nacqb_1 (AsanStartupCertNCm.NCM.lo_of nacer_1) (AsanStartupCertNCm.NCM.hi_of nacer_1) (AsanStartupCertNCm.NCM.lf_sh naq_65) (AsanStartupCertNCm.NCM.lf_sh naq_103) nacr1 nacm1 nack1_1 nack2_1 napt_T_1 napt_T_2 nacs1)))))))))))))))))))))))))))))). Qed.
Definition nash_f : shape := (AsanStartupCertNCm.NCM.lf_sh naq_65).
Local Strategy expand [nash_f].
Lemma nashE_f : nash_f = shapeB.
Proof. vm_cast_no_check (@eq_refl shape shapeB). Qed.
Lemma certBT_f : check ASEGS AHS.ITBn BOTH 207 LIMIT_T (XNS ASEGS BOTH 207 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0
  (AHC.HSB false) 0 400048 3000 None (AHC.stB false) startup_plan_segA = COk shapeB.
Proof.
  rewrite <- StartupHSTabs.HST.ITBv_eq. change (AHC.stB false) with nast_0. change startup_plan_segA with naq_0.
  fold StartupHSMach.HSM.BFUEL. rewrite <- nashE_f. exact napt_T.
Qed.
