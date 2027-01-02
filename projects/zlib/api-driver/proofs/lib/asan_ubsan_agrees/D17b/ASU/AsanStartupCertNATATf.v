(* SPDX-License-Identifier: MIT *)
(* This text of the T-limit start-up certificate of stage A on the ASan+UBSan image for CONFIG_RSEQ = false (startup_plan), checked in the kernel piece by piece:
   every piece state is a plain Definition and every piece lemma is about the piece's own constant, so each piece is
   computed once; the pieces are joined by StartupHSMach.cut_step / check_split_*, AsanStartupCertNCm.split_both_c,
   StartupHSRunCut.rcut_prun_step, AsanStartupCertN2k.leaf_ok and AsanStartupCertNAk's check_drop / drop_ok, case2_both
   and brk2_ok. The table chunks of StartupHSTabs are forced one per sentence. certAT_f joins the paths. *)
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
Local Notation ITv := StartupHSTabs.HST.IT0v.
Local Notation HSr := (AHC.HSA false).
(* chk's step budget (AsanHoleStates.chk's bfuel, a nat count, not an address), StartupHSMach's named constant *)
Local Notation BF := StartupHSMach.HSM.BFUEL.
Local Notation CK F cs p := (check ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF F None cs p).

Definition nawt_0 : bool := Eval vm_compute in StartupHSMach.HSM.warm StartupHSTabs.HST.T0_1.
Definition nawt_1 : bool := Eval vm_compute in StartupHSMach.HSM.warm StartupHSTabs.HST.T0_2a.
Definition nawt_2 : bool := Eval vm_compute in StartupHSMach.HSM.warm StartupHSTabs.HST.T0_2.
Definition nawt_3 : bool := Eval vm_compute in StartupHSMach.HSM.warm StartupHSTabs.HST.IT0v.
Lemma nahz : HSr HZ = None.
Proof. vm_cast_no_check (@eq_refl (option acs) None). Qed.

Definition nast_0 : acs := both_init false.
Local Strategy expand [nast_0].
Definition naq_0 : plan := startup_plan.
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
Proof. pose proof napc1 as H0. unfold nar_1 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2999 3000 None nast_0 naq_0 nast_1 nahz naln1 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_0) with naq_1 in H. exact H. Qed.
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
Proof. pose proof napc2 as H0. unfold nar_2 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2998 2999 None nast_1 naq_1 nast_2 nahz naln2 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_1) with naq_2 in H. exact H. Qed.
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
Proof. pose proof napc3 as H0. unfold nar_3 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2997 2998 None nast_2 naq_2 nast_3 nahz naln3 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_2) with naq_3 in H. exact H. Qed.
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
Proof. pose proof napc4 as H0. unfold nar_4 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2996 2997 None nast_3 naq_3 nast_4 nahz naln4 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_3) with naq_4 in H. exact H. Qed.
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
Proof. pose proof napc5 as H0. unfold nar_5 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2995 2996 None nast_4 naq_4 nast_5 nahz naln5 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_4) with naq_5 in H. exact H. Qed.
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
Proof. pose proof napc6 as H0. unfold nar_6 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2994 2995 None nast_5 naq_5 nast_6 nahz naln6 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_5) with naq_6 in H. exact H. Qed.
Definition nar_7 : cres := CK 2994 nast_6 (StartupHSMach.HSM.cutl HZ 1 naq_6).
Local Strategy expand [nar_7].
Definition nast_7 : acs := StartupHSMach.HSM.hole_st nar_7 nast_6.
Local Strategy expand [nast_7].
Definition naq_7 : plan := StartupHSMach.HSM.rest 1 naq_6.
Local Strategy expand [naq_7].
Lemma napc7 : nar_7 = CErr 4 (PHandoff HZ) nast_7.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_7)). Qed.
Lemma naln7 : StartupHSMach.HSM.lin 1 naq_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae7 : CK 2994 nast_6 naq_6 = CK 2993 nast_7 naq_7.
Proof. pose proof napc7 as H0. unfold nar_7 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2993 2994 None nast_6 naq_6 nast_7 nahz naln7 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_6) with naq_7 in H. exact H. Qed.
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
Proof. pose proof napc8 as H0. unfold nar_8 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2992 2993 None nast_7 naq_7 nast_8 nahz naln8 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_7) with naq_8 in H. exact H. Qed.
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
Proof. pose proof napc9 as H0. unfold nar_9 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2991 2992 None nast_8 naq_8 nast_9 nahz naln9 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_8) with naq_9 in H. exact H. Qed.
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
Proof. pose proof napc10 as H0. unfold nar_10 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2990 2991 None nast_9 naq_9 nast_10 nahz naln10 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_9) with naq_10 in H. exact H. Qed.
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
Proof. pose proof napc11 as H0. unfold nar_11 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2989 2990 None nast_10 naq_10 nast_11 nahz naln11 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_10) with naq_11 in H. exact H. Qed.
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
Proof. pose proof napc12 as H0. unfold nar_12 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2988 2989 None nast_11 naq_11 nast_12 nahz naln12 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_11) with naq_12 in H. exact H. Qed.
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
Proof. pose proof napc13 as H0. unfold nar_13 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2987 2988 None nast_12 naq_12 nast_13 nahz naln13 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_12) with naq_13 in H. exact H. Qed.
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
Proof. pose proof napc14 as H0. unfold nar_14 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2986 2987 None nast_13 naq_13 nast_14 nahz naln14 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_13) with naq_14 in H. exact H. Qed.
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
Proof. pose proof napc15 as H0. unfold nar_15 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2985 2986 None nast_14 naq_14 nast_15 nahz naln15 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_14) with naq_15 in H. exact H. Qed.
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
Proof. pose proof napc16 as H0. unfold nar_16 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2984 2985 None nast_15 naq_15 nast_16 nahz naln16 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_15) with naq_16 in H. exact H. Qed.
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
Proof. pose proof napc17 as H0. unfold nar_17 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2983 2984 None nast_16 naq_16 nast_17 nahz naln17 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_16) with naq_17 in H. exact H. Qed.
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
Proof. pose proof napc18 as H0. unfold nar_18 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2982 2983 None nast_17 naq_17 nast_18 nahz naln18 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_17) with naq_18 in H. exact H. Qed.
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
Proof. pose proof napc19 as H0. unfold nar_19 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2981 2982 None nast_18 naq_18 nast_19 nahz naln19 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_18) with naq_19 in H. exact H. Qed.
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
Proof. pose proof napc20 as H0. unfold nar_20 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2980 2981 None nast_19 naq_19 nast_20 nahz naln20 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_19) with naq_20 in H. exact H. Qed.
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
Proof. pose proof napc21 as H0. unfold nar_21 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2979 2980 None nast_20 naq_20 nast_21 nahz naln21 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_20) with naq_21 in H. exact H. Qed.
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
Proof. pose proof napc22 as H0. unfold nar_22 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2978 2979 None nast_21 naq_21 nast_22 nahz naln22 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_21) with naq_22 in H. exact H. Qed.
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
Proof. pose proof napc23 as H0. unfold nar_23 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2977 2978 None nast_22 naq_22 nast_23 nahz naln23 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_22) with naq_23 in H. exact H. Qed.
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
Proof. pose proof napc24 as H0. unfold nar_24 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2976 2977 None nast_23 naq_23 nast_24 nahz naln24 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_23) with naq_24 in H. exact H. Qed.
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
Proof. pose proof napc25 as H0. unfold nar_25 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2975 2976 None nast_24 naq_24 nast_25 nahz naln25 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_24) with naq_25 in H. exact H. Qed.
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
Proof. pose proof napc26 as H0. unfold nar_26 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2974 2975 None nast_25 naq_25 nast_26 nahz naln26 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_25) with naq_26 in H. exact H. Qed.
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
Proof. pose proof napc27 as H0. unfold nar_27 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2973 2974 None nast_26 naq_26 nast_27 nahz naln27 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_26) with naq_27 in H. exact H. Qed.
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
Proof. pose proof napc28 as H0. unfold nar_28 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2972 2973 None nast_27 naq_27 nast_28 nahz naln28 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_27) with naq_28 in H. exact H. Qed.
Definition nar_29 : cres := CK 2972 nast_28 (StartupHSMach.HSM.cutl HZ 1 naq_28).
Local Strategy expand [nar_29].
Definition nast_29 : acs := StartupHSMach.HSM.hole_st nar_29 nast_28.
Local Strategy expand [nast_29].
Definition naq_29 : plan := StartupHSMach.HSM.rest 1 naq_28.
Local Strategy expand [naq_29].
Lemma napc29 : nar_29 = CErr 4 (PHandoff HZ) nast_29.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_29)). Qed.
Lemma naln29 : StartupHSMach.HSM.lin 1 naq_28 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae29 : CK 2972 nast_28 naq_28 = CK 2971 nast_29 naq_29.
Proof. pose proof napc29 as H0. unfold nar_29 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2971 2972 None nast_28 naq_28 nast_29 nahz naln29 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_28) with naq_29 in H. exact H. Qed.
Definition nar_30 : cres := CK 2971 nast_29 (StartupHSMach.HSM.cutl HZ 1 naq_29).
Local Strategy expand [nar_30].
Definition nast_30 : acs := StartupHSMach.HSM.hole_st nar_30 nast_29.
Local Strategy expand [nast_30].
Definition naq_30 : plan := StartupHSMach.HSM.rest 1 naq_29.
Local Strategy expand [naq_30].
Lemma napc30 : nar_30 = CErr 4 (PHandoff HZ) nast_30.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_30)). Qed.
Lemma naln30 : StartupHSMach.HSM.lin 1 naq_29 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae30 : CK 2971 nast_29 naq_29 = CK 2970 nast_30 naq_30.
Proof. pose proof napc30 as H0. unfold nar_30 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2970 2971 None nast_29 naq_29 nast_30 nahz naln30 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_29) with naq_30 in H. exact H. Qed.
Definition nar_31 : cres := CK 2970 nast_30 (StartupHSMach.HSM.cutl HZ 1 naq_30).
Local Strategy expand [nar_31].
Definition nast_31 : acs := StartupHSMach.HSM.hole_st nar_31 nast_30.
Local Strategy expand [nast_31].
Definition naq_31 : plan := StartupHSMach.HSM.rest 1 naq_30.
Local Strategy expand [naq_31].
Lemma napc31 : nar_31 = CErr 4 (PHandoff HZ) nast_31.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_31)). Qed.
Lemma naln31 : StartupHSMach.HSM.lin 1 naq_30 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae31 : CK 2970 nast_30 naq_30 = CK 2969 nast_31 naq_31.
Proof. pose proof napc31 as H0. unfold nar_31 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2969 2970 None nast_30 naq_30 nast_31 nahz naln31 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_30) with naq_31 in H. exact H. Qed.
Definition nar_32 : cres := CK 2969 nast_31 (StartupHSMach.HSM.cutl HZ 1 naq_31).
Local Strategy expand [nar_32].
Definition nast_32 : acs := StartupHSMach.HSM.hole_st nar_32 nast_31.
Local Strategy expand [nast_32].
Definition naq_32 : plan := StartupHSMach.HSM.rest 1 naq_31.
Local Strategy expand [naq_32].
Lemma napc32 : nar_32 = CErr 4 (PHandoff HZ) nast_32.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_32)). Qed.
Lemma naln32 : StartupHSMach.HSM.lin 1 naq_31 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae32 : CK 2969 nast_31 naq_31 = CK 2968 nast_32 naq_32.
Proof. pose proof napc32 as H0. unfold nar_32 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2968 2969 None nast_31 naq_31 nast_32 nahz naln32 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_31) with naq_32 in H. exact H. Qed.
Definition nar_33 : cres := CK 2968 nast_32 (StartupHSMach.HSM.cutl HZ 1 naq_32).
Local Strategy expand [nar_33].
Definition nast_33 : acs := StartupHSMach.HSM.hole_st nar_33 nast_32.
Local Strategy expand [nast_33].
Definition naq_33 : plan := StartupHSMach.HSM.rest 1 naq_32.
Local Strategy expand [naq_33].
Lemma napc33 : nar_33 = CErr 4 (PHandoff HZ) nast_33.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_33)). Qed.
Lemma naln33 : StartupHSMach.HSM.lin 1 naq_32 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae33 : CK 2968 nast_32 naq_32 = CK 2967 nast_33 naq_33.
Proof. pose proof napc33 as H0. unfold nar_33 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2967 2968 None nast_32 naq_32 nast_33 nahz naln33 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_32) with naq_33 in H. exact H. Qed.
Definition nar_34 : cres := CK 2967 nast_33 (StartupHSMach.HSM.cutl HZ 1 naq_33).
Local Strategy expand [nar_34].
Definition nast_34 : acs := StartupHSMach.HSM.hole_st nar_34 nast_33.
Local Strategy expand [nast_34].
Definition naq_34 : plan := StartupHSMach.HSM.rest 1 naq_33.
Local Strategy expand [naq_34].
Lemma napc34 : nar_34 = CErr 4 (PHandoff HZ) nast_34.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_34)). Qed.
Lemma naln34 : StartupHSMach.HSM.lin 1 naq_33 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae34 : CK 2967 nast_33 naq_33 = CK 2966 nast_34 naq_34.
Proof. pose proof napc34 as H0. unfold nar_34 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2966 2967 None nast_33 naq_33 nast_34 nahz naln34 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_33) with naq_34 in H. exact H. Qed.
Definition nar_35 : cres := CK 2966 nast_34 (StartupHSMach.HSM.cutl HZ 1 naq_34).
Local Strategy expand [nar_35].
Definition nast_35 : acs := StartupHSMach.HSM.hole_st nar_35 nast_34.
Local Strategy expand [nast_35].
Definition naq_35 : plan := StartupHSMach.HSM.rest 1 naq_34.
Local Strategy expand [naq_35].
Lemma napc35 : nar_35 = CErr 4 (PHandoff HZ) nast_35.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_35)). Qed.
Lemma naln35 : StartupHSMach.HSM.lin 1 naq_34 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae35 : CK 2966 nast_34 naq_34 = CK 2965 nast_35 naq_35.
Proof. pose proof napc35 as H0. unfold nar_35 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2965 2966 None nast_34 naq_34 nast_35 nahz naln35 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_34) with naq_35 in H. exact H. Qed.
Definition nar_36 : cres := CK 2965 nast_35 (StartupHSMach.HSM.cutl HZ 1 naq_35).
Local Strategy expand [nar_36].
Definition nast_36 : acs := StartupHSMach.HSM.hole_st nar_36 nast_35.
Local Strategy expand [nast_36].
Definition naq_36 : plan := StartupHSMach.HSM.rest 1 naq_35.
Local Strategy expand [naq_36].
Lemma napc36 : nar_36 = CErr 4 (PHandoff HZ) nast_36.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_36)). Qed.
Lemma naln36 : StartupHSMach.HSM.lin 1 naq_35 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae36 : CK 2965 nast_35 naq_35 = CK 2964 nast_36 naq_36.
Proof. pose proof napc36 as H0. unfold nar_36 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2964 2965 None nast_35 naq_35 nast_36 nahz naln36 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_35) with naq_36 in H. exact H. Qed.
Definition nar_37 : cres := CK 2964 nast_36 (StartupHSMach.HSM.cutl HZ 1 naq_36).
Local Strategy expand [nar_37].
Definition nast_37 : acs := StartupHSMach.HSM.hole_st nar_37 nast_36.
Local Strategy expand [nast_37].
Definition naq_37 : plan := StartupHSMach.HSM.rest 1 naq_36.
Local Strategy expand [naq_37].
Lemma napc37 : nar_37 = CErr 4 (PHandoff HZ) nast_37.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_37)). Qed.
Lemma naln37 : StartupHSMach.HSM.lin 1 naq_36 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae37 : CK 2964 nast_36 naq_36 = CK 2963 nast_37 naq_37.
Proof. pose proof napc37 as H0. unfold nar_37 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2963 2964 None nast_36 naq_36 nast_37 nahz naln37 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_36) with naq_37 in H. exact H. Qed.
Definition nar_38 : cres := CK 2963 nast_37 (StartupHSMach.HSM.cutl HZ 1 naq_37).
Local Strategy expand [nar_38].
Definition nast_38 : acs := StartupHSMach.HSM.hole_st nar_38 nast_37.
Local Strategy expand [nast_38].
Definition naq_38 : plan := StartupHSMach.HSM.rest 1 naq_37.
Local Strategy expand [naq_38].
Lemma napc38 : nar_38 = CErr 4 (PHandoff HZ) nast_38.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_38)). Qed.
Lemma naln38 : StartupHSMach.HSM.lin 1 naq_37 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae38 : CK 2963 nast_37 naq_37 = CK 2962 nast_38 naq_38.
Proof. pose proof napc38 as H0. unfold nar_38 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2962 2963 None nast_37 naq_37 nast_38 nahz naln38 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_37) with naq_38 in H. exact H. Qed.
Definition nabc_39 := StartupHSRunCut.RCUT.rcut_bc nast_38.
Local Strategy expand [nabc_39].
Definition nakx_39 := StartupHSRunCut.RCUT.rcut_kx nast_38.
Local Strategy expand [nakx_39].
Definition nal_39_1 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_39 nakx_39 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_38 ++ STOPS BOTH) 400 (StartupHSRunCut.RCUT.rcut_start nast_38).
Local Strategy expand [nal_39_1].
Lemma naw39_1 : AsanStartupCertNCm.NCM.warm_rcl nal_39_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_39_2 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_39 nakx_39 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_38 ++ STOPS BOTH) 400 nal_39_1.
Local Strategy expand [nal_39_2].
Lemma naw39_2 : AsanStartupCertNCm.NCM.warm_rcl nal_39_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_39_3 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_39 nakx_39 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_38 ++ STOPS BOTH) 400 nal_39_2.
Local Strategy expand [nal_39_3].
Lemma naw39_3 : AsanStartupCertNCm.NCM.warm_rcl nal_39_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_39_4 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_39 nakx_39 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_38 ++ STOPS BOTH) 400 nal_39_3.
Local Strategy expand [nal_39_4].
Lemma naw39_4 : AsanStartupCertNCm.NCM.warm_rcl nal_39_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_39_5 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_39 nakx_39 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_38 ++ STOPS BOTH) 400 nal_39_4.
Local Strategy expand [nal_39_5].
Lemma naw39_5 : AsanStartupCertNCm.NCM.warm_rcl nal_39_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_39_6 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_39 nakx_39 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_38 ++ STOPS BOTH) 400 nal_39_5.
Local Strategy expand [nal_39_6].
Lemma naw39_6 : AsanStartupCertNCm.NCM.warm_rcl nal_39_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_39_7 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_39 nakx_39 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_38 ++ STOPS BOTH) 400 nal_39_6.
Local Strategy expand [nal_39_7].
Lemma naw39_7 : AsanStartupCertNCm.NCM.warm_rcl nal_39_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nafs_39 : sym_state := StartupHSRunCut.RCUT.rcut_fin ASEGS nabc_39 nakx_39 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_38 ++ STOPS BOTH) (BF - (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat) nal_39_7.
Local Strategy expand [nafs_39].
Lemma nawf39 : StartupHSMach.HSM.warm_ss nafs_39 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nalg_39 : list sentry := StartupHSMach.HSM.cl_log nafs_39.
Local Strategy expand [nalg_39].
Lemma nawg39 : StartupHSMach.HSM.warm_list nalg_39 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_39_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [naxc_39_8].
Definition naxc_39_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_39 (StartupHSMach.HSM.win nalg_39 7 8 (length nalg_39)) naxc_39_8.
Local Strategy expand [naxc_39_7].
Lemma nawx39_7 : StartupHSMach.HSM.warm_pair naxc_39_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_39_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_39 (StartupHSMach.HSM.win nalg_39 6 8 (length nalg_39)) naxc_39_7.
Local Strategy expand [naxc_39_6].
Lemma nawx39_6 : StartupHSMach.HSM.warm_pair naxc_39_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_39_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_39 (StartupHSMach.HSM.win nalg_39 5 8 (length nalg_39)) naxc_39_6.
Local Strategy expand [naxc_39_5].
Lemma nawx39_5 : StartupHSMach.HSM.warm_pair naxc_39_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_39_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_39 (StartupHSMach.HSM.win nalg_39 4 8 (length nalg_39)) naxc_39_5.
Local Strategy expand [naxc_39_4].
Lemma nawx39_4 : StartupHSMach.HSM.warm_pair naxc_39_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_39_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_39 (StartupHSMach.HSM.win nalg_39 3 8 (length nalg_39)) naxc_39_4.
Local Strategy expand [naxc_39_3].
Lemma nawx39_3 : StartupHSMach.HSM.warm_pair naxc_39_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_39_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_39 (StartupHSMach.HSM.win nalg_39 2 8 (length nalg_39)) naxc_39_3.
Local Strategy expand [naxc_39_2].
Lemma nawx39_2 : StartupHSMach.HSM.warm_pair naxc_39_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_39_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_39 (StartupHSMach.HSM.win nalg_39 1 8 (length nalg_39)) naxc_39_2.
Local Strategy expand [naxc_39_1].
Lemma nawx39_1 : StartupHSMach.HSM.warm_pair naxc_39_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_39_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_39 (StartupHSMach.HSM.win nalg_39 0 8 (length nalg_39)) naxc_39_1.
Local Strategy expand [naxc_39_0].
Lemma nawx39_0 : StartupHSMach.HSM.warm_pair naxc_39_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma naxE39 : AxSymExec3B.AX2B.mk_stxs nabc_39 nalg_39 AxSymExec3B.AX2B.nt_empty = naxc_39_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win nabc_39 nalg_39 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition nasc_39 := StartupHSMach.HSM.cl_scan nabc_39 nafs_39 naxc_39_0.
Local Strategy expand [nasc_39].
Lemma naws39 : StartupHSMach.HSM.warm_pair nasc_39 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nagl_39 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd nasc_39)) (fst naxc_39_0).
Local Strategy expand [nagl_39].
Lemma nawl39 : AsanStartupCertN2k.N2K.warm_pt nagl_39 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_39_0 : list kentry := AxSymExec3B.AX2B.entriesG nabc_39 (fst naxc_39_0) nagl_39 (StartupHSMach.HSM.win (s_know nafs_39) 0 48 (length (s_know nafs_39))) (StartupHSMach.HSM.win (fst (fst nasc_39)) 0 48 (length (s_know nafs_39))).
Local Strategy expand [naen_39_0].
Lemma nawe39_0 : StartupHSMach.HSM.warm_list naen_39_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_39_1 : list kentry := AxSymExec3B.AX2B.entriesG nabc_39 (fst naxc_39_0) nagl_39 (StartupHSMach.HSM.win (s_know nafs_39) 1 48 (length (s_know nafs_39))) (StartupHSMach.HSM.win (fst (fst nasc_39)) 1 48 (length (s_know nafs_39))).
Local Strategy expand [naen_39_1].
Lemma nawe39_1 : StartupHSMach.HSM.warm_list naen_39_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_39_2 : list kentry := AxSymExec3B.AX2B.entriesG nabc_39 (fst naxc_39_0) nagl_39 (StartupHSMach.HSM.win (s_know nafs_39) 2 48 (length (s_know nafs_39))) (StartupHSMach.HSM.win (fst (fst nasc_39)) 2 48 (length (s_know nafs_39))).
Local Strategy expand [naen_39_2].
Lemma nawe39_2 : StartupHSMach.HSM.warm_list naen_39_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_39_3 : list kentry := AxSymExec3B.AX2B.entriesG nabc_39 (fst naxc_39_0) nagl_39 (StartupHSMach.HSM.win (s_know nafs_39) 3 48 (length (s_know nafs_39))) (StartupHSMach.HSM.win (fst (fst nasc_39)) 3 48 (length (s_know nafs_39))).
Local Strategy expand [naen_39_3].
Lemma nawe39_3 : StartupHSMach.HSM.warm_list naen_39_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_39_4 : list kentry := AxSymExec3B.AX2B.entriesG nabc_39 (fst naxc_39_0) nagl_39 (StartupHSMach.HSM.win (s_know nafs_39) 4 48 (length (s_know nafs_39))) (StartupHSMach.HSM.win (fst (fst nasc_39)) 4 48 (length (s_know nafs_39))).
Local Strategy expand [naen_39_4].
Lemma nawe39_4 : StartupHSMach.HSM.warm_list naen_39_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_39_5 : list kentry := AxSymExec3B.AX2B.entriesG nabc_39 (fst naxc_39_0) nagl_39 (StartupHSMach.HSM.win (s_know nafs_39) 5 48 (length (s_know nafs_39))) (StartupHSMach.HSM.win (fst (fst nasc_39)) 5 48 (length (s_know nafs_39))).
Local Strategy expand [naen_39_5].
Lemma nawe39_5 : StartupHSMach.HSM.warm_list naen_39_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_39_6 : list kentry := AxSymExec3B.AX2B.entriesG nabc_39 (fst naxc_39_0) nagl_39 (StartupHSMach.HSM.win (s_know nafs_39) 6 48 (length (s_know nafs_39))) (StartupHSMach.HSM.win (fst (fst nasc_39)) 6 48 (length (s_know nafs_39))).
Local Strategy expand [naen_39_6].
Lemma nawe39_6 : StartupHSMach.HSM.warm_list naen_39_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_39_7 : list kentry := AxSymExec3B.AX2B.entriesG nabc_39 (fst naxc_39_0) nagl_39 (StartupHSMach.HSM.win (s_know nafs_39) 7 48 (length (s_know nafs_39))) (StartupHSMach.HSM.win (fst (fst nasc_39)) 7 48 (length (s_know nafs_39))).
Local Strategy expand [naen_39_7].
Lemma nawe39_7 : StartupHSMach.HSM.warm_list naen_39_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_39_8 : list kentry := AxSymExec3B.AX2B.entriesG nabc_39 (fst naxc_39_0) nagl_39 (StartupHSMach.HSM.win (s_know nafs_39) 8 48 (length (s_know nafs_39))) (StartupHSMach.HSM.win (fst (fst nasc_39)) 8 48 (length (s_know nafs_39))).
Local Strategy expand [naen_39_8].
Lemma nawe39_8 : StartupHSMach.HSM.warm_list naen_39_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_39_9 : list kentry := AxSymExec3B.AX2B.entriesG nabc_39 (fst naxc_39_0) nagl_39 (StartupHSMach.HSM.win (s_know nafs_39) 9 48 (length (s_know nafs_39))) (StartupHSMach.HSM.win (fst (fst nasc_39)) 9 48 (length (s_know nafs_39))).
Local Strategy expand [naen_39_9].
Lemma nawe39_9 : StartupHSMach.HSM.warm_list naen_39_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_39_10 : list kentry := AxSymExec3B.AX2B.entriesG nabc_39 (fst naxc_39_0) nagl_39 (StartupHSMach.HSM.win (s_know nafs_39) 10 48 (length (s_know nafs_39))) (StartupHSMach.HSM.win (fst (fst nasc_39)) 10 48 (length (s_know nafs_39))).
Local Strategy expand [naen_39_10].
Lemma nawe39_10 : StartupHSMach.HSM.warm_list naen_39_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_39_11 : list kentry := AxSymExec3B.AX2B.entriesG nabc_39 (fst naxc_39_0) nagl_39 (StartupHSMach.HSM.win (s_know nafs_39) 11 48 (length (s_know nafs_39))) (StartupHSMach.HSM.win (fst (fst nasc_39)) 11 48 (length (s_know nafs_39))).
Local Strategy expand [naen_39_11].
Lemma nawe39_11 : StartupHSMach.HSM.warm_list naen_39_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_39_12 : list kentry := AxSymExec3B.AX2B.entriesG nabc_39 (fst naxc_39_0) nagl_39 (StartupHSMach.HSM.win (s_know nafs_39) 12 48 (length (s_know nafs_39))) (StartupHSMach.HSM.win (fst (fst nasc_39)) 12 48 (length (s_know nafs_39))).
Local Strategy expand [naen_39_12].
Lemma nawe39_12 : StartupHSMach.HSM.warm_list naen_39_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_39_13 : list kentry := AxSymExec3B.AX2B.entriesG nabc_39 (fst naxc_39_0) nagl_39 (StartupHSMach.HSM.win (s_know nafs_39) 13 48 (length (s_know nafs_39))) (StartupHSMach.HSM.win (fst (fst nasc_39)) 13 48 (length (s_know nafs_39))).
Local Strategy expand [naen_39_13].
Lemma nawe39_13 : StartupHSMach.HSM.warm_list naen_39_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_39_14 : list kentry := AxSymExec3B.AX2B.entriesG nabc_39 (fst naxc_39_0) nagl_39 (StartupHSMach.HSM.win (s_know nafs_39) 14 48 (length (s_know nafs_39))) (StartupHSMach.HSM.win (fst (fst nasc_39)) 14 48 (length (s_know nafs_39))).
Local Strategy expand [naen_39_14].
Lemma nawe39_14 : StartupHSMach.HSM.warm_list naen_39_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_39_15 : list kentry := AxSymExec3B.AX2B.entriesG nabc_39 (fst naxc_39_0) nagl_39 (StartupHSMach.HSM.win (s_know nafs_39) 15 48 (length (s_know nafs_39))) (StartupHSMach.HSM.win (fst (fst nasc_39)) 15 48 (length (s_know nafs_39))).
Local Strategy expand [naen_39_15].
Lemma nawe39_15 : StartupHSMach.HSM.warm_list naen_39_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_39_16 : list kentry := AxSymExec3B.AX2B.entriesG nabc_39 (fst naxc_39_0) nagl_39 (StartupHSMach.HSM.win (s_know nafs_39) 16 48 (length (s_know nafs_39))) (StartupHSMach.HSM.win (fst (fst nasc_39)) 16 48 (length (s_know nafs_39))).
Local Strategy expand [naen_39_16].
Lemma nawe39_16 : StartupHSMach.HSM.warm_list naen_39_16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_39_17 : list kentry := AxSymExec3B.AX2B.entriesG nabc_39 (fst naxc_39_0) nagl_39 (StartupHSMach.HSM.win (s_know nafs_39) 17 48 (length (s_know nafs_39))) (StartupHSMach.HSM.win (fst (fst nasc_39)) 17 48 (length (s_know nafs_39))).
Local Strategy expand [naen_39_17].
Lemma nawe39_17 : StartupHSMach.HSM.warm_list naen_39_17 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_39_18 : list kentry := AxSymExec3B.AX2B.entriesG nabc_39 (fst naxc_39_0) nagl_39 (StartupHSMach.HSM.win (s_know nafs_39) 18 48 (length (s_know nafs_39))) (StartupHSMach.HSM.win (fst (fst nasc_39)) 18 48 (length (s_know nafs_39))).
Local Strategy expand [naen_39_18].
Lemma nawe39_18 : StartupHSMach.HSM.warm_list naen_39_18 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_39_19 : list kentry := AxSymExec3B.AX2B.entriesG nabc_39 (fst naxc_39_0) nagl_39 (StartupHSMach.HSM.win (s_know nafs_39) 19 48 (length (s_know nafs_39))) (StartupHSMach.HSM.win (fst (fst nasc_39)) 19 48 (length (s_know nafs_39))).
Local Strategy expand [naen_39_19].
Lemma nawe39_19 : StartupHSMach.HSM.warm_list naen_39_19 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_39_20 : list kentry := AxSymExec3B.AX2B.entriesG nabc_39 (fst naxc_39_0) nagl_39 (StartupHSMach.HSM.win (s_know nafs_39) 20 48 (length (s_know nafs_39))) (StartupHSMach.HSM.win (fst (fst nasc_39)) 20 48 (length (s_know nafs_39))).
Local Strategy expand [naen_39_20].
Lemma nawe39_20 : StartupHSMach.HSM.warm_list naen_39_20 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_39_21 : list kentry := AxSymExec3B.AX2B.entriesG nabc_39 (fst naxc_39_0) nagl_39 (StartupHSMach.HSM.win (s_know nafs_39) 21 48 (length (s_know nafs_39))) (StartupHSMach.HSM.win (fst (fst nasc_39)) 21 48 (length (s_know nafs_39))).
Local Strategy expand [naen_39_21].
Lemma nawe39_21 : StartupHSMach.HSM.warm_list naen_39_21 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_39_22 : list kentry := AxSymExec3B.AX2B.entriesG nabc_39 (fst naxc_39_0) nagl_39 (StartupHSMach.HSM.win (s_know nafs_39) 22 48 (length (s_know nafs_39))) (StartupHSMach.HSM.win (fst (fst nasc_39)) 22 48 (length (s_know nafs_39))).
Local Strategy expand [naen_39_22].
Lemma nawe39_22 : StartupHSMach.HSM.warm_list naen_39_22 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_39_23 : list kentry := AxSymExec3B.AX2B.entriesG nabc_39 (fst naxc_39_0) nagl_39 (StartupHSMach.HSM.win (s_know nafs_39) 23 48 (length (s_know nafs_39))) (StartupHSMach.HSM.win (fst (fst nasc_39)) 23 48 (length (s_know nafs_39))).
Local Strategy expand [naen_39_23].
Lemma nawe39_23 : StartupHSMach.HSM.warm_list naen_39_23 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_39_24 : list kentry := AxSymExec3B.AX2B.entriesG nabc_39 (fst naxc_39_0) nagl_39 (StartupHSMach.HSM.win (s_know nafs_39) 24 48 (length (s_know nafs_39))) (StartupHSMach.HSM.win (fst (fst nasc_39)) 24 48 (length (s_know nafs_39))).
Local Strategy expand [naen_39_24].
Lemma nawe39_24 : StartupHSMach.HSM.warm_list naen_39_24 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_39_25 : list kentry := AxSymExec3B.AX2B.entriesG nabc_39 (fst naxc_39_0) nagl_39 (StartupHSMach.HSM.win (s_know nafs_39) 25 48 (length (s_know nafs_39))) (StartupHSMach.HSM.win (fst (fst nasc_39)) 25 48 (length (s_know nafs_39))).
Local Strategy expand [naen_39_25].
Lemma nawe39_25 : StartupHSMach.HSM.warm_list naen_39_25 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_39_26 : list kentry := AxSymExec3B.AX2B.entriesG nabc_39 (fst naxc_39_0) nagl_39 (StartupHSMach.HSM.win (s_know nafs_39) 26 48 (length (s_know nafs_39))) (StartupHSMach.HSM.win (fst (fst nasc_39)) 26 48 (length (s_know nafs_39))).
Local Strategy expand [naen_39_26].
Lemma nawe39_26 : StartupHSMach.HSM.warm_list naen_39_26 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_39_27 : list kentry := AxSymExec3B.AX2B.entriesG nabc_39 (fst naxc_39_0) nagl_39 (StartupHSMach.HSM.win (s_know nafs_39) 27 48 (length (s_know nafs_39))) (StartupHSMach.HSM.win (fst (fst nasc_39)) 27 48 (length (s_know nafs_39))).
Local Strategy expand [naen_39_27].
Lemma nawe39_27 : StartupHSMach.HSM.warm_list naen_39_27 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_39_28 : list kentry := AxSymExec3B.AX2B.entriesG nabc_39 (fst naxc_39_0) nagl_39 (StartupHSMach.HSM.win (s_know nafs_39) 28 48 (length (s_know nafs_39))) (StartupHSMach.HSM.win (fst (fst nasc_39)) 28 48 (length (s_know nafs_39))).
Local Strategy expand [naen_39_28].
Lemma nawe39_28 : StartupHSMach.HSM.warm_list naen_39_28 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_39_29 : list kentry := AxSymExec3B.AX2B.entriesG nabc_39 (fst naxc_39_0) nagl_39 (StartupHSMach.HSM.win (s_know nafs_39) 29 48 (length (s_know nafs_39))) (StartupHSMach.HSM.win (fst (fst nasc_39)) 29 48 (length (s_know nafs_39))).
Local Strategy expand [naen_39_29].
Lemma nawe39_29 : StartupHSMach.HSM.warm_list naen_39_29 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_39_30 : list kentry := AxSymExec3B.AX2B.entriesG nabc_39 (fst naxc_39_0) nagl_39 (StartupHSMach.HSM.win (s_know nafs_39) 30 48 (length (s_know nafs_39))) (StartupHSMach.HSM.win (fst (fst nasc_39)) 30 48 (length (s_know nafs_39))).
Local Strategy expand [naen_39_30].
Lemma nawe39_30 : StartupHSMach.HSM.warm_list naen_39_30 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_39_31 : list kentry := AxSymExec3B.AX2B.entriesG nabc_39 (fst naxc_39_0) nagl_39 (StartupHSMach.HSM.win (s_know nafs_39) 31 48 (length (s_know nafs_39))) (StartupHSMach.HSM.win (fst (fst nasc_39)) 31 48 (length (s_know nafs_39))).
Local Strategy expand [naen_39_31].
Lemma nawe39_31 : StartupHSMach.HSM.warm_list naen_39_31 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_39_32 : list kentry := AxSymExec3B.AX2B.entriesG nabc_39 (fst naxc_39_0) nagl_39 (StartupHSMach.HSM.win (s_know nafs_39) 32 48 (length (s_know nafs_39))) (StartupHSMach.HSM.win (fst (fst nasc_39)) 32 48 (length (s_know nafs_39))).
Local Strategy expand [naen_39_32].
Lemma nawe39_32 : StartupHSMach.HSM.warm_list naen_39_32 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_39_33 : list kentry := AxSymExec3B.AX2B.entriesG nabc_39 (fst naxc_39_0) nagl_39 (StartupHSMach.HSM.win (s_know nafs_39) 33 48 (length (s_know nafs_39))) (StartupHSMach.HSM.win (fst (fst nasc_39)) 33 48 (length (s_know nafs_39))).
Local Strategy expand [naen_39_33].
Lemma nawe39_33 : StartupHSMach.HSM.warm_list naen_39_33 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_39_34 : list kentry := AxSymExec3B.AX2B.entriesG nabc_39 (fst naxc_39_0) nagl_39 (StartupHSMach.HSM.win (s_know nafs_39) 34 48 (length (s_know nafs_39))) (StartupHSMach.HSM.win (fst (fst nasc_39)) 34 48 (length (s_know nafs_39))).
Local Strategy expand [naen_39_34].
Lemma nawe39_34 : StartupHSMach.HSM.warm_list naen_39_34 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_39_35 : list kentry := AxSymExec3B.AX2B.entriesG nabc_39 (fst naxc_39_0) nagl_39 (StartupHSMach.HSM.win (s_know nafs_39) 35 48 (length (s_know nafs_39))) (StartupHSMach.HSM.win (fst (fst nasc_39)) 35 48 (length (s_know nafs_39))).
Local Strategy expand [naen_39_35].
Lemma nawe39_35 : StartupHSMach.HSM.warm_list naen_39_35 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_39_36 : list kentry := AxSymExec3B.AX2B.entriesG nabc_39 (fst naxc_39_0) nagl_39 (StartupHSMach.HSM.win (s_know nafs_39) 36 48 (length (s_know nafs_39))) (StartupHSMach.HSM.win (fst (fst nasc_39)) 36 48 (length (s_know nafs_39))).
Local Strategy expand [naen_39_36].
Lemma nawe39_36 : StartupHSMach.HSM.warm_list naen_39_36 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_39_37 : list kentry := AxSymExec3B.AX2B.entriesG nabc_39 (fst naxc_39_0) nagl_39 (StartupHSMach.HSM.win (s_know nafs_39) 37 48 (length (s_know nafs_39))) (StartupHSMach.HSM.win (fst (fst nasc_39)) 37 48 (length (s_know nafs_39))).
Local Strategy expand [naen_39_37].
Lemma nawe39_37 : StartupHSMach.HSM.warm_list naen_39_37 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_39_38 : list kentry := AxSymExec3B.AX2B.entriesG nabc_39 (fst naxc_39_0) nagl_39 (StartupHSMach.HSM.win (s_know nafs_39) 38 48 (length (s_know nafs_39))) (StartupHSMach.HSM.win (fst (fst nasc_39)) 38 48 (length (s_know nafs_39))).
Local Strategy expand [naen_39_38].
Lemma nawe39_38 : StartupHSMach.HSM.warm_list naen_39_38 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_39_39 : list kentry := AxSymExec3B.AX2B.entriesG nabc_39 (fst naxc_39_0) nagl_39 (StartupHSMach.HSM.win (s_know nafs_39) 39 48 (length (s_know nafs_39))) (StartupHSMach.HSM.win (fst (fst nasc_39)) 39 48 (length (s_know nafs_39))).
Local Strategy expand [naen_39_39].
Lemma nawe39_39 : StartupHSMach.HSM.warm_list naen_39_39 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_39_40 : list kentry := AxSymExec3B.AX2B.entriesG nabc_39 (fst naxc_39_0) nagl_39 (StartupHSMach.HSM.win (s_know nafs_39) 40 48 (length (s_know nafs_39))) (StartupHSMach.HSM.win (fst (fst nasc_39)) 40 48 (length (s_know nafs_39))).
Local Strategy expand [naen_39_40].
Lemma nawe39_40 : StartupHSMach.HSM.warm_list naen_39_40 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_39_41 : list kentry := AxSymExec3B.AX2B.entriesG nabc_39 (fst naxc_39_0) nagl_39 (StartupHSMach.HSM.win (s_know nafs_39) 41 48 (length (s_know nafs_39))) (StartupHSMach.HSM.win (fst (fst nasc_39)) 41 48 (length (s_know nafs_39))).
Local Strategy expand [naen_39_41].
Lemma nawe39_41 : StartupHSMach.HSM.warm_list naen_39_41 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_39_42 : list kentry := AxSymExec3B.AX2B.entriesG nabc_39 (fst naxc_39_0) nagl_39 (StartupHSMach.HSM.win (s_know nafs_39) 42 48 (length (s_know nafs_39))) (StartupHSMach.HSM.win (fst (fst nasc_39)) 42 48 (length (s_know nafs_39))).
Local Strategy expand [naen_39_42].
Lemma nawe39_42 : StartupHSMach.HSM.warm_list naen_39_42 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_39_43 : list kentry := AxSymExec3B.AX2B.entriesG nabc_39 (fst naxc_39_0) nagl_39 (StartupHSMach.HSM.win (s_know nafs_39) 43 48 (length (s_know nafs_39))) (StartupHSMach.HSM.win (fst (fst nasc_39)) 43 48 (length (s_know nafs_39))).
Local Strategy expand [naen_39_43].
Lemma nawe39_43 : StartupHSMach.HSM.warm_list naen_39_43 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_39_44 : list kentry := AxSymExec3B.AX2B.entriesG nabc_39 (fst naxc_39_0) nagl_39 (StartupHSMach.HSM.win (s_know nafs_39) 44 48 (length (s_know nafs_39))) (StartupHSMach.HSM.win (fst (fst nasc_39)) 44 48 (length (s_know nafs_39))).
Local Strategy expand [naen_39_44].
Lemma nawe39_44 : StartupHSMach.HSM.warm_list naen_39_44 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_39_45 : list kentry := AxSymExec3B.AX2B.entriesG nabc_39 (fst naxc_39_0) nagl_39 (StartupHSMach.HSM.win (s_know nafs_39) 45 48 (length (s_know nafs_39))) (StartupHSMach.HSM.win (fst (fst nasc_39)) 45 48 (length (s_know nafs_39))).
Local Strategy expand [naen_39_45].
Lemma nawe39_45 : StartupHSMach.HSM.warm_list naen_39_45 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_39_46 : list kentry := AxSymExec3B.AX2B.entriesG nabc_39 (fst naxc_39_0) nagl_39 (StartupHSMach.HSM.win (s_know nafs_39) 46 48 (length (s_know nafs_39))) (StartupHSMach.HSM.win (fst (fst nasc_39)) 46 48 (length (s_know nafs_39))).
Local Strategy expand [naen_39_46].
Lemma nawe39_46 : StartupHSMach.HSM.warm_list naen_39_46 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_39_47 : list kentry := AxSymExec3B.AX2B.entriesG nabc_39 (fst naxc_39_0) nagl_39 (StartupHSMach.HSM.win (s_know nafs_39) 47 48 (length (s_know nafs_39))) (StartupHSMach.HSM.win (fst (fst nasc_39)) 47 48 (length (s_know nafs_39))).
Local Strategy expand [naen_39_47].
Lemma nawe39_47 : StartupHSMach.HSM.warm_list naen_39_47 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_39 : list kentry := concat [naen_39_0; naen_39_1; naen_39_2; naen_39_3; naen_39_4; naen_39_5; naen_39_6; naen_39_7; naen_39_8; naen_39_9; naen_39_10; naen_39_11; naen_39_12; naen_39_13; naen_39_14; naen_39_15; naen_39_16; naen_39_17; naen_39_18; naen_39_19; naen_39_20; naen_39_21; naen_39_22; naen_39_23; naen_39_24; naen_39_25; naen_39_26; naen_39_27; naen_39_28; naen_39_29; naen_39_30; naen_39_31; naen_39_32; naen_39_33; naen_39_34; naen_39_35; naen_39_36; naen_39_37; naen_39_38; naen_39_39; naen_39_40; naen_39_41; naen_39_42; naen_39_43; naen_39_44; naen_39_45; naen_39_46; naen_39_47].
Local Strategy expand [naen_39].
Lemma naeE39 : AxSymExec3B.AX2B.entriesG nabc_39 (fst naxc_39_0) nagl_39 (s_know nafs_39) (fst (fst nasc_39)) = naen_39.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win nabc_39 (fst naxc_39_0) nagl_39 (s_know nafs_39) (fst (fst nasc_39)) 48 eq_refl). reflexivity. Qed.
Definition nast_39 : acs := StartupHSMach.HSM.cl_mk NX0 nast_38 nafs_39 (StartupHSMach.HSM.cl_kn nafs_39 nalg_39 (StartupHSMach.HSM.cl_sp nabc_39 naxc_39_0) naen_39).
Local Strategy expand [nast_39].
Lemma nawa39 : StartupHSMach.HSM.warm_acs nast_39 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naq_39 : plan := StartupHSMach.HSM.rest 1 naq_38.
Local Strategy expand [naq_39].
Lemma nagE39 : StartupHSMach.HSM.cl_log nafs_39 = nalg_39.
Proof. exact eq_refl. Qed.
Lemma naxF39 : StartupHSMach.HSM.cl_stx nabc_39 nalg_39 = naxc_39_0.
Proof. exact naxE39. Qed.
Lemma nasE39 : StartupHSMach.HSM.cl_scan nabc_39 nafs_39 naxc_39_0 = nasc_39.
Proof. exact eq_refl. Qed.
Lemma nalE39 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd nasc_39)) (fst naxc_39_0) = nagl_39.
Proof. exact eq_refl. Qed.
Lemma naeF39 : StartupHSMach.HSM.cl_en nabc_39 nafs_39 naxc_39_0 (StartupHSMach.HSM.cl_scan nabc_39 nafs_39 naxc_39_0) = naen_39.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite nasE39. rewrite nalE39. exact naeE39. Qed.
Lemma nacc39 : StartupHSRunCut.RCUT.rcut_close NX0 nabc_39 nast_38 nafs_39 = Some nast_39.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts NX0 nabc_39 nast_38 nafs_39). rewrite nagE39. rewrite naxF39. rewrite naeF39. exact eq_refl. Qed.
Lemma nara39 : StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_39 nakx_39 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_38 ++ STOPS BOTH) (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat (StartupHSRunCut.RCUT.rcut_start nast_38) = nal_39_7.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_39_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_39_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_39_3; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_39_4; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_39_5; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_39_6; reflexivity|]. unfold nal_39_7; reflexivity. Qed.
Lemma nabk39 : StartupHSRunCut.RCUT.rcut_bc nast_38 = nabc_39.
Proof. unfold nabc_39. reflexivity. Qed.
Lemma nakk39 : StartupHSRunCut.RCUT.rcut_kx nast_38 = nakx_39.
Proof. unfold nakx_39. reflexivity. Qed.
Lemma naqr39 : naq_38 = PRun (AsanStartupCertNCm.NCM.pr_stops naq_38) (AsanStartupCertNCm.NCM.pr_k naq_38).
Proof. vm_cast_no_check (@eq_refl plan naq_38). Qed.
Lemma nafk39 : fresh_ok NX0 nast_38 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nalq39 : Nat.leb (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae39 : CK 2962 nast_38 naq_38 = CK 2961 nast_39 naq_39.
Proof. pose proof nacc39 as H0. unfold nafs_39 in H0. refine (eq_trans (f_equal (fun p => CK 2962 nast_38 p) naqr39) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2961 nast_38 (AsanStartupCertNCm.NCM.pr_stops naq_38) (AsanStartupCertNCm.NCM.pr_k naq_38) (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat nabc_39 nakx_39 nal_39_7 nast_39 nabk39 nakk39 nafk39 nalq39 nara39 H0) as H. change (AsanStartupCertNCm.NCM.pr_k naq_38) with naq_39 in H. exact H. Qed.
Definition nabc_40 := StartupHSRunCut.RCUT.rcut_bc nast_39.
Local Strategy expand [nabc_40].
Definition nakx_40 := StartupHSRunCut.RCUT.rcut_kx nast_39.
Local Strategy expand [nakx_40].
Definition nal_40_1 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_40 nakx_40 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_39 ++ STOPS BOTH) 400 (StartupHSRunCut.RCUT.rcut_start nast_39).
Local Strategy expand [nal_40_1].
Lemma naw40_1 : AsanStartupCertNCm.NCM.warm_rcl nal_40_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_40_2 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_40 nakx_40 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_39 ++ STOPS BOTH) 400 nal_40_1.
Local Strategy expand [nal_40_2].
Lemma naw40_2 : AsanStartupCertNCm.NCM.warm_rcl nal_40_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_40_3 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_40 nakx_40 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_39 ++ STOPS BOTH) 400 nal_40_2.
Local Strategy expand [nal_40_3].
Lemma naw40_3 : AsanStartupCertNCm.NCM.warm_rcl nal_40_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_40_4 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_40 nakx_40 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_39 ++ STOPS BOTH) 400 nal_40_3.
Local Strategy expand [nal_40_4].
Lemma naw40_4 : AsanStartupCertNCm.NCM.warm_rcl nal_40_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_40_5 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_40 nakx_40 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_39 ++ STOPS BOTH) 400 nal_40_4.
Local Strategy expand [nal_40_5].
Lemma naw40_5 : AsanStartupCertNCm.NCM.warm_rcl nal_40_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_40_6 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_40 nakx_40 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_39 ++ STOPS BOTH) 400 nal_40_5.
Local Strategy expand [nal_40_6].
Lemma naw40_6 : AsanStartupCertNCm.NCM.warm_rcl nal_40_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_40_7 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_40 nakx_40 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_39 ++ STOPS BOTH) 400 nal_40_6.
Local Strategy expand [nal_40_7].
Lemma naw40_7 : AsanStartupCertNCm.NCM.warm_rcl nal_40_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nafs_40 : sym_state := StartupHSRunCut.RCUT.rcut_fin ASEGS nabc_40 nakx_40 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_39 ++ STOPS BOTH) (BF - (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat) nal_40_7.
Local Strategy expand [nafs_40].
Lemma nawf40 : StartupHSMach.HSM.warm_ss nafs_40 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nalg_40 : list sentry := StartupHSMach.HSM.cl_log nafs_40.
Local Strategy expand [nalg_40].
Lemma nawg40 : StartupHSMach.HSM.warm_list nalg_40 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_40_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [naxc_40_8].
Definition naxc_40_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_40 (StartupHSMach.HSM.win nalg_40 7 8 (length nalg_40)) naxc_40_8.
Local Strategy expand [naxc_40_7].
Lemma nawx40_7 : StartupHSMach.HSM.warm_pair naxc_40_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_40_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_40 (StartupHSMach.HSM.win nalg_40 6 8 (length nalg_40)) naxc_40_7.
Local Strategy expand [naxc_40_6].
Lemma nawx40_6 : StartupHSMach.HSM.warm_pair naxc_40_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_40_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_40 (StartupHSMach.HSM.win nalg_40 5 8 (length nalg_40)) naxc_40_6.
Local Strategy expand [naxc_40_5].
Lemma nawx40_5 : StartupHSMach.HSM.warm_pair naxc_40_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_40_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_40 (StartupHSMach.HSM.win nalg_40 4 8 (length nalg_40)) naxc_40_5.
Local Strategy expand [naxc_40_4].
Lemma nawx40_4 : StartupHSMach.HSM.warm_pair naxc_40_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_40_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_40 (StartupHSMach.HSM.win nalg_40 3 8 (length nalg_40)) naxc_40_4.
Local Strategy expand [naxc_40_3].
Lemma nawx40_3 : StartupHSMach.HSM.warm_pair naxc_40_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_40_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_40 (StartupHSMach.HSM.win nalg_40 2 8 (length nalg_40)) naxc_40_3.
Local Strategy expand [naxc_40_2].
Lemma nawx40_2 : StartupHSMach.HSM.warm_pair naxc_40_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_40_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_40 (StartupHSMach.HSM.win nalg_40 1 8 (length nalg_40)) naxc_40_2.
Local Strategy expand [naxc_40_1].
Lemma nawx40_1 : StartupHSMach.HSM.warm_pair naxc_40_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_40_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_40 (StartupHSMach.HSM.win nalg_40 0 8 (length nalg_40)) naxc_40_1.
Local Strategy expand [naxc_40_0].
Lemma nawx40_0 : StartupHSMach.HSM.warm_pair naxc_40_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma naxE40 : AxSymExec3B.AX2B.mk_stxs nabc_40 nalg_40 AxSymExec3B.AX2B.nt_empty = naxc_40_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win nabc_40 nalg_40 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition nasc_40 := StartupHSMach.HSM.cl_scan nabc_40 nafs_40 naxc_40_0.
Local Strategy expand [nasc_40].
Lemma naws40 : StartupHSMach.HSM.warm_pair nasc_40 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nagl_40 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd nasc_40)) (fst naxc_40_0).
Local Strategy expand [nagl_40].
Lemma nawl40 : AsanStartupCertN2k.N2K.warm_pt nagl_40 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_40_0 : list kentry := AxSymExec3B.AX2B.entriesG nabc_40 (fst naxc_40_0) nagl_40 (StartupHSMach.HSM.win (s_know nafs_40) 0 48 (length (s_know nafs_40))) (StartupHSMach.HSM.win (fst (fst nasc_40)) 0 48 (length (s_know nafs_40))).
Local Strategy expand [naen_40_0].
Lemma nawe40_0 : StartupHSMach.HSM.warm_list naen_40_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_40_1 : list kentry := AxSymExec3B.AX2B.entriesG nabc_40 (fst naxc_40_0) nagl_40 (StartupHSMach.HSM.win (s_know nafs_40) 1 48 (length (s_know nafs_40))) (StartupHSMach.HSM.win (fst (fst nasc_40)) 1 48 (length (s_know nafs_40))).
Local Strategy expand [naen_40_1].
Lemma nawe40_1 : StartupHSMach.HSM.warm_list naen_40_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_40_2 : list kentry := AxSymExec3B.AX2B.entriesG nabc_40 (fst naxc_40_0) nagl_40 (StartupHSMach.HSM.win (s_know nafs_40) 2 48 (length (s_know nafs_40))) (StartupHSMach.HSM.win (fst (fst nasc_40)) 2 48 (length (s_know nafs_40))).
Local Strategy expand [naen_40_2].
Lemma nawe40_2 : StartupHSMach.HSM.warm_list naen_40_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_40_3 : list kentry := AxSymExec3B.AX2B.entriesG nabc_40 (fst naxc_40_0) nagl_40 (StartupHSMach.HSM.win (s_know nafs_40) 3 48 (length (s_know nafs_40))) (StartupHSMach.HSM.win (fst (fst nasc_40)) 3 48 (length (s_know nafs_40))).
Local Strategy expand [naen_40_3].
Lemma nawe40_3 : StartupHSMach.HSM.warm_list naen_40_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_40_4 : list kentry := AxSymExec3B.AX2B.entriesG nabc_40 (fst naxc_40_0) nagl_40 (StartupHSMach.HSM.win (s_know nafs_40) 4 48 (length (s_know nafs_40))) (StartupHSMach.HSM.win (fst (fst nasc_40)) 4 48 (length (s_know nafs_40))).
Local Strategy expand [naen_40_4].
Lemma nawe40_4 : StartupHSMach.HSM.warm_list naen_40_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_40_5 : list kentry := AxSymExec3B.AX2B.entriesG nabc_40 (fst naxc_40_0) nagl_40 (StartupHSMach.HSM.win (s_know nafs_40) 5 48 (length (s_know nafs_40))) (StartupHSMach.HSM.win (fst (fst nasc_40)) 5 48 (length (s_know nafs_40))).
Local Strategy expand [naen_40_5].
Lemma nawe40_5 : StartupHSMach.HSM.warm_list naen_40_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_40_6 : list kentry := AxSymExec3B.AX2B.entriesG nabc_40 (fst naxc_40_0) nagl_40 (StartupHSMach.HSM.win (s_know nafs_40) 6 48 (length (s_know nafs_40))) (StartupHSMach.HSM.win (fst (fst nasc_40)) 6 48 (length (s_know nafs_40))).
Local Strategy expand [naen_40_6].
Lemma nawe40_6 : StartupHSMach.HSM.warm_list naen_40_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_40_7 : list kentry := AxSymExec3B.AX2B.entriesG nabc_40 (fst naxc_40_0) nagl_40 (StartupHSMach.HSM.win (s_know nafs_40) 7 48 (length (s_know nafs_40))) (StartupHSMach.HSM.win (fst (fst nasc_40)) 7 48 (length (s_know nafs_40))).
Local Strategy expand [naen_40_7].
Lemma nawe40_7 : StartupHSMach.HSM.warm_list naen_40_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_40_8 : list kentry := AxSymExec3B.AX2B.entriesG nabc_40 (fst naxc_40_0) nagl_40 (StartupHSMach.HSM.win (s_know nafs_40) 8 48 (length (s_know nafs_40))) (StartupHSMach.HSM.win (fst (fst nasc_40)) 8 48 (length (s_know nafs_40))).
Local Strategy expand [naen_40_8].
Lemma nawe40_8 : StartupHSMach.HSM.warm_list naen_40_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_40_9 : list kentry := AxSymExec3B.AX2B.entriesG nabc_40 (fst naxc_40_0) nagl_40 (StartupHSMach.HSM.win (s_know nafs_40) 9 48 (length (s_know nafs_40))) (StartupHSMach.HSM.win (fst (fst nasc_40)) 9 48 (length (s_know nafs_40))).
Local Strategy expand [naen_40_9].
Lemma nawe40_9 : StartupHSMach.HSM.warm_list naen_40_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_40_10 : list kentry := AxSymExec3B.AX2B.entriesG nabc_40 (fst naxc_40_0) nagl_40 (StartupHSMach.HSM.win (s_know nafs_40) 10 48 (length (s_know nafs_40))) (StartupHSMach.HSM.win (fst (fst nasc_40)) 10 48 (length (s_know nafs_40))).
Local Strategy expand [naen_40_10].
Lemma nawe40_10 : StartupHSMach.HSM.warm_list naen_40_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_40_11 : list kentry := AxSymExec3B.AX2B.entriesG nabc_40 (fst naxc_40_0) nagl_40 (StartupHSMach.HSM.win (s_know nafs_40) 11 48 (length (s_know nafs_40))) (StartupHSMach.HSM.win (fst (fst nasc_40)) 11 48 (length (s_know nafs_40))).
Local Strategy expand [naen_40_11].
Lemma nawe40_11 : StartupHSMach.HSM.warm_list naen_40_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_40_12 : list kentry := AxSymExec3B.AX2B.entriesG nabc_40 (fst naxc_40_0) nagl_40 (StartupHSMach.HSM.win (s_know nafs_40) 12 48 (length (s_know nafs_40))) (StartupHSMach.HSM.win (fst (fst nasc_40)) 12 48 (length (s_know nafs_40))).
Local Strategy expand [naen_40_12].
Lemma nawe40_12 : StartupHSMach.HSM.warm_list naen_40_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_40_13 : list kentry := AxSymExec3B.AX2B.entriesG nabc_40 (fst naxc_40_0) nagl_40 (StartupHSMach.HSM.win (s_know nafs_40) 13 48 (length (s_know nafs_40))) (StartupHSMach.HSM.win (fst (fst nasc_40)) 13 48 (length (s_know nafs_40))).
Local Strategy expand [naen_40_13].
Lemma nawe40_13 : StartupHSMach.HSM.warm_list naen_40_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_40_14 : list kentry := AxSymExec3B.AX2B.entriesG nabc_40 (fst naxc_40_0) nagl_40 (StartupHSMach.HSM.win (s_know nafs_40) 14 48 (length (s_know nafs_40))) (StartupHSMach.HSM.win (fst (fst nasc_40)) 14 48 (length (s_know nafs_40))).
Local Strategy expand [naen_40_14].
Lemma nawe40_14 : StartupHSMach.HSM.warm_list naen_40_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_40_15 : list kentry := AxSymExec3B.AX2B.entriesG nabc_40 (fst naxc_40_0) nagl_40 (StartupHSMach.HSM.win (s_know nafs_40) 15 48 (length (s_know nafs_40))) (StartupHSMach.HSM.win (fst (fst nasc_40)) 15 48 (length (s_know nafs_40))).
Local Strategy expand [naen_40_15].
Lemma nawe40_15 : StartupHSMach.HSM.warm_list naen_40_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_40_16 : list kentry := AxSymExec3B.AX2B.entriesG nabc_40 (fst naxc_40_0) nagl_40 (StartupHSMach.HSM.win (s_know nafs_40) 16 48 (length (s_know nafs_40))) (StartupHSMach.HSM.win (fst (fst nasc_40)) 16 48 (length (s_know nafs_40))).
Local Strategy expand [naen_40_16].
Lemma nawe40_16 : StartupHSMach.HSM.warm_list naen_40_16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_40_17 : list kentry := AxSymExec3B.AX2B.entriesG nabc_40 (fst naxc_40_0) nagl_40 (StartupHSMach.HSM.win (s_know nafs_40) 17 48 (length (s_know nafs_40))) (StartupHSMach.HSM.win (fst (fst nasc_40)) 17 48 (length (s_know nafs_40))).
Local Strategy expand [naen_40_17].
Lemma nawe40_17 : StartupHSMach.HSM.warm_list naen_40_17 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_40_18 : list kentry := AxSymExec3B.AX2B.entriesG nabc_40 (fst naxc_40_0) nagl_40 (StartupHSMach.HSM.win (s_know nafs_40) 18 48 (length (s_know nafs_40))) (StartupHSMach.HSM.win (fst (fst nasc_40)) 18 48 (length (s_know nafs_40))).
Local Strategy expand [naen_40_18].
Lemma nawe40_18 : StartupHSMach.HSM.warm_list naen_40_18 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_40_19 : list kentry := AxSymExec3B.AX2B.entriesG nabc_40 (fst naxc_40_0) nagl_40 (StartupHSMach.HSM.win (s_know nafs_40) 19 48 (length (s_know nafs_40))) (StartupHSMach.HSM.win (fst (fst nasc_40)) 19 48 (length (s_know nafs_40))).
Local Strategy expand [naen_40_19].
Lemma nawe40_19 : StartupHSMach.HSM.warm_list naen_40_19 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_40_20 : list kentry := AxSymExec3B.AX2B.entriesG nabc_40 (fst naxc_40_0) nagl_40 (StartupHSMach.HSM.win (s_know nafs_40) 20 48 (length (s_know nafs_40))) (StartupHSMach.HSM.win (fst (fst nasc_40)) 20 48 (length (s_know nafs_40))).
Local Strategy expand [naen_40_20].
Lemma nawe40_20 : StartupHSMach.HSM.warm_list naen_40_20 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_40_21 : list kentry := AxSymExec3B.AX2B.entriesG nabc_40 (fst naxc_40_0) nagl_40 (StartupHSMach.HSM.win (s_know nafs_40) 21 48 (length (s_know nafs_40))) (StartupHSMach.HSM.win (fst (fst nasc_40)) 21 48 (length (s_know nafs_40))).
Local Strategy expand [naen_40_21].
Lemma nawe40_21 : StartupHSMach.HSM.warm_list naen_40_21 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_40_22 : list kentry := AxSymExec3B.AX2B.entriesG nabc_40 (fst naxc_40_0) nagl_40 (StartupHSMach.HSM.win (s_know nafs_40) 22 48 (length (s_know nafs_40))) (StartupHSMach.HSM.win (fst (fst nasc_40)) 22 48 (length (s_know nafs_40))).
Local Strategy expand [naen_40_22].
Lemma nawe40_22 : StartupHSMach.HSM.warm_list naen_40_22 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_40_23 : list kentry := AxSymExec3B.AX2B.entriesG nabc_40 (fst naxc_40_0) nagl_40 (StartupHSMach.HSM.win (s_know nafs_40) 23 48 (length (s_know nafs_40))) (StartupHSMach.HSM.win (fst (fst nasc_40)) 23 48 (length (s_know nafs_40))).
Local Strategy expand [naen_40_23].
Lemma nawe40_23 : StartupHSMach.HSM.warm_list naen_40_23 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_40_24 : list kentry := AxSymExec3B.AX2B.entriesG nabc_40 (fst naxc_40_0) nagl_40 (StartupHSMach.HSM.win (s_know nafs_40) 24 48 (length (s_know nafs_40))) (StartupHSMach.HSM.win (fst (fst nasc_40)) 24 48 (length (s_know nafs_40))).
Local Strategy expand [naen_40_24].
Lemma nawe40_24 : StartupHSMach.HSM.warm_list naen_40_24 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_40_25 : list kentry := AxSymExec3B.AX2B.entriesG nabc_40 (fst naxc_40_0) nagl_40 (StartupHSMach.HSM.win (s_know nafs_40) 25 48 (length (s_know nafs_40))) (StartupHSMach.HSM.win (fst (fst nasc_40)) 25 48 (length (s_know nafs_40))).
Local Strategy expand [naen_40_25].
Lemma nawe40_25 : StartupHSMach.HSM.warm_list naen_40_25 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_40_26 : list kentry := AxSymExec3B.AX2B.entriesG nabc_40 (fst naxc_40_0) nagl_40 (StartupHSMach.HSM.win (s_know nafs_40) 26 48 (length (s_know nafs_40))) (StartupHSMach.HSM.win (fst (fst nasc_40)) 26 48 (length (s_know nafs_40))).
Local Strategy expand [naen_40_26].
Lemma nawe40_26 : StartupHSMach.HSM.warm_list naen_40_26 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_40_27 : list kentry := AxSymExec3B.AX2B.entriesG nabc_40 (fst naxc_40_0) nagl_40 (StartupHSMach.HSM.win (s_know nafs_40) 27 48 (length (s_know nafs_40))) (StartupHSMach.HSM.win (fst (fst nasc_40)) 27 48 (length (s_know nafs_40))).
Local Strategy expand [naen_40_27].
Lemma nawe40_27 : StartupHSMach.HSM.warm_list naen_40_27 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_40_28 : list kentry := AxSymExec3B.AX2B.entriesG nabc_40 (fst naxc_40_0) nagl_40 (StartupHSMach.HSM.win (s_know nafs_40) 28 48 (length (s_know nafs_40))) (StartupHSMach.HSM.win (fst (fst nasc_40)) 28 48 (length (s_know nafs_40))).
Local Strategy expand [naen_40_28].
Lemma nawe40_28 : StartupHSMach.HSM.warm_list naen_40_28 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_40_29 : list kentry := AxSymExec3B.AX2B.entriesG nabc_40 (fst naxc_40_0) nagl_40 (StartupHSMach.HSM.win (s_know nafs_40) 29 48 (length (s_know nafs_40))) (StartupHSMach.HSM.win (fst (fst nasc_40)) 29 48 (length (s_know nafs_40))).
Local Strategy expand [naen_40_29].
Lemma nawe40_29 : StartupHSMach.HSM.warm_list naen_40_29 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_40_30 : list kentry := AxSymExec3B.AX2B.entriesG nabc_40 (fst naxc_40_0) nagl_40 (StartupHSMach.HSM.win (s_know nafs_40) 30 48 (length (s_know nafs_40))) (StartupHSMach.HSM.win (fst (fst nasc_40)) 30 48 (length (s_know nafs_40))).
Local Strategy expand [naen_40_30].
Lemma nawe40_30 : StartupHSMach.HSM.warm_list naen_40_30 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_40_31 : list kentry := AxSymExec3B.AX2B.entriesG nabc_40 (fst naxc_40_0) nagl_40 (StartupHSMach.HSM.win (s_know nafs_40) 31 48 (length (s_know nafs_40))) (StartupHSMach.HSM.win (fst (fst nasc_40)) 31 48 (length (s_know nafs_40))).
Local Strategy expand [naen_40_31].
Lemma nawe40_31 : StartupHSMach.HSM.warm_list naen_40_31 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_40_32 : list kentry := AxSymExec3B.AX2B.entriesG nabc_40 (fst naxc_40_0) nagl_40 (StartupHSMach.HSM.win (s_know nafs_40) 32 48 (length (s_know nafs_40))) (StartupHSMach.HSM.win (fst (fst nasc_40)) 32 48 (length (s_know nafs_40))).
Local Strategy expand [naen_40_32].
Lemma nawe40_32 : StartupHSMach.HSM.warm_list naen_40_32 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_40_33 : list kentry := AxSymExec3B.AX2B.entriesG nabc_40 (fst naxc_40_0) nagl_40 (StartupHSMach.HSM.win (s_know nafs_40) 33 48 (length (s_know nafs_40))) (StartupHSMach.HSM.win (fst (fst nasc_40)) 33 48 (length (s_know nafs_40))).
Local Strategy expand [naen_40_33].
Lemma nawe40_33 : StartupHSMach.HSM.warm_list naen_40_33 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_40_34 : list kentry := AxSymExec3B.AX2B.entriesG nabc_40 (fst naxc_40_0) nagl_40 (StartupHSMach.HSM.win (s_know nafs_40) 34 48 (length (s_know nafs_40))) (StartupHSMach.HSM.win (fst (fst nasc_40)) 34 48 (length (s_know nafs_40))).
Local Strategy expand [naen_40_34].
Lemma nawe40_34 : StartupHSMach.HSM.warm_list naen_40_34 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_40_35 : list kentry := AxSymExec3B.AX2B.entriesG nabc_40 (fst naxc_40_0) nagl_40 (StartupHSMach.HSM.win (s_know nafs_40) 35 48 (length (s_know nafs_40))) (StartupHSMach.HSM.win (fst (fst nasc_40)) 35 48 (length (s_know nafs_40))).
Local Strategy expand [naen_40_35].
Lemma nawe40_35 : StartupHSMach.HSM.warm_list naen_40_35 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_40_36 : list kentry := AxSymExec3B.AX2B.entriesG nabc_40 (fst naxc_40_0) nagl_40 (StartupHSMach.HSM.win (s_know nafs_40) 36 48 (length (s_know nafs_40))) (StartupHSMach.HSM.win (fst (fst nasc_40)) 36 48 (length (s_know nafs_40))).
Local Strategy expand [naen_40_36].
Lemma nawe40_36 : StartupHSMach.HSM.warm_list naen_40_36 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_40_37 : list kentry := AxSymExec3B.AX2B.entriesG nabc_40 (fst naxc_40_0) nagl_40 (StartupHSMach.HSM.win (s_know nafs_40) 37 48 (length (s_know nafs_40))) (StartupHSMach.HSM.win (fst (fst nasc_40)) 37 48 (length (s_know nafs_40))).
Local Strategy expand [naen_40_37].
Lemma nawe40_37 : StartupHSMach.HSM.warm_list naen_40_37 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_40_38 : list kentry := AxSymExec3B.AX2B.entriesG nabc_40 (fst naxc_40_0) nagl_40 (StartupHSMach.HSM.win (s_know nafs_40) 38 48 (length (s_know nafs_40))) (StartupHSMach.HSM.win (fst (fst nasc_40)) 38 48 (length (s_know nafs_40))).
Local Strategy expand [naen_40_38].
Lemma nawe40_38 : StartupHSMach.HSM.warm_list naen_40_38 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_40_39 : list kentry := AxSymExec3B.AX2B.entriesG nabc_40 (fst naxc_40_0) nagl_40 (StartupHSMach.HSM.win (s_know nafs_40) 39 48 (length (s_know nafs_40))) (StartupHSMach.HSM.win (fst (fst nasc_40)) 39 48 (length (s_know nafs_40))).
Local Strategy expand [naen_40_39].
Lemma nawe40_39 : StartupHSMach.HSM.warm_list naen_40_39 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_40_40 : list kentry := AxSymExec3B.AX2B.entriesG nabc_40 (fst naxc_40_0) nagl_40 (StartupHSMach.HSM.win (s_know nafs_40) 40 48 (length (s_know nafs_40))) (StartupHSMach.HSM.win (fst (fst nasc_40)) 40 48 (length (s_know nafs_40))).
Local Strategy expand [naen_40_40].
Lemma nawe40_40 : StartupHSMach.HSM.warm_list naen_40_40 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_40_41 : list kentry := AxSymExec3B.AX2B.entriesG nabc_40 (fst naxc_40_0) nagl_40 (StartupHSMach.HSM.win (s_know nafs_40) 41 48 (length (s_know nafs_40))) (StartupHSMach.HSM.win (fst (fst nasc_40)) 41 48 (length (s_know nafs_40))).
Local Strategy expand [naen_40_41].
Lemma nawe40_41 : StartupHSMach.HSM.warm_list naen_40_41 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_40_42 : list kentry := AxSymExec3B.AX2B.entriesG nabc_40 (fst naxc_40_0) nagl_40 (StartupHSMach.HSM.win (s_know nafs_40) 42 48 (length (s_know nafs_40))) (StartupHSMach.HSM.win (fst (fst nasc_40)) 42 48 (length (s_know nafs_40))).
Local Strategy expand [naen_40_42].
Lemma nawe40_42 : StartupHSMach.HSM.warm_list naen_40_42 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_40_43 : list kentry := AxSymExec3B.AX2B.entriesG nabc_40 (fst naxc_40_0) nagl_40 (StartupHSMach.HSM.win (s_know nafs_40) 43 48 (length (s_know nafs_40))) (StartupHSMach.HSM.win (fst (fst nasc_40)) 43 48 (length (s_know nafs_40))).
Local Strategy expand [naen_40_43].
Lemma nawe40_43 : StartupHSMach.HSM.warm_list naen_40_43 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_40_44 : list kentry := AxSymExec3B.AX2B.entriesG nabc_40 (fst naxc_40_0) nagl_40 (StartupHSMach.HSM.win (s_know nafs_40) 44 48 (length (s_know nafs_40))) (StartupHSMach.HSM.win (fst (fst nasc_40)) 44 48 (length (s_know nafs_40))).
Local Strategy expand [naen_40_44].
Lemma nawe40_44 : StartupHSMach.HSM.warm_list naen_40_44 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_40_45 : list kentry := AxSymExec3B.AX2B.entriesG nabc_40 (fst naxc_40_0) nagl_40 (StartupHSMach.HSM.win (s_know nafs_40) 45 48 (length (s_know nafs_40))) (StartupHSMach.HSM.win (fst (fst nasc_40)) 45 48 (length (s_know nafs_40))).
Local Strategy expand [naen_40_45].
Lemma nawe40_45 : StartupHSMach.HSM.warm_list naen_40_45 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_40_46 : list kentry := AxSymExec3B.AX2B.entriesG nabc_40 (fst naxc_40_0) nagl_40 (StartupHSMach.HSM.win (s_know nafs_40) 46 48 (length (s_know nafs_40))) (StartupHSMach.HSM.win (fst (fst nasc_40)) 46 48 (length (s_know nafs_40))).
Local Strategy expand [naen_40_46].
Lemma nawe40_46 : StartupHSMach.HSM.warm_list naen_40_46 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_40_47 : list kentry := AxSymExec3B.AX2B.entriesG nabc_40 (fst naxc_40_0) nagl_40 (StartupHSMach.HSM.win (s_know nafs_40) 47 48 (length (s_know nafs_40))) (StartupHSMach.HSM.win (fst (fst nasc_40)) 47 48 (length (s_know nafs_40))).
Local Strategy expand [naen_40_47].
Lemma nawe40_47 : StartupHSMach.HSM.warm_list naen_40_47 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_40 : list kentry := concat [naen_40_0; naen_40_1; naen_40_2; naen_40_3; naen_40_4; naen_40_5; naen_40_6; naen_40_7; naen_40_8; naen_40_9; naen_40_10; naen_40_11; naen_40_12; naen_40_13; naen_40_14; naen_40_15; naen_40_16; naen_40_17; naen_40_18; naen_40_19; naen_40_20; naen_40_21; naen_40_22; naen_40_23; naen_40_24; naen_40_25; naen_40_26; naen_40_27; naen_40_28; naen_40_29; naen_40_30; naen_40_31; naen_40_32; naen_40_33; naen_40_34; naen_40_35; naen_40_36; naen_40_37; naen_40_38; naen_40_39; naen_40_40; naen_40_41; naen_40_42; naen_40_43; naen_40_44; naen_40_45; naen_40_46; naen_40_47].
Local Strategy expand [naen_40].
Lemma naeE40 : AxSymExec3B.AX2B.entriesG nabc_40 (fst naxc_40_0) nagl_40 (s_know nafs_40) (fst (fst nasc_40)) = naen_40.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win nabc_40 (fst naxc_40_0) nagl_40 (s_know nafs_40) (fst (fst nasc_40)) 48 eq_refl). reflexivity. Qed.
Definition nast_40 : acs := StartupHSMach.HSM.cl_mk NX0 nast_39 nafs_40 (StartupHSMach.HSM.cl_kn nafs_40 nalg_40 (StartupHSMach.HSM.cl_sp nabc_40 naxc_40_0) naen_40).
Local Strategy expand [nast_40].
Lemma nawa40 : StartupHSMach.HSM.warm_acs nast_40 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naq_40 : plan := StartupHSMach.HSM.rest 1 naq_39.
Local Strategy expand [naq_40].
Lemma nagE40 : StartupHSMach.HSM.cl_log nafs_40 = nalg_40.
Proof. exact eq_refl. Qed.
Lemma naxF40 : StartupHSMach.HSM.cl_stx nabc_40 nalg_40 = naxc_40_0.
Proof. exact naxE40. Qed.
Lemma nasE40 : StartupHSMach.HSM.cl_scan nabc_40 nafs_40 naxc_40_0 = nasc_40.
Proof. exact eq_refl. Qed.
Lemma nalE40 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd nasc_40)) (fst naxc_40_0) = nagl_40.
Proof. exact eq_refl. Qed.
Lemma naeF40 : StartupHSMach.HSM.cl_en nabc_40 nafs_40 naxc_40_0 (StartupHSMach.HSM.cl_scan nabc_40 nafs_40 naxc_40_0) = naen_40.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite nasE40. rewrite nalE40. exact naeE40. Qed.
Lemma nacc40 : StartupHSRunCut.RCUT.rcut_close NX0 nabc_40 nast_39 nafs_40 = Some nast_40.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts NX0 nabc_40 nast_39 nafs_40). rewrite nagE40. rewrite naxF40. rewrite naeF40. exact eq_refl. Qed.
Lemma nara40 : StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_40 nakx_40 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_39 ++ STOPS BOTH) (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat (StartupHSRunCut.RCUT.rcut_start nast_39) = nal_40_7.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_40_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_40_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_40_3; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_40_4; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_40_5; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_40_6; reflexivity|]. unfold nal_40_7; reflexivity. Qed.
Lemma nabk40 : StartupHSRunCut.RCUT.rcut_bc nast_39 = nabc_40.
Proof. unfold nabc_40. reflexivity. Qed.
Lemma nakk40 : StartupHSRunCut.RCUT.rcut_kx nast_39 = nakx_40.
Proof. unfold nakx_40. reflexivity. Qed.
Lemma naqr40 : naq_39 = PRun (AsanStartupCertNCm.NCM.pr_stops naq_39) (AsanStartupCertNCm.NCM.pr_k naq_39).
Proof. vm_cast_no_check (@eq_refl plan naq_39). Qed.
Lemma nafk40 : fresh_ok NX0 nast_39 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nalq40 : Nat.leb (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae40 : CK 2961 nast_39 naq_39 = CK 2960 nast_40 naq_40.
Proof. pose proof nacc40 as H0. unfold nafs_40 in H0. refine (eq_trans (f_equal (fun p => CK 2961 nast_39 p) naqr40) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2960 nast_39 (AsanStartupCertNCm.NCM.pr_stops naq_39) (AsanStartupCertNCm.NCM.pr_k naq_39) (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat nabc_40 nakx_40 nal_40_7 nast_40 nabk40 nakk40 nafk40 nalq40 nara40 H0) as H. change (AsanStartupCertNCm.NCM.pr_k naq_39) with naq_40 in H. exact H. Qed.
Definition nabc_41 := StartupHSRunCut.RCUT.rcut_bc nast_40.
Local Strategy expand [nabc_41].
Definition nakx_41 := StartupHSRunCut.RCUT.rcut_kx nast_40.
Local Strategy expand [nakx_41].
Definition nal_41_1 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_41 nakx_41 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_40 ++ STOPS BOTH) 400 (StartupHSRunCut.RCUT.rcut_start nast_40).
Local Strategy expand [nal_41_1].
Lemma naw41_1 : AsanStartupCertNCm.NCM.warm_rcl nal_41_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_41_2 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_41 nakx_41 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_40 ++ STOPS BOTH) 400 nal_41_1.
Local Strategy expand [nal_41_2].
Lemma naw41_2 : AsanStartupCertNCm.NCM.warm_rcl nal_41_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_41_3 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_41 nakx_41 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_40 ++ STOPS BOTH) 400 nal_41_2.
Local Strategy expand [nal_41_3].
Lemma naw41_3 : AsanStartupCertNCm.NCM.warm_rcl nal_41_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_41_4 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_41 nakx_41 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_40 ++ STOPS BOTH) 400 nal_41_3.
Local Strategy expand [nal_41_4].
Lemma naw41_4 : AsanStartupCertNCm.NCM.warm_rcl nal_41_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_41_5 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_41 nakx_41 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_40 ++ STOPS BOTH) 400 nal_41_4.
Local Strategy expand [nal_41_5].
Lemma naw41_5 : AsanStartupCertNCm.NCM.warm_rcl nal_41_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_41_6 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_41 nakx_41 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_40 ++ STOPS BOTH) 400 nal_41_5.
Local Strategy expand [nal_41_6].
Lemma naw41_6 : AsanStartupCertNCm.NCM.warm_rcl nal_41_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_41_7 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_41 nakx_41 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_40 ++ STOPS BOTH) 400 nal_41_6.
Local Strategy expand [nal_41_7].
Lemma naw41_7 : AsanStartupCertNCm.NCM.warm_rcl nal_41_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nafs_41 : sym_state := StartupHSRunCut.RCUT.rcut_fin ASEGS nabc_41 nakx_41 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_40 ++ STOPS BOTH) (BF - (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat) nal_41_7.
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
Definition naen_41_0 : list kentry := AxSymExec3B.AX2B.entriesG nabc_41 (fst naxc_41_0) nagl_41 (StartupHSMach.HSM.win (s_know nafs_41) 0 48 (length (s_know nafs_41))) (StartupHSMach.HSM.win (fst (fst nasc_41)) 0 48 (length (s_know nafs_41))).
Local Strategy expand [naen_41_0].
Lemma nawe41_0 : StartupHSMach.HSM.warm_list naen_41_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_41_1 : list kentry := AxSymExec3B.AX2B.entriesG nabc_41 (fst naxc_41_0) nagl_41 (StartupHSMach.HSM.win (s_know nafs_41) 1 48 (length (s_know nafs_41))) (StartupHSMach.HSM.win (fst (fst nasc_41)) 1 48 (length (s_know nafs_41))).
Local Strategy expand [naen_41_1].
Lemma nawe41_1 : StartupHSMach.HSM.warm_list naen_41_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_41_2 : list kentry := AxSymExec3B.AX2B.entriesG nabc_41 (fst naxc_41_0) nagl_41 (StartupHSMach.HSM.win (s_know nafs_41) 2 48 (length (s_know nafs_41))) (StartupHSMach.HSM.win (fst (fst nasc_41)) 2 48 (length (s_know nafs_41))).
Local Strategy expand [naen_41_2].
Lemma nawe41_2 : StartupHSMach.HSM.warm_list naen_41_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_41_3 : list kentry := AxSymExec3B.AX2B.entriesG nabc_41 (fst naxc_41_0) nagl_41 (StartupHSMach.HSM.win (s_know nafs_41) 3 48 (length (s_know nafs_41))) (StartupHSMach.HSM.win (fst (fst nasc_41)) 3 48 (length (s_know nafs_41))).
Local Strategy expand [naen_41_3].
Lemma nawe41_3 : StartupHSMach.HSM.warm_list naen_41_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_41_4 : list kentry := AxSymExec3B.AX2B.entriesG nabc_41 (fst naxc_41_0) nagl_41 (StartupHSMach.HSM.win (s_know nafs_41) 4 48 (length (s_know nafs_41))) (StartupHSMach.HSM.win (fst (fst nasc_41)) 4 48 (length (s_know nafs_41))).
Local Strategy expand [naen_41_4].
Lemma nawe41_4 : StartupHSMach.HSM.warm_list naen_41_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_41_5 : list kentry := AxSymExec3B.AX2B.entriesG nabc_41 (fst naxc_41_0) nagl_41 (StartupHSMach.HSM.win (s_know nafs_41) 5 48 (length (s_know nafs_41))) (StartupHSMach.HSM.win (fst (fst nasc_41)) 5 48 (length (s_know nafs_41))).
Local Strategy expand [naen_41_5].
Lemma nawe41_5 : StartupHSMach.HSM.warm_list naen_41_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_41_6 : list kentry := AxSymExec3B.AX2B.entriesG nabc_41 (fst naxc_41_0) nagl_41 (StartupHSMach.HSM.win (s_know nafs_41) 6 48 (length (s_know nafs_41))) (StartupHSMach.HSM.win (fst (fst nasc_41)) 6 48 (length (s_know nafs_41))).
Local Strategy expand [naen_41_6].
Lemma nawe41_6 : StartupHSMach.HSM.warm_list naen_41_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_41_7 : list kentry := AxSymExec3B.AX2B.entriesG nabc_41 (fst naxc_41_0) nagl_41 (StartupHSMach.HSM.win (s_know nafs_41) 7 48 (length (s_know nafs_41))) (StartupHSMach.HSM.win (fst (fst nasc_41)) 7 48 (length (s_know nafs_41))).
Local Strategy expand [naen_41_7].
Lemma nawe41_7 : StartupHSMach.HSM.warm_list naen_41_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_41_8 : list kentry := AxSymExec3B.AX2B.entriesG nabc_41 (fst naxc_41_0) nagl_41 (StartupHSMach.HSM.win (s_know nafs_41) 8 48 (length (s_know nafs_41))) (StartupHSMach.HSM.win (fst (fst nasc_41)) 8 48 (length (s_know nafs_41))).
Local Strategy expand [naen_41_8].
Lemma nawe41_8 : StartupHSMach.HSM.warm_list naen_41_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_41_9 : list kentry := AxSymExec3B.AX2B.entriesG nabc_41 (fst naxc_41_0) nagl_41 (StartupHSMach.HSM.win (s_know nafs_41) 9 48 (length (s_know nafs_41))) (StartupHSMach.HSM.win (fst (fst nasc_41)) 9 48 (length (s_know nafs_41))).
Local Strategy expand [naen_41_9].
Lemma nawe41_9 : StartupHSMach.HSM.warm_list naen_41_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_41_10 : list kentry := AxSymExec3B.AX2B.entriesG nabc_41 (fst naxc_41_0) nagl_41 (StartupHSMach.HSM.win (s_know nafs_41) 10 48 (length (s_know nafs_41))) (StartupHSMach.HSM.win (fst (fst nasc_41)) 10 48 (length (s_know nafs_41))).
Local Strategy expand [naen_41_10].
Lemma nawe41_10 : StartupHSMach.HSM.warm_list naen_41_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_41_11 : list kentry := AxSymExec3B.AX2B.entriesG nabc_41 (fst naxc_41_0) nagl_41 (StartupHSMach.HSM.win (s_know nafs_41) 11 48 (length (s_know nafs_41))) (StartupHSMach.HSM.win (fst (fst nasc_41)) 11 48 (length (s_know nafs_41))).
Local Strategy expand [naen_41_11].
Lemma nawe41_11 : StartupHSMach.HSM.warm_list naen_41_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_41_12 : list kentry := AxSymExec3B.AX2B.entriesG nabc_41 (fst naxc_41_0) nagl_41 (StartupHSMach.HSM.win (s_know nafs_41) 12 48 (length (s_know nafs_41))) (StartupHSMach.HSM.win (fst (fst nasc_41)) 12 48 (length (s_know nafs_41))).
Local Strategy expand [naen_41_12].
Lemma nawe41_12 : StartupHSMach.HSM.warm_list naen_41_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_41_13 : list kentry := AxSymExec3B.AX2B.entriesG nabc_41 (fst naxc_41_0) nagl_41 (StartupHSMach.HSM.win (s_know nafs_41) 13 48 (length (s_know nafs_41))) (StartupHSMach.HSM.win (fst (fst nasc_41)) 13 48 (length (s_know nafs_41))).
Local Strategy expand [naen_41_13].
Lemma nawe41_13 : StartupHSMach.HSM.warm_list naen_41_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_41_14 : list kentry := AxSymExec3B.AX2B.entriesG nabc_41 (fst naxc_41_0) nagl_41 (StartupHSMach.HSM.win (s_know nafs_41) 14 48 (length (s_know nafs_41))) (StartupHSMach.HSM.win (fst (fst nasc_41)) 14 48 (length (s_know nafs_41))).
Local Strategy expand [naen_41_14].
Lemma nawe41_14 : StartupHSMach.HSM.warm_list naen_41_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_41_15 : list kentry := AxSymExec3B.AX2B.entriesG nabc_41 (fst naxc_41_0) nagl_41 (StartupHSMach.HSM.win (s_know nafs_41) 15 48 (length (s_know nafs_41))) (StartupHSMach.HSM.win (fst (fst nasc_41)) 15 48 (length (s_know nafs_41))).
Local Strategy expand [naen_41_15].
Lemma nawe41_15 : StartupHSMach.HSM.warm_list naen_41_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_41_16 : list kentry := AxSymExec3B.AX2B.entriesG nabc_41 (fst naxc_41_0) nagl_41 (StartupHSMach.HSM.win (s_know nafs_41) 16 48 (length (s_know nafs_41))) (StartupHSMach.HSM.win (fst (fst nasc_41)) 16 48 (length (s_know nafs_41))).
Local Strategy expand [naen_41_16].
Lemma nawe41_16 : StartupHSMach.HSM.warm_list naen_41_16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_41_17 : list kentry := AxSymExec3B.AX2B.entriesG nabc_41 (fst naxc_41_0) nagl_41 (StartupHSMach.HSM.win (s_know nafs_41) 17 48 (length (s_know nafs_41))) (StartupHSMach.HSM.win (fst (fst nasc_41)) 17 48 (length (s_know nafs_41))).
Local Strategy expand [naen_41_17].
Lemma nawe41_17 : StartupHSMach.HSM.warm_list naen_41_17 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_41_18 : list kentry := AxSymExec3B.AX2B.entriesG nabc_41 (fst naxc_41_0) nagl_41 (StartupHSMach.HSM.win (s_know nafs_41) 18 48 (length (s_know nafs_41))) (StartupHSMach.HSM.win (fst (fst nasc_41)) 18 48 (length (s_know nafs_41))).
Local Strategy expand [naen_41_18].
Lemma nawe41_18 : StartupHSMach.HSM.warm_list naen_41_18 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_41_19 : list kentry := AxSymExec3B.AX2B.entriesG nabc_41 (fst naxc_41_0) nagl_41 (StartupHSMach.HSM.win (s_know nafs_41) 19 48 (length (s_know nafs_41))) (StartupHSMach.HSM.win (fst (fst nasc_41)) 19 48 (length (s_know nafs_41))).
Local Strategy expand [naen_41_19].
Lemma nawe41_19 : StartupHSMach.HSM.warm_list naen_41_19 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_41_20 : list kentry := AxSymExec3B.AX2B.entriesG nabc_41 (fst naxc_41_0) nagl_41 (StartupHSMach.HSM.win (s_know nafs_41) 20 48 (length (s_know nafs_41))) (StartupHSMach.HSM.win (fst (fst nasc_41)) 20 48 (length (s_know nafs_41))).
Local Strategy expand [naen_41_20].
Lemma nawe41_20 : StartupHSMach.HSM.warm_list naen_41_20 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_41_21 : list kentry := AxSymExec3B.AX2B.entriesG nabc_41 (fst naxc_41_0) nagl_41 (StartupHSMach.HSM.win (s_know nafs_41) 21 48 (length (s_know nafs_41))) (StartupHSMach.HSM.win (fst (fst nasc_41)) 21 48 (length (s_know nafs_41))).
Local Strategy expand [naen_41_21].
Lemma nawe41_21 : StartupHSMach.HSM.warm_list naen_41_21 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_41_22 : list kentry := AxSymExec3B.AX2B.entriesG nabc_41 (fst naxc_41_0) nagl_41 (StartupHSMach.HSM.win (s_know nafs_41) 22 48 (length (s_know nafs_41))) (StartupHSMach.HSM.win (fst (fst nasc_41)) 22 48 (length (s_know nafs_41))).
Local Strategy expand [naen_41_22].
Lemma nawe41_22 : StartupHSMach.HSM.warm_list naen_41_22 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_41_23 : list kentry := AxSymExec3B.AX2B.entriesG nabc_41 (fst naxc_41_0) nagl_41 (StartupHSMach.HSM.win (s_know nafs_41) 23 48 (length (s_know nafs_41))) (StartupHSMach.HSM.win (fst (fst nasc_41)) 23 48 (length (s_know nafs_41))).
Local Strategy expand [naen_41_23].
Lemma nawe41_23 : StartupHSMach.HSM.warm_list naen_41_23 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_41_24 : list kentry := AxSymExec3B.AX2B.entriesG nabc_41 (fst naxc_41_0) nagl_41 (StartupHSMach.HSM.win (s_know nafs_41) 24 48 (length (s_know nafs_41))) (StartupHSMach.HSM.win (fst (fst nasc_41)) 24 48 (length (s_know nafs_41))).
Local Strategy expand [naen_41_24].
Lemma nawe41_24 : StartupHSMach.HSM.warm_list naen_41_24 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_41_25 : list kentry := AxSymExec3B.AX2B.entriesG nabc_41 (fst naxc_41_0) nagl_41 (StartupHSMach.HSM.win (s_know nafs_41) 25 48 (length (s_know nafs_41))) (StartupHSMach.HSM.win (fst (fst nasc_41)) 25 48 (length (s_know nafs_41))).
Local Strategy expand [naen_41_25].
Lemma nawe41_25 : StartupHSMach.HSM.warm_list naen_41_25 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_41_26 : list kentry := AxSymExec3B.AX2B.entriesG nabc_41 (fst naxc_41_0) nagl_41 (StartupHSMach.HSM.win (s_know nafs_41) 26 48 (length (s_know nafs_41))) (StartupHSMach.HSM.win (fst (fst nasc_41)) 26 48 (length (s_know nafs_41))).
Local Strategy expand [naen_41_26].
Lemma nawe41_26 : StartupHSMach.HSM.warm_list naen_41_26 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_41_27 : list kentry := AxSymExec3B.AX2B.entriesG nabc_41 (fst naxc_41_0) nagl_41 (StartupHSMach.HSM.win (s_know nafs_41) 27 48 (length (s_know nafs_41))) (StartupHSMach.HSM.win (fst (fst nasc_41)) 27 48 (length (s_know nafs_41))).
Local Strategy expand [naen_41_27].
Lemma nawe41_27 : StartupHSMach.HSM.warm_list naen_41_27 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_41_28 : list kentry := AxSymExec3B.AX2B.entriesG nabc_41 (fst naxc_41_0) nagl_41 (StartupHSMach.HSM.win (s_know nafs_41) 28 48 (length (s_know nafs_41))) (StartupHSMach.HSM.win (fst (fst nasc_41)) 28 48 (length (s_know nafs_41))).
Local Strategy expand [naen_41_28].
Lemma nawe41_28 : StartupHSMach.HSM.warm_list naen_41_28 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_41_29 : list kentry := AxSymExec3B.AX2B.entriesG nabc_41 (fst naxc_41_0) nagl_41 (StartupHSMach.HSM.win (s_know nafs_41) 29 48 (length (s_know nafs_41))) (StartupHSMach.HSM.win (fst (fst nasc_41)) 29 48 (length (s_know nafs_41))).
Local Strategy expand [naen_41_29].
Lemma nawe41_29 : StartupHSMach.HSM.warm_list naen_41_29 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_41_30 : list kentry := AxSymExec3B.AX2B.entriesG nabc_41 (fst naxc_41_0) nagl_41 (StartupHSMach.HSM.win (s_know nafs_41) 30 48 (length (s_know nafs_41))) (StartupHSMach.HSM.win (fst (fst nasc_41)) 30 48 (length (s_know nafs_41))).
Local Strategy expand [naen_41_30].
Lemma nawe41_30 : StartupHSMach.HSM.warm_list naen_41_30 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_41_31 : list kentry := AxSymExec3B.AX2B.entriesG nabc_41 (fst naxc_41_0) nagl_41 (StartupHSMach.HSM.win (s_know nafs_41) 31 48 (length (s_know nafs_41))) (StartupHSMach.HSM.win (fst (fst nasc_41)) 31 48 (length (s_know nafs_41))).
Local Strategy expand [naen_41_31].
Lemma nawe41_31 : StartupHSMach.HSM.warm_list naen_41_31 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_41_32 : list kentry := AxSymExec3B.AX2B.entriesG nabc_41 (fst naxc_41_0) nagl_41 (StartupHSMach.HSM.win (s_know nafs_41) 32 48 (length (s_know nafs_41))) (StartupHSMach.HSM.win (fst (fst nasc_41)) 32 48 (length (s_know nafs_41))).
Local Strategy expand [naen_41_32].
Lemma nawe41_32 : StartupHSMach.HSM.warm_list naen_41_32 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_41_33 : list kentry := AxSymExec3B.AX2B.entriesG nabc_41 (fst naxc_41_0) nagl_41 (StartupHSMach.HSM.win (s_know nafs_41) 33 48 (length (s_know nafs_41))) (StartupHSMach.HSM.win (fst (fst nasc_41)) 33 48 (length (s_know nafs_41))).
Local Strategy expand [naen_41_33].
Lemma nawe41_33 : StartupHSMach.HSM.warm_list naen_41_33 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_41_34 : list kentry := AxSymExec3B.AX2B.entriesG nabc_41 (fst naxc_41_0) nagl_41 (StartupHSMach.HSM.win (s_know nafs_41) 34 48 (length (s_know nafs_41))) (StartupHSMach.HSM.win (fst (fst nasc_41)) 34 48 (length (s_know nafs_41))).
Local Strategy expand [naen_41_34].
Lemma nawe41_34 : StartupHSMach.HSM.warm_list naen_41_34 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_41_35 : list kentry := AxSymExec3B.AX2B.entriesG nabc_41 (fst naxc_41_0) nagl_41 (StartupHSMach.HSM.win (s_know nafs_41) 35 48 (length (s_know nafs_41))) (StartupHSMach.HSM.win (fst (fst nasc_41)) 35 48 (length (s_know nafs_41))).
Local Strategy expand [naen_41_35].
Lemma nawe41_35 : StartupHSMach.HSM.warm_list naen_41_35 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_41_36 : list kentry := AxSymExec3B.AX2B.entriesG nabc_41 (fst naxc_41_0) nagl_41 (StartupHSMach.HSM.win (s_know nafs_41) 36 48 (length (s_know nafs_41))) (StartupHSMach.HSM.win (fst (fst nasc_41)) 36 48 (length (s_know nafs_41))).
Local Strategy expand [naen_41_36].
Lemma nawe41_36 : StartupHSMach.HSM.warm_list naen_41_36 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_41_37 : list kentry := AxSymExec3B.AX2B.entriesG nabc_41 (fst naxc_41_0) nagl_41 (StartupHSMach.HSM.win (s_know nafs_41) 37 48 (length (s_know nafs_41))) (StartupHSMach.HSM.win (fst (fst nasc_41)) 37 48 (length (s_know nafs_41))).
Local Strategy expand [naen_41_37].
Lemma nawe41_37 : StartupHSMach.HSM.warm_list naen_41_37 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_41_38 : list kentry := AxSymExec3B.AX2B.entriesG nabc_41 (fst naxc_41_0) nagl_41 (StartupHSMach.HSM.win (s_know nafs_41) 38 48 (length (s_know nafs_41))) (StartupHSMach.HSM.win (fst (fst nasc_41)) 38 48 (length (s_know nafs_41))).
Local Strategy expand [naen_41_38].
Lemma nawe41_38 : StartupHSMach.HSM.warm_list naen_41_38 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_41_39 : list kentry := AxSymExec3B.AX2B.entriesG nabc_41 (fst naxc_41_0) nagl_41 (StartupHSMach.HSM.win (s_know nafs_41) 39 48 (length (s_know nafs_41))) (StartupHSMach.HSM.win (fst (fst nasc_41)) 39 48 (length (s_know nafs_41))).
Local Strategy expand [naen_41_39].
Lemma nawe41_39 : StartupHSMach.HSM.warm_list naen_41_39 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_41_40 : list kentry := AxSymExec3B.AX2B.entriesG nabc_41 (fst naxc_41_0) nagl_41 (StartupHSMach.HSM.win (s_know nafs_41) 40 48 (length (s_know nafs_41))) (StartupHSMach.HSM.win (fst (fst nasc_41)) 40 48 (length (s_know nafs_41))).
Local Strategy expand [naen_41_40].
Lemma nawe41_40 : StartupHSMach.HSM.warm_list naen_41_40 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_41_41 : list kentry := AxSymExec3B.AX2B.entriesG nabc_41 (fst naxc_41_0) nagl_41 (StartupHSMach.HSM.win (s_know nafs_41) 41 48 (length (s_know nafs_41))) (StartupHSMach.HSM.win (fst (fst nasc_41)) 41 48 (length (s_know nafs_41))).
Local Strategy expand [naen_41_41].
Lemma nawe41_41 : StartupHSMach.HSM.warm_list naen_41_41 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_41_42 : list kentry := AxSymExec3B.AX2B.entriesG nabc_41 (fst naxc_41_0) nagl_41 (StartupHSMach.HSM.win (s_know nafs_41) 42 48 (length (s_know nafs_41))) (StartupHSMach.HSM.win (fst (fst nasc_41)) 42 48 (length (s_know nafs_41))).
Local Strategy expand [naen_41_42].
Lemma nawe41_42 : StartupHSMach.HSM.warm_list naen_41_42 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_41_43 : list kentry := AxSymExec3B.AX2B.entriesG nabc_41 (fst naxc_41_0) nagl_41 (StartupHSMach.HSM.win (s_know nafs_41) 43 48 (length (s_know nafs_41))) (StartupHSMach.HSM.win (fst (fst nasc_41)) 43 48 (length (s_know nafs_41))).
Local Strategy expand [naen_41_43].
Lemma nawe41_43 : StartupHSMach.HSM.warm_list naen_41_43 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_41_44 : list kentry := AxSymExec3B.AX2B.entriesG nabc_41 (fst naxc_41_0) nagl_41 (StartupHSMach.HSM.win (s_know nafs_41) 44 48 (length (s_know nafs_41))) (StartupHSMach.HSM.win (fst (fst nasc_41)) 44 48 (length (s_know nafs_41))).
Local Strategy expand [naen_41_44].
Lemma nawe41_44 : StartupHSMach.HSM.warm_list naen_41_44 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_41_45 : list kentry := AxSymExec3B.AX2B.entriesG nabc_41 (fst naxc_41_0) nagl_41 (StartupHSMach.HSM.win (s_know nafs_41) 45 48 (length (s_know nafs_41))) (StartupHSMach.HSM.win (fst (fst nasc_41)) 45 48 (length (s_know nafs_41))).
Local Strategy expand [naen_41_45].
Lemma nawe41_45 : StartupHSMach.HSM.warm_list naen_41_45 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_41_46 : list kentry := AxSymExec3B.AX2B.entriesG nabc_41 (fst naxc_41_0) nagl_41 (StartupHSMach.HSM.win (s_know nafs_41) 46 48 (length (s_know nafs_41))) (StartupHSMach.HSM.win (fst (fst nasc_41)) 46 48 (length (s_know nafs_41))).
Local Strategy expand [naen_41_46].
Lemma nawe41_46 : StartupHSMach.HSM.warm_list naen_41_46 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_41_47 : list kentry := AxSymExec3B.AX2B.entriesG nabc_41 (fst naxc_41_0) nagl_41 (StartupHSMach.HSM.win (s_know nafs_41) 47 48 (length (s_know nafs_41))) (StartupHSMach.HSM.win (fst (fst nasc_41)) 47 48 (length (s_know nafs_41))).
Local Strategy expand [naen_41_47].
Lemma nawe41_47 : StartupHSMach.HSM.warm_list naen_41_47 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_41 : list kentry := concat [naen_41_0; naen_41_1; naen_41_2; naen_41_3; naen_41_4; naen_41_5; naen_41_6; naen_41_7; naen_41_8; naen_41_9; naen_41_10; naen_41_11; naen_41_12; naen_41_13; naen_41_14; naen_41_15; naen_41_16; naen_41_17; naen_41_18; naen_41_19; naen_41_20; naen_41_21; naen_41_22; naen_41_23; naen_41_24; naen_41_25; naen_41_26; naen_41_27; naen_41_28; naen_41_29; naen_41_30; naen_41_31; naen_41_32; naen_41_33; naen_41_34; naen_41_35; naen_41_36; naen_41_37; naen_41_38; naen_41_39; naen_41_40; naen_41_41; naen_41_42; naen_41_43; naen_41_44; naen_41_45; naen_41_46; naen_41_47].
Local Strategy expand [naen_41].
Lemma naeE41 : AxSymExec3B.AX2B.entriesG nabc_41 (fst naxc_41_0) nagl_41 (s_know nafs_41) (fst (fst nasc_41)) = naen_41.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win nabc_41 (fst naxc_41_0) nagl_41 (s_know nafs_41) (fst (fst nasc_41)) 48 eq_refl). reflexivity. Qed.
Definition nast_41 : acs := StartupHSMach.HSM.cl_mk NX0 nast_40 nafs_41 (StartupHSMach.HSM.cl_kn nafs_41 nalg_41 (StartupHSMach.HSM.cl_sp nabc_41 naxc_41_0) naen_41).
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
Lemma nacc41 : StartupHSRunCut.RCUT.rcut_close NX0 nabc_41 nast_40 nafs_41 = Some nast_41.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts NX0 nabc_41 nast_40 nafs_41). rewrite nagE41. rewrite naxF41. rewrite naeF41. exact eq_refl. Qed.
Lemma nara41 : StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_41 nakx_41 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_40 ++ STOPS BOTH) (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat (StartupHSRunCut.RCUT.rcut_start nast_40) = nal_41_7.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_41_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_41_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_41_3; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_41_4; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_41_5; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_41_6; reflexivity|]. unfold nal_41_7; reflexivity. Qed.
Lemma nabk41 : StartupHSRunCut.RCUT.rcut_bc nast_40 = nabc_41.
Proof. unfold nabc_41. reflexivity. Qed.
Lemma nakk41 : StartupHSRunCut.RCUT.rcut_kx nast_40 = nakx_41.
Proof. unfold nakx_41. reflexivity. Qed.
Lemma naqr41 : naq_40 = PRun (AsanStartupCertNCm.NCM.pr_stops naq_40) (AsanStartupCertNCm.NCM.pr_k naq_40).
Proof. vm_cast_no_check (@eq_refl plan naq_40). Qed.
Lemma nafk41 : fresh_ok NX0 nast_40 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nalq41 : Nat.leb (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae41 : CK 2960 nast_40 naq_40 = CK 2959 nast_41 naq_41.
Proof. pose proof nacc41 as H0. unfold nafs_41 in H0. refine (eq_trans (f_equal (fun p => CK 2960 nast_40 p) naqr41) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2959 nast_40 (AsanStartupCertNCm.NCM.pr_stops naq_40) (AsanStartupCertNCm.NCM.pr_k naq_40) (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat nabc_41 nakx_41 nal_41_7 nast_41 nabk41 nakk41 nafk41 nalq41 nara41 H0) as H. change (AsanStartupCertNCm.NCM.pr_k naq_40) with naq_41 in H. exact H. Qed.
Definition nabc_42 := StartupHSRunCut.RCUT.rcut_bc nast_41.
Local Strategy expand [nabc_42].
Definition nakx_42 := StartupHSRunCut.RCUT.rcut_kx nast_41.
Local Strategy expand [nakx_42].
Definition nal_42_1 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_42 nakx_42 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_41 ++ STOPS BOTH) 400 (StartupHSRunCut.RCUT.rcut_start nast_41).
Local Strategy expand [nal_42_1].
Lemma naw42_1 : AsanStartupCertNCm.NCM.warm_rcl nal_42_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_42_2 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_42 nakx_42 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_41 ++ STOPS BOTH) 400 nal_42_1.
Local Strategy expand [nal_42_2].
Lemma naw42_2 : AsanStartupCertNCm.NCM.warm_rcl nal_42_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_42_3 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_42 nakx_42 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_41 ++ STOPS BOTH) 400 nal_42_2.
Local Strategy expand [nal_42_3].
Lemma naw42_3 : AsanStartupCertNCm.NCM.warm_rcl nal_42_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_42_4 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_42 nakx_42 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_41 ++ STOPS BOTH) 400 nal_42_3.
Local Strategy expand [nal_42_4].
Lemma naw42_4 : AsanStartupCertNCm.NCM.warm_rcl nal_42_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_42_5 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_42 nakx_42 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_41 ++ STOPS BOTH) 400 nal_42_4.
Local Strategy expand [nal_42_5].
Lemma naw42_5 : AsanStartupCertNCm.NCM.warm_rcl nal_42_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_42_6 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_42 nakx_42 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_41 ++ STOPS BOTH) 400 nal_42_5.
Local Strategy expand [nal_42_6].
Lemma naw42_6 : AsanStartupCertNCm.NCM.warm_rcl nal_42_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_42_7 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_42 nakx_42 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_41 ++ STOPS BOTH) 400 nal_42_6.
Local Strategy expand [nal_42_7].
Lemma naw42_7 : AsanStartupCertNCm.NCM.warm_rcl nal_42_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nafs_42 : sym_state := StartupHSRunCut.RCUT.rcut_fin ASEGS nabc_42 nakx_42 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_41 ++ STOPS BOTH) (BF - (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat) nal_42_7.
Local Strategy expand [nafs_42].
Lemma nawf42 : StartupHSMach.HSM.warm_ss nafs_42 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nalg_42 : list sentry := StartupHSMach.HSM.cl_log nafs_42.
Local Strategy expand [nalg_42].
Lemma nawg42 : StartupHSMach.HSM.warm_list nalg_42 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_42_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [naxc_42_8].
Definition naxc_42_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_42 (StartupHSMach.HSM.win nalg_42 7 8 (length nalg_42)) naxc_42_8.
Local Strategy expand [naxc_42_7].
Lemma nawx42_7 : StartupHSMach.HSM.warm_pair naxc_42_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_42_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_42 (StartupHSMach.HSM.win nalg_42 6 8 (length nalg_42)) naxc_42_7.
Local Strategy expand [naxc_42_6].
Lemma nawx42_6 : StartupHSMach.HSM.warm_pair naxc_42_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_42_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_42 (StartupHSMach.HSM.win nalg_42 5 8 (length nalg_42)) naxc_42_6.
Local Strategy expand [naxc_42_5].
Lemma nawx42_5 : StartupHSMach.HSM.warm_pair naxc_42_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_42_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_42 (StartupHSMach.HSM.win nalg_42 4 8 (length nalg_42)) naxc_42_5.
Local Strategy expand [naxc_42_4].
Lemma nawx42_4 : StartupHSMach.HSM.warm_pair naxc_42_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_42_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_42 (StartupHSMach.HSM.win nalg_42 3 8 (length nalg_42)) naxc_42_4.
Local Strategy expand [naxc_42_3].
Lemma nawx42_3 : StartupHSMach.HSM.warm_pair naxc_42_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_42_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_42 (StartupHSMach.HSM.win nalg_42 2 8 (length nalg_42)) naxc_42_3.
Local Strategy expand [naxc_42_2].
Lemma nawx42_2 : StartupHSMach.HSM.warm_pair naxc_42_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_42_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_42 (StartupHSMach.HSM.win nalg_42 1 8 (length nalg_42)) naxc_42_2.
Local Strategy expand [naxc_42_1].
Lemma nawx42_1 : StartupHSMach.HSM.warm_pair naxc_42_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_42_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_42 (StartupHSMach.HSM.win nalg_42 0 8 (length nalg_42)) naxc_42_1.
Local Strategy expand [naxc_42_0].
Lemma nawx42_0 : StartupHSMach.HSM.warm_pair naxc_42_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma naxE42 : AxSymExec3B.AX2B.mk_stxs nabc_42 nalg_42 AxSymExec3B.AX2B.nt_empty = naxc_42_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win nabc_42 nalg_42 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition nasc_42 := StartupHSMach.HSM.cl_scan nabc_42 nafs_42 naxc_42_0.
Local Strategy expand [nasc_42].
Lemma naws42 : StartupHSMach.HSM.warm_pair nasc_42 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nagl_42 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd nasc_42)) (fst naxc_42_0).
Local Strategy expand [nagl_42].
Lemma nawl42 : AsanStartupCertN2k.N2K.warm_pt nagl_42 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_42_0 : list kentry := AxSymExec3B.AX2B.entriesG nabc_42 (fst naxc_42_0) nagl_42 (StartupHSMach.HSM.win (s_know nafs_42) 0 48 (length (s_know nafs_42))) (StartupHSMach.HSM.win (fst (fst nasc_42)) 0 48 (length (s_know nafs_42))).
Local Strategy expand [naen_42_0].
Lemma nawe42_0 : StartupHSMach.HSM.warm_list naen_42_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_42_1 : list kentry := AxSymExec3B.AX2B.entriesG nabc_42 (fst naxc_42_0) nagl_42 (StartupHSMach.HSM.win (s_know nafs_42) 1 48 (length (s_know nafs_42))) (StartupHSMach.HSM.win (fst (fst nasc_42)) 1 48 (length (s_know nafs_42))).
Local Strategy expand [naen_42_1].
Lemma nawe42_1 : StartupHSMach.HSM.warm_list naen_42_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_42_2 : list kentry := AxSymExec3B.AX2B.entriesG nabc_42 (fst naxc_42_0) nagl_42 (StartupHSMach.HSM.win (s_know nafs_42) 2 48 (length (s_know nafs_42))) (StartupHSMach.HSM.win (fst (fst nasc_42)) 2 48 (length (s_know nafs_42))).
Local Strategy expand [naen_42_2].
Lemma nawe42_2 : StartupHSMach.HSM.warm_list naen_42_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_42_3 : list kentry := AxSymExec3B.AX2B.entriesG nabc_42 (fst naxc_42_0) nagl_42 (StartupHSMach.HSM.win (s_know nafs_42) 3 48 (length (s_know nafs_42))) (StartupHSMach.HSM.win (fst (fst nasc_42)) 3 48 (length (s_know nafs_42))).
Local Strategy expand [naen_42_3].
Lemma nawe42_3 : StartupHSMach.HSM.warm_list naen_42_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_42_4 : list kentry := AxSymExec3B.AX2B.entriesG nabc_42 (fst naxc_42_0) nagl_42 (StartupHSMach.HSM.win (s_know nafs_42) 4 48 (length (s_know nafs_42))) (StartupHSMach.HSM.win (fst (fst nasc_42)) 4 48 (length (s_know nafs_42))).
Local Strategy expand [naen_42_4].
Lemma nawe42_4 : StartupHSMach.HSM.warm_list naen_42_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_42_5 : list kentry := AxSymExec3B.AX2B.entriesG nabc_42 (fst naxc_42_0) nagl_42 (StartupHSMach.HSM.win (s_know nafs_42) 5 48 (length (s_know nafs_42))) (StartupHSMach.HSM.win (fst (fst nasc_42)) 5 48 (length (s_know nafs_42))).
Local Strategy expand [naen_42_5].
Lemma nawe42_5 : StartupHSMach.HSM.warm_list naen_42_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_42_6 : list kentry := AxSymExec3B.AX2B.entriesG nabc_42 (fst naxc_42_0) nagl_42 (StartupHSMach.HSM.win (s_know nafs_42) 6 48 (length (s_know nafs_42))) (StartupHSMach.HSM.win (fst (fst nasc_42)) 6 48 (length (s_know nafs_42))).
Local Strategy expand [naen_42_6].
Lemma nawe42_6 : StartupHSMach.HSM.warm_list naen_42_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_42_7 : list kentry := AxSymExec3B.AX2B.entriesG nabc_42 (fst naxc_42_0) nagl_42 (StartupHSMach.HSM.win (s_know nafs_42) 7 48 (length (s_know nafs_42))) (StartupHSMach.HSM.win (fst (fst nasc_42)) 7 48 (length (s_know nafs_42))).
Local Strategy expand [naen_42_7].
Lemma nawe42_7 : StartupHSMach.HSM.warm_list naen_42_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_42_8 : list kentry := AxSymExec3B.AX2B.entriesG nabc_42 (fst naxc_42_0) nagl_42 (StartupHSMach.HSM.win (s_know nafs_42) 8 48 (length (s_know nafs_42))) (StartupHSMach.HSM.win (fst (fst nasc_42)) 8 48 (length (s_know nafs_42))).
Local Strategy expand [naen_42_8].
Lemma nawe42_8 : StartupHSMach.HSM.warm_list naen_42_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_42_9 : list kentry := AxSymExec3B.AX2B.entriesG nabc_42 (fst naxc_42_0) nagl_42 (StartupHSMach.HSM.win (s_know nafs_42) 9 48 (length (s_know nafs_42))) (StartupHSMach.HSM.win (fst (fst nasc_42)) 9 48 (length (s_know nafs_42))).
Local Strategy expand [naen_42_9].
Lemma nawe42_9 : StartupHSMach.HSM.warm_list naen_42_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_42_10 : list kentry := AxSymExec3B.AX2B.entriesG nabc_42 (fst naxc_42_0) nagl_42 (StartupHSMach.HSM.win (s_know nafs_42) 10 48 (length (s_know nafs_42))) (StartupHSMach.HSM.win (fst (fst nasc_42)) 10 48 (length (s_know nafs_42))).
Local Strategy expand [naen_42_10].
Lemma nawe42_10 : StartupHSMach.HSM.warm_list naen_42_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_42_11 : list kentry := AxSymExec3B.AX2B.entriesG nabc_42 (fst naxc_42_0) nagl_42 (StartupHSMach.HSM.win (s_know nafs_42) 11 48 (length (s_know nafs_42))) (StartupHSMach.HSM.win (fst (fst nasc_42)) 11 48 (length (s_know nafs_42))).
Local Strategy expand [naen_42_11].
Lemma nawe42_11 : StartupHSMach.HSM.warm_list naen_42_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_42_12 : list kentry := AxSymExec3B.AX2B.entriesG nabc_42 (fst naxc_42_0) nagl_42 (StartupHSMach.HSM.win (s_know nafs_42) 12 48 (length (s_know nafs_42))) (StartupHSMach.HSM.win (fst (fst nasc_42)) 12 48 (length (s_know nafs_42))).
Local Strategy expand [naen_42_12].
Lemma nawe42_12 : StartupHSMach.HSM.warm_list naen_42_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_42_13 : list kentry := AxSymExec3B.AX2B.entriesG nabc_42 (fst naxc_42_0) nagl_42 (StartupHSMach.HSM.win (s_know nafs_42) 13 48 (length (s_know nafs_42))) (StartupHSMach.HSM.win (fst (fst nasc_42)) 13 48 (length (s_know nafs_42))).
Local Strategy expand [naen_42_13].
Lemma nawe42_13 : StartupHSMach.HSM.warm_list naen_42_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_42_14 : list kentry := AxSymExec3B.AX2B.entriesG nabc_42 (fst naxc_42_0) nagl_42 (StartupHSMach.HSM.win (s_know nafs_42) 14 48 (length (s_know nafs_42))) (StartupHSMach.HSM.win (fst (fst nasc_42)) 14 48 (length (s_know nafs_42))).
Local Strategy expand [naen_42_14].
Lemma nawe42_14 : StartupHSMach.HSM.warm_list naen_42_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_42_15 : list kentry := AxSymExec3B.AX2B.entriesG nabc_42 (fst naxc_42_0) nagl_42 (StartupHSMach.HSM.win (s_know nafs_42) 15 48 (length (s_know nafs_42))) (StartupHSMach.HSM.win (fst (fst nasc_42)) 15 48 (length (s_know nafs_42))).
Local Strategy expand [naen_42_15].
Lemma nawe42_15 : StartupHSMach.HSM.warm_list naen_42_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_42_16 : list kentry := AxSymExec3B.AX2B.entriesG nabc_42 (fst naxc_42_0) nagl_42 (StartupHSMach.HSM.win (s_know nafs_42) 16 48 (length (s_know nafs_42))) (StartupHSMach.HSM.win (fst (fst nasc_42)) 16 48 (length (s_know nafs_42))).
Local Strategy expand [naen_42_16].
Lemma nawe42_16 : StartupHSMach.HSM.warm_list naen_42_16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_42_17 : list kentry := AxSymExec3B.AX2B.entriesG nabc_42 (fst naxc_42_0) nagl_42 (StartupHSMach.HSM.win (s_know nafs_42) 17 48 (length (s_know nafs_42))) (StartupHSMach.HSM.win (fst (fst nasc_42)) 17 48 (length (s_know nafs_42))).
Local Strategy expand [naen_42_17].
Lemma nawe42_17 : StartupHSMach.HSM.warm_list naen_42_17 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_42_18 : list kentry := AxSymExec3B.AX2B.entriesG nabc_42 (fst naxc_42_0) nagl_42 (StartupHSMach.HSM.win (s_know nafs_42) 18 48 (length (s_know nafs_42))) (StartupHSMach.HSM.win (fst (fst nasc_42)) 18 48 (length (s_know nafs_42))).
Local Strategy expand [naen_42_18].
Lemma nawe42_18 : StartupHSMach.HSM.warm_list naen_42_18 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_42_19 : list kentry := AxSymExec3B.AX2B.entriesG nabc_42 (fst naxc_42_0) nagl_42 (StartupHSMach.HSM.win (s_know nafs_42) 19 48 (length (s_know nafs_42))) (StartupHSMach.HSM.win (fst (fst nasc_42)) 19 48 (length (s_know nafs_42))).
Local Strategy expand [naen_42_19].
Lemma nawe42_19 : StartupHSMach.HSM.warm_list naen_42_19 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_42_20 : list kentry := AxSymExec3B.AX2B.entriesG nabc_42 (fst naxc_42_0) nagl_42 (StartupHSMach.HSM.win (s_know nafs_42) 20 48 (length (s_know nafs_42))) (StartupHSMach.HSM.win (fst (fst nasc_42)) 20 48 (length (s_know nafs_42))).
Local Strategy expand [naen_42_20].
Lemma nawe42_20 : StartupHSMach.HSM.warm_list naen_42_20 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_42_21 : list kentry := AxSymExec3B.AX2B.entriesG nabc_42 (fst naxc_42_0) nagl_42 (StartupHSMach.HSM.win (s_know nafs_42) 21 48 (length (s_know nafs_42))) (StartupHSMach.HSM.win (fst (fst nasc_42)) 21 48 (length (s_know nafs_42))).
Local Strategy expand [naen_42_21].
Lemma nawe42_21 : StartupHSMach.HSM.warm_list naen_42_21 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_42_22 : list kentry := AxSymExec3B.AX2B.entriesG nabc_42 (fst naxc_42_0) nagl_42 (StartupHSMach.HSM.win (s_know nafs_42) 22 48 (length (s_know nafs_42))) (StartupHSMach.HSM.win (fst (fst nasc_42)) 22 48 (length (s_know nafs_42))).
Local Strategy expand [naen_42_22].
Lemma nawe42_22 : StartupHSMach.HSM.warm_list naen_42_22 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_42_23 : list kentry := AxSymExec3B.AX2B.entriesG nabc_42 (fst naxc_42_0) nagl_42 (StartupHSMach.HSM.win (s_know nafs_42) 23 48 (length (s_know nafs_42))) (StartupHSMach.HSM.win (fst (fst nasc_42)) 23 48 (length (s_know nafs_42))).
Local Strategy expand [naen_42_23].
Lemma nawe42_23 : StartupHSMach.HSM.warm_list naen_42_23 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_42_24 : list kentry := AxSymExec3B.AX2B.entriesG nabc_42 (fst naxc_42_0) nagl_42 (StartupHSMach.HSM.win (s_know nafs_42) 24 48 (length (s_know nafs_42))) (StartupHSMach.HSM.win (fst (fst nasc_42)) 24 48 (length (s_know nafs_42))).
Local Strategy expand [naen_42_24].
Lemma nawe42_24 : StartupHSMach.HSM.warm_list naen_42_24 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_42_25 : list kentry := AxSymExec3B.AX2B.entriesG nabc_42 (fst naxc_42_0) nagl_42 (StartupHSMach.HSM.win (s_know nafs_42) 25 48 (length (s_know nafs_42))) (StartupHSMach.HSM.win (fst (fst nasc_42)) 25 48 (length (s_know nafs_42))).
Local Strategy expand [naen_42_25].
Lemma nawe42_25 : StartupHSMach.HSM.warm_list naen_42_25 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_42_26 : list kentry := AxSymExec3B.AX2B.entriesG nabc_42 (fst naxc_42_0) nagl_42 (StartupHSMach.HSM.win (s_know nafs_42) 26 48 (length (s_know nafs_42))) (StartupHSMach.HSM.win (fst (fst nasc_42)) 26 48 (length (s_know nafs_42))).
Local Strategy expand [naen_42_26].
Lemma nawe42_26 : StartupHSMach.HSM.warm_list naen_42_26 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_42_27 : list kentry := AxSymExec3B.AX2B.entriesG nabc_42 (fst naxc_42_0) nagl_42 (StartupHSMach.HSM.win (s_know nafs_42) 27 48 (length (s_know nafs_42))) (StartupHSMach.HSM.win (fst (fst nasc_42)) 27 48 (length (s_know nafs_42))).
Local Strategy expand [naen_42_27].
Lemma nawe42_27 : StartupHSMach.HSM.warm_list naen_42_27 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_42_28 : list kentry := AxSymExec3B.AX2B.entriesG nabc_42 (fst naxc_42_0) nagl_42 (StartupHSMach.HSM.win (s_know nafs_42) 28 48 (length (s_know nafs_42))) (StartupHSMach.HSM.win (fst (fst nasc_42)) 28 48 (length (s_know nafs_42))).
Local Strategy expand [naen_42_28].
Lemma nawe42_28 : StartupHSMach.HSM.warm_list naen_42_28 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_42_29 : list kentry := AxSymExec3B.AX2B.entriesG nabc_42 (fst naxc_42_0) nagl_42 (StartupHSMach.HSM.win (s_know nafs_42) 29 48 (length (s_know nafs_42))) (StartupHSMach.HSM.win (fst (fst nasc_42)) 29 48 (length (s_know nafs_42))).
Local Strategy expand [naen_42_29].
Lemma nawe42_29 : StartupHSMach.HSM.warm_list naen_42_29 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_42_30 : list kentry := AxSymExec3B.AX2B.entriesG nabc_42 (fst naxc_42_0) nagl_42 (StartupHSMach.HSM.win (s_know nafs_42) 30 48 (length (s_know nafs_42))) (StartupHSMach.HSM.win (fst (fst nasc_42)) 30 48 (length (s_know nafs_42))).
Local Strategy expand [naen_42_30].
Lemma nawe42_30 : StartupHSMach.HSM.warm_list naen_42_30 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_42_31 : list kentry := AxSymExec3B.AX2B.entriesG nabc_42 (fst naxc_42_0) nagl_42 (StartupHSMach.HSM.win (s_know nafs_42) 31 48 (length (s_know nafs_42))) (StartupHSMach.HSM.win (fst (fst nasc_42)) 31 48 (length (s_know nafs_42))).
Local Strategy expand [naen_42_31].
Lemma nawe42_31 : StartupHSMach.HSM.warm_list naen_42_31 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_42_32 : list kentry := AxSymExec3B.AX2B.entriesG nabc_42 (fst naxc_42_0) nagl_42 (StartupHSMach.HSM.win (s_know nafs_42) 32 48 (length (s_know nafs_42))) (StartupHSMach.HSM.win (fst (fst nasc_42)) 32 48 (length (s_know nafs_42))).
Local Strategy expand [naen_42_32].
Lemma nawe42_32 : StartupHSMach.HSM.warm_list naen_42_32 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_42_33 : list kentry := AxSymExec3B.AX2B.entriesG nabc_42 (fst naxc_42_0) nagl_42 (StartupHSMach.HSM.win (s_know nafs_42) 33 48 (length (s_know nafs_42))) (StartupHSMach.HSM.win (fst (fst nasc_42)) 33 48 (length (s_know nafs_42))).
Local Strategy expand [naen_42_33].
Lemma nawe42_33 : StartupHSMach.HSM.warm_list naen_42_33 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_42_34 : list kentry := AxSymExec3B.AX2B.entriesG nabc_42 (fst naxc_42_0) nagl_42 (StartupHSMach.HSM.win (s_know nafs_42) 34 48 (length (s_know nafs_42))) (StartupHSMach.HSM.win (fst (fst nasc_42)) 34 48 (length (s_know nafs_42))).
Local Strategy expand [naen_42_34].
Lemma nawe42_34 : StartupHSMach.HSM.warm_list naen_42_34 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_42_35 : list kentry := AxSymExec3B.AX2B.entriesG nabc_42 (fst naxc_42_0) nagl_42 (StartupHSMach.HSM.win (s_know nafs_42) 35 48 (length (s_know nafs_42))) (StartupHSMach.HSM.win (fst (fst nasc_42)) 35 48 (length (s_know nafs_42))).
Local Strategy expand [naen_42_35].
Lemma nawe42_35 : StartupHSMach.HSM.warm_list naen_42_35 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_42_36 : list kentry := AxSymExec3B.AX2B.entriesG nabc_42 (fst naxc_42_0) nagl_42 (StartupHSMach.HSM.win (s_know nafs_42) 36 48 (length (s_know nafs_42))) (StartupHSMach.HSM.win (fst (fst nasc_42)) 36 48 (length (s_know nafs_42))).
Local Strategy expand [naen_42_36].
Lemma nawe42_36 : StartupHSMach.HSM.warm_list naen_42_36 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_42_37 : list kentry := AxSymExec3B.AX2B.entriesG nabc_42 (fst naxc_42_0) nagl_42 (StartupHSMach.HSM.win (s_know nafs_42) 37 48 (length (s_know nafs_42))) (StartupHSMach.HSM.win (fst (fst nasc_42)) 37 48 (length (s_know nafs_42))).
Local Strategy expand [naen_42_37].
Lemma nawe42_37 : StartupHSMach.HSM.warm_list naen_42_37 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_42_38 : list kentry := AxSymExec3B.AX2B.entriesG nabc_42 (fst naxc_42_0) nagl_42 (StartupHSMach.HSM.win (s_know nafs_42) 38 48 (length (s_know nafs_42))) (StartupHSMach.HSM.win (fst (fst nasc_42)) 38 48 (length (s_know nafs_42))).
Local Strategy expand [naen_42_38].
Lemma nawe42_38 : StartupHSMach.HSM.warm_list naen_42_38 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_42_39 : list kentry := AxSymExec3B.AX2B.entriesG nabc_42 (fst naxc_42_0) nagl_42 (StartupHSMach.HSM.win (s_know nafs_42) 39 48 (length (s_know nafs_42))) (StartupHSMach.HSM.win (fst (fst nasc_42)) 39 48 (length (s_know nafs_42))).
Local Strategy expand [naen_42_39].
Lemma nawe42_39 : StartupHSMach.HSM.warm_list naen_42_39 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_42_40 : list kentry := AxSymExec3B.AX2B.entriesG nabc_42 (fst naxc_42_0) nagl_42 (StartupHSMach.HSM.win (s_know nafs_42) 40 48 (length (s_know nafs_42))) (StartupHSMach.HSM.win (fst (fst nasc_42)) 40 48 (length (s_know nafs_42))).
Local Strategy expand [naen_42_40].
Lemma nawe42_40 : StartupHSMach.HSM.warm_list naen_42_40 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_42_41 : list kentry := AxSymExec3B.AX2B.entriesG nabc_42 (fst naxc_42_0) nagl_42 (StartupHSMach.HSM.win (s_know nafs_42) 41 48 (length (s_know nafs_42))) (StartupHSMach.HSM.win (fst (fst nasc_42)) 41 48 (length (s_know nafs_42))).
Local Strategy expand [naen_42_41].
Lemma nawe42_41 : StartupHSMach.HSM.warm_list naen_42_41 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_42_42 : list kentry := AxSymExec3B.AX2B.entriesG nabc_42 (fst naxc_42_0) nagl_42 (StartupHSMach.HSM.win (s_know nafs_42) 42 48 (length (s_know nafs_42))) (StartupHSMach.HSM.win (fst (fst nasc_42)) 42 48 (length (s_know nafs_42))).
Local Strategy expand [naen_42_42].
Lemma nawe42_42 : StartupHSMach.HSM.warm_list naen_42_42 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_42_43 : list kentry := AxSymExec3B.AX2B.entriesG nabc_42 (fst naxc_42_0) nagl_42 (StartupHSMach.HSM.win (s_know nafs_42) 43 48 (length (s_know nafs_42))) (StartupHSMach.HSM.win (fst (fst nasc_42)) 43 48 (length (s_know nafs_42))).
Local Strategy expand [naen_42_43].
Lemma nawe42_43 : StartupHSMach.HSM.warm_list naen_42_43 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_42_44 : list kentry := AxSymExec3B.AX2B.entriesG nabc_42 (fst naxc_42_0) nagl_42 (StartupHSMach.HSM.win (s_know nafs_42) 44 48 (length (s_know nafs_42))) (StartupHSMach.HSM.win (fst (fst nasc_42)) 44 48 (length (s_know nafs_42))).
Local Strategy expand [naen_42_44].
Lemma nawe42_44 : StartupHSMach.HSM.warm_list naen_42_44 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_42_45 : list kentry := AxSymExec3B.AX2B.entriesG nabc_42 (fst naxc_42_0) nagl_42 (StartupHSMach.HSM.win (s_know nafs_42) 45 48 (length (s_know nafs_42))) (StartupHSMach.HSM.win (fst (fst nasc_42)) 45 48 (length (s_know nafs_42))).
Local Strategy expand [naen_42_45].
Lemma nawe42_45 : StartupHSMach.HSM.warm_list naen_42_45 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_42_46 : list kentry := AxSymExec3B.AX2B.entriesG nabc_42 (fst naxc_42_0) nagl_42 (StartupHSMach.HSM.win (s_know nafs_42) 46 48 (length (s_know nafs_42))) (StartupHSMach.HSM.win (fst (fst nasc_42)) 46 48 (length (s_know nafs_42))).
Local Strategy expand [naen_42_46].
Lemma nawe42_46 : StartupHSMach.HSM.warm_list naen_42_46 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_42_47 : list kentry := AxSymExec3B.AX2B.entriesG nabc_42 (fst naxc_42_0) nagl_42 (StartupHSMach.HSM.win (s_know nafs_42) 47 48 (length (s_know nafs_42))) (StartupHSMach.HSM.win (fst (fst nasc_42)) 47 48 (length (s_know nafs_42))).
Local Strategy expand [naen_42_47].
Lemma nawe42_47 : StartupHSMach.HSM.warm_list naen_42_47 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_42 : list kentry := concat [naen_42_0; naen_42_1; naen_42_2; naen_42_3; naen_42_4; naen_42_5; naen_42_6; naen_42_7; naen_42_8; naen_42_9; naen_42_10; naen_42_11; naen_42_12; naen_42_13; naen_42_14; naen_42_15; naen_42_16; naen_42_17; naen_42_18; naen_42_19; naen_42_20; naen_42_21; naen_42_22; naen_42_23; naen_42_24; naen_42_25; naen_42_26; naen_42_27; naen_42_28; naen_42_29; naen_42_30; naen_42_31; naen_42_32; naen_42_33; naen_42_34; naen_42_35; naen_42_36; naen_42_37; naen_42_38; naen_42_39; naen_42_40; naen_42_41; naen_42_42; naen_42_43; naen_42_44; naen_42_45; naen_42_46; naen_42_47].
Local Strategy expand [naen_42].
Lemma naeE42 : AxSymExec3B.AX2B.entriesG nabc_42 (fst naxc_42_0) nagl_42 (s_know nafs_42) (fst (fst nasc_42)) = naen_42.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win nabc_42 (fst naxc_42_0) nagl_42 (s_know nafs_42) (fst (fst nasc_42)) 48 eq_refl). reflexivity. Qed.
Definition nast_42 : acs := StartupHSMach.HSM.cl_mk NX0 nast_41 nafs_42 (StartupHSMach.HSM.cl_kn nafs_42 nalg_42 (StartupHSMach.HSM.cl_sp nabc_42 naxc_42_0) naen_42).
Local Strategy expand [nast_42].
Lemma nawa42 : StartupHSMach.HSM.warm_acs nast_42 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naq_42 : plan := StartupHSMach.HSM.rest 1 naq_41.
Local Strategy expand [naq_42].
Lemma nagE42 : StartupHSMach.HSM.cl_log nafs_42 = nalg_42.
Proof. exact eq_refl. Qed.
Lemma naxF42 : StartupHSMach.HSM.cl_stx nabc_42 nalg_42 = naxc_42_0.
Proof. exact naxE42. Qed.
Lemma nasE42 : StartupHSMach.HSM.cl_scan nabc_42 nafs_42 naxc_42_0 = nasc_42.
Proof. exact eq_refl. Qed.
Lemma nalE42 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd nasc_42)) (fst naxc_42_0) = nagl_42.
Proof. exact eq_refl. Qed.
Lemma naeF42 : StartupHSMach.HSM.cl_en nabc_42 nafs_42 naxc_42_0 (StartupHSMach.HSM.cl_scan nabc_42 nafs_42 naxc_42_0) = naen_42.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite nasE42. rewrite nalE42. exact naeE42. Qed.
Lemma nacc42 : StartupHSRunCut.RCUT.rcut_close NX0 nabc_42 nast_41 nafs_42 = Some nast_42.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts NX0 nabc_42 nast_41 nafs_42). rewrite nagE42. rewrite naxF42. rewrite naeF42. exact eq_refl. Qed.
Lemma nara42 : StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_42 nakx_42 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_41 ++ STOPS BOTH) (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat (StartupHSRunCut.RCUT.rcut_start nast_41) = nal_42_7.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_42_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_42_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_42_3; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_42_4; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_42_5; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_42_6; reflexivity|]. unfold nal_42_7; reflexivity. Qed.
Lemma nabk42 : StartupHSRunCut.RCUT.rcut_bc nast_41 = nabc_42.
Proof. unfold nabc_42. reflexivity. Qed.
Lemma nakk42 : StartupHSRunCut.RCUT.rcut_kx nast_41 = nakx_42.
Proof. unfold nakx_42. reflexivity. Qed.
Lemma naqr42 : naq_41 = PRun (AsanStartupCertNCm.NCM.pr_stops naq_41) (AsanStartupCertNCm.NCM.pr_k naq_41).
Proof. vm_cast_no_check (@eq_refl plan naq_41). Qed.
Lemma nafk42 : fresh_ok NX0 nast_41 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nalq42 : Nat.leb (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae42 : CK 2959 nast_41 naq_41 = CK 2958 nast_42 naq_42.
Proof. pose proof nacc42 as H0. unfold nafs_42 in H0. refine (eq_trans (f_equal (fun p => CK 2959 nast_41 p) naqr42) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2958 nast_41 (AsanStartupCertNCm.NCM.pr_stops naq_41) (AsanStartupCertNCm.NCM.pr_k naq_41) (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat nabc_42 nakx_42 nal_42_7 nast_42 nabk42 nakk42 nafk42 nalq42 nara42 H0) as H. change (AsanStartupCertNCm.NCM.pr_k naq_41) with naq_42 in H. exact H. Qed.
Definition nabc_43 := StartupHSRunCut.RCUT.rcut_bc nast_42.
Local Strategy expand [nabc_43].
Definition nakx_43 := StartupHSRunCut.RCUT.rcut_kx nast_42.
Local Strategy expand [nakx_43].
Definition nal_43_1 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_43 nakx_43 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_42 ++ STOPS BOTH) 400 (StartupHSRunCut.RCUT.rcut_start nast_42).
Local Strategy expand [nal_43_1].
Lemma naw43_1 : AsanStartupCertNCm.NCM.warm_rcl nal_43_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_43_2 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_43 nakx_43 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_42 ++ STOPS BOTH) 400 nal_43_1.
Local Strategy expand [nal_43_2].
Lemma naw43_2 : AsanStartupCertNCm.NCM.warm_rcl nal_43_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_43_3 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_43 nakx_43 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_42 ++ STOPS BOTH) 400 nal_43_2.
Local Strategy expand [nal_43_3].
Lemma naw43_3 : AsanStartupCertNCm.NCM.warm_rcl nal_43_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_43_4 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_43 nakx_43 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_42 ++ STOPS BOTH) 400 nal_43_3.
Local Strategy expand [nal_43_4].
Lemma naw43_4 : AsanStartupCertNCm.NCM.warm_rcl nal_43_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_43_5 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_43 nakx_43 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_42 ++ STOPS BOTH) 400 nal_43_4.
Local Strategy expand [nal_43_5].
Lemma naw43_5 : AsanStartupCertNCm.NCM.warm_rcl nal_43_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_43_6 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_43 nakx_43 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_42 ++ STOPS BOTH) 400 nal_43_5.
Local Strategy expand [nal_43_6].
Lemma naw43_6 : AsanStartupCertNCm.NCM.warm_rcl nal_43_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_43_7 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_43 nakx_43 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_42 ++ STOPS BOTH) 400 nal_43_6.
Local Strategy expand [nal_43_7].
Lemma naw43_7 : AsanStartupCertNCm.NCM.warm_rcl nal_43_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nafs_43 : sym_state := StartupHSRunCut.RCUT.rcut_fin ASEGS nabc_43 nakx_43 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_42 ++ STOPS BOTH) (BF - (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat) nal_43_7.
Local Strategy expand [nafs_43].
Lemma nawf43 : StartupHSMach.HSM.warm_ss nafs_43 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nalg_43 : list sentry := StartupHSMach.HSM.cl_log nafs_43.
Local Strategy expand [nalg_43].
Lemma nawg43 : StartupHSMach.HSM.warm_list nalg_43 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_43_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [naxc_43_8].
Definition naxc_43_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_43 (StartupHSMach.HSM.win nalg_43 7 8 (length nalg_43)) naxc_43_8.
Local Strategy expand [naxc_43_7].
Lemma nawx43_7 : StartupHSMach.HSM.warm_pair naxc_43_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_43_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_43 (StartupHSMach.HSM.win nalg_43 6 8 (length nalg_43)) naxc_43_7.
Local Strategy expand [naxc_43_6].
Lemma nawx43_6 : StartupHSMach.HSM.warm_pair naxc_43_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_43_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_43 (StartupHSMach.HSM.win nalg_43 5 8 (length nalg_43)) naxc_43_6.
Local Strategy expand [naxc_43_5].
Lemma nawx43_5 : StartupHSMach.HSM.warm_pair naxc_43_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_43_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_43 (StartupHSMach.HSM.win nalg_43 4 8 (length nalg_43)) naxc_43_5.
Local Strategy expand [naxc_43_4].
Lemma nawx43_4 : StartupHSMach.HSM.warm_pair naxc_43_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_43_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_43 (StartupHSMach.HSM.win nalg_43 3 8 (length nalg_43)) naxc_43_4.
Local Strategy expand [naxc_43_3].
Lemma nawx43_3 : StartupHSMach.HSM.warm_pair naxc_43_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_43_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_43 (StartupHSMach.HSM.win nalg_43 2 8 (length nalg_43)) naxc_43_3.
Local Strategy expand [naxc_43_2].
Lemma nawx43_2 : StartupHSMach.HSM.warm_pair naxc_43_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_43_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_43 (StartupHSMach.HSM.win nalg_43 1 8 (length nalg_43)) naxc_43_2.
Local Strategy expand [naxc_43_1].
Lemma nawx43_1 : StartupHSMach.HSM.warm_pair naxc_43_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_43_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_43 (StartupHSMach.HSM.win nalg_43 0 8 (length nalg_43)) naxc_43_1.
Local Strategy expand [naxc_43_0].
Lemma nawx43_0 : StartupHSMach.HSM.warm_pair naxc_43_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma naxE43 : AxSymExec3B.AX2B.mk_stxs nabc_43 nalg_43 AxSymExec3B.AX2B.nt_empty = naxc_43_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win nabc_43 nalg_43 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition nasc_43 := StartupHSMach.HSM.cl_scan nabc_43 nafs_43 naxc_43_0.
Local Strategy expand [nasc_43].
Lemma naws43 : StartupHSMach.HSM.warm_pair nasc_43 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nagl_43 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd nasc_43)) (fst naxc_43_0).
Local Strategy expand [nagl_43].
Lemma nawl43 : AsanStartupCertN2k.N2K.warm_pt nagl_43 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_43_0 : list kentry := AxSymExec3B.AX2B.entriesG nabc_43 (fst naxc_43_0) nagl_43 (StartupHSMach.HSM.win (s_know nafs_43) 0 48 (length (s_know nafs_43))) (StartupHSMach.HSM.win (fst (fst nasc_43)) 0 48 (length (s_know nafs_43))).
Local Strategy expand [naen_43_0].
Lemma nawe43_0 : StartupHSMach.HSM.warm_list naen_43_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_43_1 : list kentry := AxSymExec3B.AX2B.entriesG nabc_43 (fst naxc_43_0) nagl_43 (StartupHSMach.HSM.win (s_know nafs_43) 1 48 (length (s_know nafs_43))) (StartupHSMach.HSM.win (fst (fst nasc_43)) 1 48 (length (s_know nafs_43))).
Local Strategy expand [naen_43_1].
Lemma nawe43_1 : StartupHSMach.HSM.warm_list naen_43_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_43_2 : list kentry := AxSymExec3B.AX2B.entriesG nabc_43 (fst naxc_43_0) nagl_43 (StartupHSMach.HSM.win (s_know nafs_43) 2 48 (length (s_know nafs_43))) (StartupHSMach.HSM.win (fst (fst nasc_43)) 2 48 (length (s_know nafs_43))).
Local Strategy expand [naen_43_2].
Lemma nawe43_2 : StartupHSMach.HSM.warm_list naen_43_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_43_3 : list kentry := AxSymExec3B.AX2B.entriesG nabc_43 (fst naxc_43_0) nagl_43 (StartupHSMach.HSM.win (s_know nafs_43) 3 48 (length (s_know nafs_43))) (StartupHSMach.HSM.win (fst (fst nasc_43)) 3 48 (length (s_know nafs_43))).
Local Strategy expand [naen_43_3].
Lemma nawe43_3 : StartupHSMach.HSM.warm_list naen_43_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_43_4 : list kentry := AxSymExec3B.AX2B.entriesG nabc_43 (fst naxc_43_0) nagl_43 (StartupHSMach.HSM.win (s_know nafs_43) 4 48 (length (s_know nafs_43))) (StartupHSMach.HSM.win (fst (fst nasc_43)) 4 48 (length (s_know nafs_43))).
Local Strategy expand [naen_43_4].
Lemma nawe43_4 : StartupHSMach.HSM.warm_list naen_43_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_43_5 : list kentry := AxSymExec3B.AX2B.entriesG nabc_43 (fst naxc_43_0) nagl_43 (StartupHSMach.HSM.win (s_know nafs_43) 5 48 (length (s_know nafs_43))) (StartupHSMach.HSM.win (fst (fst nasc_43)) 5 48 (length (s_know nafs_43))).
Local Strategy expand [naen_43_5].
Lemma nawe43_5 : StartupHSMach.HSM.warm_list naen_43_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_43_6 : list kentry := AxSymExec3B.AX2B.entriesG nabc_43 (fst naxc_43_0) nagl_43 (StartupHSMach.HSM.win (s_know nafs_43) 6 48 (length (s_know nafs_43))) (StartupHSMach.HSM.win (fst (fst nasc_43)) 6 48 (length (s_know nafs_43))).
Local Strategy expand [naen_43_6].
Lemma nawe43_6 : StartupHSMach.HSM.warm_list naen_43_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_43_7 : list kentry := AxSymExec3B.AX2B.entriesG nabc_43 (fst naxc_43_0) nagl_43 (StartupHSMach.HSM.win (s_know nafs_43) 7 48 (length (s_know nafs_43))) (StartupHSMach.HSM.win (fst (fst nasc_43)) 7 48 (length (s_know nafs_43))).
Local Strategy expand [naen_43_7].
Lemma nawe43_7 : StartupHSMach.HSM.warm_list naen_43_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_43_8 : list kentry := AxSymExec3B.AX2B.entriesG nabc_43 (fst naxc_43_0) nagl_43 (StartupHSMach.HSM.win (s_know nafs_43) 8 48 (length (s_know nafs_43))) (StartupHSMach.HSM.win (fst (fst nasc_43)) 8 48 (length (s_know nafs_43))).
Local Strategy expand [naen_43_8].
Lemma nawe43_8 : StartupHSMach.HSM.warm_list naen_43_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_43_9 : list kentry := AxSymExec3B.AX2B.entriesG nabc_43 (fst naxc_43_0) nagl_43 (StartupHSMach.HSM.win (s_know nafs_43) 9 48 (length (s_know nafs_43))) (StartupHSMach.HSM.win (fst (fst nasc_43)) 9 48 (length (s_know nafs_43))).
Local Strategy expand [naen_43_9].
Lemma nawe43_9 : StartupHSMach.HSM.warm_list naen_43_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_43_10 : list kentry := AxSymExec3B.AX2B.entriesG nabc_43 (fst naxc_43_0) nagl_43 (StartupHSMach.HSM.win (s_know nafs_43) 10 48 (length (s_know nafs_43))) (StartupHSMach.HSM.win (fst (fst nasc_43)) 10 48 (length (s_know nafs_43))).
Local Strategy expand [naen_43_10].
Lemma nawe43_10 : StartupHSMach.HSM.warm_list naen_43_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_43_11 : list kentry := AxSymExec3B.AX2B.entriesG nabc_43 (fst naxc_43_0) nagl_43 (StartupHSMach.HSM.win (s_know nafs_43) 11 48 (length (s_know nafs_43))) (StartupHSMach.HSM.win (fst (fst nasc_43)) 11 48 (length (s_know nafs_43))).
Local Strategy expand [naen_43_11].
Lemma nawe43_11 : StartupHSMach.HSM.warm_list naen_43_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_43_12 : list kentry := AxSymExec3B.AX2B.entriesG nabc_43 (fst naxc_43_0) nagl_43 (StartupHSMach.HSM.win (s_know nafs_43) 12 48 (length (s_know nafs_43))) (StartupHSMach.HSM.win (fst (fst nasc_43)) 12 48 (length (s_know nafs_43))).
Local Strategy expand [naen_43_12].
Lemma nawe43_12 : StartupHSMach.HSM.warm_list naen_43_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_43_13 : list kentry := AxSymExec3B.AX2B.entriesG nabc_43 (fst naxc_43_0) nagl_43 (StartupHSMach.HSM.win (s_know nafs_43) 13 48 (length (s_know nafs_43))) (StartupHSMach.HSM.win (fst (fst nasc_43)) 13 48 (length (s_know nafs_43))).
Local Strategy expand [naen_43_13].
Lemma nawe43_13 : StartupHSMach.HSM.warm_list naen_43_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_43_14 : list kentry := AxSymExec3B.AX2B.entriesG nabc_43 (fst naxc_43_0) nagl_43 (StartupHSMach.HSM.win (s_know nafs_43) 14 48 (length (s_know nafs_43))) (StartupHSMach.HSM.win (fst (fst nasc_43)) 14 48 (length (s_know nafs_43))).
Local Strategy expand [naen_43_14].
Lemma nawe43_14 : StartupHSMach.HSM.warm_list naen_43_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_43_15 : list kentry := AxSymExec3B.AX2B.entriesG nabc_43 (fst naxc_43_0) nagl_43 (StartupHSMach.HSM.win (s_know nafs_43) 15 48 (length (s_know nafs_43))) (StartupHSMach.HSM.win (fst (fst nasc_43)) 15 48 (length (s_know nafs_43))).
Local Strategy expand [naen_43_15].
Lemma nawe43_15 : StartupHSMach.HSM.warm_list naen_43_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_43_16 : list kentry := AxSymExec3B.AX2B.entriesG nabc_43 (fst naxc_43_0) nagl_43 (StartupHSMach.HSM.win (s_know nafs_43) 16 48 (length (s_know nafs_43))) (StartupHSMach.HSM.win (fst (fst nasc_43)) 16 48 (length (s_know nafs_43))).
Local Strategy expand [naen_43_16].
Lemma nawe43_16 : StartupHSMach.HSM.warm_list naen_43_16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_43_17 : list kentry := AxSymExec3B.AX2B.entriesG nabc_43 (fst naxc_43_0) nagl_43 (StartupHSMach.HSM.win (s_know nafs_43) 17 48 (length (s_know nafs_43))) (StartupHSMach.HSM.win (fst (fst nasc_43)) 17 48 (length (s_know nafs_43))).
Local Strategy expand [naen_43_17].
Lemma nawe43_17 : StartupHSMach.HSM.warm_list naen_43_17 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_43_18 : list kentry := AxSymExec3B.AX2B.entriesG nabc_43 (fst naxc_43_0) nagl_43 (StartupHSMach.HSM.win (s_know nafs_43) 18 48 (length (s_know nafs_43))) (StartupHSMach.HSM.win (fst (fst nasc_43)) 18 48 (length (s_know nafs_43))).
Local Strategy expand [naen_43_18].
Lemma nawe43_18 : StartupHSMach.HSM.warm_list naen_43_18 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_43_19 : list kentry := AxSymExec3B.AX2B.entriesG nabc_43 (fst naxc_43_0) nagl_43 (StartupHSMach.HSM.win (s_know nafs_43) 19 48 (length (s_know nafs_43))) (StartupHSMach.HSM.win (fst (fst nasc_43)) 19 48 (length (s_know nafs_43))).
Local Strategy expand [naen_43_19].
Lemma nawe43_19 : StartupHSMach.HSM.warm_list naen_43_19 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_43_20 : list kentry := AxSymExec3B.AX2B.entriesG nabc_43 (fst naxc_43_0) nagl_43 (StartupHSMach.HSM.win (s_know nafs_43) 20 48 (length (s_know nafs_43))) (StartupHSMach.HSM.win (fst (fst nasc_43)) 20 48 (length (s_know nafs_43))).
Local Strategy expand [naen_43_20].
Lemma nawe43_20 : StartupHSMach.HSM.warm_list naen_43_20 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_43_21 : list kentry := AxSymExec3B.AX2B.entriesG nabc_43 (fst naxc_43_0) nagl_43 (StartupHSMach.HSM.win (s_know nafs_43) 21 48 (length (s_know nafs_43))) (StartupHSMach.HSM.win (fst (fst nasc_43)) 21 48 (length (s_know nafs_43))).
Local Strategy expand [naen_43_21].
Lemma nawe43_21 : StartupHSMach.HSM.warm_list naen_43_21 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_43_22 : list kentry := AxSymExec3B.AX2B.entriesG nabc_43 (fst naxc_43_0) nagl_43 (StartupHSMach.HSM.win (s_know nafs_43) 22 48 (length (s_know nafs_43))) (StartupHSMach.HSM.win (fst (fst nasc_43)) 22 48 (length (s_know nafs_43))).
Local Strategy expand [naen_43_22].
Lemma nawe43_22 : StartupHSMach.HSM.warm_list naen_43_22 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_43_23 : list kentry := AxSymExec3B.AX2B.entriesG nabc_43 (fst naxc_43_0) nagl_43 (StartupHSMach.HSM.win (s_know nafs_43) 23 48 (length (s_know nafs_43))) (StartupHSMach.HSM.win (fst (fst nasc_43)) 23 48 (length (s_know nafs_43))).
Local Strategy expand [naen_43_23].
Lemma nawe43_23 : StartupHSMach.HSM.warm_list naen_43_23 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_43_24 : list kentry := AxSymExec3B.AX2B.entriesG nabc_43 (fst naxc_43_0) nagl_43 (StartupHSMach.HSM.win (s_know nafs_43) 24 48 (length (s_know nafs_43))) (StartupHSMach.HSM.win (fst (fst nasc_43)) 24 48 (length (s_know nafs_43))).
Local Strategy expand [naen_43_24].
Lemma nawe43_24 : StartupHSMach.HSM.warm_list naen_43_24 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_43_25 : list kentry := AxSymExec3B.AX2B.entriesG nabc_43 (fst naxc_43_0) nagl_43 (StartupHSMach.HSM.win (s_know nafs_43) 25 48 (length (s_know nafs_43))) (StartupHSMach.HSM.win (fst (fst nasc_43)) 25 48 (length (s_know nafs_43))).
Local Strategy expand [naen_43_25].
Lemma nawe43_25 : StartupHSMach.HSM.warm_list naen_43_25 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_43_26 : list kentry := AxSymExec3B.AX2B.entriesG nabc_43 (fst naxc_43_0) nagl_43 (StartupHSMach.HSM.win (s_know nafs_43) 26 48 (length (s_know nafs_43))) (StartupHSMach.HSM.win (fst (fst nasc_43)) 26 48 (length (s_know nafs_43))).
Local Strategy expand [naen_43_26].
Lemma nawe43_26 : StartupHSMach.HSM.warm_list naen_43_26 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_43_27 : list kentry := AxSymExec3B.AX2B.entriesG nabc_43 (fst naxc_43_0) nagl_43 (StartupHSMach.HSM.win (s_know nafs_43) 27 48 (length (s_know nafs_43))) (StartupHSMach.HSM.win (fst (fst nasc_43)) 27 48 (length (s_know nafs_43))).
Local Strategy expand [naen_43_27].
Lemma nawe43_27 : StartupHSMach.HSM.warm_list naen_43_27 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_43_28 : list kentry := AxSymExec3B.AX2B.entriesG nabc_43 (fst naxc_43_0) nagl_43 (StartupHSMach.HSM.win (s_know nafs_43) 28 48 (length (s_know nafs_43))) (StartupHSMach.HSM.win (fst (fst nasc_43)) 28 48 (length (s_know nafs_43))).
Local Strategy expand [naen_43_28].
Lemma nawe43_28 : StartupHSMach.HSM.warm_list naen_43_28 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_43_29 : list kentry := AxSymExec3B.AX2B.entriesG nabc_43 (fst naxc_43_0) nagl_43 (StartupHSMach.HSM.win (s_know nafs_43) 29 48 (length (s_know nafs_43))) (StartupHSMach.HSM.win (fst (fst nasc_43)) 29 48 (length (s_know nafs_43))).
Local Strategy expand [naen_43_29].
Lemma nawe43_29 : StartupHSMach.HSM.warm_list naen_43_29 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_43_30 : list kentry := AxSymExec3B.AX2B.entriesG nabc_43 (fst naxc_43_0) nagl_43 (StartupHSMach.HSM.win (s_know nafs_43) 30 48 (length (s_know nafs_43))) (StartupHSMach.HSM.win (fst (fst nasc_43)) 30 48 (length (s_know nafs_43))).
Local Strategy expand [naen_43_30].
Lemma nawe43_30 : StartupHSMach.HSM.warm_list naen_43_30 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_43_31 : list kentry := AxSymExec3B.AX2B.entriesG nabc_43 (fst naxc_43_0) nagl_43 (StartupHSMach.HSM.win (s_know nafs_43) 31 48 (length (s_know nafs_43))) (StartupHSMach.HSM.win (fst (fst nasc_43)) 31 48 (length (s_know nafs_43))).
Local Strategy expand [naen_43_31].
Lemma nawe43_31 : StartupHSMach.HSM.warm_list naen_43_31 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_43_32 : list kentry := AxSymExec3B.AX2B.entriesG nabc_43 (fst naxc_43_0) nagl_43 (StartupHSMach.HSM.win (s_know nafs_43) 32 48 (length (s_know nafs_43))) (StartupHSMach.HSM.win (fst (fst nasc_43)) 32 48 (length (s_know nafs_43))).
Local Strategy expand [naen_43_32].
Lemma nawe43_32 : StartupHSMach.HSM.warm_list naen_43_32 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_43_33 : list kentry := AxSymExec3B.AX2B.entriesG nabc_43 (fst naxc_43_0) nagl_43 (StartupHSMach.HSM.win (s_know nafs_43) 33 48 (length (s_know nafs_43))) (StartupHSMach.HSM.win (fst (fst nasc_43)) 33 48 (length (s_know nafs_43))).
Local Strategy expand [naen_43_33].
Lemma nawe43_33 : StartupHSMach.HSM.warm_list naen_43_33 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_43_34 : list kentry := AxSymExec3B.AX2B.entriesG nabc_43 (fst naxc_43_0) nagl_43 (StartupHSMach.HSM.win (s_know nafs_43) 34 48 (length (s_know nafs_43))) (StartupHSMach.HSM.win (fst (fst nasc_43)) 34 48 (length (s_know nafs_43))).
Local Strategy expand [naen_43_34].
Lemma nawe43_34 : StartupHSMach.HSM.warm_list naen_43_34 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_43_35 : list kentry := AxSymExec3B.AX2B.entriesG nabc_43 (fst naxc_43_0) nagl_43 (StartupHSMach.HSM.win (s_know nafs_43) 35 48 (length (s_know nafs_43))) (StartupHSMach.HSM.win (fst (fst nasc_43)) 35 48 (length (s_know nafs_43))).
Local Strategy expand [naen_43_35].
Lemma nawe43_35 : StartupHSMach.HSM.warm_list naen_43_35 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_43_36 : list kentry := AxSymExec3B.AX2B.entriesG nabc_43 (fst naxc_43_0) nagl_43 (StartupHSMach.HSM.win (s_know nafs_43) 36 48 (length (s_know nafs_43))) (StartupHSMach.HSM.win (fst (fst nasc_43)) 36 48 (length (s_know nafs_43))).
Local Strategy expand [naen_43_36].
Lemma nawe43_36 : StartupHSMach.HSM.warm_list naen_43_36 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_43_37 : list kentry := AxSymExec3B.AX2B.entriesG nabc_43 (fst naxc_43_0) nagl_43 (StartupHSMach.HSM.win (s_know nafs_43) 37 48 (length (s_know nafs_43))) (StartupHSMach.HSM.win (fst (fst nasc_43)) 37 48 (length (s_know nafs_43))).
Local Strategy expand [naen_43_37].
Lemma nawe43_37 : StartupHSMach.HSM.warm_list naen_43_37 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_43_38 : list kentry := AxSymExec3B.AX2B.entriesG nabc_43 (fst naxc_43_0) nagl_43 (StartupHSMach.HSM.win (s_know nafs_43) 38 48 (length (s_know nafs_43))) (StartupHSMach.HSM.win (fst (fst nasc_43)) 38 48 (length (s_know nafs_43))).
Local Strategy expand [naen_43_38].
Lemma nawe43_38 : StartupHSMach.HSM.warm_list naen_43_38 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_43_39 : list kentry := AxSymExec3B.AX2B.entriesG nabc_43 (fst naxc_43_0) nagl_43 (StartupHSMach.HSM.win (s_know nafs_43) 39 48 (length (s_know nafs_43))) (StartupHSMach.HSM.win (fst (fst nasc_43)) 39 48 (length (s_know nafs_43))).
Local Strategy expand [naen_43_39].
Lemma nawe43_39 : StartupHSMach.HSM.warm_list naen_43_39 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_43_40 : list kentry := AxSymExec3B.AX2B.entriesG nabc_43 (fst naxc_43_0) nagl_43 (StartupHSMach.HSM.win (s_know nafs_43) 40 48 (length (s_know nafs_43))) (StartupHSMach.HSM.win (fst (fst nasc_43)) 40 48 (length (s_know nafs_43))).
Local Strategy expand [naen_43_40].
Lemma nawe43_40 : StartupHSMach.HSM.warm_list naen_43_40 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_43_41 : list kentry := AxSymExec3B.AX2B.entriesG nabc_43 (fst naxc_43_0) nagl_43 (StartupHSMach.HSM.win (s_know nafs_43) 41 48 (length (s_know nafs_43))) (StartupHSMach.HSM.win (fst (fst nasc_43)) 41 48 (length (s_know nafs_43))).
Local Strategy expand [naen_43_41].
Lemma nawe43_41 : StartupHSMach.HSM.warm_list naen_43_41 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_43_42 : list kentry := AxSymExec3B.AX2B.entriesG nabc_43 (fst naxc_43_0) nagl_43 (StartupHSMach.HSM.win (s_know nafs_43) 42 48 (length (s_know nafs_43))) (StartupHSMach.HSM.win (fst (fst nasc_43)) 42 48 (length (s_know nafs_43))).
Local Strategy expand [naen_43_42].
Lemma nawe43_42 : StartupHSMach.HSM.warm_list naen_43_42 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_43_43 : list kentry := AxSymExec3B.AX2B.entriesG nabc_43 (fst naxc_43_0) nagl_43 (StartupHSMach.HSM.win (s_know nafs_43) 43 48 (length (s_know nafs_43))) (StartupHSMach.HSM.win (fst (fst nasc_43)) 43 48 (length (s_know nafs_43))).
Local Strategy expand [naen_43_43].
Lemma nawe43_43 : StartupHSMach.HSM.warm_list naen_43_43 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_43_44 : list kentry := AxSymExec3B.AX2B.entriesG nabc_43 (fst naxc_43_0) nagl_43 (StartupHSMach.HSM.win (s_know nafs_43) 44 48 (length (s_know nafs_43))) (StartupHSMach.HSM.win (fst (fst nasc_43)) 44 48 (length (s_know nafs_43))).
Local Strategy expand [naen_43_44].
Lemma nawe43_44 : StartupHSMach.HSM.warm_list naen_43_44 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_43_45 : list kentry := AxSymExec3B.AX2B.entriesG nabc_43 (fst naxc_43_0) nagl_43 (StartupHSMach.HSM.win (s_know nafs_43) 45 48 (length (s_know nafs_43))) (StartupHSMach.HSM.win (fst (fst nasc_43)) 45 48 (length (s_know nafs_43))).
Local Strategy expand [naen_43_45].
Lemma nawe43_45 : StartupHSMach.HSM.warm_list naen_43_45 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_43_46 : list kentry := AxSymExec3B.AX2B.entriesG nabc_43 (fst naxc_43_0) nagl_43 (StartupHSMach.HSM.win (s_know nafs_43) 46 48 (length (s_know nafs_43))) (StartupHSMach.HSM.win (fst (fst nasc_43)) 46 48 (length (s_know nafs_43))).
Local Strategy expand [naen_43_46].
Lemma nawe43_46 : StartupHSMach.HSM.warm_list naen_43_46 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_43_47 : list kentry := AxSymExec3B.AX2B.entriesG nabc_43 (fst naxc_43_0) nagl_43 (StartupHSMach.HSM.win (s_know nafs_43) 47 48 (length (s_know nafs_43))) (StartupHSMach.HSM.win (fst (fst nasc_43)) 47 48 (length (s_know nafs_43))).
Local Strategy expand [naen_43_47].
Lemma nawe43_47 : StartupHSMach.HSM.warm_list naen_43_47 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_43 : list kentry := concat [naen_43_0; naen_43_1; naen_43_2; naen_43_3; naen_43_4; naen_43_5; naen_43_6; naen_43_7; naen_43_8; naen_43_9; naen_43_10; naen_43_11; naen_43_12; naen_43_13; naen_43_14; naen_43_15; naen_43_16; naen_43_17; naen_43_18; naen_43_19; naen_43_20; naen_43_21; naen_43_22; naen_43_23; naen_43_24; naen_43_25; naen_43_26; naen_43_27; naen_43_28; naen_43_29; naen_43_30; naen_43_31; naen_43_32; naen_43_33; naen_43_34; naen_43_35; naen_43_36; naen_43_37; naen_43_38; naen_43_39; naen_43_40; naen_43_41; naen_43_42; naen_43_43; naen_43_44; naen_43_45; naen_43_46; naen_43_47].
Local Strategy expand [naen_43].
Lemma naeE43 : AxSymExec3B.AX2B.entriesG nabc_43 (fst naxc_43_0) nagl_43 (s_know nafs_43) (fst (fst nasc_43)) = naen_43.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win nabc_43 (fst naxc_43_0) nagl_43 (s_know nafs_43) (fst (fst nasc_43)) 48 eq_refl). reflexivity. Qed.
Definition nast_43 : acs := StartupHSMach.HSM.cl_mk NX0 nast_42 nafs_43 (StartupHSMach.HSM.cl_kn nafs_43 nalg_43 (StartupHSMach.HSM.cl_sp nabc_43 naxc_43_0) naen_43).
Local Strategy expand [nast_43].
Lemma nawa43 : StartupHSMach.HSM.warm_acs nast_43 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naq_43 : plan := StartupHSMach.HSM.rest 1 naq_42.
Local Strategy expand [naq_43].
Lemma nagE43 : StartupHSMach.HSM.cl_log nafs_43 = nalg_43.
Proof. exact eq_refl. Qed.
Lemma naxF43 : StartupHSMach.HSM.cl_stx nabc_43 nalg_43 = naxc_43_0.
Proof. exact naxE43. Qed.
Lemma nasE43 : StartupHSMach.HSM.cl_scan nabc_43 nafs_43 naxc_43_0 = nasc_43.
Proof. exact eq_refl. Qed.
Lemma nalE43 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd nasc_43)) (fst naxc_43_0) = nagl_43.
Proof. exact eq_refl. Qed.
Lemma naeF43 : StartupHSMach.HSM.cl_en nabc_43 nafs_43 naxc_43_0 (StartupHSMach.HSM.cl_scan nabc_43 nafs_43 naxc_43_0) = naen_43.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite nasE43. rewrite nalE43. exact naeE43. Qed.
Lemma nacc43 : StartupHSRunCut.RCUT.rcut_close NX0 nabc_43 nast_42 nafs_43 = Some nast_43.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts NX0 nabc_43 nast_42 nafs_43). rewrite nagE43. rewrite naxF43. rewrite naeF43. exact eq_refl. Qed.
Lemma nara43 : StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_43 nakx_43 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_42 ++ STOPS BOTH) (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat (StartupHSRunCut.RCUT.rcut_start nast_42) = nal_43_7.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_43_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_43_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_43_3; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_43_4; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_43_5; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_43_6; reflexivity|]. unfold nal_43_7; reflexivity. Qed.
Lemma nabk43 : StartupHSRunCut.RCUT.rcut_bc nast_42 = nabc_43.
Proof. unfold nabc_43. reflexivity. Qed.
Lemma nakk43 : StartupHSRunCut.RCUT.rcut_kx nast_42 = nakx_43.
Proof. unfold nakx_43. reflexivity. Qed.
Lemma naqr43 : naq_42 = PRun (AsanStartupCertNCm.NCM.pr_stops naq_42) (AsanStartupCertNCm.NCM.pr_k naq_42).
Proof. vm_cast_no_check (@eq_refl plan naq_42). Qed.
Lemma nafk43 : fresh_ok NX0 nast_42 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nalq43 : Nat.leb (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae43 : CK 2958 nast_42 naq_42 = CK 2957 nast_43 naq_43.
Proof. pose proof nacc43 as H0. unfold nafs_43 in H0. refine (eq_trans (f_equal (fun p => CK 2958 nast_42 p) naqr43) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2957 nast_42 (AsanStartupCertNCm.NCM.pr_stops naq_42) (AsanStartupCertNCm.NCM.pr_k naq_42) (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat nabc_43 nakx_43 nal_43_7 nast_43 nabk43 nakk43 nafk43 nalq43 nara43 H0) as H. change (AsanStartupCertNCm.NCM.pr_k naq_42) with naq_43 in H. exact H. Qed.
Definition nabc_44 := StartupHSRunCut.RCUT.rcut_bc nast_43.
Local Strategy expand [nabc_44].
Definition nakx_44 := StartupHSRunCut.RCUT.rcut_kx nast_43.
Local Strategy expand [nakx_44].
Definition nal_44_1 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_44 nakx_44 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_43 ++ STOPS BOTH) 400 (StartupHSRunCut.RCUT.rcut_start nast_43).
Local Strategy expand [nal_44_1].
Lemma naw44_1 : AsanStartupCertNCm.NCM.warm_rcl nal_44_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_44_2 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_44 nakx_44 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_43 ++ STOPS BOTH) 400 nal_44_1.
Local Strategy expand [nal_44_2].
Lemma naw44_2 : AsanStartupCertNCm.NCM.warm_rcl nal_44_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_44_3 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_44 nakx_44 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_43 ++ STOPS BOTH) 400 nal_44_2.
Local Strategy expand [nal_44_3].
Lemma naw44_3 : AsanStartupCertNCm.NCM.warm_rcl nal_44_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_44_4 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_44 nakx_44 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_43 ++ STOPS BOTH) 400 nal_44_3.
Local Strategy expand [nal_44_4].
Lemma naw44_4 : AsanStartupCertNCm.NCM.warm_rcl nal_44_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_44_5 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_44 nakx_44 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_43 ++ STOPS BOTH) 400 nal_44_4.
Local Strategy expand [nal_44_5].
Lemma naw44_5 : AsanStartupCertNCm.NCM.warm_rcl nal_44_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_44_6 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_44 nakx_44 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_43 ++ STOPS BOTH) 400 nal_44_5.
Local Strategy expand [nal_44_6].
Lemma naw44_6 : AsanStartupCertNCm.NCM.warm_rcl nal_44_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_44_7 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_44 nakx_44 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_43 ++ STOPS BOTH) 400 nal_44_6.
Local Strategy expand [nal_44_7].
Lemma naw44_7 : AsanStartupCertNCm.NCM.warm_rcl nal_44_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nafs_44 : sym_state := StartupHSRunCut.RCUT.rcut_fin ASEGS nabc_44 nakx_44 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_43 ++ STOPS BOTH) (BF - (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat) nal_44_7.
Local Strategy expand [nafs_44].
Lemma nawf44 : StartupHSMach.HSM.warm_ss nafs_44 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nalg_44 : list sentry := StartupHSMach.HSM.cl_log nafs_44.
Local Strategy expand [nalg_44].
Lemma nawg44 : StartupHSMach.HSM.warm_list nalg_44 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_44_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [naxc_44_8].
Definition naxc_44_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_44 (StartupHSMach.HSM.win nalg_44 7 8 (length nalg_44)) naxc_44_8.
Local Strategy expand [naxc_44_7].
Lemma nawx44_7 : StartupHSMach.HSM.warm_pair naxc_44_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_44_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_44 (StartupHSMach.HSM.win nalg_44 6 8 (length nalg_44)) naxc_44_7.
Local Strategy expand [naxc_44_6].
Lemma nawx44_6 : StartupHSMach.HSM.warm_pair naxc_44_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_44_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_44 (StartupHSMach.HSM.win nalg_44 5 8 (length nalg_44)) naxc_44_6.
Local Strategy expand [naxc_44_5].
Lemma nawx44_5 : StartupHSMach.HSM.warm_pair naxc_44_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_44_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_44 (StartupHSMach.HSM.win nalg_44 4 8 (length nalg_44)) naxc_44_5.
Local Strategy expand [naxc_44_4].
Lemma nawx44_4 : StartupHSMach.HSM.warm_pair naxc_44_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_44_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_44 (StartupHSMach.HSM.win nalg_44 3 8 (length nalg_44)) naxc_44_4.
Local Strategy expand [naxc_44_3].
Lemma nawx44_3 : StartupHSMach.HSM.warm_pair naxc_44_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_44_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_44 (StartupHSMach.HSM.win nalg_44 2 8 (length nalg_44)) naxc_44_3.
Local Strategy expand [naxc_44_2].
Lemma nawx44_2 : StartupHSMach.HSM.warm_pair naxc_44_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_44_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_44 (StartupHSMach.HSM.win nalg_44 1 8 (length nalg_44)) naxc_44_2.
Local Strategy expand [naxc_44_1].
Lemma nawx44_1 : StartupHSMach.HSM.warm_pair naxc_44_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_44_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_44 (StartupHSMach.HSM.win nalg_44 0 8 (length nalg_44)) naxc_44_1.
Local Strategy expand [naxc_44_0].
Lemma nawx44_0 : StartupHSMach.HSM.warm_pair naxc_44_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma naxE44 : AxSymExec3B.AX2B.mk_stxs nabc_44 nalg_44 AxSymExec3B.AX2B.nt_empty = naxc_44_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win nabc_44 nalg_44 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition nasc_44 := StartupHSMach.HSM.cl_scan nabc_44 nafs_44 naxc_44_0.
Local Strategy expand [nasc_44].
Lemma naws44 : StartupHSMach.HSM.warm_pair nasc_44 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nagl_44 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd nasc_44)) (fst naxc_44_0).
Local Strategy expand [nagl_44].
Lemma nawl44 : AsanStartupCertN2k.N2K.warm_pt nagl_44 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_44_0 : list kentry := AxSymExec3B.AX2B.entriesG nabc_44 (fst naxc_44_0) nagl_44 (StartupHSMach.HSM.win (s_know nafs_44) 0 48 (length (s_know nafs_44))) (StartupHSMach.HSM.win (fst (fst nasc_44)) 0 48 (length (s_know nafs_44))).
Local Strategy expand [naen_44_0].
Lemma nawe44_0 : StartupHSMach.HSM.warm_list naen_44_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_44_1 : list kentry := AxSymExec3B.AX2B.entriesG nabc_44 (fst naxc_44_0) nagl_44 (StartupHSMach.HSM.win (s_know nafs_44) 1 48 (length (s_know nafs_44))) (StartupHSMach.HSM.win (fst (fst nasc_44)) 1 48 (length (s_know nafs_44))).
Local Strategy expand [naen_44_1].
Lemma nawe44_1 : StartupHSMach.HSM.warm_list naen_44_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_44_2 : list kentry := AxSymExec3B.AX2B.entriesG nabc_44 (fst naxc_44_0) nagl_44 (StartupHSMach.HSM.win (s_know nafs_44) 2 48 (length (s_know nafs_44))) (StartupHSMach.HSM.win (fst (fst nasc_44)) 2 48 (length (s_know nafs_44))).
Local Strategy expand [naen_44_2].
Lemma nawe44_2 : StartupHSMach.HSM.warm_list naen_44_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_44_3 : list kentry := AxSymExec3B.AX2B.entriesG nabc_44 (fst naxc_44_0) nagl_44 (StartupHSMach.HSM.win (s_know nafs_44) 3 48 (length (s_know nafs_44))) (StartupHSMach.HSM.win (fst (fst nasc_44)) 3 48 (length (s_know nafs_44))).
Local Strategy expand [naen_44_3].
Lemma nawe44_3 : StartupHSMach.HSM.warm_list naen_44_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_44_4 : list kentry := AxSymExec3B.AX2B.entriesG nabc_44 (fst naxc_44_0) nagl_44 (StartupHSMach.HSM.win (s_know nafs_44) 4 48 (length (s_know nafs_44))) (StartupHSMach.HSM.win (fst (fst nasc_44)) 4 48 (length (s_know nafs_44))).
Local Strategy expand [naen_44_4].
Lemma nawe44_4 : StartupHSMach.HSM.warm_list naen_44_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_44_5 : list kentry := AxSymExec3B.AX2B.entriesG nabc_44 (fst naxc_44_0) nagl_44 (StartupHSMach.HSM.win (s_know nafs_44) 5 48 (length (s_know nafs_44))) (StartupHSMach.HSM.win (fst (fst nasc_44)) 5 48 (length (s_know nafs_44))).
Local Strategy expand [naen_44_5].
Lemma nawe44_5 : StartupHSMach.HSM.warm_list naen_44_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_44_6 : list kentry := AxSymExec3B.AX2B.entriesG nabc_44 (fst naxc_44_0) nagl_44 (StartupHSMach.HSM.win (s_know nafs_44) 6 48 (length (s_know nafs_44))) (StartupHSMach.HSM.win (fst (fst nasc_44)) 6 48 (length (s_know nafs_44))).
Local Strategy expand [naen_44_6].
Lemma nawe44_6 : StartupHSMach.HSM.warm_list naen_44_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_44_7 : list kentry := AxSymExec3B.AX2B.entriesG nabc_44 (fst naxc_44_0) nagl_44 (StartupHSMach.HSM.win (s_know nafs_44) 7 48 (length (s_know nafs_44))) (StartupHSMach.HSM.win (fst (fst nasc_44)) 7 48 (length (s_know nafs_44))).
Local Strategy expand [naen_44_7].
Lemma nawe44_7 : StartupHSMach.HSM.warm_list naen_44_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_44_8 : list kentry := AxSymExec3B.AX2B.entriesG nabc_44 (fst naxc_44_0) nagl_44 (StartupHSMach.HSM.win (s_know nafs_44) 8 48 (length (s_know nafs_44))) (StartupHSMach.HSM.win (fst (fst nasc_44)) 8 48 (length (s_know nafs_44))).
Local Strategy expand [naen_44_8].
Lemma nawe44_8 : StartupHSMach.HSM.warm_list naen_44_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_44_9 : list kentry := AxSymExec3B.AX2B.entriesG nabc_44 (fst naxc_44_0) nagl_44 (StartupHSMach.HSM.win (s_know nafs_44) 9 48 (length (s_know nafs_44))) (StartupHSMach.HSM.win (fst (fst nasc_44)) 9 48 (length (s_know nafs_44))).
Local Strategy expand [naen_44_9].
Lemma nawe44_9 : StartupHSMach.HSM.warm_list naen_44_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_44_10 : list kentry := AxSymExec3B.AX2B.entriesG nabc_44 (fst naxc_44_0) nagl_44 (StartupHSMach.HSM.win (s_know nafs_44) 10 48 (length (s_know nafs_44))) (StartupHSMach.HSM.win (fst (fst nasc_44)) 10 48 (length (s_know nafs_44))).
Local Strategy expand [naen_44_10].
Lemma nawe44_10 : StartupHSMach.HSM.warm_list naen_44_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_44_11 : list kentry := AxSymExec3B.AX2B.entriesG nabc_44 (fst naxc_44_0) nagl_44 (StartupHSMach.HSM.win (s_know nafs_44) 11 48 (length (s_know nafs_44))) (StartupHSMach.HSM.win (fst (fst nasc_44)) 11 48 (length (s_know nafs_44))).
Local Strategy expand [naen_44_11].
Lemma nawe44_11 : StartupHSMach.HSM.warm_list naen_44_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_44_12 : list kentry := AxSymExec3B.AX2B.entriesG nabc_44 (fst naxc_44_0) nagl_44 (StartupHSMach.HSM.win (s_know nafs_44) 12 48 (length (s_know nafs_44))) (StartupHSMach.HSM.win (fst (fst nasc_44)) 12 48 (length (s_know nafs_44))).
Local Strategy expand [naen_44_12].
Lemma nawe44_12 : StartupHSMach.HSM.warm_list naen_44_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_44_13 : list kentry := AxSymExec3B.AX2B.entriesG nabc_44 (fst naxc_44_0) nagl_44 (StartupHSMach.HSM.win (s_know nafs_44) 13 48 (length (s_know nafs_44))) (StartupHSMach.HSM.win (fst (fst nasc_44)) 13 48 (length (s_know nafs_44))).
Local Strategy expand [naen_44_13].
Lemma nawe44_13 : StartupHSMach.HSM.warm_list naen_44_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_44_14 : list kentry := AxSymExec3B.AX2B.entriesG nabc_44 (fst naxc_44_0) nagl_44 (StartupHSMach.HSM.win (s_know nafs_44) 14 48 (length (s_know nafs_44))) (StartupHSMach.HSM.win (fst (fst nasc_44)) 14 48 (length (s_know nafs_44))).
Local Strategy expand [naen_44_14].
Lemma nawe44_14 : StartupHSMach.HSM.warm_list naen_44_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_44_15 : list kentry := AxSymExec3B.AX2B.entriesG nabc_44 (fst naxc_44_0) nagl_44 (StartupHSMach.HSM.win (s_know nafs_44) 15 48 (length (s_know nafs_44))) (StartupHSMach.HSM.win (fst (fst nasc_44)) 15 48 (length (s_know nafs_44))).
Local Strategy expand [naen_44_15].
Lemma nawe44_15 : StartupHSMach.HSM.warm_list naen_44_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_44_16 : list kentry := AxSymExec3B.AX2B.entriesG nabc_44 (fst naxc_44_0) nagl_44 (StartupHSMach.HSM.win (s_know nafs_44) 16 48 (length (s_know nafs_44))) (StartupHSMach.HSM.win (fst (fst nasc_44)) 16 48 (length (s_know nafs_44))).
Local Strategy expand [naen_44_16].
Lemma nawe44_16 : StartupHSMach.HSM.warm_list naen_44_16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_44_17 : list kentry := AxSymExec3B.AX2B.entriesG nabc_44 (fst naxc_44_0) nagl_44 (StartupHSMach.HSM.win (s_know nafs_44) 17 48 (length (s_know nafs_44))) (StartupHSMach.HSM.win (fst (fst nasc_44)) 17 48 (length (s_know nafs_44))).
Local Strategy expand [naen_44_17].
Lemma nawe44_17 : StartupHSMach.HSM.warm_list naen_44_17 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_44_18 : list kentry := AxSymExec3B.AX2B.entriesG nabc_44 (fst naxc_44_0) nagl_44 (StartupHSMach.HSM.win (s_know nafs_44) 18 48 (length (s_know nafs_44))) (StartupHSMach.HSM.win (fst (fst nasc_44)) 18 48 (length (s_know nafs_44))).
Local Strategy expand [naen_44_18].
Lemma nawe44_18 : StartupHSMach.HSM.warm_list naen_44_18 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_44_19 : list kentry := AxSymExec3B.AX2B.entriesG nabc_44 (fst naxc_44_0) nagl_44 (StartupHSMach.HSM.win (s_know nafs_44) 19 48 (length (s_know nafs_44))) (StartupHSMach.HSM.win (fst (fst nasc_44)) 19 48 (length (s_know nafs_44))).
Local Strategy expand [naen_44_19].
Lemma nawe44_19 : StartupHSMach.HSM.warm_list naen_44_19 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_44_20 : list kentry := AxSymExec3B.AX2B.entriesG nabc_44 (fst naxc_44_0) nagl_44 (StartupHSMach.HSM.win (s_know nafs_44) 20 48 (length (s_know nafs_44))) (StartupHSMach.HSM.win (fst (fst nasc_44)) 20 48 (length (s_know nafs_44))).
Local Strategy expand [naen_44_20].
Lemma nawe44_20 : StartupHSMach.HSM.warm_list naen_44_20 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_44_21 : list kentry := AxSymExec3B.AX2B.entriesG nabc_44 (fst naxc_44_0) nagl_44 (StartupHSMach.HSM.win (s_know nafs_44) 21 48 (length (s_know nafs_44))) (StartupHSMach.HSM.win (fst (fst nasc_44)) 21 48 (length (s_know nafs_44))).
Local Strategy expand [naen_44_21].
Lemma nawe44_21 : StartupHSMach.HSM.warm_list naen_44_21 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_44_22 : list kentry := AxSymExec3B.AX2B.entriesG nabc_44 (fst naxc_44_0) nagl_44 (StartupHSMach.HSM.win (s_know nafs_44) 22 48 (length (s_know nafs_44))) (StartupHSMach.HSM.win (fst (fst nasc_44)) 22 48 (length (s_know nafs_44))).
Local Strategy expand [naen_44_22].
Lemma nawe44_22 : StartupHSMach.HSM.warm_list naen_44_22 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_44_23 : list kentry := AxSymExec3B.AX2B.entriesG nabc_44 (fst naxc_44_0) nagl_44 (StartupHSMach.HSM.win (s_know nafs_44) 23 48 (length (s_know nafs_44))) (StartupHSMach.HSM.win (fst (fst nasc_44)) 23 48 (length (s_know nafs_44))).
Local Strategy expand [naen_44_23].
Lemma nawe44_23 : StartupHSMach.HSM.warm_list naen_44_23 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_44_24 : list kentry := AxSymExec3B.AX2B.entriesG nabc_44 (fst naxc_44_0) nagl_44 (StartupHSMach.HSM.win (s_know nafs_44) 24 48 (length (s_know nafs_44))) (StartupHSMach.HSM.win (fst (fst nasc_44)) 24 48 (length (s_know nafs_44))).
Local Strategy expand [naen_44_24].
Lemma nawe44_24 : StartupHSMach.HSM.warm_list naen_44_24 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_44_25 : list kentry := AxSymExec3B.AX2B.entriesG nabc_44 (fst naxc_44_0) nagl_44 (StartupHSMach.HSM.win (s_know nafs_44) 25 48 (length (s_know nafs_44))) (StartupHSMach.HSM.win (fst (fst nasc_44)) 25 48 (length (s_know nafs_44))).
Local Strategy expand [naen_44_25].
Lemma nawe44_25 : StartupHSMach.HSM.warm_list naen_44_25 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_44_26 : list kentry := AxSymExec3B.AX2B.entriesG nabc_44 (fst naxc_44_0) nagl_44 (StartupHSMach.HSM.win (s_know nafs_44) 26 48 (length (s_know nafs_44))) (StartupHSMach.HSM.win (fst (fst nasc_44)) 26 48 (length (s_know nafs_44))).
Local Strategy expand [naen_44_26].
Lemma nawe44_26 : StartupHSMach.HSM.warm_list naen_44_26 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_44_27 : list kentry := AxSymExec3B.AX2B.entriesG nabc_44 (fst naxc_44_0) nagl_44 (StartupHSMach.HSM.win (s_know nafs_44) 27 48 (length (s_know nafs_44))) (StartupHSMach.HSM.win (fst (fst nasc_44)) 27 48 (length (s_know nafs_44))).
Local Strategy expand [naen_44_27].
Lemma nawe44_27 : StartupHSMach.HSM.warm_list naen_44_27 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_44_28 : list kentry := AxSymExec3B.AX2B.entriesG nabc_44 (fst naxc_44_0) nagl_44 (StartupHSMach.HSM.win (s_know nafs_44) 28 48 (length (s_know nafs_44))) (StartupHSMach.HSM.win (fst (fst nasc_44)) 28 48 (length (s_know nafs_44))).
Local Strategy expand [naen_44_28].
Lemma nawe44_28 : StartupHSMach.HSM.warm_list naen_44_28 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_44_29 : list kentry := AxSymExec3B.AX2B.entriesG nabc_44 (fst naxc_44_0) nagl_44 (StartupHSMach.HSM.win (s_know nafs_44) 29 48 (length (s_know nafs_44))) (StartupHSMach.HSM.win (fst (fst nasc_44)) 29 48 (length (s_know nafs_44))).
Local Strategy expand [naen_44_29].
Lemma nawe44_29 : StartupHSMach.HSM.warm_list naen_44_29 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_44_30 : list kentry := AxSymExec3B.AX2B.entriesG nabc_44 (fst naxc_44_0) nagl_44 (StartupHSMach.HSM.win (s_know nafs_44) 30 48 (length (s_know nafs_44))) (StartupHSMach.HSM.win (fst (fst nasc_44)) 30 48 (length (s_know nafs_44))).
Local Strategy expand [naen_44_30].
Lemma nawe44_30 : StartupHSMach.HSM.warm_list naen_44_30 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_44_31 : list kentry := AxSymExec3B.AX2B.entriesG nabc_44 (fst naxc_44_0) nagl_44 (StartupHSMach.HSM.win (s_know nafs_44) 31 48 (length (s_know nafs_44))) (StartupHSMach.HSM.win (fst (fst nasc_44)) 31 48 (length (s_know nafs_44))).
Local Strategy expand [naen_44_31].
Lemma nawe44_31 : StartupHSMach.HSM.warm_list naen_44_31 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_44_32 : list kentry := AxSymExec3B.AX2B.entriesG nabc_44 (fst naxc_44_0) nagl_44 (StartupHSMach.HSM.win (s_know nafs_44) 32 48 (length (s_know nafs_44))) (StartupHSMach.HSM.win (fst (fst nasc_44)) 32 48 (length (s_know nafs_44))).
Local Strategy expand [naen_44_32].
Lemma nawe44_32 : StartupHSMach.HSM.warm_list naen_44_32 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_44_33 : list kentry := AxSymExec3B.AX2B.entriesG nabc_44 (fst naxc_44_0) nagl_44 (StartupHSMach.HSM.win (s_know nafs_44) 33 48 (length (s_know nafs_44))) (StartupHSMach.HSM.win (fst (fst nasc_44)) 33 48 (length (s_know nafs_44))).
Local Strategy expand [naen_44_33].
Lemma nawe44_33 : StartupHSMach.HSM.warm_list naen_44_33 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_44_34 : list kentry := AxSymExec3B.AX2B.entriesG nabc_44 (fst naxc_44_0) nagl_44 (StartupHSMach.HSM.win (s_know nafs_44) 34 48 (length (s_know nafs_44))) (StartupHSMach.HSM.win (fst (fst nasc_44)) 34 48 (length (s_know nafs_44))).
Local Strategy expand [naen_44_34].
Lemma nawe44_34 : StartupHSMach.HSM.warm_list naen_44_34 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_44_35 : list kentry := AxSymExec3B.AX2B.entriesG nabc_44 (fst naxc_44_0) nagl_44 (StartupHSMach.HSM.win (s_know nafs_44) 35 48 (length (s_know nafs_44))) (StartupHSMach.HSM.win (fst (fst nasc_44)) 35 48 (length (s_know nafs_44))).
Local Strategy expand [naen_44_35].
Lemma nawe44_35 : StartupHSMach.HSM.warm_list naen_44_35 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_44_36 : list kentry := AxSymExec3B.AX2B.entriesG nabc_44 (fst naxc_44_0) nagl_44 (StartupHSMach.HSM.win (s_know nafs_44) 36 48 (length (s_know nafs_44))) (StartupHSMach.HSM.win (fst (fst nasc_44)) 36 48 (length (s_know nafs_44))).
Local Strategy expand [naen_44_36].
Lemma nawe44_36 : StartupHSMach.HSM.warm_list naen_44_36 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_44_37 : list kentry := AxSymExec3B.AX2B.entriesG nabc_44 (fst naxc_44_0) nagl_44 (StartupHSMach.HSM.win (s_know nafs_44) 37 48 (length (s_know nafs_44))) (StartupHSMach.HSM.win (fst (fst nasc_44)) 37 48 (length (s_know nafs_44))).
Local Strategy expand [naen_44_37].
Lemma nawe44_37 : StartupHSMach.HSM.warm_list naen_44_37 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_44_38 : list kentry := AxSymExec3B.AX2B.entriesG nabc_44 (fst naxc_44_0) nagl_44 (StartupHSMach.HSM.win (s_know nafs_44) 38 48 (length (s_know nafs_44))) (StartupHSMach.HSM.win (fst (fst nasc_44)) 38 48 (length (s_know nafs_44))).
Local Strategy expand [naen_44_38].
Lemma nawe44_38 : StartupHSMach.HSM.warm_list naen_44_38 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_44_39 : list kentry := AxSymExec3B.AX2B.entriesG nabc_44 (fst naxc_44_0) nagl_44 (StartupHSMach.HSM.win (s_know nafs_44) 39 48 (length (s_know nafs_44))) (StartupHSMach.HSM.win (fst (fst nasc_44)) 39 48 (length (s_know nafs_44))).
Local Strategy expand [naen_44_39].
Lemma nawe44_39 : StartupHSMach.HSM.warm_list naen_44_39 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_44_40 : list kentry := AxSymExec3B.AX2B.entriesG nabc_44 (fst naxc_44_0) nagl_44 (StartupHSMach.HSM.win (s_know nafs_44) 40 48 (length (s_know nafs_44))) (StartupHSMach.HSM.win (fst (fst nasc_44)) 40 48 (length (s_know nafs_44))).
Local Strategy expand [naen_44_40].
Lemma nawe44_40 : StartupHSMach.HSM.warm_list naen_44_40 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_44_41 : list kentry := AxSymExec3B.AX2B.entriesG nabc_44 (fst naxc_44_0) nagl_44 (StartupHSMach.HSM.win (s_know nafs_44) 41 48 (length (s_know nafs_44))) (StartupHSMach.HSM.win (fst (fst nasc_44)) 41 48 (length (s_know nafs_44))).
Local Strategy expand [naen_44_41].
Lemma nawe44_41 : StartupHSMach.HSM.warm_list naen_44_41 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_44_42 : list kentry := AxSymExec3B.AX2B.entriesG nabc_44 (fst naxc_44_0) nagl_44 (StartupHSMach.HSM.win (s_know nafs_44) 42 48 (length (s_know nafs_44))) (StartupHSMach.HSM.win (fst (fst nasc_44)) 42 48 (length (s_know nafs_44))).
Local Strategy expand [naen_44_42].
Lemma nawe44_42 : StartupHSMach.HSM.warm_list naen_44_42 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_44_43 : list kentry := AxSymExec3B.AX2B.entriesG nabc_44 (fst naxc_44_0) nagl_44 (StartupHSMach.HSM.win (s_know nafs_44) 43 48 (length (s_know nafs_44))) (StartupHSMach.HSM.win (fst (fst nasc_44)) 43 48 (length (s_know nafs_44))).
Local Strategy expand [naen_44_43].
Lemma nawe44_43 : StartupHSMach.HSM.warm_list naen_44_43 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_44_44 : list kentry := AxSymExec3B.AX2B.entriesG nabc_44 (fst naxc_44_0) nagl_44 (StartupHSMach.HSM.win (s_know nafs_44) 44 48 (length (s_know nafs_44))) (StartupHSMach.HSM.win (fst (fst nasc_44)) 44 48 (length (s_know nafs_44))).
Local Strategy expand [naen_44_44].
Lemma nawe44_44 : StartupHSMach.HSM.warm_list naen_44_44 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_44_45 : list kentry := AxSymExec3B.AX2B.entriesG nabc_44 (fst naxc_44_0) nagl_44 (StartupHSMach.HSM.win (s_know nafs_44) 45 48 (length (s_know nafs_44))) (StartupHSMach.HSM.win (fst (fst nasc_44)) 45 48 (length (s_know nafs_44))).
Local Strategy expand [naen_44_45].
Lemma nawe44_45 : StartupHSMach.HSM.warm_list naen_44_45 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_44_46 : list kentry := AxSymExec3B.AX2B.entriesG nabc_44 (fst naxc_44_0) nagl_44 (StartupHSMach.HSM.win (s_know nafs_44) 46 48 (length (s_know nafs_44))) (StartupHSMach.HSM.win (fst (fst nasc_44)) 46 48 (length (s_know nafs_44))).
Local Strategy expand [naen_44_46].
Lemma nawe44_46 : StartupHSMach.HSM.warm_list naen_44_46 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_44_47 : list kentry := AxSymExec3B.AX2B.entriesG nabc_44 (fst naxc_44_0) nagl_44 (StartupHSMach.HSM.win (s_know nafs_44) 47 48 (length (s_know nafs_44))) (StartupHSMach.HSM.win (fst (fst nasc_44)) 47 48 (length (s_know nafs_44))).
Local Strategy expand [naen_44_47].
Lemma nawe44_47 : StartupHSMach.HSM.warm_list naen_44_47 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_44 : list kentry := concat [naen_44_0; naen_44_1; naen_44_2; naen_44_3; naen_44_4; naen_44_5; naen_44_6; naen_44_7; naen_44_8; naen_44_9; naen_44_10; naen_44_11; naen_44_12; naen_44_13; naen_44_14; naen_44_15; naen_44_16; naen_44_17; naen_44_18; naen_44_19; naen_44_20; naen_44_21; naen_44_22; naen_44_23; naen_44_24; naen_44_25; naen_44_26; naen_44_27; naen_44_28; naen_44_29; naen_44_30; naen_44_31; naen_44_32; naen_44_33; naen_44_34; naen_44_35; naen_44_36; naen_44_37; naen_44_38; naen_44_39; naen_44_40; naen_44_41; naen_44_42; naen_44_43; naen_44_44; naen_44_45; naen_44_46; naen_44_47].
Local Strategy expand [naen_44].
Lemma naeE44 : AxSymExec3B.AX2B.entriesG nabc_44 (fst naxc_44_0) nagl_44 (s_know nafs_44) (fst (fst nasc_44)) = naen_44.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win nabc_44 (fst naxc_44_0) nagl_44 (s_know nafs_44) (fst (fst nasc_44)) 48 eq_refl). reflexivity. Qed.
Definition nast_44 : acs := StartupHSMach.HSM.cl_mk NX0 nast_43 nafs_44 (StartupHSMach.HSM.cl_kn nafs_44 nalg_44 (StartupHSMach.HSM.cl_sp nabc_44 naxc_44_0) naen_44).
Local Strategy expand [nast_44].
Lemma nawa44 : StartupHSMach.HSM.warm_acs nast_44 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naq_44 : plan := StartupHSMach.HSM.rest 1 naq_43.
Local Strategy expand [naq_44].
Lemma nagE44 : StartupHSMach.HSM.cl_log nafs_44 = nalg_44.
Proof. exact eq_refl. Qed.
Lemma naxF44 : StartupHSMach.HSM.cl_stx nabc_44 nalg_44 = naxc_44_0.
Proof. exact naxE44. Qed.
Lemma nasE44 : StartupHSMach.HSM.cl_scan nabc_44 nafs_44 naxc_44_0 = nasc_44.
Proof. exact eq_refl. Qed.
Lemma nalE44 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd nasc_44)) (fst naxc_44_0) = nagl_44.
Proof. exact eq_refl. Qed.
Lemma naeF44 : StartupHSMach.HSM.cl_en nabc_44 nafs_44 naxc_44_0 (StartupHSMach.HSM.cl_scan nabc_44 nafs_44 naxc_44_0) = naen_44.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite nasE44. rewrite nalE44. exact naeE44. Qed.
Lemma nacc44 : StartupHSRunCut.RCUT.rcut_close NX0 nabc_44 nast_43 nafs_44 = Some nast_44.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts NX0 nabc_44 nast_43 nafs_44). rewrite nagE44. rewrite naxF44. rewrite naeF44. exact eq_refl. Qed.
Lemma nara44 : StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_44 nakx_44 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_43 ++ STOPS BOTH) (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat (StartupHSRunCut.RCUT.rcut_start nast_43) = nal_44_7.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_44_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_44_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_44_3; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_44_4; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_44_5; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_44_6; reflexivity|]. unfold nal_44_7; reflexivity. Qed.
Lemma nabk44 : StartupHSRunCut.RCUT.rcut_bc nast_43 = nabc_44.
Proof. unfold nabc_44. reflexivity. Qed.
Lemma nakk44 : StartupHSRunCut.RCUT.rcut_kx nast_43 = nakx_44.
Proof. unfold nakx_44. reflexivity. Qed.
Lemma naqr44 : naq_43 = PRun (AsanStartupCertNCm.NCM.pr_stops naq_43) (AsanStartupCertNCm.NCM.pr_k naq_43).
Proof. vm_cast_no_check (@eq_refl plan naq_43). Qed.
Lemma nafk44 : fresh_ok NX0 nast_43 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nalq44 : Nat.leb (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae44 : CK 2957 nast_43 naq_43 = CK 2956 nast_44 naq_44.
Proof. pose proof nacc44 as H0. unfold nafs_44 in H0. refine (eq_trans (f_equal (fun p => CK 2957 nast_43 p) naqr44) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2956 nast_43 (AsanStartupCertNCm.NCM.pr_stops naq_43) (AsanStartupCertNCm.NCM.pr_k naq_43) (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat nabc_44 nakx_44 nal_44_7 nast_44 nabk44 nakk44 nafk44 nalq44 nara44 H0) as H. change (AsanStartupCertNCm.NCM.pr_k naq_43) with naq_44 in H. exact H. Qed.
Definition nabc_45 := StartupHSRunCut.RCUT.rcut_bc nast_44.
Local Strategy expand [nabc_45].
Definition nakx_45 := StartupHSRunCut.RCUT.rcut_kx nast_44.
Local Strategy expand [nakx_45].
Definition nal_45_1 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_45 nakx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_44 ++ STOPS BOTH) 400 (StartupHSRunCut.RCUT.rcut_start nast_44).
Local Strategy expand [nal_45_1].
Lemma naw45_1 : AsanStartupCertNCm.NCM.warm_rcl nal_45_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_45_2 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_45 nakx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_44 ++ STOPS BOTH) 400 nal_45_1.
Local Strategy expand [nal_45_2].
Lemma naw45_2 : AsanStartupCertNCm.NCM.warm_rcl nal_45_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_45_3 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_45 nakx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_44 ++ STOPS BOTH) 400 nal_45_2.
Local Strategy expand [nal_45_3].
Lemma naw45_3 : AsanStartupCertNCm.NCM.warm_rcl nal_45_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_45_4 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_45 nakx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_44 ++ STOPS BOTH) 400 nal_45_3.
Local Strategy expand [nal_45_4].
Lemma naw45_4 : AsanStartupCertNCm.NCM.warm_rcl nal_45_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_45_5 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_45 nakx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_44 ++ STOPS BOTH) 400 nal_45_4.
Local Strategy expand [nal_45_5].
Lemma naw45_5 : AsanStartupCertNCm.NCM.warm_rcl nal_45_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_45_6 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_45 nakx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_44 ++ STOPS BOTH) 400 nal_45_5.
Local Strategy expand [nal_45_6].
Lemma naw45_6 : AsanStartupCertNCm.NCM.warm_rcl nal_45_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_45_7 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_45 nakx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_44 ++ STOPS BOTH) 400 nal_45_6.
Local Strategy expand [nal_45_7].
Lemma naw45_7 : AsanStartupCertNCm.NCM.warm_rcl nal_45_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nafs_45 : sym_state := StartupHSRunCut.RCUT.rcut_fin ASEGS nabc_45 nakx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_44 ++ STOPS BOTH) (BF - (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat) nal_45_7.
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
Definition naen_45_0 : list kentry := AxSymExec3B.AX2B.entriesG nabc_45 (fst naxc_45_0) nagl_45 (StartupHSMach.HSM.win (s_know nafs_45) 0 48 (length (s_know nafs_45))) (StartupHSMach.HSM.win (fst (fst nasc_45)) 0 48 (length (s_know nafs_45))).
Local Strategy expand [naen_45_0].
Lemma nawe45_0 : StartupHSMach.HSM.warm_list naen_45_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_45_1 : list kentry := AxSymExec3B.AX2B.entriesG nabc_45 (fst naxc_45_0) nagl_45 (StartupHSMach.HSM.win (s_know nafs_45) 1 48 (length (s_know nafs_45))) (StartupHSMach.HSM.win (fst (fst nasc_45)) 1 48 (length (s_know nafs_45))).
Local Strategy expand [naen_45_1].
Lemma nawe45_1 : StartupHSMach.HSM.warm_list naen_45_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_45_2 : list kentry := AxSymExec3B.AX2B.entriesG nabc_45 (fst naxc_45_0) nagl_45 (StartupHSMach.HSM.win (s_know nafs_45) 2 48 (length (s_know nafs_45))) (StartupHSMach.HSM.win (fst (fst nasc_45)) 2 48 (length (s_know nafs_45))).
Local Strategy expand [naen_45_2].
Lemma nawe45_2 : StartupHSMach.HSM.warm_list naen_45_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_45_3 : list kentry := AxSymExec3B.AX2B.entriesG nabc_45 (fst naxc_45_0) nagl_45 (StartupHSMach.HSM.win (s_know nafs_45) 3 48 (length (s_know nafs_45))) (StartupHSMach.HSM.win (fst (fst nasc_45)) 3 48 (length (s_know nafs_45))).
Local Strategy expand [naen_45_3].
Lemma nawe45_3 : StartupHSMach.HSM.warm_list naen_45_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_45_4 : list kentry := AxSymExec3B.AX2B.entriesG nabc_45 (fst naxc_45_0) nagl_45 (StartupHSMach.HSM.win (s_know nafs_45) 4 48 (length (s_know nafs_45))) (StartupHSMach.HSM.win (fst (fst nasc_45)) 4 48 (length (s_know nafs_45))).
Local Strategy expand [naen_45_4].
Lemma nawe45_4 : StartupHSMach.HSM.warm_list naen_45_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_45_5 : list kentry := AxSymExec3B.AX2B.entriesG nabc_45 (fst naxc_45_0) nagl_45 (StartupHSMach.HSM.win (s_know nafs_45) 5 48 (length (s_know nafs_45))) (StartupHSMach.HSM.win (fst (fst nasc_45)) 5 48 (length (s_know nafs_45))).
Local Strategy expand [naen_45_5].
Lemma nawe45_5 : StartupHSMach.HSM.warm_list naen_45_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_45_6 : list kentry := AxSymExec3B.AX2B.entriesG nabc_45 (fst naxc_45_0) nagl_45 (StartupHSMach.HSM.win (s_know nafs_45) 6 48 (length (s_know nafs_45))) (StartupHSMach.HSM.win (fst (fst nasc_45)) 6 48 (length (s_know nafs_45))).
Local Strategy expand [naen_45_6].
Lemma nawe45_6 : StartupHSMach.HSM.warm_list naen_45_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_45_7 : list kentry := AxSymExec3B.AX2B.entriesG nabc_45 (fst naxc_45_0) nagl_45 (StartupHSMach.HSM.win (s_know nafs_45) 7 48 (length (s_know nafs_45))) (StartupHSMach.HSM.win (fst (fst nasc_45)) 7 48 (length (s_know nafs_45))).
Local Strategy expand [naen_45_7].
Lemma nawe45_7 : StartupHSMach.HSM.warm_list naen_45_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_45_8 : list kentry := AxSymExec3B.AX2B.entriesG nabc_45 (fst naxc_45_0) nagl_45 (StartupHSMach.HSM.win (s_know nafs_45) 8 48 (length (s_know nafs_45))) (StartupHSMach.HSM.win (fst (fst nasc_45)) 8 48 (length (s_know nafs_45))).
Local Strategy expand [naen_45_8].
Lemma nawe45_8 : StartupHSMach.HSM.warm_list naen_45_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_45_9 : list kentry := AxSymExec3B.AX2B.entriesG nabc_45 (fst naxc_45_0) nagl_45 (StartupHSMach.HSM.win (s_know nafs_45) 9 48 (length (s_know nafs_45))) (StartupHSMach.HSM.win (fst (fst nasc_45)) 9 48 (length (s_know nafs_45))).
Local Strategy expand [naen_45_9].
Lemma nawe45_9 : StartupHSMach.HSM.warm_list naen_45_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_45_10 : list kentry := AxSymExec3B.AX2B.entriesG nabc_45 (fst naxc_45_0) nagl_45 (StartupHSMach.HSM.win (s_know nafs_45) 10 48 (length (s_know nafs_45))) (StartupHSMach.HSM.win (fst (fst nasc_45)) 10 48 (length (s_know nafs_45))).
Local Strategy expand [naen_45_10].
Lemma nawe45_10 : StartupHSMach.HSM.warm_list naen_45_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_45_11 : list kentry := AxSymExec3B.AX2B.entriesG nabc_45 (fst naxc_45_0) nagl_45 (StartupHSMach.HSM.win (s_know nafs_45) 11 48 (length (s_know nafs_45))) (StartupHSMach.HSM.win (fst (fst nasc_45)) 11 48 (length (s_know nafs_45))).
Local Strategy expand [naen_45_11].
Lemma nawe45_11 : StartupHSMach.HSM.warm_list naen_45_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_45_12 : list kentry := AxSymExec3B.AX2B.entriesG nabc_45 (fst naxc_45_0) nagl_45 (StartupHSMach.HSM.win (s_know nafs_45) 12 48 (length (s_know nafs_45))) (StartupHSMach.HSM.win (fst (fst nasc_45)) 12 48 (length (s_know nafs_45))).
Local Strategy expand [naen_45_12].
Lemma nawe45_12 : StartupHSMach.HSM.warm_list naen_45_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_45_13 : list kentry := AxSymExec3B.AX2B.entriesG nabc_45 (fst naxc_45_0) nagl_45 (StartupHSMach.HSM.win (s_know nafs_45) 13 48 (length (s_know nafs_45))) (StartupHSMach.HSM.win (fst (fst nasc_45)) 13 48 (length (s_know nafs_45))).
Local Strategy expand [naen_45_13].
Lemma nawe45_13 : StartupHSMach.HSM.warm_list naen_45_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_45_14 : list kentry := AxSymExec3B.AX2B.entriesG nabc_45 (fst naxc_45_0) nagl_45 (StartupHSMach.HSM.win (s_know nafs_45) 14 48 (length (s_know nafs_45))) (StartupHSMach.HSM.win (fst (fst nasc_45)) 14 48 (length (s_know nafs_45))).
Local Strategy expand [naen_45_14].
Lemma nawe45_14 : StartupHSMach.HSM.warm_list naen_45_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_45_15 : list kentry := AxSymExec3B.AX2B.entriesG nabc_45 (fst naxc_45_0) nagl_45 (StartupHSMach.HSM.win (s_know nafs_45) 15 48 (length (s_know nafs_45))) (StartupHSMach.HSM.win (fst (fst nasc_45)) 15 48 (length (s_know nafs_45))).
Local Strategy expand [naen_45_15].
Lemma nawe45_15 : StartupHSMach.HSM.warm_list naen_45_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_45_16 : list kentry := AxSymExec3B.AX2B.entriesG nabc_45 (fst naxc_45_0) nagl_45 (StartupHSMach.HSM.win (s_know nafs_45) 16 48 (length (s_know nafs_45))) (StartupHSMach.HSM.win (fst (fst nasc_45)) 16 48 (length (s_know nafs_45))).
Local Strategy expand [naen_45_16].
Lemma nawe45_16 : StartupHSMach.HSM.warm_list naen_45_16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_45_17 : list kentry := AxSymExec3B.AX2B.entriesG nabc_45 (fst naxc_45_0) nagl_45 (StartupHSMach.HSM.win (s_know nafs_45) 17 48 (length (s_know nafs_45))) (StartupHSMach.HSM.win (fst (fst nasc_45)) 17 48 (length (s_know nafs_45))).
Local Strategy expand [naen_45_17].
Lemma nawe45_17 : StartupHSMach.HSM.warm_list naen_45_17 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_45_18 : list kentry := AxSymExec3B.AX2B.entriesG nabc_45 (fst naxc_45_0) nagl_45 (StartupHSMach.HSM.win (s_know nafs_45) 18 48 (length (s_know nafs_45))) (StartupHSMach.HSM.win (fst (fst nasc_45)) 18 48 (length (s_know nafs_45))).
Local Strategy expand [naen_45_18].
Lemma nawe45_18 : StartupHSMach.HSM.warm_list naen_45_18 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_45_19 : list kentry := AxSymExec3B.AX2B.entriesG nabc_45 (fst naxc_45_0) nagl_45 (StartupHSMach.HSM.win (s_know nafs_45) 19 48 (length (s_know nafs_45))) (StartupHSMach.HSM.win (fst (fst nasc_45)) 19 48 (length (s_know nafs_45))).
Local Strategy expand [naen_45_19].
Lemma nawe45_19 : StartupHSMach.HSM.warm_list naen_45_19 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_45_20 : list kentry := AxSymExec3B.AX2B.entriesG nabc_45 (fst naxc_45_0) nagl_45 (StartupHSMach.HSM.win (s_know nafs_45) 20 48 (length (s_know nafs_45))) (StartupHSMach.HSM.win (fst (fst nasc_45)) 20 48 (length (s_know nafs_45))).
Local Strategy expand [naen_45_20].
Lemma nawe45_20 : StartupHSMach.HSM.warm_list naen_45_20 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_45_21 : list kentry := AxSymExec3B.AX2B.entriesG nabc_45 (fst naxc_45_0) nagl_45 (StartupHSMach.HSM.win (s_know nafs_45) 21 48 (length (s_know nafs_45))) (StartupHSMach.HSM.win (fst (fst nasc_45)) 21 48 (length (s_know nafs_45))).
Local Strategy expand [naen_45_21].
Lemma nawe45_21 : StartupHSMach.HSM.warm_list naen_45_21 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_45_22 : list kentry := AxSymExec3B.AX2B.entriesG nabc_45 (fst naxc_45_0) nagl_45 (StartupHSMach.HSM.win (s_know nafs_45) 22 48 (length (s_know nafs_45))) (StartupHSMach.HSM.win (fst (fst nasc_45)) 22 48 (length (s_know nafs_45))).
Local Strategy expand [naen_45_22].
Lemma nawe45_22 : StartupHSMach.HSM.warm_list naen_45_22 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_45_23 : list kentry := AxSymExec3B.AX2B.entriesG nabc_45 (fst naxc_45_0) nagl_45 (StartupHSMach.HSM.win (s_know nafs_45) 23 48 (length (s_know nafs_45))) (StartupHSMach.HSM.win (fst (fst nasc_45)) 23 48 (length (s_know nafs_45))).
Local Strategy expand [naen_45_23].
Lemma nawe45_23 : StartupHSMach.HSM.warm_list naen_45_23 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_45_24 : list kentry := AxSymExec3B.AX2B.entriesG nabc_45 (fst naxc_45_0) nagl_45 (StartupHSMach.HSM.win (s_know nafs_45) 24 48 (length (s_know nafs_45))) (StartupHSMach.HSM.win (fst (fst nasc_45)) 24 48 (length (s_know nafs_45))).
Local Strategy expand [naen_45_24].
Lemma nawe45_24 : StartupHSMach.HSM.warm_list naen_45_24 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_45_25 : list kentry := AxSymExec3B.AX2B.entriesG nabc_45 (fst naxc_45_0) nagl_45 (StartupHSMach.HSM.win (s_know nafs_45) 25 48 (length (s_know nafs_45))) (StartupHSMach.HSM.win (fst (fst nasc_45)) 25 48 (length (s_know nafs_45))).
Local Strategy expand [naen_45_25].
Lemma nawe45_25 : StartupHSMach.HSM.warm_list naen_45_25 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_45_26 : list kentry := AxSymExec3B.AX2B.entriesG nabc_45 (fst naxc_45_0) nagl_45 (StartupHSMach.HSM.win (s_know nafs_45) 26 48 (length (s_know nafs_45))) (StartupHSMach.HSM.win (fst (fst nasc_45)) 26 48 (length (s_know nafs_45))).
Local Strategy expand [naen_45_26].
Lemma nawe45_26 : StartupHSMach.HSM.warm_list naen_45_26 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_45_27 : list kentry := AxSymExec3B.AX2B.entriesG nabc_45 (fst naxc_45_0) nagl_45 (StartupHSMach.HSM.win (s_know nafs_45) 27 48 (length (s_know nafs_45))) (StartupHSMach.HSM.win (fst (fst nasc_45)) 27 48 (length (s_know nafs_45))).
Local Strategy expand [naen_45_27].
Lemma nawe45_27 : StartupHSMach.HSM.warm_list naen_45_27 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_45_28 : list kentry := AxSymExec3B.AX2B.entriesG nabc_45 (fst naxc_45_0) nagl_45 (StartupHSMach.HSM.win (s_know nafs_45) 28 48 (length (s_know nafs_45))) (StartupHSMach.HSM.win (fst (fst nasc_45)) 28 48 (length (s_know nafs_45))).
Local Strategy expand [naen_45_28].
Lemma nawe45_28 : StartupHSMach.HSM.warm_list naen_45_28 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_45_29 : list kentry := AxSymExec3B.AX2B.entriesG nabc_45 (fst naxc_45_0) nagl_45 (StartupHSMach.HSM.win (s_know nafs_45) 29 48 (length (s_know nafs_45))) (StartupHSMach.HSM.win (fst (fst nasc_45)) 29 48 (length (s_know nafs_45))).
Local Strategy expand [naen_45_29].
Lemma nawe45_29 : StartupHSMach.HSM.warm_list naen_45_29 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_45_30 : list kentry := AxSymExec3B.AX2B.entriesG nabc_45 (fst naxc_45_0) nagl_45 (StartupHSMach.HSM.win (s_know nafs_45) 30 48 (length (s_know nafs_45))) (StartupHSMach.HSM.win (fst (fst nasc_45)) 30 48 (length (s_know nafs_45))).
Local Strategy expand [naen_45_30].
Lemma nawe45_30 : StartupHSMach.HSM.warm_list naen_45_30 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_45_31 : list kentry := AxSymExec3B.AX2B.entriesG nabc_45 (fst naxc_45_0) nagl_45 (StartupHSMach.HSM.win (s_know nafs_45) 31 48 (length (s_know nafs_45))) (StartupHSMach.HSM.win (fst (fst nasc_45)) 31 48 (length (s_know nafs_45))).
Local Strategy expand [naen_45_31].
Lemma nawe45_31 : StartupHSMach.HSM.warm_list naen_45_31 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_45_32 : list kentry := AxSymExec3B.AX2B.entriesG nabc_45 (fst naxc_45_0) nagl_45 (StartupHSMach.HSM.win (s_know nafs_45) 32 48 (length (s_know nafs_45))) (StartupHSMach.HSM.win (fst (fst nasc_45)) 32 48 (length (s_know nafs_45))).
Local Strategy expand [naen_45_32].
Lemma nawe45_32 : StartupHSMach.HSM.warm_list naen_45_32 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_45_33 : list kentry := AxSymExec3B.AX2B.entriesG nabc_45 (fst naxc_45_0) nagl_45 (StartupHSMach.HSM.win (s_know nafs_45) 33 48 (length (s_know nafs_45))) (StartupHSMach.HSM.win (fst (fst nasc_45)) 33 48 (length (s_know nafs_45))).
Local Strategy expand [naen_45_33].
Lemma nawe45_33 : StartupHSMach.HSM.warm_list naen_45_33 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_45_34 : list kentry := AxSymExec3B.AX2B.entriesG nabc_45 (fst naxc_45_0) nagl_45 (StartupHSMach.HSM.win (s_know nafs_45) 34 48 (length (s_know nafs_45))) (StartupHSMach.HSM.win (fst (fst nasc_45)) 34 48 (length (s_know nafs_45))).
Local Strategy expand [naen_45_34].
Lemma nawe45_34 : StartupHSMach.HSM.warm_list naen_45_34 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_45_35 : list kentry := AxSymExec3B.AX2B.entriesG nabc_45 (fst naxc_45_0) nagl_45 (StartupHSMach.HSM.win (s_know nafs_45) 35 48 (length (s_know nafs_45))) (StartupHSMach.HSM.win (fst (fst nasc_45)) 35 48 (length (s_know nafs_45))).
Local Strategy expand [naen_45_35].
Lemma nawe45_35 : StartupHSMach.HSM.warm_list naen_45_35 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_45_36 : list kentry := AxSymExec3B.AX2B.entriesG nabc_45 (fst naxc_45_0) nagl_45 (StartupHSMach.HSM.win (s_know nafs_45) 36 48 (length (s_know nafs_45))) (StartupHSMach.HSM.win (fst (fst nasc_45)) 36 48 (length (s_know nafs_45))).
Local Strategy expand [naen_45_36].
Lemma nawe45_36 : StartupHSMach.HSM.warm_list naen_45_36 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_45_37 : list kentry := AxSymExec3B.AX2B.entriesG nabc_45 (fst naxc_45_0) nagl_45 (StartupHSMach.HSM.win (s_know nafs_45) 37 48 (length (s_know nafs_45))) (StartupHSMach.HSM.win (fst (fst nasc_45)) 37 48 (length (s_know nafs_45))).
Local Strategy expand [naen_45_37].
Lemma nawe45_37 : StartupHSMach.HSM.warm_list naen_45_37 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_45_38 : list kentry := AxSymExec3B.AX2B.entriesG nabc_45 (fst naxc_45_0) nagl_45 (StartupHSMach.HSM.win (s_know nafs_45) 38 48 (length (s_know nafs_45))) (StartupHSMach.HSM.win (fst (fst nasc_45)) 38 48 (length (s_know nafs_45))).
Local Strategy expand [naen_45_38].
Lemma nawe45_38 : StartupHSMach.HSM.warm_list naen_45_38 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_45_39 : list kentry := AxSymExec3B.AX2B.entriesG nabc_45 (fst naxc_45_0) nagl_45 (StartupHSMach.HSM.win (s_know nafs_45) 39 48 (length (s_know nafs_45))) (StartupHSMach.HSM.win (fst (fst nasc_45)) 39 48 (length (s_know nafs_45))).
Local Strategy expand [naen_45_39].
Lemma nawe45_39 : StartupHSMach.HSM.warm_list naen_45_39 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_45_40 : list kentry := AxSymExec3B.AX2B.entriesG nabc_45 (fst naxc_45_0) nagl_45 (StartupHSMach.HSM.win (s_know nafs_45) 40 48 (length (s_know nafs_45))) (StartupHSMach.HSM.win (fst (fst nasc_45)) 40 48 (length (s_know nafs_45))).
Local Strategy expand [naen_45_40].
Lemma nawe45_40 : StartupHSMach.HSM.warm_list naen_45_40 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_45_41 : list kentry := AxSymExec3B.AX2B.entriesG nabc_45 (fst naxc_45_0) nagl_45 (StartupHSMach.HSM.win (s_know nafs_45) 41 48 (length (s_know nafs_45))) (StartupHSMach.HSM.win (fst (fst nasc_45)) 41 48 (length (s_know nafs_45))).
Local Strategy expand [naen_45_41].
Lemma nawe45_41 : StartupHSMach.HSM.warm_list naen_45_41 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_45_42 : list kentry := AxSymExec3B.AX2B.entriesG nabc_45 (fst naxc_45_0) nagl_45 (StartupHSMach.HSM.win (s_know nafs_45) 42 48 (length (s_know nafs_45))) (StartupHSMach.HSM.win (fst (fst nasc_45)) 42 48 (length (s_know nafs_45))).
Local Strategy expand [naen_45_42].
Lemma nawe45_42 : StartupHSMach.HSM.warm_list naen_45_42 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_45_43 : list kentry := AxSymExec3B.AX2B.entriesG nabc_45 (fst naxc_45_0) nagl_45 (StartupHSMach.HSM.win (s_know nafs_45) 43 48 (length (s_know nafs_45))) (StartupHSMach.HSM.win (fst (fst nasc_45)) 43 48 (length (s_know nafs_45))).
Local Strategy expand [naen_45_43].
Lemma nawe45_43 : StartupHSMach.HSM.warm_list naen_45_43 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_45_44 : list kentry := AxSymExec3B.AX2B.entriesG nabc_45 (fst naxc_45_0) nagl_45 (StartupHSMach.HSM.win (s_know nafs_45) 44 48 (length (s_know nafs_45))) (StartupHSMach.HSM.win (fst (fst nasc_45)) 44 48 (length (s_know nafs_45))).
Local Strategy expand [naen_45_44].
Lemma nawe45_44 : StartupHSMach.HSM.warm_list naen_45_44 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_45_45 : list kentry := AxSymExec3B.AX2B.entriesG nabc_45 (fst naxc_45_0) nagl_45 (StartupHSMach.HSM.win (s_know nafs_45) 45 48 (length (s_know nafs_45))) (StartupHSMach.HSM.win (fst (fst nasc_45)) 45 48 (length (s_know nafs_45))).
Local Strategy expand [naen_45_45].
Lemma nawe45_45 : StartupHSMach.HSM.warm_list naen_45_45 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_45_46 : list kentry := AxSymExec3B.AX2B.entriesG nabc_45 (fst naxc_45_0) nagl_45 (StartupHSMach.HSM.win (s_know nafs_45) 46 48 (length (s_know nafs_45))) (StartupHSMach.HSM.win (fst (fst nasc_45)) 46 48 (length (s_know nafs_45))).
Local Strategy expand [naen_45_46].
Lemma nawe45_46 : StartupHSMach.HSM.warm_list naen_45_46 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_45_47 : list kentry := AxSymExec3B.AX2B.entriesG nabc_45 (fst naxc_45_0) nagl_45 (StartupHSMach.HSM.win (s_know nafs_45) 47 48 (length (s_know nafs_45))) (StartupHSMach.HSM.win (fst (fst nasc_45)) 47 48 (length (s_know nafs_45))).
Local Strategy expand [naen_45_47].
Lemma nawe45_47 : StartupHSMach.HSM.warm_list naen_45_47 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_45 : list kentry := concat [naen_45_0; naen_45_1; naen_45_2; naen_45_3; naen_45_4; naen_45_5; naen_45_6; naen_45_7; naen_45_8; naen_45_9; naen_45_10; naen_45_11; naen_45_12; naen_45_13; naen_45_14; naen_45_15; naen_45_16; naen_45_17; naen_45_18; naen_45_19; naen_45_20; naen_45_21; naen_45_22; naen_45_23; naen_45_24; naen_45_25; naen_45_26; naen_45_27; naen_45_28; naen_45_29; naen_45_30; naen_45_31; naen_45_32; naen_45_33; naen_45_34; naen_45_35; naen_45_36; naen_45_37; naen_45_38; naen_45_39; naen_45_40; naen_45_41; naen_45_42; naen_45_43; naen_45_44; naen_45_45; naen_45_46; naen_45_47].
Local Strategy expand [naen_45].
Lemma naeE45 : AxSymExec3B.AX2B.entriesG nabc_45 (fst naxc_45_0) nagl_45 (s_know nafs_45) (fst (fst nasc_45)) = naen_45.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win nabc_45 (fst naxc_45_0) nagl_45 (s_know nafs_45) (fst (fst nasc_45)) 48 eq_refl). reflexivity. Qed.
Definition nast_45 : acs := StartupHSMach.HSM.cl_mk NX0 nast_44 nafs_45 (StartupHSMach.HSM.cl_kn nafs_45 nalg_45 (StartupHSMach.HSM.cl_sp nabc_45 naxc_45_0) naen_45).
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
Lemma nacc45 : StartupHSRunCut.RCUT.rcut_close NX0 nabc_45 nast_44 nafs_45 = Some nast_45.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts NX0 nabc_45 nast_44 nafs_45). rewrite nagE45. rewrite naxF45. rewrite naeF45. exact eq_refl. Qed.
Lemma nara45 : StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_45 nakx_45 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_44 ++ STOPS BOTH) (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat (StartupHSRunCut.RCUT.rcut_start nast_44) = nal_45_7.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_45_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_45_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_45_3; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_45_4; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_45_5; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_45_6; reflexivity|]. unfold nal_45_7; reflexivity. Qed.
Lemma nabk45 : StartupHSRunCut.RCUT.rcut_bc nast_44 = nabc_45.
Proof. unfold nabc_45. reflexivity. Qed.
Lemma nakk45 : StartupHSRunCut.RCUT.rcut_kx nast_44 = nakx_45.
Proof. unfold nakx_45. reflexivity. Qed.
Lemma naqr45 : naq_44 = PRun (AsanStartupCertNCm.NCM.pr_stops naq_44) (AsanStartupCertNCm.NCM.pr_k naq_44).
Proof. vm_cast_no_check (@eq_refl plan naq_44). Qed.
Lemma nafk45 : fresh_ok NX0 nast_44 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nalq45 : Nat.leb (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae45 : CK 2956 nast_44 naq_44 = CK 2955 nast_45 naq_45.
Proof. pose proof nacc45 as H0. unfold nafs_45 in H0. refine (eq_trans (f_equal (fun p => CK 2956 nast_44 p) naqr45) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2955 nast_44 (AsanStartupCertNCm.NCM.pr_stops naq_44) (AsanStartupCertNCm.NCM.pr_k naq_44) (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat nabc_45 nakx_45 nal_45_7 nast_45 nabk45 nakk45 nafk45 nalq45 nara45 H0) as H. change (AsanStartupCertNCm.NCM.pr_k naq_44) with naq_45 in H. exact H. Qed.
Definition nabc_46 := StartupHSRunCut.RCUT.rcut_bc nast_45.
Local Strategy expand [nabc_46].
Definition nakx_46 := StartupHSRunCut.RCUT.rcut_kx nast_45.
Local Strategy expand [nakx_46].
Definition nal_46_1 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_46 nakx_46 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_45 ++ STOPS BOTH) 400 (StartupHSRunCut.RCUT.rcut_start nast_45).
Local Strategy expand [nal_46_1].
Lemma naw46_1 : AsanStartupCertNCm.NCM.warm_rcl nal_46_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_46_2 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_46 nakx_46 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_45 ++ STOPS BOTH) 400 nal_46_1.
Local Strategy expand [nal_46_2].
Lemma naw46_2 : AsanStartupCertNCm.NCM.warm_rcl nal_46_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_46_3 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_46 nakx_46 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_45 ++ STOPS BOTH) 400 nal_46_2.
Local Strategy expand [nal_46_3].
Lemma naw46_3 : AsanStartupCertNCm.NCM.warm_rcl nal_46_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_46_4 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_46 nakx_46 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_45 ++ STOPS BOTH) 400 nal_46_3.
Local Strategy expand [nal_46_4].
Lemma naw46_4 : AsanStartupCertNCm.NCM.warm_rcl nal_46_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_46_5 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_46 nakx_46 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_45 ++ STOPS BOTH) 400 nal_46_4.
Local Strategy expand [nal_46_5].
Lemma naw46_5 : AsanStartupCertNCm.NCM.warm_rcl nal_46_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_46_6 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_46 nakx_46 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_45 ++ STOPS BOTH) 400 nal_46_5.
Local Strategy expand [nal_46_6].
Lemma naw46_6 : AsanStartupCertNCm.NCM.warm_rcl nal_46_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_46_7 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_46 nakx_46 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_45 ++ STOPS BOTH) 400 nal_46_6.
Local Strategy expand [nal_46_7].
Lemma naw46_7 : AsanStartupCertNCm.NCM.warm_rcl nal_46_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nafs_46 : sym_state := StartupHSRunCut.RCUT.rcut_fin ASEGS nabc_46 nakx_46 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_45 ++ STOPS BOTH) (BF - (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat) nal_46_7.
Local Strategy expand [nafs_46].
Lemma nawf46 : StartupHSMach.HSM.warm_ss nafs_46 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nalg_46 : list sentry := StartupHSMach.HSM.cl_log nafs_46.
Local Strategy expand [nalg_46].
Lemma nawg46 : StartupHSMach.HSM.warm_list nalg_46 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_46_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [naxc_46_8].
Definition naxc_46_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_46 (StartupHSMach.HSM.win nalg_46 7 8 (length nalg_46)) naxc_46_8.
Local Strategy expand [naxc_46_7].
Lemma nawx46_7 : StartupHSMach.HSM.warm_pair naxc_46_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_46_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_46 (StartupHSMach.HSM.win nalg_46 6 8 (length nalg_46)) naxc_46_7.
Local Strategy expand [naxc_46_6].
Lemma nawx46_6 : StartupHSMach.HSM.warm_pair naxc_46_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_46_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_46 (StartupHSMach.HSM.win nalg_46 5 8 (length nalg_46)) naxc_46_6.
Local Strategy expand [naxc_46_5].
Lemma nawx46_5 : StartupHSMach.HSM.warm_pair naxc_46_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_46_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_46 (StartupHSMach.HSM.win nalg_46 4 8 (length nalg_46)) naxc_46_5.
Local Strategy expand [naxc_46_4].
Lemma nawx46_4 : StartupHSMach.HSM.warm_pair naxc_46_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_46_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_46 (StartupHSMach.HSM.win nalg_46 3 8 (length nalg_46)) naxc_46_4.
Local Strategy expand [naxc_46_3].
Lemma nawx46_3 : StartupHSMach.HSM.warm_pair naxc_46_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_46_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_46 (StartupHSMach.HSM.win nalg_46 2 8 (length nalg_46)) naxc_46_3.
Local Strategy expand [naxc_46_2].
Lemma nawx46_2 : StartupHSMach.HSM.warm_pair naxc_46_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_46_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_46 (StartupHSMach.HSM.win nalg_46 1 8 (length nalg_46)) naxc_46_2.
Local Strategy expand [naxc_46_1].
Lemma nawx46_1 : StartupHSMach.HSM.warm_pair naxc_46_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_46_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_46 (StartupHSMach.HSM.win nalg_46 0 8 (length nalg_46)) naxc_46_1.
Local Strategy expand [naxc_46_0].
Lemma nawx46_0 : StartupHSMach.HSM.warm_pair naxc_46_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma naxE46 : AxSymExec3B.AX2B.mk_stxs nabc_46 nalg_46 AxSymExec3B.AX2B.nt_empty = naxc_46_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win nabc_46 nalg_46 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition nasc_46 := StartupHSMach.HSM.cl_scan nabc_46 nafs_46 naxc_46_0.
Local Strategy expand [nasc_46].
Lemma naws46 : StartupHSMach.HSM.warm_pair nasc_46 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nagl_46 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd nasc_46)) (fst naxc_46_0).
Local Strategy expand [nagl_46].
Lemma nawl46 : AsanStartupCertN2k.N2K.warm_pt nagl_46 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_46_0 : list kentry := AxSymExec3B.AX2B.entriesG nabc_46 (fst naxc_46_0) nagl_46 (StartupHSMach.HSM.win (s_know nafs_46) 0 48 (length (s_know nafs_46))) (StartupHSMach.HSM.win (fst (fst nasc_46)) 0 48 (length (s_know nafs_46))).
Local Strategy expand [naen_46_0].
Lemma nawe46_0 : StartupHSMach.HSM.warm_list naen_46_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_46_1 : list kentry := AxSymExec3B.AX2B.entriesG nabc_46 (fst naxc_46_0) nagl_46 (StartupHSMach.HSM.win (s_know nafs_46) 1 48 (length (s_know nafs_46))) (StartupHSMach.HSM.win (fst (fst nasc_46)) 1 48 (length (s_know nafs_46))).
Local Strategy expand [naen_46_1].
Lemma nawe46_1 : StartupHSMach.HSM.warm_list naen_46_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_46_2 : list kentry := AxSymExec3B.AX2B.entriesG nabc_46 (fst naxc_46_0) nagl_46 (StartupHSMach.HSM.win (s_know nafs_46) 2 48 (length (s_know nafs_46))) (StartupHSMach.HSM.win (fst (fst nasc_46)) 2 48 (length (s_know nafs_46))).
Local Strategy expand [naen_46_2].
Lemma nawe46_2 : StartupHSMach.HSM.warm_list naen_46_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_46_3 : list kentry := AxSymExec3B.AX2B.entriesG nabc_46 (fst naxc_46_0) nagl_46 (StartupHSMach.HSM.win (s_know nafs_46) 3 48 (length (s_know nafs_46))) (StartupHSMach.HSM.win (fst (fst nasc_46)) 3 48 (length (s_know nafs_46))).
Local Strategy expand [naen_46_3].
Lemma nawe46_3 : StartupHSMach.HSM.warm_list naen_46_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_46_4 : list kentry := AxSymExec3B.AX2B.entriesG nabc_46 (fst naxc_46_0) nagl_46 (StartupHSMach.HSM.win (s_know nafs_46) 4 48 (length (s_know nafs_46))) (StartupHSMach.HSM.win (fst (fst nasc_46)) 4 48 (length (s_know nafs_46))).
Local Strategy expand [naen_46_4].
Lemma nawe46_4 : StartupHSMach.HSM.warm_list naen_46_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_46_5 : list kentry := AxSymExec3B.AX2B.entriesG nabc_46 (fst naxc_46_0) nagl_46 (StartupHSMach.HSM.win (s_know nafs_46) 5 48 (length (s_know nafs_46))) (StartupHSMach.HSM.win (fst (fst nasc_46)) 5 48 (length (s_know nafs_46))).
Local Strategy expand [naen_46_5].
Lemma nawe46_5 : StartupHSMach.HSM.warm_list naen_46_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_46_6 : list kentry := AxSymExec3B.AX2B.entriesG nabc_46 (fst naxc_46_0) nagl_46 (StartupHSMach.HSM.win (s_know nafs_46) 6 48 (length (s_know nafs_46))) (StartupHSMach.HSM.win (fst (fst nasc_46)) 6 48 (length (s_know nafs_46))).
Local Strategy expand [naen_46_6].
Lemma nawe46_6 : StartupHSMach.HSM.warm_list naen_46_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_46_7 : list kentry := AxSymExec3B.AX2B.entriesG nabc_46 (fst naxc_46_0) nagl_46 (StartupHSMach.HSM.win (s_know nafs_46) 7 48 (length (s_know nafs_46))) (StartupHSMach.HSM.win (fst (fst nasc_46)) 7 48 (length (s_know nafs_46))).
Local Strategy expand [naen_46_7].
Lemma nawe46_7 : StartupHSMach.HSM.warm_list naen_46_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_46_8 : list kentry := AxSymExec3B.AX2B.entriesG nabc_46 (fst naxc_46_0) nagl_46 (StartupHSMach.HSM.win (s_know nafs_46) 8 48 (length (s_know nafs_46))) (StartupHSMach.HSM.win (fst (fst nasc_46)) 8 48 (length (s_know nafs_46))).
Local Strategy expand [naen_46_8].
Lemma nawe46_8 : StartupHSMach.HSM.warm_list naen_46_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_46_9 : list kentry := AxSymExec3B.AX2B.entriesG nabc_46 (fst naxc_46_0) nagl_46 (StartupHSMach.HSM.win (s_know nafs_46) 9 48 (length (s_know nafs_46))) (StartupHSMach.HSM.win (fst (fst nasc_46)) 9 48 (length (s_know nafs_46))).
Local Strategy expand [naen_46_9].
Lemma nawe46_9 : StartupHSMach.HSM.warm_list naen_46_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_46_10 : list kentry := AxSymExec3B.AX2B.entriesG nabc_46 (fst naxc_46_0) nagl_46 (StartupHSMach.HSM.win (s_know nafs_46) 10 48 (length (s_know nafs_46))) (StartupHSMach.HSM.win (fst (fst nasc_46)) 10 48 (length (s_know nafs_46))).
Local Strategy expand [naen_46_10].
Lemma nawe46_10 : StartupHSMach.HSM.warm_list naen_46_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_46_11 : list kentry := AxSymExec3B.AX2B.entriesG nabc_46 (fst naxc_46_0) nagl_46 (StartupHSMach.HSM.win (s_know nafs_46) 11 48 (length (s_know nafs_46))) (StartupHSMach.HSM.win (fst (fst nasc_46)) 11 48 (length (s_know nafs_46))).
Local Strategy expand [naen_46_11].
Lemma nawe46_11 : StartupHSMach.HSM.warm_list naen_46_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_46_12 : list kentry := AxSymExec3B.AX2B.entriesG nabc_46 (fst naxc_46_0) nagl_46 (StartupHSMach.HSM.win (s_know nafs_46) 12 48 (length (s_know nafs_46))) (StartupHSMach.HSM.win (fst (fst nasc_46)) 12 48 (length (s_know nafs_46))).
Local Strategy expand [naen_46_12].
Lemma nawe46_12 : StartupHSMach.HSM.warm_list naen_46_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_46_13 : list kentry := AxSymExec3B.AX2B.entriesG nabc_46 (fst naxc_46_0) nagl_46 (StartupHSMach.HSM.win (s_know nafs_46) 13 48 (length (s_know nafs_46))) (StartupHSMach.HSM.win (fst (fst nasc_46)) 13 48 (length (s_know nafs_46))).
Local Strategy expand [naen_46_13].
Lemma nawe46_13 : StartupHSMach.HSM.warm_list naen_46_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_46_14 : list kentry := AxSymExec3B.AX2B.entriesG nabc_46 (fst naxc_46_0) nagl_46 (StartupHSMach.HSM.win (s_know nafs_46) 14 48 (length (s_know nafs_46))) (StartupHSMach.HSM.win (fst (fst nasc_46)) 14 48 (length (s_know nafs_46))).
Local Strategy expand [naen_46_14].
Lemma nawe46_14 : StartupHSMach.HSM.warm_list naen_46_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_46_15 : list kentry := AxSymExec3B.AX2B.entriesG nabc_46 (fst naxc_46_0) nagl_46 (StartupHSMach.HSM.win (s_know nafs_46) 15 48 (length (s_know nafs_46))) (StartupHSMach.HSM.win (fst (fst nasc_46)) 15 48 (length (s_know nafs_46))).
Local Strategy expand [naen_46_15].
Lemma nawe46_15 : StartupHSMach.HSM.warm_list naen_46_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_46_16 : list kentry := AxSymExec3B.AX2B.entriesG nabc_46 (fst naxc_46_0) nagl_46 (StartupHSMach.HSM.win (s_know nafs_46) 16 48 (length (s_know nafs_46))) (StartupHSMach.HSM.win (fst (fst nasc_46)) 16 48 (length (s_know nafs_46))).
Local Strategy expand [naen_46_16].
Lemma nawe46_16 : StartupHSMach.HSM.warm_list naen_46_16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_46_17 : list kentry := AxSymExec3B.AX2B.entriesG nabc_46 (fst naxc_46_0) nagl_46 (StartupHSMach.HSM.win (s_know nafs_46) 17 48 (length (s_know nafs_46))) (StartupHSMach.HSM.win (fst (fst nasc_46)) 17 48 (length (s_know nafs_46))).
Local Strategy expand [naen_46_17].
Lemma nawe46_17 : StartupHSMach.HSM.warm_list naen_46_17 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_46_18 : list kentry := AxSymExec3B.AX2B.entriesG nabc_46 (fst naxc_46_0) nagl_46 (StartupHSMach.HSM.win (s_know nafs_46) 18 48 (length (s_know nafs_46))) (StartupHSMach.HSM.win (fst (fst nasc_46)) 18 48 (length (s_know nafs_46))).
Local Strategy expand [naen_46_18].
Lemma nawe46_18 : StartupHSMach.HSM.warm_list naen_46_18 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_46_19 : list kentry := AxSymExec3B.AX2B.entriesG nabc_46 (fst naxc_46_0) nagl_46 (StartupHSMach.HSM.win (s_know nafs_46) 19 48 (length (s_know nafs_46))) (StartupHSMach.HSM.win (fst (fst nasc_46)) 19 48 (length (s_know nafs_46))).
Local Strategy expand [naen_46_19].
Lemma nawe46_19 : StartupHSMach.HSM.warm_list naen_46_19 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_46_20 : list kentry := AxSymExec3B.AX2B.entriesG nabc_46 (fst naxc_46_0) nagl_46 (StartupHSMach.HSM.win (s_know nafs_46) 20 48 (length (s_know nafs_46))) (StartupHSMach.HSM.win (fst (fst nasc_46)) 20 48 (length (s_know nafs_46))).
Local Strategy expand [naen_46_20].
Lemma nawe46_20 : StartupHSMach.HSM.warm_list naen_46_20 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_46_21 : list kentry := AxSymExec3B.AX2B.entriesG nabc_46 (fst naxc_46_0) nagl_46 (StartupHSMach.HSM.win (s_know nafs_46) 21 48 (length (s_know nafs_46))) (StartupHSMach.HSM.win (fst (fst nasc_46)) 21 48 (length (s_know nafs_46))).
Local Strategy expand [naen_46_21].
Lemma nawe46_21 : StartupHSMach.HSM.warm_list naen_46_21 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_46_22 : list kentry := AxSymExec3B.AX2B.entriesG nabc_46 (fst naxc_46_0) nagl_46 (StartupHSMach.HSM.win (s_know nafs_46) 22 48 (length (s_know nafs_46))) (StartupHSMach.HSM.win (fst (fst nasc_46)) 22 48 (length (s_know nafs_46))).
Local Strategy expand [naen_46_22].
Lemma nawe46_22 : StartupHSMach.HSM.warm_list naen_46_22 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_46_23 : list kentry := AxSymExec3B.AX2B.entriesG nabc_46 (fst naxc_46_0) nagl_46 (StartupHSMach.HSM.win (s_know nafs_46) 23 48 (length (s_know nafs_46))) (StartupHSMach.HSM.win (fst (fst nasc_46)) 23 48 (length (s_know nafs_46))).
Local Strategy expand [naen_46_23].
Lemma nawe46_23 : StartupHSMach.HSM.warm_list naen_46_23 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_46_24 : list kentry := AxSymExec3B.AX2B.entriesG nabc_46 (fst naxc_46_0) nagl_46 (StartupHSMach.HSM.win (s_know nafs_46) 24 48 (length (s_know nafs_46))) (StartupHSMach.HSM.win (fst (fst nasc_46)) 24 48 (length (s_know nafs_46))).
Local Strategy expand [naen_46_24].
Lemma nawe46_24 : StartupHSMach.HSM.warm_list naen_46_24 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_46_25 : list kentry := AxSymExec3B.AX2B.entriesG nabc_46 (fst naxc_46_0) nagl_46 (StartupHSMach.HSM.win (s_know nafs_46) 25 48 (length (s_know nafs_46))) (StartupHSMach.HSM.win (fst (fst nasc_46)) 25 48 (length (s_know nafs_46))).
Local Strategy expand [naen_46_25].
Lemma nawe46_25 : StartupHSMach.HSM.warm_list naen_46_25 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_46_26 : list kentry := AxSymExec3B.AX2B.entriesG nabc_46 (fst naxc_46_0) nagl_46 (StartupHSMach.HSM.win (s_know nafs_46) 26 48 (length (s_know nafs_46))) (StartupHSMach.HSM.win (fst (fst nasc_46)) 26 48 (length (s_know nafs_46))).
Local Strategy expand [naen_46_26].
Lemma nawe46_26 : StartupHSMach.HSM.warm_list naen_46_26 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_46_27 : list kentry := AxSymExec3B.AX2B.entriesG nabc_46 (fst naxc_46_0) nagl_46 (StartupHSMach.HSM.win (s_know nafs_46) 27 48 (length (s_know nafs_46))) (StartupHSMach.HSM.win (fst (fst nasc_46)) 27 48 (length (s_know nafs_46))).
Local Strategy expand [naen_46_27].
Lemma nawe46_27 : StartupHSMach.HSM.warm_list naen_46_27 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_46_28 : list kentry := AxSymExec3B.AX2B.entriesG nabc_46 (fst naxc_46_0) nagl_46 (StartupHSMach.HSM.win (s_know nafs_46) 28 48 (length (s_know nafs_46))) (StartupHSMach.HSM.win (fst (fst nasc_46)) 28 48 (length (s_know nafs_46))).
Local Strategy expand [naen_46_28].
Lemma nawe46_28 : StartupHSMach.HSM.warm_list naen_46_28 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_46_29 : list kentry := AxSymExec3B.AX2B.entriesG nabc_46 (fst naxc_46_0) nagl_46 (StartupHSMach.HSM.win (s_know nafs_46) 29 48 (length (s_know nafs_46))) (StartupHSMach.HSM.win (fst (fst nasc_46)) 29 48 (length (s_know nafs_46))).
Local Strategy expand [naen_46_29].
Lemma nawe46_29 : StartupHSMach.HSM.warm_list naen_46_29 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_46_30 : list kentry := AxSymExec3B.AX2B.entriesG nabc_46 (fst naxc_46_0) nagl_46 (StartupHSMach.HSM.win (s_know nafs_46) 30 48 (length (s_know nafs_46))) (StartupHSMach.HSM.win (fst (fst nasc_46)) 30 48 (length (s_know nafs_46))).
Local Strategy expand [naen_46_30].
Lemma nawe46_30 : StartupHSMach.HSM.warm_list naen_46_30 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_46_31 : list kentry := AxSymExec3B.AX2B.entriesG nabc_46 (fst naxc_46_0) nagl_46 (StartupHSMach.HSM.win (s_know nafs_46) 31 48 (length (s_know nafs_46))) (StartupHSMach.HSM.win (fst (fst nasc_46)) 31 48 (length (s_know nafs_46))).
Local Strategy expand [naen_46_31].
Lemma nawe46_31 : StartupHSMach.HSM.warm_list naen_46_31 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_46_32 : list kentry := AxSymExec3B.AX2B.entriesG nabc_46 (fst naxc_46_0) nagl_46 (StartupHSMach.HSM.win (s_know nafs_46) 32 48 (length (s_know nafs_46))) (StartupHSMach.HSM.win (fst (fst nasc_46)) 32 48 (length (s_know nafs_46))).
Local Strategy expand [naen_46_32].
Lemma nawe46_32 : StartupHSMach.HSM.warm_list naen_46_32 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_46_33 : list kentry := AxSymExec3B.AX2B.entriesG nabc_46 (fst naxc_46_0) nagl_46 (StartupHSMach.HSM.win (s_know nafs_46) 33 48 (length (s_know nafs_46))) (StartupHSMach.HSM.win (fst (fst nasc_46)) 33 48 (length (s_know nafs_46))).
Local Strategy expand [naen_46_33].
Lemma nawe46_33 : StartupHSMach.HSM.warm_list naen_46_33 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_46_34 : list kentry := AxSymExec3B.AX2B.entriesG nabc_46 (fst naxc_46_0) nagl_46 (StartupHSMach.HSM.win (s_know nafs_46) 34 48 (length (s_know nafs_46))) (StartupHSMach.HSM.win (fst (fst nasc_46)) 34 48 (length (s_know nafs_46))).
Local Strategy expand [naen_46_34].
Lemma nawe46_34 : StartupHSMach.HSM.warm_list naen_46_34 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_46_35 : list kentry := AxSymExec3B.AX2B.entriesG nabc_46 (fst naxc_46_0) nagl_46 (StartupHSMach.HSM.win (s_know nafs_46) 35 48 (length (s_know nafs_46))) (StartupHSMach.HSM.win (fst (fst nasc_46)) 35 48 (length (s_know nafs_46))).
Local Strategy expand [naen_46_35].
Lemma nawe46_35 : StartupHSMach.HSM.warm_list naen_46_35 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_46_36 : list kentry := AxSymExec3B.AX2B.entriesG nabc_46 (fst naxc_46_0) nagl_46 (StartupHSMach.HSM.win (s_know nafs_46) 36 48 (length (s_know nafs_46))) (StartupHSMach.HSM.win (fst (fst nasc_46)) 36 48 (length (s_know nafs_46))).
Local Strategy expand [naen_46_36].
Lemma nawe46_36 : StartupHSMach.HSM.warm_list naen_46_36 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_46_37 : list kentry := AxSymExec3B.AX2B.entriesG nabc_46 (fst naxc_46_0) nagl_46 (StartupHSMach.HSM.win (s_know nafs_46) 37 48 (length (s_know nafs_46))) (StartupHSMach.HSM.win (fst (fst nasc_46)) 37 48 (length (s_know nafs_46))).
Local Strategy expand [naen_46_37].
Lemma nawe46_37 : StartupHSMach.HSM.warm_list naen_46_37 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_46_38 : list kentry := AxSymExec3B.AX2B.entriesG nabc_46 (fst naxc_46_0) nagl_46 (StartupHSMach.HSM.win (s_know nafs_46) 38 48 (length (s_know nafs_46))) (StartupHSMach.HSM.win (fst (fst nasc_46)) 38 48 (length (s_know nafs_46))).
Local Strategy expand [naen_46_38].
Lemma nawe46_38 : StartupHSMach.HSM.warm_list naen_46_38 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_46_39 : list kentry := AxSymExec3B.AX2B.entriesG nabc_46 (fst naxc_46_0) nagl_46 (StartupHSMach.HSM.win (s_know nafs_46) 39 48 (length (s_know nafs_46))) (StartupHSMach.HSM.win (fst (fst nasc_46)) 39 48 (length (s_know nafs_46))).
Local Strategy expand [naen_46_39].
Lemma nawe46_39 : StartupHSMach.HSM.warm_list naen_46_39 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_46_40 : list kentry := AxSymExec3B.AX2B.entriesG nabc_46 (fst naxc_46_0) nagl_46 (StartupHSMach.HSM.win (s_know nafs_46) 40 48 (length (s_know nafs_46))) (StartupHSMach.HSM.win (fst (fst nasc_46)) 40 48 (length (s_know nafs_46))).
Local Strategy expand [naen_46_40].
Lemma nawe46_40 : StartupHSMach.HSM.warm_list naen_46_40 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_46_41 : list kentry := AxSymExec3B.AX2B.entriesG nabc_46 (fst naxc_46_0) nagl_46 (StartupHSMach.HSM.win (s_know nafs_46) 41 48 (length (s_know nafs_46))) (StartupHSMach.HSM.win (fst (fst nasc_46)) 41 48 (length (s_know nafs_46))).
Local Strategy expand [naen_46_41].
Lemma nawe46_41 : StartupHSMach.HSM.warm_list naen_46_41 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_46_42 : list kentry := AxSymExec3B.AX2B.entriesG nabc_46 (fst naxc_46_0) nagl_46 (StartupHSMach.HSM.win (s_know nafs_46) 42 48 (length (s_know nafs_46))) (StartupHSMach.HSM.win (fst (fst nasc_46)) 42 48 (length (s_know nafs_46))).
Local Strategy expand [naen_46_42].
Lemma nawe46_42 : StartupHSMach.HSM.warm_list naen_46_42 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_46_43 : list kentry := AxSymExec3B.AX2B.entriesG nabc_46 (fst naxc_46_0) nagl_46 (StartupHSMach.HSM.win (s_know nafs_46) 43 48 (length (s_know nafs_46))) (StartupHSMach.HSM.win (fst (fst nasc_46)) 43 48 (length (s_know nafs_46))).
Local Strategy expand [naen_46_43].
Lemma nawe46_43 : StartupHSMach.HSM.warm_list naen_46_43 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_46_44 : list kentry := AxSymExec3B.AX2B.entriesG nabc_46 (fst naxc_46_0) nagl_46 (StartupHSMach.HSM.win (s_know nafs_46) 44 48 (length (s_know nafs_46))) (StartupHSMach.HSM.win (fst (fst nasc_46)) 44 48 (length (s_know nafs_46))).
Local Strategy expand [naen_46_44].
Lemma nawe46_44 : StartupHSMach.HSM.warm_list naen_46_44 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_46_45 : list kentry := AxSymExec3B.AX2B.entriesG nabc_46 (fst naxc_46_0) nagl_46 (StartupHSMach.HSM.win (s_know nafs_46) 45 48 (length (s_know nafs_46))) (StartupHSMach.HSM.win (fst (fst nasc_46)) 45 48 (length (s_know nafs_46))).
Local Strategy expand [naen_46_45].
Lemma nawe46_45 : StartupHSMach.HSM.warm_list naen_46_45 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_46_46 : list kentry := AxSymExec3B.AX2B.entriesG nabc_46 (fst naxc_46_0) nagl_46 (StartupHSMach.HSM.win (s_know nafs_46) 46 48 (length (s_know nafs_46))) (StartupHSMach.HSM.win (fst (fst nasc_46)) 46 48 (length (s_know nafs_46))).
Local Strategy expand [naen_46_46].
Lemma nawe46_46 : StartupHSMach.HSM.warm_list naen_46_46 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_46_47 : list kentry := AxSymExec3B.AX2B.entriesG nabc_46 (fst naxc_46_0) nagl_46 (StartupHSMach.HSM.win (s_know nafs_46) 47 48 (length (s_know nafs_46))) (StartupHSMach.HSM.win (fst (fst nasc_46)) 47 48 (length (s_know nafs_46))).
Local Strategy expand [naen_46_47].
Lemma nawe46_47 : StartupHSMach.HSM.warm_list naen_46_47 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_46 : list kentry := concat [naen_46_0; naen_46_1; naen_46_2; naen_46_3; naen_46_4; naen_46_5; naen_46_6; naen_46_7; naen_46_8; naen_46_9; naen_46_10; naen_46_11; naen_46_12; naen_46_13; naen_46_14; naen_46_15; naen_46_16; naen_46_17; naen_46_18; naen_46_19; naen_46_20; naen_46_21; naen_46_22; naen_46_23; naen_46_24; naen_46_25; naen_46_26; naen_46_27; naen_46_28; naen_46_29; naen_46_30; naen_46_31; naen_46_32; naen_46_33; naen_46_34; naen_46_35; naen_46_36; naen_46_37; naen_46_38; naen_46_39; naen_46_40; naen_46_41; naen_46_42; naen_46_43; naen_46_44; naen_46_45; naen_46_46; naen_46_47].
Local Strategy expand [naen_46].
Lemma naeE46 : AxSymExec3B.AX2B.entriesG nabc_46 (fst naxc_46_0) nagl_46 (s_know nafs_46) (fst (fst nasc_46)) = naen_46.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win nabc_46 (fst naxc_46_0) nagl_46 (s_know nafs_46) (fst (fst nasc_46)) 48 eq_refl). reflexivity. Qed.
Definition nast_46 : acs := StartupHSMach.HSM.cl_mk NX0 nast_45 nafs_46 (StartupHSMach.HSM.cl_kn nafs_46 nalg_46 (StartupHSMach.HSM.cl_sp nabc_46 naxc_46_0) naen_46).
Local Strategy expand [nast_46].
Lemma nawa46 : StartupHSMach.HSM.warm_acs nast_46 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naq_46 : plan := StartupHSMach.HSM.rest 1 naq_45.
Local Strategy expand [naq_46].
Lemma nagE46 : StartupHSMach.HSM.cl_log nafs_46 = nalg_46.
Proof. exact eq_refl. Qed.
Lemma naxF46 : StartupHSMach.HSM.cl_stx nabc_46 nalg_46 = naxc_46_0.
Proof. exact naxE46. Qed.
Lemma nasE46 : StartupHSMach.HSM.cl_scan nabc_46 nafs_46 naxc_46_0 = nasc_46.
Proof. exact eq_refl. Qed.
Lemma nalE46 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd nasc_46)) (fst naxc_46_0) = nagl_46.
Proof. exact eq_refl. Qed.
Lemma naeF46 : StartupHSMach.HSM.cl_en nabc_46 nafs_46 naxc_46_0 (StartupHSMach.HSM.cl_scan nabc_46 nafs_46 naxc_46_0) = naen_46.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite nasE46. rewrite nalE46. exact naeE46. Qed.
Lemma nacc46 : StartupHSRunCut.RCUT.rcut_close NX0 nabc_46 nast_45 nafs_46 = Some nast_46.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts NX0 nabc_46 nast_45 nafs_46). rewrite nagE46. rewrite naxF46. rewrite naeF46. exact eq_refl. Qed.
Lemma nara46 : StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_46 nakx_46 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_45 ++ STOPS BOTH) (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat (StartupHSRunCut.RCUT.rcut_start nast_45) = nal_46_7.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_46_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_46_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_46_3; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_46_4; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_46_5; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_46_6; reflexivity|]. unfold nal_46_7; reflexivity. Qed.
Lemma nabk46 : StartupHSRunCut.RCUT.rcut_bc nast_45 = nabc_46.
Proof. unfold nabc_46. reflexivity. Qed.
Lemma nakk46 : StartupHSRunCut.RCUT.rcut_kx nast_45 = nakx_46.
Proof. unfold nakx_46. reflexivity. Qed.
Lemma naqr46 : naq_45 = PRun (AsanStartupCertNCm.NCM.pr_stops naq_45) (AsanStartupCertNCm.NCM.pr_k naq_45).
Proof. vm_cast_no_check (@eq_refl plan naq_45). Qed.
Lemma nafk46 : fresh_ok NX0 nast_45 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nalq46 : Nat.leb (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae46 : CK 2955 nast_45 naq_45 = CK 2954 nast_46 naq_46.
Proof. pose proof nacc46 as H0. unfold nafs_46 in H0. refine (eq_trans (f_equal (fun p => CK 2955 nast_45 p) naqr46) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2954 nast_45 (AsanStartupCertNCm.NCM.pr_stops naq_45) (AsanStartupCertNCm.NCM.pr_k naq_45) (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat nabc_46 nakx_46 nal_46_7 nast_46 nabk46 nakk46 nafk46 nalq46 nara46 H0) as H. change (AsanStartupCertNCm.NCM.pr_k naq_45) with naq_46 in H. exact H. Qed.
Definition nabc_47 := StartupHSRunCut.RCUT.rcut_bc nast_46.
Local Strategy expand [nabc_47].
Definition nakx_47 := StartupHSRunCut.RCUT.rcut_kx nast_46.
Local Strategy expand [nakx_47].
Definition nal_47_1 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_47 nakx_47 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_46 ++ STOPS BOTH) 400 (StartupHSRunCut.RCUT.rcut_start nast_46).
Local Strategy expand [nal_47_1].
Lemma naw47_1 : AsanStartupCertNCm.NCM.warm_rcl nal_47_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_47_2 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_47 nakx_47 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_46 ++ STOPS BOTH) 400 nal_47_1.
Local Strategy expand [nal_47_2].
Lemma naw47_2 : AsanStartupCertNCm.NCM.warm_rcl nal_47_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_47_3 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_47 nakx_47 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_46 ++ STOPS BOTH) 400 nal_47_2.
Local Strategy expand [nal_47_3].
Lemma naw47_3 : AsanStartupCertNCm.NCM.warm_rcl nal_47_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_47_4 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_47 nakx_47 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_46 ++ STOPS BOTH) 400 nal_47_3.
Local Strategy expand [nal_47_4].
Lemma naw47_4 : AsanStartupCertNCm.NCM.warm_rcl nal_47_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_47_5 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_47 nakx_47 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_46 ++ STOPS BOTH) 400 nal_47_4.
Local Strategy expand [nal_47_5].
Lemma naw47_5 : AsanStartupCertNCm.NCM.warm_rcl nal_47_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_47_6 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_47 nakx_47 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_46 ++ STOPS BOTH) 400 nal_47_5.
Local Strategy expand [nal_47_6].
Lemma naw47_6 : AsanStartupCertNCm.NCM.warm_rcl nal_47_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_47_7 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_47 nakx_47 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_46 ++ STOPS BOTH) 400 nal_47_6.
Local Strategy expand [nal_47_7].
Lemma naw47_7 : AsanStartupCertNCm.NCM.warm_rcl nal_47_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nafs_47 : sym_state := StartupHSRunCut.RCUT.rcut_fin ASEGS nabc_47 nakx_47 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_46 ++ STOPS BOTH) (BF - (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat) nal_47_7.
Local Strategy expand [nafs_47].
Lemma nawf47 : StartupHSMach.HSM.warm_ss nafs_47 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nalg_47 : list sentry := StartupHSMach.HSM.cl_log nafs_47.
Local Strategy expand [nalg_47].
Lemma nawg47 : StartupHSMach.HSM.warm_list nalg_47 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_47_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [naxc_47_8].
Definition naxc_47_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_47 (StartupHSMach.HSM.win nalg_47 7 8 (length nalg_47)) naxc_47_8.
Local Strategy expand [naxc_47_7].
Lemma nawx47_7 : StartupHSMach.HSM.warm_pair naxc_47_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_47_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_47 (StartupHSMach.HSM.win nalg_47 6 8 (length nalg_47)) naxc_47_7.
Local Strategy expand [naxc_47_6].
Lemma nawx47_6 : StartupHSMach.HSM.warm_pair naxc_47_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_47_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_47 (StartupHSMach.HSM.win nalg_47 5 8 (length nalg_47)) naxc_47_6.
Local Strategy expand [naxc_47_5].
Lemma nawx47_5 : StartupHSMach.HSM.warm_pair naxc_47_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_47_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_47 (StartupHSMach.HSM.win nalg_47 4 8 (length nalg_47)) naxc_47_5.
Local Strategy expand [naxc_47_4].
Lemma nawx47_4 : StartupHSMach.HSM.warm_pair naxc_47_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_47_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_47 (StartupHSMach.HSM.win nalg_47 3 8 (length nalg_47)) naxc_47_4.
Local Strategy expand [naxc_47_3].
Lemma nawx47_3 : StartupHSMach.HSM.warm_pair naxc_47_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_47_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_47 (StartupHSMach.HSM.win nalg_47 2 8 (length nalg_47)) naxc_47_3.
Local Strategy expand [naxc_47_2].
Lemma nawx47_2 : StartupHSMach.HSM.warm_pair naxc_47_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_47_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_47 (StartupHSMach.HSM.win nalg_47 1 8 (length nalg_47)) naxc_47_2.
Local Strategy expand [naxc_47_1].
Lemma nawx47_1 : StartupHSMach.HSM.warm_pair naxc_47_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_47_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_47 (StartupHSMach.HSM.win nalg_47 0 8 (length nalg_47)) naxc_47_1.
Local Strategy expand [naxc_47_0].
Lemma nawx47_0 : StartupHSMach.HSM.warm_pair naxc_47_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma naxE47 : AxSymExec3B.AX2B.mk_stxs nabc_47 nalg_47 AxSymExec3B.AX2B.nt_empty = naxc_47_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win nabc_47 nalg_47 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition nasc_47 := StartupHSMach.HSM.cl_scan nabc_47 nafs_47 naxc_47_0.
Local Strategy expand [nasc_47].
Lemma naws47 : StartupHSMach.HSM.warm_pair nasc_47 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nagl_47 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd nasc_47)) (fst naxc_47_0).
Local Strategy expand [nagl_47].
Lemma nawl47 : AsanStartupCertN2k.N2K.warm_pt nagl_47 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_47_0 : list kentry := AxSymExec3B.AX2B.entriesG nabc_47 (fst naxc_47_0) nagl_47 (StartupHSMach.HSM.win (s_know nafs_47) 0 48 (length (s_know nafs_47))) (StartupHSMach.HSM.win (fst (fst nasc_47)) 0 48 (length (s_know nafs_47))).
Local Strategy expand [naen_47_0].
Lemma nawe47_0 : StartupHSMach.HSM.warm_list naen_47_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_47_1 : list kentry := AxSymExec3B.AX2B.entriesG nabc_47 (fst naxc_47_0) nagl_47 (StartupHSMach.HSM.win (s_know nafs_47) 1 48 (length (s_know nafs_47))) (StartupHSMach.HSM.win (fst (fst nasc_47)) 1 48 (length (s_know nafs_47))).
Local Strategy expand [naen_47_1].
Lemma nawe47_1 : StartupHSMach.HSM.warm_list naen_47_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_47_2 : list kentry := AxSymExec3B.AX2B.entriesG nabc_47 (fst naxc_47_0) nagl_47 (StartupHSMach.HSM.win (s_know nafs_47) 2 48 (length (s_know nafs_47))) (StartupHSMach.HSM.win (fst (fst nasc_47)) 2 48 (length (s_know nafs_47))).
Local Strategy expand [naen_47_2].
Lemma nawe47_2 : StartupHSMach.HSM.warm_list naen_47_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_47_3 : list kentry := AxSymExec3B.AX2B.entriesG nabc_47 (fst naxc_47_0) nagl_47 (StartupHSMach.HSM.win (s_know nafs_47) 3 48 (length (s_know nafs_47))) (StartupHSMach.HSM.win (fst (fst nasc_47)) 3 48 (length (s_know nafs_47))).
Local Strategy expand [naen_47_3].
Lemma nawe47_3 : StartupHSMach.HSM.warm_list naen_47_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_47_4 : list kentry := AxSymExec3B.AX2B.entriesG nabc_47 (fst naxc_47_0) nagl_47 (StartupHSMach.HSM.win (s_know nafs_47) 4 48 (length (s_know nafs_47))) (StartupHSMach.HSM.win (fst (fst nasc_47)) 4 48 (length (s_know nafs_47))).
Local Strategy expand [naen_47_4].
Lemma nawe47_4 : StartupHSMach.HSM.warm_list naen_47_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_47_5 : list kentry := AxSymExec3B.AX2B.entriesG nabc_47 (fst naxc_47_0) nagl_47 (StartupHSMach.HSM.win (s_know nafs_47) 5 48 (length (s_know nafs_47))) (StartupHSMach.HSM.win (fst (fst nasc_47)) 5 48 (length (s_know nafs_47))).
Local Strategy expand [naen_47_5].
Lemma nawe47_5 : StartupHSMach.HSM.warm_list naen_47_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_47_6 : list kentry := AxSymExec3B.AX2B.entriesG nabc_47 (fst naxc_47_0) nagl_47 (StartupHSMach.HSM.win (s_know nafs_47) 6 48 (length (s_know nafs_47))) (StartupHSMach.HSM.win (fst (fst nasc_47)) 6 48 (length (s_know nafs_47))).
Local Strategy expand [naen_47_6].
Lemma nawe47_6 : StartupHSMach.HSM.warm_list naen_47_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_47_7 : list kentry := AxSymExec3B.AX2B.entriesG nabc_47 (fst naxc_47_0) nagl_47 (StartupHSMach.HSM.win (s_know nafs_47) 7 48 (length (s_know nafs_47))) (StartupHSMach.HSM.win (fst (fst nasc_47)) 7 48 (length (s_know nafs_47))).
Local Strategy expand [naen_47_7].
Lemma nawe47_7 : StartupHSMach.HSM.warm_list naen_47_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_47_8 : list kentry := AxSymExec3B.AX2B.entriesG nabc_47 (fst naxc_47_0) nagl_47 (StartupHSMach.HSM.win (s_know nafs_47) 8 48 (length (s_know nafs_47))) (StartupHSMach.HSM.win (fst (fst nasc_47)) 8 48 (length (s_know nafs_47))).
Local Strategy expand [naen_47_8].
Lemma nawe47_8 : StartupHSMach.HSM.warm_list naen_47_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_47_9 : list kentry := AxSymExec3B.AX2B.entriesG nabc_47 (fst naxc_47_0) nagl_47 (StartupHSMach.HSM.win (s_know nafs_47) 9 48 (length (s_know nafs_47))) (StartupHSMach.HSM.win (fst (fst nasc_47)) 9 48 (length (s_know nafs_47))).
Local Strategy expand [naen_47_9].
Lemma nawe47_9 : StartupHSMach.HSM.warm_list naen_47_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_47_10 : list kentry := AxSymExec3B.AX2B.entriesG nabc_47 (fst naxc_47_0) nagl_47 (StartupHSMach.HSM.win (s_know nafs_47) 10 48 (length (s_know nafs_47))) (StartupHSMach.HSM.win (fst (fst nasc_47)) 10 48 (length (s_know nafs_47))).
Local Strategy expand [naen_47_10].
Lemma nawe47_10 : StartupHSMach.HSM.warm_list naen_47_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_47_11 : list kentry := AxSymExec3B.AX2B.entriesG nabc_47 (fst naxc_47_0) nagl_47 (StartupHSMach.HSM.win (s_know nafs_47) 11 48 (length (s_know nafs_47))) (StartupHSMach.HSM.win (fst (fst nasc_47)) 11 48 (length (s_know nafs_47))).
Local Strategy expand [naen_47_11].
Lemma nawe47_11 : StartupHSMach.HSM.warm_list naen_47_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_47_12 : list kentry := AxSymExec3B.AX2B.entriesG nabc_47 (fst naxc_47_0) nagl_47 (StartupHSMach.HSM.win (s_know nafs_47) 12 48 (length (s_know nafs_47))) (StartupHSMach.HSM.win (fst (fst nasc_47)) 12 48 (length (s_know nafs_47))).
Local Strategy expand [naen_47_12].
Lemma nawe47_12 : StartupHSMach.HSM.warm_list naen_47_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_47_13 : list kentry := AxSymExec3B.AX2B.entriesG nabc_47 (fst naxc_47_0) nagl_47 (StartupHSMach.HSM.win (s_know nafs_47) 13 48 (length (s_know nafs_47))) (StartupHSMach.HSM.win (fst (fst nasc_47)) 13 48 (length (s_know nafs_47))).
Local Strategy expand [naen_47_13].
Lemma nawe47_13 : StartupHSMach.HSM.warm_list naen_47_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_47_14 : list kentry := AxSymExec3B.AX2B.entriesG nabc_47 (fst naxc_47_0) nagl_47 (StartupHSMach.HSM.win (s_know nafs_47) 14 48 (length (s_know nafs_47))) (StartupHSMach.HSM.win (fst (fst nasc_47)) 14 48 (length (s_know nafs_47))).
Local Strategy expand [naen_47_14].
Lemma nawe47_14 : StartupHSMach.HSM.warm_list naen_47_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_47_15 : list kentry := AxSymExec3B.AX2B.entriesG nabc_47 (fst naxc_47_0) nagl_47 (StartupHSMach.HSM.win (s_know nafs_47) 15 48 (length (s_know nafs_47))) (StartupHSMach.HSM.win (fst (fst nasc_47)) 15 48 (length (s_know nafs_47))).
Local Strategy expand [naen_47_15].
Lemma nawe47_15 : StartupHSMach.HSM.warm_list naen_47_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_47_16 : list kentry := AxSymExec3B.AX2B.entriesG nabc_47 (fst naxc_47_0) nagl_47 (StartupHSMach.HSM.win (s_know nafs_47) 16 48 (length (s_know nafs_47))) (StartupHSMach.HSM.win (fst (fst nasc_47)) 16 48 (length (s_know nafs_47))).
Local Strategy expand [naen_47_16].
Lemma nawe47_16 : StartupHSMach.HSM.warm_list naen_47_16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_47_17 : list kentry := AxSymExec3B.AX2B.entriesG nabc_47 (fst naxc_47_0) nagl_47 (StartupHSMach.HSM.win (s_know nafs_47) 17 48 (length (s_know nafs_47))) (StartupHSMach.HSM.win (fst (fst nasc_47)) 17 48 (length (s_know nafs_47))).
Local Strategy expand [naen_47_17].
Lemma nawe47_17 : StartupHSMach.HSM.warm_list naen_47_17 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_47_18 : list kentry := AxSymExec3B.AX2B.entriesG nabc_47 (fst naxc_47_0) nagl_47 (StartupHSMach.HSM.win (s_know nafs_47) 18 48 (length (s_know nafs_47))) (StartupHSMach.HSM.win (fst (fst nasc_47)) 18 48 (length (s_know nafs_47))).
Local Strategy expand [naen_47_18].
Lemma nawe47_18 : StartupHSMach.HSM.warm_list naen_47_18 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_47_19 : list kentry := AxSymExec3B.AX2B.entriesG nabc_47 (fst naxc_47_0) nagl_47 (StartupHSMach.HSM.win (s_know nafs_47) 19 48 (length (s_know nafs_47))) (StartupHSMach.HSM.win (fst (fst nasc_47)) 19 48 (length (s_know nafs_47))).
Local Strategy expand [naen_47_19].
Lemma nawe47_19 : StartupHSMach.HSM.warm_list naen_47_19 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_47_20 : list kentry := AxSymExec3B.AX2B.entriesG nabc_47 (fst naxc_47_0) nagl_47 (StartupHSMach.HSM.win (s_know nafs_47) 20 48 (length (s_know nafs_47))) (StartupHSMach.HSM.win (fst (fst nasc_47)) 20 48 (length (s_know nafs_47))).
Local Strategy expand [naen_47_20].
Lemma nawe47_20 : StartupHSMach.HSM.warm_list naen_47_20 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_47_21 : list kentry := AxSymExec3B.AX2B.entriesG nabc_47 (fst naxc_47_0) nagl_47 (StartupHSMach.HSM.win (s_know nafs_47) 21 48 (length (s_know nafs_47))) (StartupHSMach.HSM.win (fst (fst nasc_47)) 21 48 (length (s_know nafs_47))).
Local Strategy expand [naen_47_21].
Lemma nawe47_21 : StartupHSMach.HSM.warm_list naen_47_21 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_47_22 : list kentry := AxSymExec3B.AX2B.entriesG nabc_47 (fst naxc_47_0) nagl_47 (StartupHSMach.HSM.win (s_know nafs_47) 22 48 (length (s_know nafs_47))) (StartupHSMach.HSM.win (fst (fst nasc_47)) 22 48 (length (s_know nafs_47))).
Local Strategy expand [naen_47_22].
Lemma nawe47_22 : StartupHSMach.HSM.warm_list naen_47_22 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_47_23 : list kentry := AxSymExec3B.AX2B.entriesG nabc_47 (fst naxc_47_0) nagl_47 (StartupHSMach.HSM.win (s_know nafs_47) 23 48 (length (s_know nafs_47))) (StartupHSMach.HSM.win (fst (fst nasc_47)) 23 48 (length (s_know nafs_47))).
Local Strategy expand [naen_47_23].
Lemma nawe47_23 : StartupHSMach.HSM.warm_list naen_47_23 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_47_24 : list kentry := AxSymExec3B.AX2B.entriesG nabc_47 (fst naxc_47_0) nagl_47 (StartupHSMach.HSM.win (s_know nafs_47) 24 48 (length (s_know nafs_47))) (StartupHSMach.HSM.win (fst (fst nasc_47)) 24 48 (length (s_know nafs_47))).
Local Strategy expand [naen_47_24].
Lemma nawe47_24 : StartupHSMach.HSM.warm_list naen_47_24 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_47_25 : list kentry := AxSymExec3B.AX2B.entriesG nabc_47 (fst naxc_47_0) nagl_47 (StartupHSMach.HSM.win (s_know nafs_47) 25 48 (length (s_know nafs_47))) (StartupHSMach.HSM.win (fst (fst nasc_47)) 25 48 (length (s_know nafs_47))).
Local Strategy expand [naen_47_25].
Lemma nawe47_25 : StartupHSMach.HSM.warm_list naen_47_25 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_47_26 : list kentry := AxSymExec3B.AX2B.entriesG nabc_47 (fst naxc_47_0) nagl_47 (StartupHSMach.HSM.win (s_know nafs_47) 26 48 (length (s_know nafs_47))) (StartupHSMach.HSM.win (fst (fst nasc_47)) 26 48 (length (s_know nafs_47))).
Local Strategy expand [naen_47_26].
Lemma nawe47_26 : StartupHSMach.HSM.warm_list naen_47_26 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_47_27 : list kentry := AxSymExec3B.AX2B.entriesG nabc_47 (fst naxc_47_0) nagl_47 (StartupHSMach.HSM.win (s_know nafs_47) 27 48 (length (s_know nafs_47))) (StartupHSMach.HSM.win (fst (fst nasc_47)) 27 48 (length (s_know nafs_47))).
Local Strategy expand [naen_47_27].
Lemma nawe47_27 : StartupHSMach.HSM.warm_list naen_47_27 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_47_28 : list kentry := AxSymExec3B.AX2B.entriesG nabc_47 (fst naxc_47_0) nagl_47 (StartupHSMach.HSM.win (s_know nafs_47) 28 48 (length (s_know nafs_47))) (StartupHSMach.HSM.win (fst (fst nasc_47)) 28 48 (length (s_know nafs_47))).
Local Strategy expand [naen_47_28].
Lemma nawe47_28 : StartupHSMach.HSM.warm_list naen_47_28 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_47_29 : list kentry := AxSymExec3B.AX2B.entriesG nabc_47 (fst naxc_47_0) nagl_47 (StartupHSMach.HSM.win (s_know nafs_47) 29 48 (length (s_know nafs_47))) (StartupHSMach.HSM.win (fst (fst nasc_47)) 29 48 (length (s_know nafs_47))).
Local Strategy expand [naen_47_29].
Lemma nawe47_29 : StartupHSMach.HSM.warm_list naen_47_29 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_47_30 : list kentry := AxSymExec3B.AX2B.entriesG nabc_47 (fst naxc_47_0) nagl_47 (StartupHSMach.HSM.win (s_know nafs_47) 30 48 (length (s_know nafs_47))) (StartupHSMach.HSM.win (fst (fst nasc_47)) 30 48 (length (s_know nafs_47))).
Local Strategy expand [naen_47_30].
Lemma nawe47_30 : StartupHSMach.HSM.warm_list naen_47_30 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_47_31 : list kentry := AxSymExec3B.AX2B.entriesG nabc_47 (fst naxc_47_0) nagl_47 (StartupHSMach.HSM.win (s_know nafs_47) 31 48 (length (s_know nafs_47))) (StartupHSMach.HSM.win (fst (fst nasc_47)) 31 48 (length (s_know nafs_47))).
Local Strategy expand [naen_47_31].
Lemma nawe47_31 : StartupHSMach.HSM.warm_list naen_47_31 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_47_32 : list kentry := AxSymExec3B.AX2B.entriesG nabc_47 (fst naxc_47_0) nagl_47 (StartupHSMach.HSM.win (s_know nafs_47) 32 48 (length (s_know nafs_47))) (StartupHSMach.HSM.win (fst (fst nasc_47)) 32 48 (length (s_know nafs_47))).
Local Strategy expand [naen_47_32].
Lemma nawe47_32 : StartupHSMach.HSM.warm_list naen_47_32 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_47_33 : list kentry := AxSymExec3B.AX2B.entriesG nabc_47 (fst naxc_47_0) nagl_47 (StartupHSMach.HSM.win (s_know nafs_47) 33 48 (length (s_know nafs_47))) (StartupHSMach.HSM.win (fst (fst nasc_47)) 33 48 (length (s_know nafs_47))).
Local Strategy expand [naen_47_33].
Lemma nawe47_33 : StartupHSMach.HSM.warm_list naen_47_33 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_47_34 : list kentry := AxSymExec3B.AX2B.entriesG nabc_47 (fst naxc_47_0) nagl_47 (StartupHSMach.HSM.win (s_know nafs_47) 34 48 (length (s_know nafs_47))) (StartupHSMach.HSM.win (fst (fst nasc_47)) 34 48 (length (s_know nafs_47))).
Local Strategy expand [naen_47_34].
Lemma nawe47_34 : StartupHSMach.HSM.warm_list naen_47_34 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_47_35 : list kentry := AxSymExec3B.AX2B.entriesG nabc_47 (fst naxc_47_0) nagl_47 (StartupHSMach.HSM.win (s_know nafs_47) 35 48 (length (s_know nafs_47))) (StartupHSMach.HSM.win (fst (fst nasc_47)) 35 48 (length (s_know nafs_47))).
Local Strategy expand [naen_47_35].
Lemma nawe47_35 : StartupHSMach.HSM.warm_list naen_47_35 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_47_36 : list kentry := AxSymExec3B.AX2B.entriesG nabc_47 (fst naxc_47_0) nagl_47 (StartupHSMach.HSM.win (s_know nafs_47) 36 48 (length (s_know nafs_47))) (StartupHSMach.HSM.win (fst (fst nasc_47)) 36 48 (length (s_know nafs_47))).
Local Strategy expand [naen_47_36].
Lemma nawe47_36 : StartupHSMach.HSM.warm_list naen_47_36 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_47_37 : list kentry := AxSymExec3B.AX2B.entriesG nabc_47 (fst naxc_47_0) nagl_47 (StartupHSMach.HSM.win (s_know nafs_47) 37 48 (length (s_know nafs_47))) (StartupHSMach.HSM.win (fst (fst nasc_47)) 37 48 (length (s_know nafs_47))).
Local Strategy expand [naen_47_37].
Lemma nawe47_37 : StartupHSMach.HSM.warm_list naen_47_37 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_47_38 : list kentry := AxSymExec3B.AX2B.entriesG nabc_47 (fst naxc_47_0) nagl_47 (StartupHSMach.HSM.win (s_know nafs_47) 38 48 (length (s_know nafs_47))) (StartupHSMach.HSM.win (fst (fst nasc_47)) 38 48 (length (s_know nafs_47))).
Local Strategy expand [naen_47_38].
Lemma nawe47_38 : StartupHSMach.HSM.warm_list naen_47_38 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_47_39 : list kentry := AxSymExec3B.AX2B.entriesG nabc_47 (fst naxc_47_0) nagl_47 (StartupHSMach.HSM.win (s_know nafs_47) 39 48 (length (s_know nafs_47))) (StartupHSMach.HSM.win (fst (fst nasc_47)) 39 48 (length (s_know nafs_47))).
Local Strategy expand [naen_47_39].
Lemma nawe47_39 : StartupHSMach.HSM.warm_list naen_47_39 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_47_40 : list kentry := AxSymExec3B.AX2B.entriesG nabc_47 (fst naxc_47_0) nagl_47 (StartupHSMach.HSM.win (s_know nafs_47) 40 48 (length (s_know nafs_47))) (StartupHSMach.HSM.win (fst (fst nasc_47)) 40 48 (length (s_know nafs_47))).
Local Strategy expand [naen_47_40].
Lemma nawe47_40 : StartupHSMach.HSM.warm_list naen_47_40 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_47_41 : list kentry := AxSymExec3B.AX2B.entriesG nabc_47 (fst naxc_47_0) nagl_47 (StartupHSMach.HSM.win (s_know nafs_47) 41 48 (length (s_know nafs_47))) (StartupHSMach.HSM.win (fst (fst nasc_47)) 41 48 (length (s_know nafs_47))).
Local Strategy expand [naen_47_41].
Lemma nawe47_41 : StartupHSMach.HSM.warm_list naen_47_41 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_47_42 : list kentry := AxSymExec3B.AX2B.entriesG nabc_47 (fst naxc_47_0) nagl_47 (StartupHSMach.HSM.win (s_know nafs_47) 42 48 (length (s_know nafs_47))) (StartupHSMach.HSM.win (fst (fst nasc_47)) 42 48 (length (s_know nafs_47))).
Local Strategy expand [naen_47_42].
Lemma nawe47_42 : StartupHSMach.HSM.warm_list naen_47_42 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_47_43 : list kentry := AxSymExec3B.AX2B.entriesG nabc_47 (fst naxc_47_0) nagl_47 (StartupHSMach.HSM.win (s_know nafs_47) 43 48 (length (s_know nafs_47))) (StartupHSMach.HSM.win (fst (fst nasc_47)) 43 48 (length (s_know nafs_47))).
Local Strategy expand [naen_47_43].
Lemma nawe47_43 : StartupHSMach.HSM.warm_list naen_47_43 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_47_44 : list kentry := AxSymExec3B.AX2B.entriesG nabc_47 (fst naxc_47_0) nagl_47 (StartupHSMach.HSM.win (s_know nafs_47) 44 48 (length (s_know nafs_47))) (StartupHSMach.HSM.win (fst (fst nasc_47)) 44 48 (length (s_know nafs_47))).
Local Strategy expand [naen_47_44].
Lemma nawe47_44 : StartupHSMach.HSM.warm_list naen_47_44 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_47_45 : list kentry := AxSymExec3B.AX2B.entriesG nabc_47 (fst naxc_47_0) nagl_47 (StartupHSMach.HSM.win (s_know nafs_47) 45 48 (length (s_know nafs_47))) (StartupHSMach.HSM.win (fst (fst nasc_47)) 45 48 (length (s_know nafs_47))).
Local Strategy expand [naen_47_45].
Lemma nawe47_45 : StartupHSMach.HSM.warm_list naen_47_45 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_47_46 : list kentry := AxSymExec3B.AX2B.entriesG nabc_47 (fst naxc_47_0) nagl_47 (StartupHSMach.HSM.win (s_know nafs_47) 46 48 (length (s_know nafs_47))) (StartupHSMach.HSM.win (fst (fst nasc_47)) 46 48 (length (s_know nafs_47))).
Local Strategy expand [naen_47_46].
Lemma nawe47_46 : StartupHSMach.HSM.warm_list naen_47_46 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_47_47 : list kentry := AxSymExec3B.AX2B.entriesG nabc_47 (fst naxc_47_0) nagl_47 (StartupHSMach.HSM.win (s_know nafs_47) 47 48 (length (s_know nafs_47))) (StartupHSMach.HSM.win (fst (fst nasc_47)) 47 48 (length (s_know nafs_47))).
Local Strategy expand [naen_47_47].
Lemma nawe47_47 : StartupHSMach.HSM.warm_list naen_47_47 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_47 : list kentry := concat [naen_47_0; naen_47_1; naen_47_2; naen_47_3; naen_47_4; naen_47_5; naen_47_6; naen_47_7; naen_47_8; naen_47_9; naen_47_10; naen_47_11; naen_47_12; naen_47_13; naen_47_14; naen_47_15; naen_47_16; naen_47_17; naen_47_18; naen_47_19; naen_47_20; naen_47_21; naen_47_22; naen_47_23; naen_47_24; naen_47_25; naen_47_26; naen_47_27; naen_47_28; naen_47_29; naen_47_30; naen_47_31; naen_47_32; naen_47_33; naen_47_34; naen_47_35; naen_47_36; naen_47_37; naen_47_38; naen_47_39; naen_47_40; naen_47_41; naen_47_42; naen_47_43; naen_47_44; naen_47_45; naen_47_46; naen_47_47].
Local Strategy expand [naen_47].
Lemma naeE47 : AxSymExec3B.AX2B.entriesG nabc_47 (fst naxc_47_0) nagl_47 (s_know nafs_47) (fst (fst nasc_47)) = naen_47.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win nabc_47 (fst naxc_47_0) nagl_47 (s_know nafs_47) (fst (fst nasc_47)) 48 eq_refl). reflexivity. Qed.
Definition nast_47 : acs := StartupHSMach.HSM.cl_mk NX0 nast_46 nafs_47 (StartupHSMach.HSM.cl_kn nafs_47 nalg_47 (StartupHSMach.HSM.cl_sp nabc_47 naxc_47_0) naen_47).
Local Strategy expand [nast_47].
Lemma nawa47 : StartupHSMach.HSM.warm_acs nast_47 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naq_47 : plan := StartupHSMach.HSM.rest 1 naq_46.
Local Strategy expand [naq_47].
Lemma nagE47 : StartupHSMach.HSM.cl_log nafs_47 = nalg_47.
Proof. exact eq_refl. Qed.
Lemma naxF47 : StartupHSMach.HSM.cl_stx nabc_47 nalg_47 = naxc_47_0.
Proof. exact naxE47. Qed.
Lemma nasE47 : StartupHSMach.HSM.cl_scan nabc_47 nafs_47 naxc_47_0 = nasc_47.
Proof. exact eq_refl. Qed.
Lemma nalE47 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd nasc_47)) (fst naxc_47_0) = nagl_47.
Proof. exact eq_refl. Qed.
Lemma naeF47 : StartupHSMach.HSM.cl_en nabc_47 nafs_47 naxc_47_0 (StartupHSMach.HSM.cl_scan nabc_47 nafs_47 naxc_47_0) = naen_47.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite nasE47. rewrite nalE47. exact naeE47. Qed.
Lemma nacc47 : StartupHSRunCut.RCUT.rcut_close NX0 nabc_47 nast_46 nafs_47 = Some nast_47.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts NX0 nabc_47 nast_46 nafs_47). rewrite nagE47. rewrite naxF47. rewrite naeF47. exact eq_refl. Qed.
Lemma nara47 : StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_47 nakx_47 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_46 ++ STOPS BOTH) (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat (StartupHSRunCut.RCUT.rcut_start nast_46) = nal_47_7.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_47_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_47_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_47_3; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_47_4; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_47_5; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_47_6; reflexivity|]. unfold nal_47_7; reflexivity. Qed.
Lemma nabk47 : StartupHSRunCut.RCUT.rcut_bc nast_46 = nabc_47.
Proof. unfold nabc_47. reflexivity. Qed.
Lemma nakk47 : StartupHSRunCut.RCUT.rcut_kx nast_46 = nakx_47.
Proof. unfold nakx_47. reflexivity. Qed.
Lemma naqr47 : naq_46 = PRun (AsanStartupCertNCm.NCM.pr_stops naq_46) (AsanStartupCertNCm.NCM.pr_k naq_46).
Proof. vm_cast_no_check (@eq_refl plan naq_46). Qed.
Lemma nafk47 : fresh_ok NX0 nast_46 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nalq47 : Nat.leb (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae47 : CK 2954 nast_46 naq_46 = CK 2953 nast_47 naq_47.
Proof. pose proof nacc47 as H0. unfold nafs_47 in H0. refine (eq_trans (f_equal (fun p => CK 2954 nast_46 p) naqr47) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2953 nast_46 (AsanStartupCertNCm.NCM.pr_stops naq_46) (AsanStartupCertNCm.NCM.pr_k naq_46) (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat nabc_47 nakx_47 nal_47_7 nast_47 nabk47 nakk47 nafk47 nalq47 nara47 H0) as H. change (AsanStartupCertNCm.NCM.pr_k naq_46) with naq_47 in H. exact H. Qed.
Definition nabc_48 := StartupHSRunCut.RCUT.rcut_bc nast_47.
Local Strategy expand [nabc_48].
Definition nakx_48 := StartupHSRunCut.RCUT.rcut_kx nast_47.
Local Strategy expand [nakx_48].
Definition nal_48_1 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_48 nakx_48 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_47 ++ STOPS BOTH) 400 (StartupHSRunCut.RCUT.rcut_start nast_47).
Local Strategy expand [nal_48_1].
Lemma naw48_1 : AsanStartupCertNCm.NCM.warm_rcl nal_48_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_48_2 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_48 nakx_48 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_47 ++ STOPS BOTH) 400 nal_48_1.
Local Strategy expand [nal_48_2].
Lemma naw48_2 : AsanStartupCertNCm.NCM.warm_rcl nal_48_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_48_3 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_48 nakx_48 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_47 ++ STOPS BOTH) 400 nal_48_2.
Local Strategy expand [nal_48_3].
Lemma naw48_3 : AsanStartupCertNCm.NCM.warm_rcl nal_48_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_48_4 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_48 nakx_48 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_47 ++ STOPS BOTH) 400 nal_48_3.
Local Strategy expand [nal_48_4].
Lemma naw48_4 : AsanStartupCertNCm.NCM.warm_rcl nal_48_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_48_5 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_48 nakx_48 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_47 ++ STOPS BOTH) 400 nal_48_4.
Local Strategy expand [nal_48_5].
Lemma naw48_5 : AsanStartupCertNCm.NCM.warm_rcl nal_48_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_48_6 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_48 nakx_48 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_47 ++ STOPS BOTH) 400 nal_48_5.
Local Strategy expand [nal_48_6].
Lemma naw48_6 : AsanStartupCertNCm.NCM.warm_rcl nal_48_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_48_7 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_48 nakx_48 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_47 ++ STOPS BOTH) 400 nal_48_6.
Local Strategy expand [nal_48_7].
Lemma naw48_7 : AsanStartupCertNCm.NCM.warm_rcl nal_48_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nafs_48 : sym_state := StartupHSRunCut.RCUT.rcut_fin ASEGS nabc_48 nakx_48 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_47 ++ STOPS BOTH) (BF - (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat) nal_48_7.
Local Strategy expand [nafs_48].
Lemma nawf48 : StartupHSMach.HSM.warm_ss nafs_48 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nalg_48 : list sentry := StartupHSMach.HSM.cl_log nafs_48.
Local Strategy expand [nalg_48].
Lemma nawg48 : StartupHSMach.HSM.warm_list nalg_48 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_48_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [naxc_48_8].
Definition naxc_48_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_48 (StartupHSMach.HSM.win nalg_48 7 8 (length nalg_48)) naxc_48_8.
Local Strategy expand [naxc_48_7].
Lemma nawx48_7 : StartupHSMach.HSM.warm_pair naxc_48_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_48_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_48 (StartupHSMach.HSM.win nalg_48 6 8 (length nalg_48)) naxc_48_7.
Local Strategy expand [naxc_48_6].
Lemma nawx48_6 : StartupHSMach.HSM.warm_pair naxc_48_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_48_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_48 (StartupHSMach.HSM.win nalg_48 5 8 (length nalg_48)) naxc_48_6.
Local Strategy expand [naxc_48_5].
Lemma nawx48_5 : StartupHSMach.HSM.warm_pair naxc_48_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_48_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_48 (StartupHSMach.HSM.win nalg_48 4 8 (length nalg_48)) naxc_48_5.
Local Strategy expand [naxc_48_4].
Lemma nawx48_4 : StartupHSMach.HSM.warm_pair naxc_48_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_48_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_48 (StartupHSMach.HSM.win nalg_48 3 8 (length nalg_48)) naxc_48_4.
Local Strategy expand [naxc_48_3].
Lemma nawx48_3 : StartupHSMach.HSM.warm_pair naxc_48_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_48_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_48 (StartupHSMach.HSM.win nalg_48 2 8 (length nalg_48)) naxc_48_3.
Local Strategy expand [naxc_48_2].
Lemma nawx48_2 : StartupHSMach.HSM.warm_pair naxc_48_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_48_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_48 (StartupHSMach.HSM.win nalg_48 1 8 (length nalg_48)) naxc_48_2.
Local Strategy expand [naxc_48_1].
Lemma nawx48_1 : StartupHSMach.HSM.warm_pair naxc_48_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_48_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_48 (StartupHSMach.HSM.win nalg_48 0 8 (length nalg_48)) naxc_48_1.
Local Strategy expand [naxc_48_0].
Lemma nawx48_0 : StartupHSMach.HSM.warm_pair naxc_48_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma naxE48 : AxSymExec3B.AX2B.mk_stxs nabc_48 nalg_48 AxSymExec3B.AX2B.nt_empty = naxc_48_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win nabc_48 nalg_48 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition nasc_48 := StartupHSMach.HSM.cl_scan nabc_48 nafs_48 naxc_48_0.
Local Strategy expand [nasc_48].
Lemma naws48 : StartupHSMach.HSM.warm_pair nasc_48 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nagl_48 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd nasc_48)) (fst naxc_48_0).
Local Strategy expand [nagl_48].
Lemma nawl48 : AsanStartupCertN2k.N2K.warm_pt nagl_48 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_48_0 : list kentry := AxSymExec3B.AX2B.entriesG nabc_48 (fst naxc_48_0) nagl_48 (StartupHSMach.HSM.win (s_know nafs_48) 0 48 (length (s_know nafs_48))) (StartupHSMach.HSM.win (fst (fst nasc_48)) 0 48 (length (s_know nafs_48))).
Local Strategy expand [naen_48_0].
Lemma nawe48_0 : StartupHSMach.HSM.warm_list naen_48_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_48_1 : list kentry := AxSymExec3B.AX2B.entriesG nabc_48 (fst naxc_48_0) nagl_48 (StartupHSMach.HSM.win (s_know nafs_48) 1 48 (length (s_know nafs_48))) (StartupHSMach.HSM.win (fst (fst nasc_48)) 1 48 (length (s_know nafs_48))).
Local Strategy expand [naen_48_1].
Lemma nawe48_1 : StartupHSMach.HSM.warm_list naen_48_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_48_2 : list kentry := AxSymExec3B.AX2B.entriesG nabc_48 (fst naxc_48_0) nagl_48 (StartupHSMach.HSM.win (s_know nafs_48) 2 48 (length (s_know nafs_48))) (StartupHSMach.HSM.win (fst (fst nasc_48)) 2 48 (length (s_know nafs_48))).
Local Strategy expand [naen_48_2].
Lemma nawe48_2 : StartupHSMach.HSM.warm_list naen_48_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_48_3 : list kentry := AxSymExec3B.AX2B.entriesG nabc_48 (fst naxc_48_0) nagl_48 (StartupHSMach.HSM.win (s_know nafs_48) 3 48 (length (s_know nafs_48))) (StartupHSMach.HSM.win (fst (fst nasc_48)) 3 48 (length (s_know nafs_48))).
Local Strategy expand [naen_48_3].
Lemma nawe48_3 : StartupHSMach.HSM.warm_list naen_48_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_48_4 : list kentry := AxSymExec3B.AX2B.entriesG nabc_48 (fst naxc_48_0) nagl_48 (StartupHSMach.HSM.win (s_know nafs_48) 4 48 (length (s_know nafs_48))) (StartupHSMach.HSM.win (fst (fst nasc_48)) 4 48 (length (s_know nafs_48))).
Local Strategy expand [naen_48_4].
Lemma nawe48_4 : StartupHSMach.HSM.warm_list naen_48_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_48_5 : list kentry := AxSymExec3B.AX2B.entriesG nabc_48 (fst naxc_48_0) nagl_48 (StartupHSMach.HSM.win (s_know nafs_48) 5 48 (length (s_know nafs_48))) (StartupHSMach.HSM.win (fst (fst nasc_48)) 5 48 (length (s_know nafs_48))).
Local Strategy expand [naen_48_5].
Lemma nawe48_5 : StartupHSMach.HSM.warm_list naen_48_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_48_6 : list kentry := AxSymExec3B.AX2B.entriesG nabc_48 (fst naxc_48_0) nagl_48 (StartupHSMach.HSM.win (s_know nafs_48) 6 48 (length (s_know nafs_48))) (StartupHSMach.HSM.win (fst (fst nasc_48)) 6 48 (length (s_know nafs_48))).
Local Strategy expand [naen_48_6].
Lemma nawe48_6 : StartupHSMach.HSM.warm_list naen_48_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_48_7 : list kentry := AxSymExec3B.AX2B.entriesG nabc_48 (fst naxc_48_0) nagl_48 (StartupHSMach.HSM.win (s_know nafs_48) 7 48 (length (s_know nafs_48))) (StartupHSMach.HSM.win (fst (fst nasc_48)) 7 48 (length (s_know nafs_48))).
Local Strategy expand [naen_48_7].
Lemma nawe48_7 : StartupHSMach.HSM.warm_list naen_48_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_48_8 : list kentry := AxSymExec3B.AX2B.entriesG nabc_48 (fst naxc_48_0) nagl_48 (StartupHSMach.HSM.win (s_know nafs_48) 8 48 (length (s_know nafs_48))) (StartupHSMach.HSM.win (fst (fst nasc_48)) 8 48 (length (s_know nafs_48))).
Local Strategy expand [naen_48_8].
Lemma nawe48_8 : StartupHSMach.HSM.warm_list naen_48_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_48_9 : list kentry := AxSymExec3B.AX2B.entriesG nabc_48 (fst naxc_48_0) nagl_48 (StartupHSMach.HSM.win (s_know nafs_48) 9 48 (length (s_know nafs_48))) (StartupHSMach.HSM.win (fst (fst nasc_48)) 9 48 (length (s_know nafs_48))).
Local Strategy expand [naen_48_9].
Lemma nawe48_9 : StartupHSMach.HSM.warm_list naen_48_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_48_10 : list kentry := AxSymExec3B.AX2B.entriesG nabc_48 (fst naxc_48_0) nagl_48 (StartupHSMach.HSM.win (s_know nafs_48) 10 48 (length (s_know nafs_48))) (StartupHSMach.HSM.win (fst (fst nasc_48)) 10 48 (length (s_know nafs_48))).
Local Strategy expand [naen_48_10].
Lemma nawe48_10 : StartupHSMach.HSM.warm_list naen_48_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_48_11 : list kentry := AxSymExec3B.AX2B.entriesG nabc_48 (fst naxc_48_0) nagl_48 (StartupHSMach.HSM.win (s_know nafs_48) 11 48 (length (s_know nafs_48))) (StartupHSMach.HSM.win (fst (fst nasc_48)) 11 48 (length (s_know nafs_48))).
Local Strategy expand [naen_48_11].
Lemma nawe48_11 : StartupHSMach.HSM.warm_list naen_48_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_48_12 : list kentry := AxSymExec3B.AX2B.entriesG nabc_48 (fst naxc_48_0) nagl_48 (StartupHSMach.HSM.win (s_know nafs_48) 12 48 (length (s_know nafs_48))) (StartupHSMach.HSM.win (fst (fst nasc_48)) 12 48 (length (s_know nafs_48))).
Local Strategy expand [naen_48_12].
Lemma nawe48_12 : StartupHSMach.HSM.warm_list naen_48_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_48_13 : list kentry := AxSymExec3B.AX2B.entriesG nabc_48 (fst naxc_48_0) nagl_48 (StartupHSMach.HSM.win (s_know nafs_48) 13 48 (length (s_know nafs_48))) (StartupHSMach.HSM.win (fst (fst nasc_48)) 13 48 (length (s_know nafs_48))).
Local Strategy expand [naen_48_13].
Lemma nawe48_13 : StartupHSMach.HSM.warm_list naen_48_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_48_14 : list kentry := AxSymExec3B.AX2B.entriesG nabc_48 (fst naxc_48_0) nagl_48 (StartupHSMach.HSM.win (s_know nafs_48) 14 48 (length (s_know nafs_48))) (StartupHSMach.HSM.win (fst (fst nasc_48)) 14 48 (length (s_know nafs_48))).
Local Strategy expand [naen_48_14].
Lemma nawe48_14 : StartupHSMach.HSM.warm_list naen_48_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_48_15 : list kentry := AxSymExec3B.AX2B.entriesG nabc_48 (fst naxc_48_0) nagl_48 (StartupHSMach.HSM.win (s_know nafs_48) 15 48 (length (s_know nafs_48))) (StartupHSMach.HSM.win (fst (fst nasc_48)) 15 48 (length (s_know nafs_48))).
Local Strategy expand [naen_48_15].
Lemma nawe48_15 : StartupHSMach.HSM.warm_list naen_48_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_48_16 : list kentry := AxSymExec3B.AX2B.entriesG nabc_48 (fst naxc_48_0) nagl_48 (StartupHSMach.HSM.win (s_know nafs_48) 16 48 (length (s_know nafs_48))) (StartupHSMach.HSM.win (fst (fst nasc_48)) 16 48 (length (s_know nafs_48))).
Local Strategy expand [naen_48_16].
Lemma nawe48_16 : StartupHSMach.HSM.warm_list naen_48_16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_48_17 : list kentry := AxSymExec3B.AX2B.entriesG nabc_48 (fst naxc_48_0) nagl_48 (StartupHSMach.HSM.win (s_know nafs_48) 17 48 (length (s_know nafs_48))) (StartupHSMach.HSM.win (fst (fst nasc_48)) 17 48 (length (s_know nafs_48))).
Local Strategy expand [naen_48_17].
Lemma nawe48_17 : StartupHSMach.HSM.warm_list naen_48_17 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_48_18 : list kentry := AxSymExec3B.AX2B.entriesG nabc_48 (fst naxc_48_0) nagl_48 (StartupHSMach.HSM.win (s_know nafs_48) 18 48 (length (s_know nafs_48))) (StartupHSMach.HSM.win (fst (fst nasc_48)) 18 48 (length (s_know nafs_48))).
Local Strategy expand [naen_48_18].
Lemma nawe48_18 : StartupHSMach.HSM.warm_list naen_48_18 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_48_19 : list kentry := AxSymExec3B.AX2B.entriesG nabc_48 (fst naxc_48_0) nagl_48 (StartupHSMach.HSM.win (s_know nafs_48) 19 48 (length (s_know nafs_48))) (StartupHSMach.HSM.win (fst (fst nasc_48)) 19 48 (length (s_know nafs_48))).
Local Strategy expand [naen_48_19].
Lemma nawe48_19 : StartupHSMach.HSM.warm_list naen_48_19 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_48_20 : list kentry := AxSymExec3B.AX2B.entriesG nabc_48 (fst naxc_48_0) nagl_48 (StartupHSMach.HSM.win (s_know nafs_48) 20 48 (length (s_know nafs_48))) (StartupHSMach.HSM.win (fst (fst nasc_48)) 20 48 (length (s_know nafs_48))).
Local Strategy expand [naen_48_20].
Lemma nawe48_20 : StartupHSMach.HSM.warm_list naen_48_20 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_48_21 : list kentry := AxSymExec3B.AX2B.entriesG nabc_48 (fst naxc_48_0) nagl_48 (StartupHSMach.HSM.win (s_know nafs_48) 21 48 (length (s_know nafs_48))) (StartupHSMach.HSM.win (fst (fst nasc_48)) 21 48 (length (s_know nafs_48))).
Local Strategy expand [naen_48_21].
Lemma nawe48_21 : StartupHSMach.HSM.warm_list naen_48_21 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_48_22 : list kentry := AxSymExec3B.AX2B.entriesG nabc_48 (fst naxc_48_0) nagl_48 (StartupHSMach.HSM.win (s_know nafs_48) 22 48 (length (s_know nafs_48))) (StartupHSMach.HSM.win (fst (fst nasc_48)) 22 48 (length (s_know nafs_48))).
Local Strategy expand [naen_48_22].
Lemma nawe48_22 : StartupHSMach.HSM.warm_list naen_48_22 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_48_23 : list kentry := AxSymExec3B.AX2B.entriesG nabc_48 (fst naxc_48_0) nagl_48 (StartupHSMach.HSM.win (s_know nafs_48) 23 48 (length (s_know nafs_48))) (StartupHSMach.HSM.win (fst (fst nasc_48)) 23 48 (length (s_know nafs_48))).
Local Strategy expand [naen_48_23].
Lemma nawe48_23 : StartupHSMach.HSM.warm_list naen_48_23 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_48_24 : list kentry := AxSymExec3B.AX2B.entriesG nabc_48 (fst naxc_48_0) nagl_48 (StartupHSMach.HSM.win (s_know nafs_48) 24 48 (length (s_know nafs_48))) (StartupHSMach.HSM.win (fst (fst nasc_48)) 24 48 (length (s_know nafs_48))).
Local Strategy expand [naen_48_24].
Lemma nawe48_24 : StartupHSMach.HSM.warm_list naen_48_24 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_48_25 : list kentry := AxSymExec3B.AX2B.entriesG nabc_48 (fst naxc_48_0) nagl_48 (StartupHSMach.HSM.win (s_know nafs_48) 25 48 (length (s_know nafs_48))) (StartupHSMach.HSM.win (fst (fst nasc_48)) 25 48 (length (s_know nafs_48))).
Local Strategy expand [naen_48_25].
Lemma nawe48_25 : StartupHSMach.HSM.warm_list naen_48_25 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_48_26 : list kentry := AxSymExec3B.AX2B.entriesG nabc_48 (fst naxc_48_0) nagl_48 (StartupHSMach.HSM.win (s_know nafs_48) 26 48 (length (s_know nafs_48))) (StartupHSMach.HSM.win (fst (fst nasc_48)) 26 48 (length (s_know nafs_48))).
Local Strategy expand [naen_48_26].
Lemma nawe48_26 : StartupHSMach.HSM.warm_list naen_48_26 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_48_27 : list kentry := AxSymExec3B.AX2B.entriesG nabc_48 (fst naxc_48_0) nagl_48 (StartupHSMach.HSM.win (s_know nafs_48) 27 48 (length (s_know nafs_48))) (StartupHSMach.HSM.win (fst (fst nasc_48)) 27 48 (length (s_know nafs_48))).
Local Strategy expand [naen_48_27].
Lemma nawe48_27 : StartupHSMach.HSM.warm_list naen_48_27 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_48_28 : list kentry := AxSymExec3B.AX2B.entriesG nabc_48 (fst naxc_48_0) nagl_48 (StartupHSMach.HSM.win (s_know nafs_48) 28 48 (length (s_know nafs_48))) (StartupHSMach.HSM.win (fst (fst nasc_48)) 28 48 (length (s_know nafs_48))).
Local Strategy expand [naen_48_28].
Lemma nawe48_28 : StartupHSMach.HSM.warm_list naen_48_28 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_48_29 : list kentry := AxSymExec3B.AX2B.entriesG nabc_48 (fst naxc_48_0) nagl_48 (StartupHSMach.HSM.win (s_know nafs_48) 29 48 (length (s_know nafs_48))) (StartupHSMach.HSM.win (fst (fst nasc_48)) 29 48 (length (s_know nafs_48))).
Local Strategy expand [naen_48_29].
Lemma nawe48_29 : StartupHSMach.HSM.warm_list naen_48_29 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_48_30 : list kentry := AxSymExec3B.AX2B.entriesG nabc_48 (fst naxc_48_0) nagl_48 (StartupHSMach.HSM.win (s_know nafs_48) 30 48 (length (s_know nafs_48))) (StartupHSMach.HSM.win (fst (fst nasc_48)) 30 48 (length (s_know nafs_48))).
Local Strategy expand [naen_48_30].
Lemma nawe48_30 : StartupHSMach.HSM.warm_list naen_48_30 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_48_31 : list kentry := AxSymExec3B.AX2B.entriesG nabc_48 (fst naxc_48_0) nagl_48 (StartupHSMach.HSM.win (s_know nafs_48) 31 48 (length (s_know nafs_48))) (StartupHSMach.HSM.win (fst (fst nasc_48)) 31 48 (length (s_know nafs_48))).
Local Strategy expand [naen_48_31].
Lemma nawe48_31 : StartupHSMach.HSM.warm_list naen_48_31 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_48_32 : list kentry := AxSymExec3B.AX2B.entriesG nabc_48 (fst naxc_48_0) nagl_48 (StartupHSMach.HSM.win (s_know nafs_48) 32 48 (length (s_know nafs_48))) (StartupHSMach.HSM.win (fst (fst nasc_48)) 32 48 (length (s_know nafs_48))).
Local Strategy expand [naen_48_32].
Lemma nawe48_32 : StartupHSMach.HSM.warm_list naen_48_32 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_48_33 : list kentry := AxSymExec3B.AX2B.entriesG nabc_48 (fst naxc_48_0) nagl_48 (StartupHSMach.HSM.win (s_know nafs_48) 33 48 (length (s_know nafs_48))) (StartupHSMach.HSM.win (fst (fst nasc_48)) 33 48 (length (s_know nafs_48))).
Local Strategy expand [naen_48_33].
Lemma nawe48_33 : StartupHSMach.HSM.warm_list naen_48_33 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_48_34 : list kentry := AxSymExec3B.AX2B.entriesG nabc_48 (fst naxc_48_0) nagl_48 (StartupHSMach.HSM.win (s_know nafs_48) 34 48 (length (s_know nafs_48))) (StartupHSMach.HSM.win (fst (fst nasc_48)) 34 48 (length (s_know nafs_48))).
Local Strategy expand [naen_48_34].
Lemma nawe48_34 : StartupHSMach.HSM.warm_list naen_48_34 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_48_35 : list kentry := AxSymExec3B.AX2B.entriesG nabc_48 (fst naxc_48_0) nagl_48 (StartupHSMach.HSM.win (s_know nafs_48) 35 48 (length (s_know nafs_48))) (StartupHSMach.HSM.win (fst (fst nasc_48)) 35 48 (length (s_know nafs_48))).
Local Strategy expand [naen_48_35].
Lemma nawe48_35 : StartupHSMach.HSM.warm_list naen_48_35 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_48_36 : list kentry := AxSymExec3B.AX2B.entriesG nabc_48 (fst naxc_48_0) nagl_48 (StartupHSMach.HSM.win (s_know nafs_48) 36 48 (length (s_know nafs_48))) (StartupHSMach.HSM.win (fst (fst nasc_48)) 36 48 (length (s_know nafs_48))).
Local Strategy expand [naen_48_36].
Lemma nawe48_36 : StartupHSMach.HSM.warm_list naen_48_36 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_48_37 : list kentry := AxSymExec3B.AX2B.entriesG nabc_48 (fst naxc_48_0) nagl_48 (StartupHSMach.HSM.win (s_know nafs_48) 37 48 (length (s_know nafs_48))) (StartupHSMach.HSM.win (fst (fst nasc_48)) 37 48 (length (s_know nafs_48))).
Local Strategy expand [naen_48_37].
Lemma nawe48_37 : StartupHSMach.HSM.warm_list naen_48_37 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_48_38 : list kentry := AxSymExec3B.AX2B.entriesG nabc_48 (fst naxc_48_0) nagl_48 (StartupHSMach.HSM.win (s_know nafs_48) 38 48 (length (s_know nafs_48))) (StartupHSMach.HSM.win (fst (fst nasc_48)) 38 48 (length (s_know nafs_48))).
Local Strategy expand [naen_48_38].
Lemma nawe48_38 : StartupHSMach.HSM.warm_list naen_48_38 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_48_39 : list kentry := AxSymExec3B.AX2B.entriesG nabc_48 (fst naxc_48_0) nagl_48 (StartupHSMach.HSM.win (s_know nafs_48) 39 48 (length (s_know nafs_48))) (StartupHSMach.HSM.win (fst (fst nasc_48)) 39 48 (length (s_know nafs_48))).
Local Strategy expand [naen_48_39].
Lemma nawe48_39 : StartupHSMach.HSM.warm_list naen_48_39 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_48_40 : list kentry := AxSymExec3B.AX2B.entriesG nabc_48 (fst naxc_48_0) nagl_48 (StartupHSMach.HSM.win (s_know nafs_48) 40 48 (length (s_know nafs_48))) (StartupHSMach.HSM.win (fst (fst nasc_48)) 40 48 (length (s_know nafs_48))).
Local Strategy expand [naen_48_40].
Lemma nawe48_40 : StartupHSMach.HSM.warm_list naen_48_40 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_48_41 : list kentry := AxSymExec3B.AX2B.entriesG nabc_48 (fst naxc_48_0) nagl_48 (StartupHSMach.HSM.win (s_know nafs_48) 41 48 (length (s_know nafs_48))) (StartupHSMach.HSM.win (fst (fst nasc_48)) 41 48 (length (s_know nafs_48))).
Local Strategy expand [naen_48_41].
Lemma nawe48_41 : StartupHSMach.HSM.warm_list naen_48_41 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_48_42 : list kentry := AxSymExec3B.AX2B.entriesG nabc_48 (fst naxc_48_0) nagl_48 (StartupHSMach.HSM.win (s_know nafs_48) 42 48 (length (s_know nafs_48))) (StartupHSMach.HSM.win (fst (fst nasc_48)) 42 48 (length (s_know nafs_48))).
Local Strategy expand [naen_48_42].
Lemma nawe48_42 : StartupHSMach.HSM.warm_list naen_48_42 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_48_43 : list kentry := AxSymExec3B.AX2B.entriesG nabc_48 (fst naxc_48_0) nagl_48 (StartupHSMach.HSM.win (s_know nafs_48) 43 48 (length (s_know nafs_48))) (StartupHSMach.HSM.win (fst (fst nasc_48)) 43 48 (length (s_know nafs_48))).
Local Strategy expand [naen_48_43].
Lemma nawe48_43 : StartupHSMach.HSM.warm_list naen_48_43 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_48_44 : list kentry := AxSymExec3B.AX2B.entriesG nabc_48 (fst naxc_48_0) nagl_48 (StartupHSMach.HSM.win (s_know nafs_48) 44 48 (length (s_know nafs_48))) (StartupHSMach.HSM.win (fst (fst nasc_48)) 44 48 (length (s_know nafs_48))).
Local Strategy expand [naen_48_44].
Lemma nawe48_44 : StartupHSMach.HSM.warm_list naen_48_44 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_48_45 : list kentry := AxSymExec3B.AX2B.entriesG nabc_48 (fst naxc_48_0) nagl_48 (StartupHSMach.HSM.win (s_know nafs_48) 45 48 (length (s_know nafs_48))) (StartupHSMach.HSM.win (fst (fst nasc_48)) 45 48 (length (s_know nafs_48))).
Local Strategy expand [naen_48_45].
Lemma nawe48_45 : StartupHSMach.HSM.warm_list naen_48_45 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_48_46 : list kentry := AxSymExec3B.AX2B.entriesG nabc_48 (fst naxc_48_0) nagl_48 (StartupHSMach.HSM.win (s_know nafs_48) 46 48 (length (s_know nafs_48))) (StartupHSMach.HSM.win (fst (fst nasc_48)) 46 48 (length (s_know nafs_48))).
Local Strategy expand [naen_48_46].
Lemma nawe48_46 : StartupHSMach.HSM.warm_list naen_48_46 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_48_47 : list kentry := AxSymExec3B.AX2B.entriesG nabc_48 (fst naxc_48_0) nagl_48 (StartupHSMach.HSM.win (s_know nafs_48) 47 48 (length (s_know nafs_48))) (StartupHSMach.HSM.win (fst (fst nasc_48)) 47 48 (length (s_know nafs_48))).
Local Strategy expand [naen_48_47].
Lemma nawe48_47 : StartupHSMach.HSM.warm_list naen_48_47 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_48 : list kentry := concat [naen_48_0; naen_48_1; naen_48_2; naen_48_3; naen_48_4; naen_48_5; naen_48_6; naen_48_7; naen_48_8; naen_48_9; naen_48_10; naen_48_11; naen_48_12; naen_48_13; naen_48_14; naen_48_15; naen_48_16; naen_48_17; naen_48_18; naen_48_19; naen_48_20; naen_48_21; naen_48_22; naen_48_23; naen_48_24; naen_48_25; naen_48_26; naen_48_27; naen_48_28; naen_48_29; naen_48_30; naen_48_31; naen_48_32; naen_48_33; naen_48_34; naen_48_35; naen_48_36; naen_48_37; naen_48_38; naen_48_39; naen_48_40; naen_48_41; naen_48_42; naen_48_43; naen_48_44; naen_48_45; naen_48_46; naen_48_47].
Local Strategy expand [naen_48].
Lemma naeE48 : AxSymExec3B.AX2B.entriesG nabc_48 (fst naxc_48_0) nagl_48 (s_know nafs_48) (fst (fst nasc_48)) = naen_48.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win nabc_48 (fst naxc_48_0) nagl_48 (s_know nafs_48) (fst (fst nasc_48)) 48 eq_refl). reflexivity. Qed.
Definition nast_48 : acs := StartupHSMach.HSM.cl_mk NX0 nast_47 nafs_48 (StartupHSMach.HSM.cl_kn nafs_48 nalg_48 (StartupHSMach.HSM.cl_sp nabc_48 naxc_48_0) naen_48).
Local Strategy expand [nast_48].
Lemma nawa48 : StartupHSMach.HSM.warm_acs nast_48 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naq_48 : plan := StartupHSMach.HSM.rest 1 naq_47.
Local Strategy expand [naq_48].
Lemma nagE48 : StartupHSMach.HSM.cl_log nafs_48 = nalg_48.
Proof. exact eq_refl. Qed.
Lemma naxF48 : StartupHSMach.HSM.cl_stx nabc_48 nalg_48 = naxc_48_0.
Proof. exact naxE48. Qed.
Lemma nasE48 : StartupHSMach.HSM.cl_scan nabc_48 nafs_48 naxc_48_0 = nasc_48.
Proof. exact eq_refl. Qed.
Lemma nalE48 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd nasc_48)) (fst naxc_48_0) = nagl_48.
Proof. exact eq_refl. Qed.
Lemma naeF48 : StartupHSMach.HSM.cl_en nabc_48 nafs_48 naxc_48_0 (StartupHSMach.HSM.cl_scan nabc_48 nafs_48 naxc_48_0) = naen_48.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite nasE48. rewrite nalE48. exact naeE48. Qed.
Lemma nacc48 : StartupHSRunCut.RCUT.rcut_close NX0 nabc_48 nast_47 nafs_48 = Some nast_48.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts NX0 nabc_48 nast_47 nafs_48). rewrite nagE48. rewrite naxF48. rewrite naeF48. exact eq_refl. Qed.
Lemma nara48 : StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_48 nakx_48 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_47 ++ STOPS BOTH) (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat (StartupHSRunCut.RCUT.rcut_start nast_47) = nal_48_7.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_48_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_48_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_48_3; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_48_4; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_48_5; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_48_6; reflexivity|]. unfold nal_48_7; reflexivity. Qed.
Lemma nabk48 : StartupHSRunCut.RCUT.rcut_bc nast_47 = nabc_48.
Proof. unfold nabc_48. reflexivity. Qed.
Lemma nakk48 : StartupHSRunCut.RCUT.rcut_kx nast_47 = nakx_48.
Proof. unfold nakx_48. reflexivity. Qed.
Lemma naqr48 : naq_47 = PRun (AsanStartupCertNCm.NCM.pr_stops naq_47) (AsanStartupCertNCm.NCM.pr_k naq_47).
Proof. vm_cast_no_check (@eq_refl plan naq_47). Qed.
Lemma nafk48 : fresh_ok NX0 nast_47 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nalq48 : Nat.leb (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae48 : CK 2953 nast_47 naq_47 = CK 2952 nast_48 naq_48.
Proof. pose proof nacc48 as H0. unfold nafs_48 in H0. refine (eq_trans (f_equal (fun p => CK 2953 nast_47 p) naqr48) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2952 nast_47 (AsanStartupCertNCm.NCM.pr_stops naq_47) (AsanStartupCertNCm.NCM.pr_k naq_47) (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat nabc_48 nakx_48 nal_48_7 nast_48 nabk48 nakk48 nafk48 nalq48 nara48 H0) as H. change (AsanStartupCertNCm.NCM.pr_k naq_47) with naq_48 in H. exact H. Qed.
Definition nabc_49 := StartupHSRunCut.RCUT.rcut_bc nast_48.
Local Strategy expand [nabc_49].
Definition nakx_49 := StartupHSRunCut.RCUT.rcut_kx nast_48.
Local Strategy expand [nakx_49].
Definition nal_49_1 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_49 nakx_49 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_48 ++ STOPS BOTH) 400 (StartupHSRunCut.RCUT.rcut_start nast_48).
Local Strategy expand [nal_49_1].
Lemma naw49_1 : AsanStartupCertNCm.NCM.warm_rcl nal_49_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_49_2 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_49 nakx_49 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_48 ++ STOPS BOTH) 400 nal_49_1.
Local Strategy expand [nal_49_2].
Lemma naw49_2 : AsanStartupCertNCm.NCM.warm_rcl nal_49_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_49_3 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_49 nakx_49 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_48 ++ STOPS BOTH) 400 nal_49_2.
Local Strategy expand [nal_49_3].
Lemma naw49_3 : AsanStartupCertNCm.NCM.warm_rcl nal_49_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_49_4 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_49 nakx_49 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_48 ++ STOPS BOTH) 400 nal_49_3.
Local Strategy expand [nal_49_4].
Lemma naw49_4 : AsanStartupCertNCm.NCM.warm_rcl nal_49_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_49_5 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_49 nakx_49 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_48 ++ STOPS BOTH) 400 nal_49_4.
Local Strategy expand [nal_49_5].
Lemma naw49_5 : AsanStartupCertNCm.NCM.warm_rcl nal_49_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_49_6 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_49 nakx_49 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_48 ++ STOPS BOTH) 400 nal_49_5.
Local Strategy expand [nal_49_6].
Lemma naw49_6 : AsanStartupCertNCm.NCM.warm_rcl nal_49_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_49_7 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_49 nakx_49 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_48 ++ STOPS BOTH) 400 nal_49_6.
Local Strategy expand [nal_49_7].
Lemma naw49_7 : AsanStartupCertNCm.NCM.warm_rcl nal_49_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nafs_49 : sym_state := StartupHSRunCut.RCUT.rcut_fin ASEGS nabc_49 nakx_49 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_48 ++ STOPS BOTH) (BF - (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat) nal_49_7.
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
Definition naen_49_0 : list kentry := AxSymExec3B.AX2B.entriesG nabc_49 (fst naxc_49_0) nagl_49 (StartupHSMach.HSM.win (s_know nafs_49) 0 48 (length (s_know nafs_49))) (StartupHSMach.HSM.win (fst (fst nasc_49)) 0 48 (length (s_know nafs_49))).
Local Strategy expand [naen_49_0].
Lemma nawe49_0 : StartupHSMach.HSM.warm_list naen_49_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_49_1 : list kentry := AxSymExec3B.AX2B.entriesG nabc_49 (fst naxc_49_0) nagl_49 (StartupHSMach.HSM.win (s_know nafs_49) 1 48 (length (s_know nafs_49))) (StartupHSMach.HSM.win (fst (fst nasc_49)) 1 48 (length (s_know nafs_49))).
Local Strategy expand [naen_49_1].
Lemma nawe49_1 : StartupHSMach.HSM.warm_list naen_49_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_49_2 : list kentry := AxSymExec3B.AX2B.entriesG nabc_49 (fst naxc_49_0) nagl_49 (StartupHSMach.HSM.win (s_know nafs_49) 2 48 (length (s_know nafs_49))) (StartupHSMach.HSM.win (fst (fst nasc_49)) 2 48 (length (s_know nafs_49))).
Local Strategy expand [naen_49_2].
Lemma nawe49_2 : StartupHSMach.HSM.warm_list naen_49_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_49_3 : list kentry := AxSymExec3B.AX2B.entriesG nabc_49 (fst naxc_49_0) nagl_49 (StartupHSMach.HSM.win (s_know nafs_49) 3 48 (length (s_know nafs_49))) (StartupHSMach.HSM.win (fst (fst nasc_49)) 3 48 (length (s_know nafs_49))).
Local Strategy expand [naen_49_3].
Lemma nawe49_3 : StartupHSMach.HSM.warm_list naen_49_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_49_4 : list kentry := AxSymExec3B.AX2B.entriesG nabc_49 (fst naxc_49_0) nagl_49 (StartupHSMach.HSM.win (s_know nafs_49) 4 48 (length (s_know nafs_49))) (StartupHSMach.HSM.win (fst (fst nasc_49)) 4 48 (length (s_know nafs_49))).
Local Strategy expand [naen_49_4].
Lemma nawe49_4 : StartupHSMach.HSM.warm_list naen_49_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_49_5 : list kentry := AxSymExec3B.AX2B.entriesG nabc_49 (fst naxc_49_0) nagl_49 (StartupHSMach.HSM.win (s_know nafs_49) 5 48 (length (s_know nafs_49))) (StartupHSMach.HSM.win (fst (fst nasc_49)) 5 48 (length (s_know nafs_49))).
Local Strategy expand [naen_49_5].
Lemma nawe49_5 : StartupHSMach.HSM.warm_list naen_49_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_49_6 : list kentry := AxSymExec3B.AX2B.entriesG nabc_49 (fst naxc_49_0) nagl_49 (StartupHSMach.HSM.win (s_know nafs_49) 6 48 (length (s_know nafs_49))) (StartupHSMach.HSM.win (fst (fst nasc_49)) 6 48 (length (s_know nafs_49))).
Local Strategy expand [naen_49_6].
Lemma nawe49_6 : StartupHSMach.HSM.warm_list naen_49_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_49_7 : list kentry := AxSymExec3B.AX2B.entriesG nabc_49 (fst naxc_49_0) nagl_49 (StartupHSMach.HSM.win (s_know nafs_49) 7 48 (length (s_know nafs_49))) (StartupHSMach.HSM.win (fst (fst nasc_49)) 7 48 (length (s_know nafs_49))).
Local Strategy expand [naen_49_7].
Lemma nawe49_7 : StartupHSMach.HSM.warm_list naen_49_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_49_8 : list kentry := AxSymExec3B.AX2B.entriesG nabc_49 (fst naxc_49_0) nagl_49 (StartupHSMach.HSM.win (s_know nafs_49) 8 48 (length (s_know nafs_49))) (StartupHSMach.HSM.win (fst (fst nasc_49)) 8 48 (length (s_know nafs_49))).
Local Strategy expand [naen_49_8].
Lemma nawe49_8 : StartupHSMach.HSM.warm_list naen_49_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_49_9 : list kentry := AxSymExec3B.AX2B.entriesG nabc_49 (fst naxc_49_0) nagl_49 (StartupHSMach.HSM.win (s_know nafs_49) 9 48 (length (s_know nafs_49))) (StartupHSMach.HSM.win (fst (fst nasc_49)) 9 48 (length (s_know nafs_49))).
Local Strategy expand [naen_49_9].
Lemma nawe49_9 : StartupHSMach.HSM.warm_list naen_49_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_49_10 : list kentry := AxSymExec3B.AX2B.entriesG nabc_49 (fst naxc_49_0) nagl_49 (StartupHSMach.HSM.win (s_know nafs_49) 10 48 (length (s_know nafs_49))) (StartupHSMach.HSM.win (fst (fst nasc_49)) 10 48 (length (s_know nafs_49))).
Local Strategy expand [naen_49_10].
Lemma nawe49_10 : StartupHSMach.HSM.warm_list naen_49_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_49_11 : list kentry := AxSymExec3B.AX2B.entriesG nabc_49 (fst naxc_49_0) nagl_49 (StartupHSMach.HSM.win (s_know nafs_49) 11 48 (length (s_know nafs_49))) (StartupHSMach.HSM.win (fst (fst nasc_49)) 11 48 (length (s_know nafs_49))).
Local Strategy expand [naen_49_11].
Lemma nawe49_11 : StartupHSMach.HSM.warm_list naen_49_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_49_12 : list kentry := AxSymExec3B.AX2B.entriesG nabc_49 (fst naxc_49_0) nagl_49 (StartupHSMach.HSM.win (s_know nafs_49) 12 48 (length (s_know nafs_49))) (StartupHSMach.HSM.win (fst (fst nasc_49)) 12 48 (length (s_know nafs_49))).
Local Strategy expand [naen_49_12].
Lemma nawe49_12 : StartupHSMach.HSM.warm_list naen_49_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_49_13 : list kentry := AxSymExec3B.AX2B.entriesG nabc_49 (fst naxc_49_0) nagl_49 (StartupHSMach.HSM.win (s_know nafs_49) 13 48 (length (s_know nafs_49))) (StartupHSMach.HSM.win (fst (fst nasc_49)) 13 48 (length (s_know nafs_49))).
Local Strategy expand [naen_49_13].
Lemma nawe49_13 : StartupHSMach.HSM.warm_list naen_49_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_49_14 : list kentry := AxSymExec3B.AX2B.entriesG nabc_49 (fst naxc_49_0) nagl_49 (StartupHSMach.HSM.win (s_know nafs_49) 14 48 (length (s_know nafs_49))) (StartupHSMach.HSM.win (fst (fst nasc_49)) 14 48 (length (s_know nafs_49))).
Local Strategy expand [naen_49_14].
Lemma nawe49_14 : StartupHSMach.HSM.warm_list naen_49_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_49_15 : list kentry := AxSymExec3B.AX2B.entriesG nabc_49 (fst naxc_49_0) nagl_49 (StartupHSMach.HSM.win (s_know nafs_49) 15 48 (length (s_know nafs_49))) (StartupHSMach.HSM.win (fst (fst nasc_49)) 15 48 (length (s_know nafs_49))).
Local Strategy expand [naen_49_15].
Lemma nawe49_15 : StartupHSMach.HSM.warm_list naen_49_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_49_16 : list kentry := AxSymExec3B.AX2B.entriesG nabc_49 (fst naxc_49_0) nagl_49 (StartupHSMach.HSM.win (s_know nafs_49) 16 48 (length (s_know nafs_49))) (StartupHSMach.HSM.win (fst (fst nasc_49)) 16 48 (length (s_know nafs_49))).
Local Strategy expand [naen_49_16].
Lemma nawe49_16 : StartupHSMach.HSM.warm_list naen_49_16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_49_17 : list kentry := AxSymExec3B.AX2B.entriesG nabc_49 (fst naxc_49_0) nagl_49 (StartupHSMach.HSM.win (s_know nafs_49) 17 48 (length (s_know nafs_49))) (StartupHSMach.HSM.win (fst (fst nasc_49)) 17 48 (length (s_know nafs_49))).
Local Strategy expand [naen_49_17].
Lemma nawe49_17 : StartupHSMach.HSM.warm_list naen_49_17 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_49_18 : list kentry := AxSymExec3B.AX2B.entriesG nabc_49 (fst naxc_49_0) nagl_49 (StartupHSMach.HSM.win (s_know nafs_49) 18 48 (length (s_know nafs_49))) (StartupHSMach.HSM.win (fst (fst nasc_49)) 18 48 (length (s_know nafs_49))).
Local Strategy expand [naen_49_18].
Lemma nawe49_18 : StartupHSMach.HSM.warm_list naen_49_18 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_49_19 : list kentry := AxSymExec3B.AX2B.entriesG nabc_49 (fst naxc_49_0) nagl_49 (StartupHSMach.HSM.win (s_know nafs_49) 19 48 (length (s_know nafs_49))) (StartupHSMach.HSM.win (fst (fst nasc_49)) 19 48 (length (s_know nafs_49))).
Local Strategy expand [naen_49_19].
Lemma nawe49_19 : StartupHSMach.HSM.warm_list naen_49_19 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_49_20 : list kentry := AxSymExec3B.AX2B.entriesG nabc_49 (fst naxc_49_0) nagl_49 (StartupHSMach.HSM.win (s_know nafs_49) 20 48 (length (s_know nafs_49))) (StartupHSMach.HSM.win (fst (fst nasc_49)) 20 48 (length (s_know nafs_49))).
Local Strategy expand [naen_49_20].
Lemma nawe49_20 : StartupHSMach.HSM.warm_list naen_49_20 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_49_21 : list kentry := AxSymExec3B.AX2B.entriesG nabc_49 (fst naxc_49_0) nagl_49 (StartupHSMach.HSM.win (s_know nafs_49) 21 48 (length (s_know nafs_49))) (StartupHSMach.HSM.win (fst (fst nasc_49)) 21 48 (length (s_know nafs_49))).
Local Strategy expand [naen_49_21].
Lemma nawe49_21 : StartupHSMach.HSM.warm_list naen_49_21 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_49_22 : list kentry := AxSymExec3B.AX2B.entriesG nabc_49 (fst naxc_49_0) nagl_49 (StartupHSMach.HSM.win (s_know nafs_49) 22 48 (length (s_know nafs_49))) (StartupHSMach.HSM.win (fst (fst nasc_49)) 22 48 (length (s_know nafs_49))).
Local Strategy expand [naen_49_22].
Lemma nawe49_22 : StartupHSMach.HSM.warm_list naen_49_22 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_49_23 : list kentry := AxSymExec3B.AX2B.entriesG nabc_49 (fst naxc_49_0) nagl_49 (StartupHSMach.HSM.win (s_know nafs_49) 23 48 (length (s_know nafs_49))) (StartupHSMach.HSM.win (fst (fst nasc_49)) 23 48 (length (s_know nafs_49))).
Local Strategy expand [naen_49_23].
Lemma nawe49_23 : StartupHSMach.HSM.warm_list naen_49_23 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_49_24 : list kentry := AxSymExec3B.AX2B.entriesG nabc_49 (fst naxc_49_0) nagl_49 (StartupHSMach.HSM.win (s_know nafs_49) 24 48 (length (s_know nafs_49))) (StartupHSMach.HSM.win (fst (fst nasc_49)) 24 48 (length (s_know nafs_49))).
Local Strategy expand [naen_49_24].
Lemma nawe49_24 : StartupHSMach.HSM.warm_list naen_49_24 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_49_25 : list kentry := AxSymExec3B.AX2B.entriesG nabc_49 (fst naxc_49_0) nagl_49 (StartupHSMach.HSM.win (s_know nafs_49) 25 48 (length (s_know nafs_49))) (StartupHSMach.HSM.win (fst (fst nasc_49)) 25 48 (length (s_know nafs_49))).
Local Strategy expand [naen_49_25].
Lemma nawe49_25 : StartupHSMach.HSM.warm_list naen_49_25 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_49_26 : list kentry := AxSymExec3B.AX2B.entriesG nabc_49 (fst naxc_49_0) nagl_49 (StartupHSMach.HSM.win (s_know nafs_49) 26 48 (length (s_know nafs_49))) (StartupHSMach.HSM.win (fst (fst nasc_49)) 26 48 (length (s_know nafs_49))).
Local Strategy expand [naen_49_26].
Lemma nawe49_26 : StartupHSMach.HSM.warm_list naen_49_26 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_49_27 : list kentry := AxSymExec3B.AX2B.entriesG nabc_49 (fst naxc_49_0) nagl_49 (StartupHSMach.HSM.win (s_know nafs_49) 27 48 (length (s_know nafs_49))) (StartupHSMach.HSM.win (fst (fst nasc_49)) 27 48 (length (s_know nafs_49))).
Local Strategy expand [naen_49_27].
Lemma nawe49_27 : StartupHSMach.HSM.warm_list naen_49_27 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_49_28 : list kentry := AxSymExec3B.AX2B.entriesG nabc_49 (fst naxc_49_0) nagl_49 (StartupHSMach.HSM.win (s_know nafs_49) 28 48 (length (s_know nafs_49))) (StartupHSMach.HSM.win (fst (fst nasc_49)) 28 48 (length (s_know nafs_49))).
Local Strategy expand [naen_49_28].
Lemma nawe49_28 : StartupHSMach.HSM.warm_list naen_49_28 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_49_29 : list kentry := AxSymExec3B.AX2B.entriesG nabc_49 (fst naxc_49_0) nagl_49 (StartupHSMach.HSM.win (s_know nafs_49) 29 48 (length (s_know nafs_49))) (StartupHSMach.HSM.win (fst (fst nasc_49)) 29 48 (length (s_know nafs_49))).
Local Strategy expand [naen_49_29].
Lemma nawe49_29 : StartupHSMach.HSM.warm_list naen_49_29 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_49_30 : list kentry := AxSymExec3B.AX2B.entriesG nabc_49 (fst naxc_49_0) nagl_49 (StartupHSMach.HSM.win (s_know nafs_49) 30 48 (length (s_know nafs_49))) (StartupHSMach.HSM.win (fst (fst nasc_49)) 30 48 (length (s_know nafs_49))).
Local Strategy expand [naen_49_30].
Lemma nawe49_30 : StartupHSMach.HSM.warm_list naen_49_30 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_49_31 : list kentry := AxSymExec3B.AX2B.entriesG nabc_49 (fst naxc_49_0) nagl_49 (StartupHSMach.HSM.win (s_know nafs_49) 31 48 (length (s_know nafs_49))) (StartupHSMach.HSM.win (fst (fst nasc_49)) 31 48 (length (s_know nafs_49))).
Local Strategy expand [naen_49_31].
Lemma nawe49_31 : StartupHSMach.HSM.warm_list naen_49_31 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_49_32 : list kentry := AxSymExec3B.AX2B.entriesG nabc_49 (fst naxc_49_0) nagl_49 (StartupHSMach.HSM.win (s_know nafs_49) 32 48 (length (s_know nafs_49))) (StartupHSMach.HSM.win (fst (fst nasc_49)) 32 48 (length (s_know nafs_49))).
Local Strategy expand [naen_49_32].
Lemma nawe49_32 : StartupHSMach.HSM.warm_list naen_49_32 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_49_33 : list kentry := AxSymExec3B.AX2B.entriesG nabc_49 (fst naxc_49_0) nagl_49 (StartupHSMach.HSM.win (s_know nafs_49) 33 48 (length (s_know nafs_49))) (StartupHSMach.HSM.win (fst (fst nasc_49)) 33 48 (length (s_know nafs_49))).
Local Strategy expand [naen_49_33].
Lemma nawe49_33 : StartupHSMach.HSM.warm_list naen_49_33 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_49_34 : list kentry := AxSymExec3B.AX2B.entriesG nabc_49 (fst naxc_49_0) nagl_49 (StartupHSMach.HSM.win (s_know nafs_49) 34 48 (length (s_know nafs_49))) (StartupHSMach.HSM.win (fst (fst nasc_49)) 34 48 (length (s_know nafs_49))).
Local Strategy expand [naen_49_34].
Lemma nawe49_34 : StartupHSMach.HSM.warm_list naen_49_34 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_49_35 : list kentry := AxSymExec3B.AX2B.entriesG nabc_49 (fst naxc_49_0) nagl_49 (StartupHSMach.HSM.win (s_know nafs_49) 35 48 (length (s_know nafs_49))) (StartupHSMach.HSM.win (fst (fst nasc_49)) 35 48 (length (s_know nafs_49))).
Local Strategy expand [naen_49_35].
Lemma nawe49_35 : StartupHSMach.HSM.warm_list naen_49_35 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_49_36 : list kentry := AxSymExec3B.AX2B.entriesG nabc_49 (fst naxc_49_0) nagl_49 (StartupHSMach.HSM.win (s_know nafs_49) 36 48 (length (s_know nafs_49))) (StartupHSMach.HSM.win (fst (fst nasc_49)) 36 48 (length (s_know nafs_49))).
Local Strategy expand [naen_49_36].
Lemma nawe49_36 : StartupHSMach.HSM.warm_list naen_49_36 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_49_37 : list kentry := AxSymExec3B.AX2B.entriesG nabc_49 (fst naxc_49_0) nagl_49 (StartupHSMach.HSM.win (s_know nafs_49) 37 48 (length (s_know nafs_49))) (StartupHSMach.HSM.win (fst (fst nasc_49)) 37 48 (length (s_know nafs_49))).
Local Strategy expand [naen_49_37].
Lemma nawe49_37 : StartupHSMach.HSM.warm_list naen_49_37 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_49_38 : list kentry := AxSymExec3B.AX2B.entriesG nabc_49 (fst naxc_49_0) nagl_49 (StartupHSMach.HSM.win (s_know nafs_49) 38 48 (length (s_know nafs_49))) (StartupHSMach.HSM.win (fst (fst nasc_49)) 38 48 (length (s_know nafs_49))).
Local Strategy expand [naen_49_38].
Lemma nawe49_38 : StartupHSMach.HSM.warm_list naen_49_38 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_49_39 : list kentry := AxSymExec3B.AX2B.entriesG nabc_49 (fst naxc_49_0) nagl_49 (StartupHSMach.HSM.win (s_know nafs_49) 39 48 (length (s_know nafs_49))) (StartupHSMach.HSM.win (fst (fst nasc_49)) 39 48 (length (s_know nafs_49))).
Local Strategy expand [naen_49_39].
Lemma nawe49_39 : StartupHSMach.HSM.warm_list naen_49_39 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_49_40 : list kentry := AxSymExec3B.AX2B.entriesG nabc_49 (fst naxc_49_0) nagl_49 (StartupHSMach.HSM.win (s_know nafs_49) 40 48 (length (s_know nafs_49))) (StartupHSMach.HSM.win (fst (fst nasc_49)) 40 48 (length (s_know nafs_49))).
Local Strategy expand [naen_49_40].
Lemma nawe49_40 : StartupHSMach.HSM.warm_list naen_49_40 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_49_41 : list kentry := AxSymExec3B.AX2B.entriesG nabc_49 (fst naxc_49_0) nagl_49 (StartupHSMach.HSM.win (s_know nafs_49) 41 48 (length (s_know nafs_49))) (StartupHSMach.HSM.win (fst (fst nasc_49)) 41 48 (length (s_know nafs_49))).
Local Strategy expand [naen_49_41].
Lemma nawe49_41 : StartupHSMach.HSM.warm_list naen_49_41 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_49_42 : list kentry := AxSymExec3B.AX2B.entriesG nabc_49 (fst naxc_49_0) nagl_49 (StartupHSMach.HSM.win (s_know nafs_49) 42 48 (length (s_know nafs_49))) (StartupHSMach.HSM.win (fst (fst nasc_49)) 42 48 (length (s_know nafs_49))).
Local Strategy expand [naen_49_42].
Lemma nawe49_42 : StartupHSMach.HSM.warm_list naen_49_42 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_49_43 : list kentry := AxSymExec3B.AX2B.entriesG nabc_49 (fst naxc_49_0) nagl_49 (StartupHSMach.HSM.win (s_know nafs_49) 43 48 (length (s_know nafs_49))) (StartupHSMach.HSM.win (fst (fst nasc_49)) 43 48 (length (s_know nafs_49))).
Local Strategy expand [naen_49_43].
Lemma nawe49_43 : StartupHSMach.HSM.warm_list naen_49_43 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_49_44 : list kentry := AxSymExec3B.AX2B.entriesG nabc_49 (fst naxc_49_0) nagl_49 (StartupHSMach.HSM.win (s_know nafs_49) 44 48 (length (s_know nafs_49))) (StartupHSMach.HSM.win (fst (fst nasc_49)) 44 48 (length (s_know nafs_49))).
Local Strategy expand [naen_49_44].
Lemma nawe49_44 : StartupHSMach.HSM.warm_list naen_49_44 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_49_45 : list kentry := AxSymExec3B.AX2B.entriesG nabc_49 (fst naxc_49_0) nagl_49 (StartupHSMach.HSM.win (s_know nafs_49) 45 48 (length (s_know nafs_49))) (StartupHSMach.HSM.win (fst (fst nasc_49)) 45 48 (length (s_know nafs_49))).
Local Strategy expand [naen_49_45].
Lemma nawe49_45 : StartupHSMach.HSM.warm_list naen_49_45 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_49_46 : list kentry := AxSymExec3B.AX2B.entriesG nabc_49 (fst naxc_49_0) nagl_49 (StartupHSMach.HSM.win (s_know nafs_49) 46 48 (length (s_know nafs_49))) (StartupHSMach.HSM.win (fst (fst nasc_49)) 46 48 (length (s_know nafs_49))).
Local Strategy expand [naen_49_46].
Lemma nawe49_46 : StartupHSMach.HSM.warm_list naen_49_46 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_49_47 : list kentry := AxSymExec3B.AX2B.entriesG nabc_49 (fst naxc_49_0) nagl_49 (StartupHSMach.HSM.win (s_know nafs_49) 47 48 (length (s_know nafs_49))) (StartupHSMach.HSM.win (fst (fst nasc_49)) 47 48 (length (s_know nafs_49))).
Local Strategy expand [naen_49_47].
Lemma nawe49_47 : StartupHSMach.HSM.warm_list naen_49_47 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_49 : list kentry := concat [naen_49_0; naen_49_1; naen_49_2; naen_49_3; naen_49_4; naen_49_5; naen_49_6; naen_49_7; naen_49_8; naen_49_9; naen_49_10; naen_49_11; naen_49_12; naen_49_13; naen_49_14; naen_49_15; naen_49_16; naen_49_17; naen_49_18; naen_49_19; naen_49_20; naen_49_21; naen_49_22; naen_49_23; naen_49_24; naen_49_25; naen_49_26; naen_49_27; naen_49_28; naen_49_29; naen_49_30; naen_49_31; naen_49_32; naen_49_33; naen_49_34; naen_49_35; naen_49_36; naen_49_37; naen_49_38; naen_49_39; naen_49_40; naen_49_41; naen_49_42; naen_49_43; naen_49_44; naen_49_45; naen_49_46; naen_49_47].
Local Strategy expand [naen_49].
Lemma naeE49 : AxSymExec3B.AX2B.entriesG nabc_49 (fst naxc_49_0) nagl_49 (s_know nafs_49) (fst (fst nasc_49)) = naen_49.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win nabc_49 (fst naxc_49_0) nagl_49 (s_know nafs_49) (fst (fst nasc_49)) 48 eq_refl). reflexivity. Qed.
Definition nast_49 : acs := StartupHSMach.HSM.cl_mk NX0 nast_48 nafs_49 (StartupHSMach.HSM.cl_kn nafs_49 nalg_49 (StartupHSMach.HSM.cl_sp nabc_49 naxc_49_0) naen_49).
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
Lemma nacc49 : StartupHSRunCut.RCUT.rcut_close NX0 nabc_49 nast_48 nafs_49 = Some nast_49.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts NX0 nabc_49 nast_48 nafs_49). rewrite nagE49. rewrite naxF49. rewrite naeF49. exact eq_refl. Qed.
Lemma nara49 : StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_49 nakx_49 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_48 ++ STOPS BOTH) (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat (StartupHSRunCut.RCUT.rcut_start nast_48) = nal_49_7.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_49_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_49_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_49_3; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_49_4; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_49_5; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_49_6; reflexivity|]. unfold nal_49_7; reflexivity. Qed.
Lemma nabk49 : StartupHSRunCut.RCUT.rcut_bc nast_48 = nabc_49.
Proof. unfold nabc_49. reflexivity. Qed.
Lemma nakk49 : StartupHSRunCut.RCUT.rcut_kx nast_48 = nakx_49.
Proof. unfold nakx_49. reflexivity. Qed.
Lemma naqr49 : naq_48 = PRun (AsanStartupCertNCm.NCM.pr_stops naq_48) (AsanStartupCertNCm.NCM.pr_k naq_48).
Proof. vm_cast_no_check (@eq_refl plan naq_48). Qed.
Lemma nafk49 : fresh_ok NX0 nast_48 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nalq49 : Nat.leb (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae49 : CK 2952 nast_48 naq_48 = CK 2951 nast_49 naq_49.
Proof. pose proof nacc49 as H0. unfold nafs_49 in H0. refine (eq_trans (f_equal (fun p => CK 2952 nast_48 p) naqr49) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2951 nast_48 (AsanStartupCertNCm.NCM.pr_stops naq_48) (AsanStartupCertNCm.NCM.pr_k naq_48) (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat nabc_49 nakx_49 nal_49_7 nast_49 nabk49 nakk49 nafk49 nalq49 nara49 H0) as H. change (AsanStartupCertNCm.NCM.pr_k naq_48) with naq_49 in H. exact H. Qed.
Definition nabc_50 := StartupHSRunCut.RCUT.rcut_bc nast_49.
Local Strategy expand [nabc_50].
Definition nakx_50 := StartupHSRunCut.RCUT.rcut_kx nast_49.
Local Strategy expand [nakx_50].
Definition nal_50_1 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_50 nakx_50 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_49 ++ STOPS BOTH) 400 (StartupHSRunCut.RCUT.rcut_start nast_49).
Local Strategy expand [nal_50_1].
Lemma naw50_1 : AsanStartupCertNCm.NCM.warm_rcl nal_50_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_50_2 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_50 nakx_50 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_49 ++ STOPS BOTH) 400 nal_50_1.
Local Strategy expand [nal_50_2].
Lemma naw50_2 : AsanStartupCertNCm.NCM.warm_rcl nal_50_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_50_3 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_50 nakx_50 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_49 ++ STOPS BOTH) 400 nal_50_2.
Local Strategy expand [nal_50_3].
Lemma naw50_3 : AsanStartupCertNCm.NCM.warm_rcl nal_50_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_50_4 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_50 nakx_50 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_49 ++ STOPS BOTH) 400 nal_50_3.
Local Strategy expand [nal_50_4].
Lemma naw50_4 : AsanStartupCertNCm.NCM.warm_rcl nal_50_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_50_5 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_50 nakx_50 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_49 ++ STOPS BOTH) 400 nal_50_4.
Local Strategy expand [nal_50_5].
Lemma naw50_5 : AsanStartupCertNCm.NCM.warm_rcl nal_50_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_50_6 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_50 nakx_50 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_49 ++ STOPS BOTH) 400 nal_50_5.
Local Strategy expand [nal_50_6].
Lemma naw50_6 : AsanStartupCertNCm.NCM.warm_rcl nal_50_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_50_7 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_50 nakx_50 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_49 ++ STOPS BOTH) 400 nal_50_6.
Local Strategy expand [nal_50_7].
Lemma naw50_7 : AsanStartupCertNCm.NCM.warm_rcl nal_50_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nafs_50 : sym_state := StartupHSRunCut.RCUT.rcut_fin ASEGS nabc_50 nakx_50 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_49 ++ STOPS BOTH) (BF - (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat) nal_50_7.
Local Strategy expand [nafs_50].
Lemma nawf50 : StartupHSMach.HSM.warm_ss nafs_50 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nalg_50 : list sentry := StartupHSMach.HSM.cl_log nafs_50.
Local Strategy expand [nalg_50].
Lemma nawg50 : StartupHSMach.HSM.warm_list nalg_50 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_50_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [naxc_50_8].
Definition naxc_50_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_50 (StartupHSMach.HSM.win nalg_50 7 8 (length nalg_50)) naxc_50_8.
Local Strategy expand [naxc_50_7].
Lemma nawx50_7 : StartupHSMach.HSM.warm_pair naxc_50_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_50_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_50 (StartupHSMach.HSM.win nalg_50 6 8 (length nalg_50)) naxc_50_7.
Local Strategy expand [naxc_50_6].
Lemma nawx50_6 : StartupHSMach.HSM.warm_pair naxc_50_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_50_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_50 (StartupHSMach.HSM.win nalg_50 5 8 (length nalg_50)) naxc_50_6.
Local Strategy expand [naxc_50_5].
Lemma nawx50_5 : StartupHSMach.HSM.warm_pair naxc_50_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_50_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_50 (StartupHSMach.HSM.win nalg_50 4 8 (length nalg_50)) naxc_50_5.
Local Strategy expand [naxc_50_4].
Lemma nawx50_4 : StartupHSMach.HSM.warm_pair naxc_50_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_50_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_50 (StartupHSMach.HSM.win nalg_50 3 8 (length nalg_50)) naxc_50_4.
Local Strategy expand [naxc_50_3].
Lemma nawx50_3 : StartupHSMach.HSM.warm_pair naxc_50_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_50_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_50 (StartupHSMach.HSM.win nalg_50 2 8 (length nalg_50)) naxc_50_3.
Local Strategy expand [naxc_50_2].
Lemma nawx50_2 : StartupHSMach.HSM.warm_pair naxc_50_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_50_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_50 (StartupHSMach.HSM.win nalg_50 1 8 (length nalg_50)) naxc_50_2.
Local Strategy expand [naxc_50_1].
Lemma nawx50_1 : StartupHSMach.HSM.warm_pair naxc_50_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_50_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_50 (StartupHSMach.HSM.win nalg_50 0 8 (length nalg_50)) naxc_50_1.
Local Strategy expand [naxc_50_0].
Lemma nawx50_0 : StartupHSMach.HSM.warm_pair naxc_50_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma naxE50 : AxSymExec3B.AX2B.mk_stxs nabc_50 nalg_50 AxSymExec3B.AX2B.nt_empty = naxc_50_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win nabc_50 nalg_50 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition nasc_50 := StartupHSMach.HSM.cl_scan nabc_50 nafs_50 naxc_50_0.
Local Strategy expand [nasc_50].
Lemma naws50 : StartupHSMach.HSM.warm_pair nasc_50 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nagl_50 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd nasc_50)) (fst naxc_50_0).
Local Strategy expand [nagl_50].
Lemma nawl50 : AsanStartupCertN2k.N2K.warm_pt nagl_50 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_50_0 : list kentry := AxSymExec3B.AX2B.entriesG nabc_50 (fst naxc_50_0) nagl_50 (StartupHSMach.HSM.win (s_know nafs_50) 0 48 (length (s_know nafs_50))) (StartupHSMach.HSM.win (fst (fst nasc_50)) 0 48 (length (s_know nafs_50))).
Local Strategy expand [naen_50_0].
Lemma nawe50_0 : StartupHSMach.HSM.warm_list naen_50_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_50_1 : list kentry := AxSymExec3B.AX2B.entriesG nabc_50 (fst naxc_50_0) nagl_50 (StartupHSMach.HSM.win (s_know nafs_50) 1 48 (length (s_know nafs_50))) (StartupHSMach.HSM.win (fst (fst nasc_50)) 1 48 (length (s_know nafs_50))).
Local Strategy expand [naen_50_1].
Lemma nawe50_1 : StartupHSMach.HSM.warm_list naen_50_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_50_2 : list kentry := AxSymExec3B.AX2B.entriesG nabc_50 (fst naxc_50_0) nagl_50 (StartupHSMach.HSM.win (s_know nafs_50) 2 48 (length (s_know nafs_50))) (StartupHSMach.HSM.win (fst (fst nasc_50)) 2 48 (length (s_know nafs_50))).
Local Strategy expand [naen_50_2].
Lemma nawe50_2 : StartupHSMach.HSM.warm_list naen_50_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_50_3 : list kentry := AxSymExec3B.AX2B.entriesG nabc_50 (fst naxc_50_0) nagl_50 (StartupHSMach.HSM.win (s_know nafs_50) 3 48 (length (s_know nafs_50))) (StartupHSMach.HSM.win (fst (fst nasc_50)) 3 48 (length (s_know nafs_50))).
Local Strategy expand [naen_50_3].
Lemma nawe50_3 : StartupHSMach.HSM.warm_list naen_50_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_50_4 : list kentry := AxSymExec3B.AX2B.entriesG nabc_50 (fst naxc_50_0) nagl_50 (StartupHSMach.HSM.win (s_know nafs_50) 4 48 (length (s_know nafs_50))) (StartupHSMach.HSM.win (fst (fst nasc_50)) 4 48 (length (s_know nafs_50))).
Local Strategy expand [naen_50_4].
Lemma nawe50_4 : StartupHSMach.HSM.warm_list naen_50_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_50_5 : list kentry := AxSymExec3B.AX2B.entriesG nabc_50 (fst naxc_50_0) nagl_50 (StartupHSMach.HSM.win (s_know nafs_50) 5 48 (length (s_know nafs_50))) (StartupHSMach.HSM.win (fst (fst nasc_50)) 5 48 (length (s_know nafs_50))).
Local Strategy expand [naen_50_5].
Lemma nawe50_5 : StartupHSMach.HSM.warm_list naen_50_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_50_6 : list kentry := AxSymExec3B.AX2B.entriesG nabc_50 (fst naxc_50_0) nagl_50 (StartupHSMach.HSM.win (s_know nafs_50) 6 48 (length (s_know nafs_50))) (StartupHSMach.HSM.win (fst (fst nasc_50)) 6 48 (length (s_know nafs_50))).
Local Strategy expand [naen_50_6].
Lemma nawe50_6 : StartupHSMach.HSM.warm_list naen_50_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_50_7 : list kentry := AxSymExec3B.AX2B.entriesG nabc_50 (fst naxc_50_0) nagl_50 (StartupHSMach.HSM.win (s_know nafs_50) 7 48 (length (s_know nafs_50))) (StartupHSMach.HSM.win (fst (fst nasc_50)) 7 48 (length (s_know nafs_50))).
Local Strategy expand [naen_50_7].
Lemma nawe50_7 : StartupHSMach.HSM.warm_list naen_50_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_50_8 : list kentry := AxSymExec3B.AX2B.entriesG nabc_50 (fst naxc_50_0) nagl_50 (StartupHSMach.HSM.win (s_know nafs_50) 8 48 (length (s_know nafs_50))) (StartupHSMach.HSM.win (fst (fst nasc_50)) 8 48 (length (s_know nafs_50))).
Local Strategy expand [naen_50_8].
Lemma nawe50_8 : StartupHSMach.HSM.warm_list naen_50_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_50_9 : list kentry := AxSymExec3B.AX2B.entriesG nabc_50 (fst naxc_50_0) nagl_50 (StartupHSMach.HSM.win (s_know nafs_50) 9 48 (length (s_know nafs_50))) (StartupHSMach.HSM.win (fst (fst nasc_50)) 9 48 (length (s_know nafs_50))).
Local Strategy expand [naen_50_9].
Lemma nawe50_9 : StartupHSMach.HSM.warm_list naen_50_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_50_10 : list kentry := AxSymExec3B.AX2B.entriesG nabc_50 (fst naxc_50_0) nagl_50 (StartupHSMach.HSM.win (s_know nafs_50) 10 48 (length (s_know nafs_50))) (StartupHSMach.HSM.win (fst (fst nasc_50)) 10 48 (length (s_know nafs_50))).
Local Strategy expand [naen_50_10].
Lemma nawe50_10 : StartupHSMach.HSM.warm_list naen_50_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_50_11 : list kentry := AxSymExec3B.AX2B.entriesG nabc_50 (fst naxc_50_0) nagl_50 (StartupHSMach.HSM.win (s_know nafs_50) 11 48 (length (s_know nafs_50))) (StartupHSMach.HSM.win (fst (fst nasc_50)) 11 48 (length (s_know nafs_50))).
Local Strategy expand [naen_50_11].
Lemma nawe50_11 : StartupHSMach.HSM.warm_list naen_50_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_50_12 : list kentry := AxSymExec3B.AX2B.entriesG nabc_50 (fst naxc_50_0) nagl_50 (StartupHSMach.HSM.win (s_know nafs_50) 12 48 (length (s_know nafs_50))) (StartupHSMach.HSM.win (fst (fst nasc_50)) 12 48 (length (s_know nafs_50))).
Local Strategy expand [naen_50_12].
Lemma nawe50_12 : StartupHSMach.HSM.warm_list naen_50_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_50_13 : list kentry := AxSymExec3B.AX2B.entriesG nabc_50 (fst naxc_50_0) nagl_50 (StartupHSMach.HSM.win (s_know nafs_50) 13 48 (length (s_know nafs_50))) (StartupHSMach.HSM.win (fst (fst nasc_50)) 13 48 (length (s_know nafs_50))).
Local Strategy expand [naen_50_13].
Lemma nawe50_13 : StartupHSMach.HSM.warm_list naen_50_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_50_14 : list kentry := AxSymExec3B.AX2B.entriesG nabc_50 (fst naxc_50_0) nagl_50 (StartupHSMach.HSM.win (s_know nafs_50) 14 48 (length (s_know nafs_50))) (StartupHSMach.HSM.win (fst (fst nasc_50)) 14 48 (length (s_know nafs_50))).
Local Strategy expand [naen_50_14].
Lemma nawe50_14 : StartupHSMach.HSM.warm_list naen_50_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_50_15 : list kentry := AxSymExec3B.AX2B.entriesG nabc_50 (fst naxc_50_0) nagl_50 (StartupHSMach.HSM.win (s_know nafs_50) 15 48 (length (s_know nafs_50))) (StartupHSMach.HSM.win (fst (fst nasc_50)) 15 48 (length (s_know nafs_50))).
Local Strategy expand [naen_50_15].
Lemma nawe50_15 : StartupHSMach.HSM.warm_list naen_50_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_50_16 : list kentry := AxSymExec3B.AX2B.entriesG nabc_50 (fst naxc_50_0) nagl_50 (StartupHSMach.HSM.win (s_know nafs_50) 16 48 (length (s_know nafs_50))) (StartupHSMach.HSM.win (fst (fst nasc_50)) 16 48 (length (s_know nafs_50))).
Local Strategy expand [naen_50_16].
Lemma nawe50_16 : StartupHSMach.HSM.warm_list naen_50_16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_50_17 : list kentry := AxSymExec3B.AX2B.entriesG nabc_50 (fst naxc_50_0) nagl_50 (StartupHSMach.HSM.win (s_know nafs_50) 17 48 (length (s_know nafs_50))) (StartupHSMach.HSM.win (fst (fst nasc_50)) 17 48 (length (s_know nafs_50))).
Local Strategy expand [naen_50_17].
Lemma nawe50_17 : StartupHSMach.HSM.warm_list naen_50_17 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_50_18 : list kentry := AxSymExec3B.AX2B.entriesG nabc_50 (fst naxc_50_0) nagl_50 (StartupHSMach.HSM.win (s_know nafs_50) 18 48 (length (s_know nafs_50))) (StartupHSMach.HSM.win (fst (fst nasc_50)) 18 48 (length (s_know nafs_50))).
Local Strategy expand [naen_50_18].
Lemma nawe50_18 : StartupHSMach.HSM.warm_list naen_50_18 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_50_19 : list kentry := AxSymExec3B.AX2B.entriesG nabc_50 (fst naxc_50_0) nagl_50 (StartupHSMach.HSM.win (s_know nafs_50) 19 48 (length (s_know nafs_50))) (StartupHSMach.HSM.win (fst (fst nasc_50)) 19 48 (length (s_know nafs_50))).
Local Strategy expand [naen_50_19].
Lemma nawe50_19 : StartupHSMach.HSM.warm_list naen_50_19 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_50_20 : list kentry := AxSymExec3B.AX2B.entriesG nabc_50 (fst naxc_50_0) nagl_50 (StartupHSMach.HSM.win (s_know nafs_50) 20 48 (length (s_know nafs_50))) (StartupHSMach.HSM.win (fst (fst nasc_50)) 20 48 (length (s_know nafs_50))).
Local Strategy expand [naen_50_20].
Lemma nawe50_20 : StartupHSMach.HSM.warm_list naen_50_20 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_50_21 : list kentry := AxSymExec3B.AX2B.entriesG nabc_50 (fst naxc_50_0) nagl_50 (StartupHSMach.HSM.win (s_know nafs_50) 21 48 (length (s_know nafs_50))) (StartupHSMach.HSM.win (fst (fst nasc_50)) 21 48 (length (s_know nafs_50))).
Local Strategy expand [naen_50_21].
Lemma nawe50_21 : StartupHSMach.HSM.warm_list naen_50_21 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_50_22 : list kentry := AxSymExec3B.AX2B.entriesG nabc_50 (fst naxc_50_0) nagl_50 (StartupHSMach.HSM.win (s_know nafs_50) 22 48 (length (s_know nafs_50))) (StartupHSMach.HSM.win (fst (fst nasc_50)) 22 48 (length (s_know nafs_50))).
Local Strategy expand [naen_50_22].
Lemma nawe50_22 : StartupHSMach.HSM.warm_list naen_50_22 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_50_23 : list kentry := AxSymExec3B.AX2B.entriesG nabc_50 (fst naxc_50_0) nagl_50 (StartupHSMach.HSM.win (s_know nafs_50) 23 48 (length (s_know nafs_50))) (StartupHSMach.HSM.win (fst (fst nasc_50)) 23 48 (length (s_know nafs_50))).
Local Strategy expand [naen_50_23].
Lemma nawe50_23 : StartupHSMach.HSM.warm_list naen_50_23 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_50_24 : list kentry := AxSymExec3B.AX2B.entriesG nabc_50 (fst naxc_50_0) nagl_50 (StartupHSMach.HSM.win (s_know nafs_50) 24 48 (length (s_know nafs_50))) (StartupHSMach.HSM.win (fst (fst nasc_50)) 24 48 (length (s_know nafs_50))).
Local Strategy expand [naen_50_24].
Lemma nawe50_24 : StartupHSMach.HSM.warm_list naen_50_24 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_50_25 : list kentry := AxSymExec3B.AX2B.entriesG nabc_50 (fst naxc_50_0) nagl_50 (StartupHSMach.HSM.win (s_know nafs_50) 25 48 (length (s_know nafs_50))) (StartupHSMach.HSM.win (fst (fst nasc_50)) 25 48 (length (s_know nafs_50))).
Local Strategy expand [naen_50_25].
Lemma nawe50_25 : StartupHSMach.HSM.warm_list naen_50_25 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_50_26 : list kentry := AxSymExec3B.AX2B.entriesG nabc_50 (fst naxc_50_0) nagl_50 (StartupHSMach.HSM.win (s_know nafs_50) 26 48 (length (s_know nafs_50))) (StartupHSMach.HSM.win (fst (fst nasc_50)) 26 48 (length (s_know nafs_50))).
Local Strategy expand [naen_50_26].
Lemma nawe50_26 : StartupHSMach.HSM.warm_list naen_50_26 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_50_27 : list kentry := AxSymExec3B.AX2B.entriesG nabc_50 (fst naxc_50_0) nagl_50 (StartupHSMach.HSM.win (s_know nafs_50) 27 48 (length (s_know nafs_50))) (StartupHSMach.HSM.win (fst (fst nasc_50)) 27 48 (length (s_know nafs_50))).
Local Strategy expand [naen_50_27].
Lemma nawe50_27 : StartupHSMach.HSM.warm_list naen_50_27 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_50_28 : list kentry := AxSymExec3B.AX2B.entriesG nabc_50 (fst naxc_50_0) nagl_50 (StartupHSMach.HSM.win (s_know nafs_50) 28 48 (length (s_know nafs_50))) (StartupHSMach.HSM.win (fst (fst nasc_50)) 28 48 (length (s_know nafs_50))).
Local Strategy expand [naen_50_28].
Lemma nawe50_28 : StartupHSMach.HSM.warm_list naen_50_28 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_50_29 : list kentry := AxSymExec3B.AX2B.entriesG nabc_50 (fst naxc_50_0) nagl_50 (StartupHSMach.HSM.win (s_know nafs_50) 29 48 (length (s_know nafs_50))) (StartupHSMach.HSM.win (fst (fst nasc_50)) 29 48 (length (s_know nafs_50))).
Local Strategy expand [naen_50_29].
Lemma nawe50_29 : StartupHSMach.HSM.warm_list naen_50_29 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_50_30 : list kentry := AxSymExec3B.AX2B.entriesG nabc_50 (fst naxc_50_0) nagl_50 (StartupHSMach.HSM.win (s_know nafs_50) 30 48 (length (s_know nafs_50))) (StartupHSMach.HSM.win (fst (fst nasc_50)) 30 48 (length (s_know nafs_50))).
Local Strategy expand [naen_50_30].
Lemma nawe50_30 : StartupHSMach.HSM.warm_list naen_50_30 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_50_31 : list kentry := AxSymExec3B.AX2B.entriesG nabc_50 (fst naxc_50_0) nagl_50 (StartupHSMach.HSM.win (s_know nafs_50) 31 48 (length (s_know nafs_50))) (StartupHSMach.HSM.win (fst (fst nasc_50)) 31 48 (length (s_know nafs_50))).
Local Strategy expand [naen_50_31].
Lemma nawe50_31 : StartupHSMach.HSM.warm_list naen_50_31 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_50_32 : list kentry := AxSymExec3B.AX2B.entriesG nabc_50 (fst naxc_50_0) nagl_50 (StartupHSMach.HSM.win (s_know nafs_50) 32 48 (length (s_know nafs_50))) (StartupHSMach.HSM.win (fst (fst nasc_50)) 32 48 (length (s_know nafs_50))).
Local Strategy expand [naen_50_32].
Lemma nawe50_32 : StartupHSMach.HSM.warm_list naen_50_32 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_50_33 : list kentry := AxSymExec3B.AX2B.entriesG nabc_50 (fst naxc_50_0) nagl_50 (StartupHSMach.HSM.win (s_know nafs_50) 33 48 (length (s_know nafs_50))) (StartupHSMach.HSM.win (fst (fst nasc_50)) 33 48 (length (s_know nafs_50))).
Local Strategy expand [naen_50_33].
Lemma nawe50_33 : StartupHSMach.HSM.warm_list naen_50_33 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_50_34 : list kentry := AxSymExec3B.AX2B.entriesG nabc_50 (fst naxc_50_0) nagl_50 (StartupHSMach.HSM.win (s_know nafs_50) 34 48 (length (s_know nafs_50))) (StartupHSMach.HSM.win (fst (fst nasc_50)) 34 48 (length (s_know nafs_50))).
Local Strategy expand [naen_50_34].
Lemma nawe50_34 : StartupHSMach.HSM.warm_list naen_50_34 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_50_35 : list kentry := AxSymExec3B.AX2B.entriesG nabc_50 (fst naxc_50_0) nagl_50 (StartupHSMach.HSM.win (s_know nafs_50) 35 48 (length (s_know nafs_50))) (StartupHSMach.HSM.win (fst (fst nasc_50)) 35 48 (length (s_know nafs_50))).
Local Strategy expand [naen_50_35].
Lemma nawe50_35 : StartupHSMach.HSM.warm_list naen_50_35 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_50_36 : list kentry := AxSymExec3B.AX2B.entriesG nabc_50 (fst naxc_50_0) nagl_50 (StartupHSMach.HSM.win (s_know nafs_50) 36 48 (length (s_know nafs_50))) (StartupHSMach.HSM.win (fst (fst nasc_50)) 36 48 (length (s_know nafs_50))).
Local Strategy expand [naen_50_36].
Lemma nawe50_36 : StartupHSMach.HSM.warm_list naen_50_36 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_50_37 : list kentry := AxSymExec3B.AX2B.entriesG nabc_50 (fst naxc_50_0) nagl_50 (StartupHSMach.HSM.win (s_know nafs_50) 37 48 (length (s_know nafs_50))) (StartupHSMach.HSM.win (fst (fst nasc_50)) 37 48 (length (s_know nafs_50))).
Local Strategy expand [naen_50_37].
Lemma nawe50_37 : StartupHSMach.HSM.warm_list naen_50_37 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_50_38 : list kentry := AxSymExec3B.AX2B.entriesG nabc_50 (fst naxc_50_0) nagl_50 (StartupHSMach.HSM.win (s_know nafs_50) 38 48 (length (s_know nafs_50))) (StartupHSMach.HSM.win (fst (fst nasc_50)) 38 48 (length (s_know nafs_50))).
Local Strategy expand [naen_50_38].
Lemma nawe50_38 : StartupHSMach.HSM.warm_list naen_50_38 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_50_39 : list kentry := AxSymExec3B.AX2B.entriesG nabc_50 (fst naxc_50_0) nagl_50 (StartupHSMach.HSM.win (s_know nafs_50) 39 48 (length (s_know nafs_50))) (StartupHSMach.HSM.win (fst (fst nasc_50)) 39 48 (length (s_know nafs_50))).
Local Strategy expand [naen_50_39].
Lemma nawe50_39 : StartupHSMach.HSM.warm_list naen_50_39 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_50_40 : list kentry := AxSymExec3B.AX2B.entriesG nabc_50 (fst naxc_50_0) nagl_50 (StartupHSMach.HSM.win (s_know nafs_50) 40 48 (length (s_know nafs_50))) (StartupHSMach.HSM.win (fst (fst nasc_50)) 40 48 (length (s_know nafs_50))).
Local Strategy expand [naen_50_40].
Lemma nawe50_40 : StartupHSMach.HSM.warm_list naen_50_40 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_50_41 : list kentry := AxSymExec3B.AX2B.entriesG nabc_50 (fst naxc_50_0) nagl_50 (StartupHSMach.HSM.win (s_know nafs_50) 41 48 (length (s_know nafs_50))) (StartupHSMach.HSM.win (fst (fst nasc_50)) 41 48 (length (s_know nafs_50))).
Local Strategy expand [naen_50_41].
Lemma nawe50_41 : StartupHSMach.HSM.warm_list naen_50_41 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_50_42 : list kentry := AxSymExec3B.AX2B.entriesG nabc_50 (fst naxc_50_0) nagl_50 (StartupHSMach.HSM.win (s_know nafs_50) 42 48 (length (s_know nafs_50))) (StartupHSMach.HSM.win (fst (fst nasc_50)) 42 48 (length (s_know nafs_50))).
Local Strategy expand [naen_50_42].
Lemma nawe50_42 : StartupHSMach.HSM.warm_list naen_50_42 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_50_43 : list kentry := AxSymExec3B.AX2B.entriesG nabc_50 (fst naxc_50_0) nagl_50 (StartupHSMach.HSM.win (s_know nafs_50) 43 48 (length (s_know nafs_50))) (StartupHSMach.HSM.win (fst (fst nasc_50)) 43 48 (length (s_know nafs_50))).
Local Strategy expand [naen_50_43].
Lemma nawe50_43 : StartupHSMach.HSM.warm_list naen_50_43 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_50_44 : list kentry := AxSymExec3B.AX2B.entriesG nabc_50 (fst naxc_50_0) nagl_50 (StartupHSMach.HSM.win (s_know nafs_50) 44 48 (length (s_know nafs_50))) (StartupHSMach.HSM.win (fst (fst nasc_50)) 44 48 (length (s_know nafs_50))).
Local Strategy expand [naen_50_44].
Lemma nawe50_44 : StartupHSMach.HSM.warm_list naen_50_44 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_50_45 : list kentry := AxSymExec3B.AX2B.entriesG nabc_50 (fst naxc_50_0) nagl_50 (StartupHSMach.HSM.win (s_know nafs_50) 45 48 (length (s_know nafs_50))) (StartupHSMach.HSM.win (fst (fst nasc_50)) 45 48 (length (s_know nafs_50))).
Local Strategy expand [naen_50_45].
Lemma nawe50_45 : StartupHSMach.HSM.warm_list naen_50_45 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_50_46 : list kentry := AxSymExec3B.AX2B.entriesG nabc_50 (fst naxc_50_0) nagl_50 (StartupHSMach.HSM.win (s_know nafs_50) 46 48 (length (s_know nafs_50))) (StartupHSMach.HSM.win (fst (fst nasc_50)) 46 48 (length (s_know nafs_50))).
Local Strategy expand [naen_50_46].
Lemma nawe50_46 : StartupHSMach.HSM.warm_list naen_50_46 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_50_47 : list kentry := AxSymExec3B.AX2B.entriesG nabc_50 (fst naxc_50_0) nagl_50 (StartupHSMach.HSM.win (s_know nafs_50) 47 48 (length (s_know nafs_50))) (StartupHSMach.HSM.win (fst (fst nasc_50)) 47 48 (length (s_know nafs_50))).
Local Strategy expand [naen_50_47].
Lemma nawe50_47 : StartupHSMach.HSM.warm_list naen_50_47 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_50 : list kentry := concat [naen_50_0; naen_50_1; naen_50_2; naen_50_3; naen_50_4; naen_50_5; naen_50_6; naen_50_7; naen_50_8; naen_50_9; naen_50_10; naen_50_11; naen_50_12; naen_50_13; naen_50_14; naen_50_15; naen_50_16; naen_50_17; naen_50_18; naen_50_19; naen_50_20; naen_50_21; naen_50_22; naen_50_23; naen_50_24; naen_50_25; naen_50_26; naen_50_27; naen_50_28; naen_50_29; naen_50_30; naen_50_31; naen_50_32; naen_50_33; naen_50_34; naen_50_35; naen_50_36; naen_50_37; naen_50_38; naen_50_39; naen_50_40; naen_50_41; naen_50_42; naen_50_43; naen_50_44; naen_50_45; naen_50_46; naen_50_47].
Local Strategy expand [naen_50].
Lemma naeE50 : AxSymExec3B.AX2B.entriesG nabc_50 (fst naxc_50_0) nagl_50 (s_know nafs_50) (fst (fst nasc_50)) = naen_50.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win nabc_50 (fst naxc_50_0) nagl_50 (s_know nafs_50) (fst (fst nasc_50)) 48 eq_refl). reflexivity. Qed.
Definition nast_50 : acs := StartupHSMach.HSM.cl_mk NX0 nast_49 nafs_50 (StartupHSMach.HSM.cl_kn nafs_50 nalg_50 (StartupHSMach.HSM.cl_sp nabc_50 naxc_50_0) naen_50).
Local Strategy expand [nast_50].
Lemma nawa50 : StartupHSMach.HSM.warm_acs nast_50 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naq_50 : plan := StartupHSMach.HSM.rest 1 naq_49.
Local Strategy expand [naq_50].
Lemma nagE50 : StartupHSMach.HSM.cl_log nafs_50 = nalg_50.
Proof. exact eq_refl. Qed.
Lemma naxF50 : StartupHSMach.HSM.cl_stx nabc_50 nalg_50 = naxc_50_0.
Proof. exact naxE50. Qed.
Lemma nasE50 : StartupHSMach.HSM.cl_scan nabc_50 nafs_50 naxc_50_0 = nasc_50.
Proof. exact eq_refl. Qed.
Lemma nalE50 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd nasc_50)) (fst naxc_50_0) = nagl_50.
Proof. exact eq_refl. Qed.
Lemma naeF50 : StartupHSMach.HSM.cl_en nabc_50 nafs_50 naxc_50_0 (StartupHSMach.HSM.cl_scan nabc_50 nafs_50 naxc_50_0) = naen_50.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite nasE50. rewrite nalE50. exact naeE50. Qed.
Lemma nacc50 : StartupHSRunCut.RCUT.rcut_close NX0 nabc_50 nast_49 nafs_50 = Some nast_50.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts NX0 nabc_50 nast_49 nafs_50). rewrite nagE50. rewrite naxF50. rewrite naeF50. exact eq_refl. Qed.
Lemma nara50 : StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_50 nakx_50 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_49 ++ STOPS BOTH) (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat (StartupHSRunCut.RCUT.rcut_start nast_49) = nal_50_7.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_50_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_50_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_50_3; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_50_4; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_50_5; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_50_6; reflexivity|]. unfold nal_50_7; reflexivity. Qed.
Lemma nabk50 : StartupHSRunCut.RCUT.rcut_bc nast_49 = nabc_50.
Proof. unfold nabc_50. reflexivity. Qed.
Lemma nakk50 : StartupHSRunCut.RCUT.rcut_kx nast_49 = nakx_50.
Proof. unfold nakx_50. reflexivity. Qed.
Lemma naqr50 : naq_49 = PRun (AsanStartupCertNCm.NCM.pr_stops naq_49) (AsanStartupCertNCm.NCM.pr_k naq_49).
Proof. vm_cast_no_check (@eq_refl plan naq_49). Qed.
Lemma nafk50 : fresh_ok NX0 nast_49 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nalq50 : Nat.leb (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae50 : CK 2951 nast_49 naq_49 = CK 2950 nast_50 naq_50.
Proof. pose proof nacc50 as H0. unfold nafs_50 in H0. refine (eq_trans (f_equal (fun p => CK 2951 nast_49 p) naqr50) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2950 nast_49 (AsanStartupCertNCm.NCM.pr_stops naq_49) (AsanStartupCertNCm.NCM.pr_k naq_49) (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat nabc_50 nakx_50 nal_50_7 nast_50 nabk50 nakk50 nafk50 nalq50 nara50 H0) as H. change (AsanStartupCertNCm.NCM.pr_k naq_49) with naq_50 in H. exact H. Qed.
Definition nabc_51 := StartupHSRunCut.RCUT.rcut_bc nast_50.
Local Strategy expand [nabc_51].
Definition nakx_51 := StartupHSRunCut.RCUT.rcut_kx nast_50.
Local Strategy expand [nakx_51].
Definition nal_51_1 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_51 nakx_51 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_50 ++ STOPS BOTH) 400 (StartupHSRunCut.RCUT.rcut_start nast_50).
Local Strategy expand [nal_51_1].
Lemma naw51_1 : AsanStartupCertNCm.NCM.warm_rcl nal_51_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_51_2 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_51 nakx_51 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_50 ++ STOPS BOTH) 400 nal_51_1.
Local Strategy expand [nal_51_2].
Lemma naw51_2 : AsanStartupCertNCm.NCM.warm_rcl nal_51_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_51_3 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_51 nakx_51 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_50 ++ STOPS BOTH) 400 nal_51_2.
Local Strategy expand [nal_51_3].
Lemma naw51_3 : AsanStartupCertNCm.NCM.warm_rcl nal_51_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_51_4 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_51 nakx_51 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_50 ++ STOPS BOTH) 400 nal_51_3.
Local Strategy expand [nal_51_4].
Lemma naw51_4 : AsanStartupCertNCm.NCM.warm_rcl nal_51_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_51_5 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_51 nakx_51 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_50 ++ STOPS BOTH) 400 nal_51_4.
Local Strategy expand [nal_51_5].
Lemma naw51_5 : AsanStartupCertNCm.NCM.warm_rcl nal_51_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_51_6 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_51 nakx_51 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_50 ++ STOPS BOTH) 400 nal_51_5.
Local Strategy expand [nal_51_6].
Lemma naw51_6 : AsanStartupCertNCm.NCM.warm_rcl nal_51_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_51_7 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_51 nakx_51 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_50 ++ STOPS BOTH) 400 nal_51_6.
Local Strategy expand [nal_51_7].
Lemma naw51_7 : AsanStartupCertNCm.NCM.warm_rcl nal_51_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nafs_51 : sym_state := StartupHSRunCut.RCUT.rcut_fin ASEGS nabc_51 nakx_51 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_50 ++ STOPS BOTH) (BF - (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat) nal_51_7.
Local Strategy expand [nafs_51].
Lemma nawf51 : StartupHSMach.HSM.warm_ss nafs_51 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nalg_51 : list sentry := StartupHSMach.HSM.cl_log nafs_51.
Local Strategy expand [nalg_51].
Lemma nawg51 : StartupHSMach.HSM.warm_list nalg_51 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_51_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [naxc_51_8].
Definition naxc_51_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_51 (StartupHSMach.HSM.win nalg_51 7 8 (length nalg_51)) naxc_51_8.
Local Strategy expand [naxc_51_7].
Lemma nawx51_7 : StartupHSMach.HSM.warm_pair naxc_51_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_51_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_51 (StartupHSMach.HSM.win nalg_51 6 8 (length nalg_51)) naxc_51_7.
Local Strategy expand [naxc_51_6].
Lemma nawx51_6 : StartupHSMach.HSM.warm_pair naxc_51_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_51_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_51 (StartupHSMach.HSM.win nalg_51 5 8 (length nalg_51)) naxc_51_6.
Local Strategy expand [naxc_51_5].
Lemma nawx51_5 : StartupHSMach.HSM.warm_pair naxc_51_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_51_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_51 (StartupHSMach.HSM.win nalg_51 4 8 (length nalg_51)) naxc_51_5.
Local Strategy expand [naxc_51_4].
Lemma nawx51_4 : StartupHSMach.HSM.warm_pair naxc_51_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_51_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_51 (StartupHSMach.HSM.win nalg_51 3 8 (length nalg_51)) naxc_51_4.
Local Strategy expand [naxc_51_3].
Lemma nawx51_3 : StartupHSMach.HSM.warm_pair naxc_51_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_51_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_51 (StartupHSMach.HSM.win nalg_51 2 8 (length nalg_51)) naxc_51_3.
Local Strategy expand [naxc_51_2].
Lemma nawx51_2 : StartupHSMach.HSM.warm_pair naxc_51_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_51_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_51 (StartupHSMach.HSM.win nalg_51 1 8 (length nalg_51)) naxc_51_2.
Local Strategy expand [naxc_51_1].
Lemma nawx51_1 : StartupHSMach.HSM.warm_pair naxc_51_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_51_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_51 (StartupHSMach.HSM.win nalg_51 0 8 (length nalg_51)) naxc_51_1.
Local Strategy expand [naxc_51_0].
Lemma nawx51_0 : StartupHSMach.HSM.warm_pair naxc_51_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma naxE51 : AxSymExec3B.AX2B.mk_stxs nabc_51 nalg_51 AxSymExec3B.AX2B.nt_empty = naxc_51_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win nabc_51 nalg_51 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition nasc_51 := StartupHSMach.HSM.cl_scan nabc_51 nafs_51 naxc_51_0.
Local Strategy expand [nasc_51].
Lemma naws51 : StartupHSMach.HSM.warm_pair nasc_51 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nagl_51 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd nasc_51)) (fst naxc_51_0).
Local Strategy expand [nagl_51].
Lemma nawl51 : AsanStartupCertN2k.N2K.warm_pt nagl_51 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_51_0 : list kentry := AxSymExec3B.AX2B.entriesG nabc_51 (fst naxc_51_0) nagl_51 (StartupHSMach.HSM.win (s_know nafs_51) 0 48 (length (s_know nafs_51))) (StartupHSMach.HSM.win (fst (fst nasc_51)) 0 48 (length (s_know nafs_51))).
Local Strategy expand [naen_51_0].
Lemma nawe51_0 : StartupHSMach.HSM.warm_list naen_51_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_51_1 : list kentry := AxSymExec3B.AX2B.entriesG nabc_51 (fst naxc_51_0) nagl_51 (StartupHSMach.HSM.win (s_know nafs_51) 1 48 (length (s_know nafs_51))) (StartupHSMach.HSM.win (fst (fst nasc_51)) 1 48 (length (s_know nafs_51))).
Local Strategy expand [naen_51_1].
Lemma nawe51_1 : StartupHSMach.HSM.warm_list naen_51_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_51_2 : list kentry := AxSymExec3B.AX2B.entriesG nabc_51 (fst naxc_51_0) nagl_51 (StartupHSMach.HSM.win (s_know nafs_51) 2 48 (length (s_know nafs_51))) (StartupHSMach.HSM.win (fst (fst nasc_51)) 2 48 (length (s_know nafs_51))).
Local Strategy expand [naen_51_2].
Lemma nawe51_2 : StartupHSMach.HSM.warm_list naen_51_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_51_3 : list kentry := AxSymExec3B.AX2B.entriesG nabc_51 (fst naxc_51_0) nagl_51 (StartupHSMach.HSM.win (s_know nafs_51) 3 48 (length (s_know nafs_51))) (StartupHSMach.HSM.win (fst (fst nasc_51)) 3 48 (length (s_know nafs_51))).
Local Strategy expand [naen_51_3].
Lemma nawe51_3 : StartupHSMach.HSM.warm_list naen_51_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_51_4 : list kentry := AxSymExec3B.AX2B.entriesG nabc_51 (fst naxc_51_0) nagl_51 (StartupHSMach.HSM.win (s_know nafs_51) 4 48 (length (s_know nafs_51))) (StartupHSMach.HSM.win (fst (fst nasc_51)) 4 48 (length (s_know nafs_51))).
Local Strategy expand [naen_51_4].
Lemma nawe51_4 : StartupHSMach.HSM.warm_list naen_51_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_51_5 : list kentry := AxSymExec3B.AX2B.entriesG nabc_51 (fst naxc_51_0) nagl_51 (StartupHSMach.HSM.win (s_know nafs_51) 5 48 (length (s_know nafs_51))) (StartupHSMach.HSM.win (fst (fst nasc_51)) 5 48 (length (s_know nafs_51))).
Local Strategy expand [naen_51_5].
Lemma nawe51_5 : StartupHSMach.HSM.warm_list naen_51_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_51_6 : list kentry := AxSymExec3B.AX2B.entriesG nabc_51 (fst naxc_51_0) nagl_51 (StartupHSMach.HSM.win (s_know nafs_51) 6 48 (length (s_know nafs_51))) (StartupHSMach.HSM.win (fst (fst nasc_51)) 6 48 (length (s_know nafs_51))).
Local Strategy expand [naen_51_6].
Lemma nawe51_6 : StartupHSMach.HSM.warm_list naen_51_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_51_7 : list kentry := AxSymExec3B.AX2B.entriesG nabc_51 (fst naxc_51_0) nagl_51 (StartupHSMach.HSM.win (s_know nafs_51) 7 48 (length (s_know nafs_51))) (StartupHSMach.HSM.win (fst (fst nasc_51)) 7 48 (length (s_know nafs_51))).
Local Strategy expand [naen_51_7].
Lemma nawe51_7 : StartupHSMach.HSM.warm_list naen_51_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_51_8 : list kentry := AxSymExec3B.AX2B.entriesG nabc_51 (fst naxc_51_0) nagl_51 (StartupHSMach.HSM.win (s_know nafs_51) 8 48 (length (s_know nafs_51))) (StartupHSMach.HSM.win (fst (fst nasc_51)) 8 48 (length (s_know nafs_51))).
Local Strategy expand [naen_51_8].
Lemma nawe51_8 : StartupHSMach.HSM.warm_list naen_51_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_51_9 : list kentry := AxSymExec3B.AX2B.entriesG nabc_51 (fst naxc_51_0) nagl_51 (StartupHSMach.HSM.win (s_know nafs_51) 9 48 (length (s_know nafs_51))) (StartupHSMach.HSM.win (fst (fst nasc_51)) 9 48 (length (s_know nafs_51))).
Local Strategy expand [naen_51_9].
Lemma nawe51_9 : StartupHSMach.HSM.warm_list naen_51_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_51_10 : list kentry := AxSymExec3B.AX2B.entriesG nabc_51 (fst naxc_51_0) nagl_51 (StartupHSMach.HSM.win (s_know nafs_51) 10 48 (length (s_know nafs_51))) (StartupHSMach.HSM.win (fst (fst nasc_51)) 10 48 (length (s_know nafs_51))).
Local Strategy expand [naen_51_10].
Lemma nawe51_10 : StartupHSMach.HSM.warm_list naen_51_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_51_11 : list kentry := AxSymExec3B.AX2B.entriesG nabc_51 (fst naxc_51_0) nagl_51 (StartupHSMach.HSM.win (s_know nafs_51) 11 48 (length (s_know nafs_51))) (StartupHSMach.HSM.win (fst (fst nasc_51)) 11 48 (length (s_know nafs_51))).
Local Strategy expand [naen_51_11].
Lemma nawe51_11 : StartupHSMach.HSM.warm_list naen_51_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_51_12 : list kentry := AxSymExec3B.AX2B.entriesG nabc_51 (fst naxc_51_0) nagl_51 (StartupHSMach.HSM.win (s_know nafs_51) 12 48 (length (s_know nafs_51))) (StartupHSMach.HSM.win (fst (fst nasc_51)) 12 48 (length (s_know nafs_51))).
Local Strategy expand [naen_51_12].
Lemma nawe51_12 : StartupHSMach.HSM.warm_list naen_51_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_51_13 : list kentry := AxSymExec3B.AX2B.entriesG nabc_51 (fst naxc_51_0) nagl_51 (StartupHSMach.HSM.win (s_know nafs_51) 13 48 (length (s_know nafs_51))) (StartupHSMach.HSM.win (fst (fst nasc_51)) 13 48 (length (s_know nafs_51))).
Local Strategy expand [naen_51_13].
Lemma nawe51_13 : StartupHSMach.HSM.warm_list naen_51_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_51_14 : list kentry := AxSymExec3B.AX2B.entriesG nabc_51 (fst naxc_51_0) nagl_51 (StartupHSMach.HSM.win (s_know nafs_51) 14 48 (length (s_know nafs_51))) (StartupHSMach.HSM.win (fst (fst nasc_51)) 14 48 (length (s_know nafs_51))).
Local Strategy expand [naen_51_14].
Lemma nawe51_14 : StartupHSMach.HSM.warm_list naen_51_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_51_15 : list kentry := AxSymExec3B.AX2B.entriesG nabc_51 (fst naxc_51_0) nagl_51 (StartupHSMach.HSM.win (s_know nafs_51) 15 48 (length (s_know nafs_51))) (StartupHSMach.HSM.win (fst (fst nasc_51)) 15 48 (length (s_know nafs_51))).
Local Strategy expand [naen_51_15].
Lemma nawe51_15 : StartupHSMach.HSM.warm_list naen_51_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_51_16 : list kentry := AxSymExec3B.AX2B.entriesG nabc_51 (fst naxc_51_0) nagl_51 (StartupHSMach.HSM.win (s_know nafs_51) 16 48 (length (s_know nafs_51))) (StartupHSMach.HSM.win (fst (fst nasc_51)) 16 48 (length (s_know nafs_51))).
Local Strategy expand [naen_51_16].
Lemma nawe51_16 : StartupHSMach.HSM.warm_list naen_51_16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_51_17 : list kentry := AxSymExec3B.AX2B.entriesG nabc_51 (fst naxc_51_0) nagl_51 (StartupHSMach.HSM.win (s_know nafs_51) 17 48 (length (s_know nafs_51))) (StartupHSMach.HSM.win (fst (fst nasc_51)) 17 48 (length (s_know nafs_51))).
Local Strategy expand [naen_51_17].
Lemma nawe51_17 : StartupHSMach.HSM.warm_list naen_51_17 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_51_18 : list kentry := AxSymExec3B.AX2B.entriesG nabc_51 (fst naxc_51_0) nagl_51 (StartupHSMach.HSM.win (s_know nafs_51) 18 48 (length (s_know nafs_51))) (StartupHSMach.HSM.win (fst (fst nasc_51)) 18 48 (length (s_know nafs_51))).
Local Strategy expand [naen_51_18].
Lemma nawe51_18 : StartupHSMach.HSM.warm_list naen_51_18 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_51_19 : list kentry := AxSymExec3B.AX2B.entriesG nabc_51 (fst naxc_51_0) nagl_51 (StartupHSMach.HSM.win (s_know nafs_51) 19 48 (length (s_know nafs_51))) (StartupHSMach.HSM.win (fst (fst nasc_51)) 19 48 (length (s_know nafs_51))).
Local Strategy expand [naen_51_19].
Lemma nawe51_19 : StartupHSMach.HSM.warm_list naen_51_19 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_51_20 : list kentry := AxSymExec3B.AX2B.entriesG nabc_51 (fst naxc_51_0) nagl_51 (StartupHSMach.HSM.win (s_know nafs_51) 20 48 (length (s_know nafs_51))) (StartupHSMach.HSM.win (fst (fst nasc_51)) 20 48 (length (s_know nafs_51))).
Local Strategy expand [naen_51_20].
Lemma nawe51_20 : StartupHSMach.HSM.warm_list naen_51_20 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_51_21 : list kentry := AxSymExec3B.AX2B.entriesG nabc_51 (fst naxc_51_0) nagl_51 (StartupHSMach.HSM.win (s_know nafs_51) 21 48 (length (s_know nafs_51))) (StartupHSMach.HSM.win (fst (fst nasc_51)) 21 48 (length (s_know nafs_51))).
Local Strategy expand [naen_51_21].
Lemma nawe51_21 : StartupHSMach.HSM.warm_list naen_51_21 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_51_22 : list kentry := AxSymExec3B.AX2B.entriesG nabc_51 (fst naxc_51_0) nagl_51 (StartupHSMach.HSM.win (s_know nafs_51) 22 48 (length (s_know nafs_51))) (StartupHSMach.HSM.win (fst (fst nasc_51)) 22 48 (length (s_know nafs_51))).
Local Strategy expand [naen_51_22].
Lemma nawe51_22 : StartupHSMach.HSM.warm_list naen_51_22 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_51_23 : list kentry := AxSymExec3B.AX2B.entriesG nabc_51 (fst naxc_51_0) nagl_51 (StartupHSMach.HSM.win (s_know nafs_51) 23 48 (length (s_know nafs_51))) (StartupHSMach.HSM.win (fst (fst nasc_51)) 23 48 (length (s_know nafs_51))).
Local Strategy expand [naen_51_23].
Lemma nawe51_23 : StartupHSMach.HSM.warm_list naen_51_23 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_51_24 : list kentry := AxSymExec3B.AX2B.entriesG nabc_51 (fst naxc_51_0) nagl_51 (StartupHSMach.HSM.win (s_know nafs_51) 24 48 (length (s_know nafs_51))) (StartupHSMach.HSM.win (fst (fst nasc_51)) 24 48 (length (s_know nafs_51))).
Local Strategy expand [naen_51_24].
Lemma nawe51_24 : StartupHSMach.HSM.warm_list naen_51_24 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_51_25 : list kentry := AxSymExec3B.AX2B.entriesG nabc_51 (fst naxc_51_0) nagl_51 (StartupHSMach.HSM.win (s_know nafs_51) 25 48 (length (s_know nafs_51))) (StartupHSMach.HSM.win (fst (fst nasc_51)) 25 48 (length (s_know nafs_51))).
Local Strategy expand [naen_51_25].
Lemma nawe51_25 : StartupHSMach.HSM.warm_list naen_51_25 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_51_26 : list kentry := AxSymExec3B.AX2B.entriesG nabc_51 (fst naxc_51_0) nagl_51 (StartupHSMach.HSM.win (s_know nafs_51) 26 48 (length (s_know nafs_51))) (StartupHSMach.HSM.win (fst (fst nasc_51)) 26 48 (length (s_know nafs_51))).
Local Strategy expand [naen_51_26].
Lemma nawe51_26 : StartupHSMach.HSM.warm_list naen_51_26 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_51_27 : list kentry := AxSymExec3B.AX2B.entriesG nabc_51 (fst naxc_51_0) nagl_51 (StartupHSMach.HSM.win (s_know nafs_51) 27 48 (length (s_know nafs_51))) (StartupHSMach.HSM.win (fst (fst nasc_51)) 27 48 (length (s_know nafs_51))).
Local Strategy expand [naen_51_27].
Lemma nawe51_27 : StartupHSMach.HSM.warm_list naen_51_27 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_51_28 : list kentry := AxSymExec3B.AX2B.entriesG nabc_51 (fst naxc_51_0) nagl_51 (StartupHSMach.HSM.win (s_know nafs_51) 28 48 (length (s_know nafs_51))) (StartupHSMach.HSM.win (fst (fst nasc_51)) 28 48 (length (s_know nafs_51))).
Local Strategy expand [naen_51_28].
Lemma nawe51_28 : StartupHSMach.HSM.warm_list naen_51_28 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_51_29 : list kentry := AxSymExec3B.AX2B.entriesG nabc_51 (fst naxc_51_0) nagl_51 (StartupHSMach.HSM.win (s_know nafs_51) 29 48 (length (s_know nafs_51))) (StartupHSMach.HSM.win (fst (fst nasc_51)) 29 48 (length (s_know nafs_51))).
Local Strategy expand [naen_51_29].
Lemma nawe51_29 : StartupHSMach.HSM.warm_list naen_51_29 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_51_30 : list kentry := AxSymExec3B.AX2B.entriesG nabc_51 (fst naxc_51_0) nagl_51 (StartupHSMach.HSM.win (s_know nafs_51) 30 48 (length (s_know nafs_51))) (StartupHSMach.HSM.win (fst (fst nasc_51)) 30 48 (length (s_know nafs_51))).
Local Strategy expand [naen_51_30].
Lemma nawe51_30 : StartupHSMach.HSM.warm_list naen_51_30 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_51_31 : list kentry := AxSymExec3B.AX2B.entriesG nabc_51 (fst naxc_51_0) nagl_51 (StartupHSMach.HSM.win (s_know nafs_51) 31 48 (length (s_know nafs_51))) (StartupHSMach.HSM.win (fst (fst nasc_51)) 31 48 (length (s_know nafs_51))).
Local Strategy expand [naen_51_31].
Lemma nawe51_31 : StartupHSMach.HSM.warm_list naen_51_31 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_51_32 : list kentry := AxSymExec3B.AX2B.entriesG nabc_51 (fst naxc_51_0) nagl_51 (StartupHSMach.HSM.win (s_know nafs_51) 32 48 (length (s_know nafs_51))) (StartupHSMach.HSM.win (fst (fst nasc_51)) 32 48 (length (s_know nafs_51))).
Local Strategy expand [naen_51_32].
Lemma nawe51_32 : StartupHSMach.HSM.warm_list naen_51_32 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_51_33 : list kentry := AxSymExec3B.AX2B.entriesG nabc_51 (fst naxc_51_0) nagl_51 (StartupHSMach.HSM.win (s_know nafs_51) 33 48 (length (s_know nafs_51))) (StartupHSMach.HSM.win (fst (fst nasc_51)) 33 48 (length (s_know nafs_51))).
Local Strategy expand [naen_51_33].
Lemma nawe51_33 : StartupHSMach.HSM.warm_list naen_51_33 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_51_34 : list kentry := AxSymExec3B.AX2B.entriesG nabc_51 (fst naxc_51_0) nagl_51 (StartupHSMach.HSM.win (s_know nafs_51) 34 48 (length (s_know nafs_51))) (StartupHSMach.HSM.win (fst (fst nasc_51)) 34 48 (length (s_know nafs_51))).
Local Strategy expand [naen_51_34].
Lemma nawe51_34 : StartupHSMach.HSM.warm_list naen_51_34 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_51_35 : list kentry := AxSymExec3B.AX2B.entriesG nabc_51 (fst naxc_51_0) nagl_51 (StartupHSMach.HSM.win (s_know nafs_51) 35 48 (length (s_know nafs_51))) (StartupHSMach.HSM.win (fst (fst nasc_51)) 35 48 (length (s_know nafs_51))).
Local Strategy expand [naen_51_35].
Lemma nawe51_35 : StartupHSMach.HSM.warm_list naen_51_35 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_51_36 : list kentry := AxSymExec3B.AX2B.entriesG nabc_51 (fst naxc_51_0) nagl_51 (StartupHSMach.HSM.win (s_know nafs_51) 36 48 (length (s_know nafs_51))) (StartupHSMach.HSM.win (fst (fst nasc_51)) 36 48 (length (s_know nafs_51))).
Local Strategy expand [naen_51_36].
Lemma nawe51_36 : StartupHSMach.HSM.warm_list naen_51_36 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_51_37 : list kentry := AxSymExec3B.AX2B.entriesG nabc_51 (fst naxc_51_0) nagl_51 (StartupHSMach.HSM.win (s_know nafs_51) 37 48 (length (s_know nafs_51))) (StartupHSMach.HSM.win (fst (fst nasc_51)) 37 48 (length (s_know nafs_51))).
Local Strategy expand [naen_51_37].
Lemma nawe51_37 : StartupHSMach.HSM.warm_list naen_51_37 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_51_38 : list kentry := AxSymExec3B.AX2B.entriesG nabc_51 (fst naxc_51_0) nagl_51 (StartupHSMach.HSM.win (s_know nafs_51) 38 48 (length (s_know nafs_51))) (StartupHSMach.HSM.win (fst (fst nasc_51)) 38 48 (length (s_know nafs_51))).
Local Strategy expand [naen_51_38].
Lemma nawe51_38 : StartupHSMach.HSM.warm_list naen_51_38 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_51_39 : list kentry := AxSymExec3B.AX2B.entriesG nabc_51 (fst naxc_51_0) nagl_51 (StartupHSMach.HSM.win (s_know nafs_51) 39 48 (length (s_know nafs_51))) (StartupHSMach.HSM.win (fst (fst nasc_51)) 39 48 (length (s_know nafs_51))).
Local Strategy expand [naen_51_39].
Lemma nawe51_39 : StartupHSMach.HSM.warm_list naen_51_39 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_51_40 : list kentry := AxSymExec3B.AX2B.entriesG nabc_51 (fst naxc_51_0) nagl_51 (StartupHSMach.HSM.win (s_know nafs_51) 40 48 (length (s_know nafs_51))) (StartupHSMach.HSM.win (fst (fst nasc_51)) 40 48 (length (s_know nafs_51))).
Local Strategy expand [naen_51_40].
Lemma nawe51_40 : StartupHSMach.HSM.warm_list naen_51_40 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_51_41 : list kentry := AxSymExec3B.AX2B.entriesG nabc_51 (fst naxc_51_0) nagl_51 (StartupHSMach.HSM.win (s_know nafs_51) 41 48 (length (s_know nafs_51))) (StartupHSMach.HSM.win (fst (fst nasc_51)) 41 48 (length (s_know nafs_51))).
Local Strategy expand [naen_51_41].
Lemma nawe51_41 : StartupHSMach.HSM.warm_list naen_51_41 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_51_42 : list kentry := AxSymExec3B.AX2B.entriesG nabc_51 (fst naxc_51_0) nagl_51 (StartupHSMach.HSM.win (s_know nafs_51) 42 48 (length (s_know nafs_51))) (StartupHSMach.HSM.win (fst (fst nasc_51)) 42 48 (length (s_know nafs_51))).
Local Strategy expand [naen_51_42].
Lemma nawe51_42 : StartupHSMach.HSM.warm_list naen_51_42 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_51_43 : list kentry := AxSymExec3B.AX2B.entriesG nabc_51 (fst naxc_51_0) nagl_51 (StartupHSMach.HSM.win (s_know nafs_51) 43 48 (length (s_know nafs_51))) (StartupHSMach.HSM.win (fst (fst nasc_51)) 43 48 (length (s_know nafs_51))).
Local Strategy expand [naen_51_43].
Lemma nawe51_43 : StartupHSMach.HSM.warm_list naen_51_43 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_51_44 : list kentry := AxSymExec3B.AX2B.entriesG nabc_51 (fst naxc_51_0) nagl_51 (StartupHSMach.HSM.win (s_know nafs_51) 44 48 (length (s_know nafs_51))) (StartupHSMach.HSM.win (fst (fst nasc_51)) 44 48 (length (s_know nafs_51))).
Local Strategy expand [naen_51_44].
Lemma nawe51_44 : StartupHSMach.HSM.warm_list naen_51_44 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_51_45 : list kentry := AxSymExec3B.AX2B.entriesG nabc_51 (fst naxc_51_0) nagl_51 (StartupHSMach.HSM.win (s_know nafs_51) 45 48 (length (s_know nafs_51))) (StartupHSMach.HSM.win (fst (fst nasc_51)) 45 48 (length (s_know nafs_51))).
Local Strategy expand [naen_51_45].
Lemma nawe51_45 : StartupHSMach.HSM.warm_list naen_51_45 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_51_46 : list kentry := AxSymExec3B.AX2B.entriesG nabc_51 (fst naxc_51_0) nagl_51 (StartupHSMach.HSM.win (s_know nafs_51) 46 48 (length (s_know nafs_51))) (StartupHSMach.HSM.win (fst (fst nasc_51)) 46 48 (length (s_know nafs_51))).
Local Strategy expand [naen_51_46].
Lemma nawe51_46 : StartupHSMach.HSM.warm_list naen_51_46 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_51_47 : list kentry := AxSymExec3B.AX2B.entriesG nabc_51 (fst naxc_51_0) nagl_51 (StartupHSMach.HSM.win (s_know nafs_51) 47 48 (length (s_know nafs_51))) (StartupHSMach.HSM.win (fst (fst nasc_51)) 47 48 (length (s_know nafs_51))).
Local Strategy expand [naen_51_47].
Lemma nawe51_47 : StartupHSMach.HSM.warm_list naen_51_47 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_51 : list kentry := concat [naen_51_0; naen_51_1; naen_51_2; naen_51_3; naen_51_4; naen_51_5; naen_51_6; naen_51_7; naen_51_8; naen_51_9; naen_51_10; naen_51_11; naen_51_12; naen_51_13; naen_51_14; naen_51_15; naen_51_16; naen_51_17; naen_51_18; naen_51_19; naen_51_20; naen_51_21; naen_51_22; naen_51_23; naen_51_24; naen_51_25; naen_51_26; naen_51_27; naen_51_28; naen_51_29; naen_51_30; naen_51_31; naen_51_32; naen_51_33; naen_51_34; naen_51_35; naen_51_36; naen_51_37; naen_51_38; naen_51_39; naen_51_40; naen_51_41; naen_51_42; naen_51_43; naen_51_44; naen_51_45; naen_51_46; naen_51_47].
Local Strategy expand [naen_51].
Lemma naeE51 : AxSymExec3B.AX2B.entriesG nabc_51 (fst naxc_51_0) nagl_51 (s_know nafs_51) (fst (fst nasc_51)) = naen_51.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win nabc_51 (fst naxc_51_0) nagl_51 (s_know nafs_51) (fst (fst nasc_51)) 48 eq_refl). reflexivity. Qed.
Definition nast_51 : acs := StartupHSMach.HSM.cl_mk NX0 nast_50 nafs_51 (StartupHSMach.HSM.cl_kn nafs_51 nalg_51 (StartupHSMach.HSM.cl_sp nabc_51 naxc_51_0) naen_51).
Local Strategy expand [nast_51].
Lemma nawa51 : StartupHSMach.HSM.warm_acs nast_51 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naq_51 : plan := StartupHSMach.HSM.rest 1 naq_50.
Local Strategy expand [naq_51].
Lemma nagE51 : StartupHSMach.HSM.cl_log nafs_51 = nalg_51.
Proof. exact eq_refl. Qed.
Lemma naxF51 : StartupHSMach.HSM.cl_stx nabc_51 nalg_51 = naxc_51_0.
Proof. exact naxE51. Qed.
Lemma nasE51 : StartupHSMach.HSM.cl_scan nabc_51 nafs_51 naxc_51_0 = nasc_51.
Proof. exact eq_refl. Qed.
Lemma nalE51 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd nasc_51)) (fst naxc_51_0) = nagl_51.
Proof. exact eq_refl. Qed.
Lemma naeF51 : StartupHSMach.HSM.cl_en nabc_51 nafs_51 naxc_51_0 (StartupHSMach.HSM.cl_scan nabc_51 nafs_51 naxc_51_0) = naen_51.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite nasE51. rewrite nalE51. exact naeE51. Qed.
Lemma nacc51 : StartupHSRunCut.RCUT.rcut_close NX0 nabc_51 nast_50 nafs_51 = Some nast_51.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts NX0 nabc_51 nast_50 nafs_51). rewrite nagE51. rewrite naxF51. rewrite naeF51. exact eq_refl. Qed.
Lemma nara51 : StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_51 nakx_51 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_50 ++ STOPS BOTH) (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat (StartupHSRunCut.RCUT.rcut_start nast_50) = nal_51_7.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_51_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_51_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_51_3; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_51_4; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_51_5; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_51_6; reflexivity|]. unfold nal_51_7; reflexivity. Qed.
Lemma nabk51 : StartupHSRunCut.RCUT.rcut_bc nast_50 = nabc_51.
Proof. unfold nabc_51. reflexivity. Qed.
Lemma nakk51 : StartupHSRunCut.RCUT.rcut_kx nast_50 = nakx_51.
Proof. unfold nakx_51. reflexivity. Qed.
Lemma naqr51 : naq_50 = PRun (AsanStartupCertNCm.NCM.pr_stops naq_50) (AsanStartupCertNCm.NCM.pr_k naq_50).
Proof. vm_cast_no_check (@eq_refl plan naq_50). Qed.
Lemma nafk51 : fresh_ok NX0 nast_50 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nalq51 : Nat.leb (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae51 : CK 2950 nast_50 naq_50 = CK 2949 nast_51 naq_51.
Proof. pose proof nacc51 as H0. unfold nafs_51 in H0. refine (eq_trans (f_equal (fun p => CK 2950 nast_50 p) naqr51) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2949 nast_50 (AsanStartupCertNCm.NCM.pr_stops naq_50) (AsanStartupCertNCm.NCM.pr_k naq_50) (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat nabc_51 nakx_51 nal_51_7 nast_51 nabk51 nakk51 nafk51 nalq51 nara51 H0) as H. change (AsanStartupCertNCm.NCM.pr_k naq_50) with naq_51 in H. exact H. Qed.
Definition nabc_52 := StartupHSRunCut.RCUT.rcut_bc nast_51.
Local Strategy expand [nabc_52].
Definition nakx_52 := StartupHSRunCut.RCUT.rcut_kx nast_51.
Local Strategy expand [nakx_52].
Definition nal_52_1 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_52 nakx_52 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_51 ++ STOPS BOTH) 400 (StartupHSRunCut.RCUT.rcut_start nast_51).
Local Strategy expand [nal_52_1].
Lemma naw52_1 : AsanStartupCertNCm.NCM.warm_rcl nal_52_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_52_2 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_52 nakx_52 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_51 ++ STOPS BOTH) 400 nal_52_1.
Local Strategy expand [nal_52_2].
Lemma naw52_2 : AsanStartupCertNCm.NCM.warm_rcl nal_52_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_52_3 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_52 nakx_52 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_51 ++ STOPS BOTH) 400 nal_52_2.
Local Strategy expand [nal_52_3].
Lemma naw52_3 : AsanStartupCertNCm.NCM.warm_rcl nal_52_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_52_4 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_52 nakx_52 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_51 ++ STOPS BOTH) 400 nal_52_3.
Local Strategy expand [nal_52_4].
Lemma naw52_4 : AsanStartupCertNCm.NCM.warm_rcl nal_52_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_52_5 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_52 nakx_52 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_51 ++ STOPS BOTH) 400 nal_52_4.
Local Strategy expand [nal_52_5].
Lemma naw52_5 : AsanStartupCertNCm.NCM.warm_rcl nal_52_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_52_6 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_52 nakx_52 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_51 ++ STOPS BOTH) 400 nal_52_5.
Local Strategy expand [nal_52_6].
Lemma naw52_6 : AsanStartupCertNCm.NCM.warm_rcl nal_52_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_52_7 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_52 nakx_52 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_51 ++ STOPS BOTH) 400 nal_52_6.
Local Strategy expand [nal_52_7].
Lemma naw52_7 : AsanStartupCertNCm.NCM.warm_rcl nal_52_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nafs_52 : sym_state := StartupHSRunCut.RCUT.rcut_fin ASEGS nabc_52 nakx_52 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_51 ++ STOPS BOTH) (BF - (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat) nal_52_7.
Local Strategy expand [nafs_52].
Lemma nawf52 : StartupHSMach.HSM.warm_ss nafs_52 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nalg_52 : list sentry := StartupHSMach.HSM.cl_log nafs_52.
Local Strategy expand [nalg_52].
Lemma nawg52 : StartupHSMach.HSM.warm_list nalg_52 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_52_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [naxc_52_8].
Definition naxc_52_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_52 (StartupHSMach.HSM.win nalg_52 7 8 (length nalg_52)) naxc_52_8.
Local Strategy expand [naxc_52_7].
Lemma nawx52_7 : StartupHSMach.HSM.warm_pair naxc_52_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_52_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_52 (StartupHSMach.HSM.win nalg_52 6 8 (length nalg_52)) naxc_52_7.
Local Strategy expand [naxc_52_6].
Lemma nawx52_6 : StartupHSMach.HSM.warm_pair naxc_52_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_52_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_52 (StartupHSMach.HSM.win nalg_52 5 8 (length nalg_52)) naxc_52_6.
Local Strategy expand [naxc_52_5].
Lemma nawx52_5 : StartupHSMach.HSM.warm_pair naxc_52_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_52_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_52 (StartupHSMach.HSM.win nalg_52 4 8 (length nalg_52)) naxc_52_5.
Local Strategy expand [naxc_52_4].
Lemma nawx52_4 : StartupHSMach.HSM.warm_pair naxc_52_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_52_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_52 (StartupHSMach.HSM.win nalg_52 3 8 (length nalg_52)) naxc_52_4.
Local Strategy expand [naxc_52_3].
Lemma nawx52_3 : StartupHSMach.HSM.warm_pair naxc_52_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_52_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_52 (StartupHSMach.HSM.win nalg_52 2 8 (length nalg_52)) naxc_52_3.
Local Strategy expand [naxc_52_2].
Lemma nawx52_2 : StartupHSMach.HSM.warm_pair naxc_52_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_52_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_52 (StartupHSMach.HSM.win nalg_52 1 8 (length nalg_52)) naxc_52_2.
Local Strategy expand [naxc_52_1].
Lemma nawx52_1 : StartupHSMach.HSM.warm_pair naxc_52_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_52_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_52 (StartupHSMach.HSM.win nalg_52 0 8 (length nalg_52)) naxc_52_1.
Local Strategy expand [naxc_52_0].
Lemma nawx52_0 : StartupHSMach.HSM.warm_pair naxc_52_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma naxE52 : AxSymExec3B.AX2B.mk_stxs nabc_52 nalg_52 AxSymExec3B.AX2B.nt_empty = naxc_52_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win nabc_52 nalg_52 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition nasc_52 := StartupHSMach.HSM.cl_scan nabc_52 nafs_52 naxc_52_0.
Local Strategy expand [nasc_52].
Lemma naws52 : StartupHSMach.HSM.warm_pair nasc_52 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nagl_52 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd nasc_52)) (fst naxc_52_0).
Local Strategy expand [nagl_52].
Lemma nawl52 : AsanStartupCertN2k.N2K.warm_pt nagl_52 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_52_0 : list kentry := AxSymExec3B.AX2B.entriesG nabc_52 (fst naxc_52_0) nagl_52 (StartupHSMach.HSM.win (s_know nafs_52) 0 48 (length (s_know nafs_52))) (StartupHSMach.HSM.win (fst (fst nasc_52)) 0 48 (length (s_know nafs_52))).
Local Strategy expand [naen_52_0].
Lemma nawe52_0 : StartupHSMach.HSM.warm_list naen_52_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_52_1 : list kentry := AxSymExec3B.AX2B.entriesG nabc_52 (fst naxc_52_0) nagl_52 (StartupHSMach.HSM.win (s_know nafs_52) 1 48 (length (s_know nafs_52))) (StartupHSMach.HSM.win (fst (fst nasc_52)) 1 48 (length (s_know nafs_52))).
Local Strategy expand [naen_52_1].
Lemma nawe52_1 : StartupHSMach.HSM.warm_list naen_52_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_52_2 : list kentry := AxSymExec3B.AX2B.entriesG nabc_52 (fst naxc_52_0) nagl_52 (StartupHSMach.HSM.win (s_know nafs_52) 2 48 (length (s_know nafs_52))) (StartupHSMach.HSM.win (fst (fst nasc_52)) 2 48 (length (s_know nafs_52))).
Local Strategy expand [naen_52_2].
Lemma nawe52_2 : StartupHSMach.HSM.warm_list naen_52_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_52_3 : list kentry := AxSymExec3B.AX2B.entriesG nabc_52 (fst naxc_52_0) nagl_52 (StartupHSMach.HSM.win (s_know nafs_52) 3 48 (length (s_know nafs_52))) (StartupHSMach.HSM.win (fst (fst nasc_52)) 3 48 (length (s_know nafs_52))).
Local Strategy expand [naen_52_3].
Lemma nawe52_3 : StartupHSMach.HSM.warm_list naen_52_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_52_4 : list kentry := AxSymExec3B.AX2B.entriesG nabc_52 (fst naxc_52_0) nagl_52 (StartupHSMach.HSM.win (s_know nafs_52) 4 48 (length (s_know nafs_52))) (StartupHSMach.HSM.win (fst (fst nasc_52)) 4 48 (length (s_know nafs_52))).
Local Strategy expand [naen_52_4].
Lemma nawe52_4 : StartupHSMach.HSM.warm_list naen_52_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_52_5 : list kentry := AxSymExec3B.AX2B.entriesG nabc_52 (fst naxc_52_0) nagl_52 (StartupHSMach.HSM.win (s_know nafs_52) 5 48 (length (s_know nafs_52))) (StartupHSMach.HSM.win (fst (fst nasc_52)) 5 48 (length (s_know nafs_52))).
Local Strategy expand [naen_52_5].
Lemma nawe52_5 : StartupHSMach.HSM.warm_list naen_52_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_52_6 : list kentry := AxSymExec3B.AX2B.entriesG nabc_52 (fst naxc_52_0) nagl_52 (StartupHSMach.HSM.win (s_know nafs_52) 6 48 (length (s_know nafs_52))) (StartupHSMach.HSM.win (fst (fst nasc_52)) 6 48 (length (s_know nafs_52))).
Local Strategy expand [naen_52_6].
Lemma nawe52_6 : StartupHSMach.HSM.warm_list naen_52_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_52_7 : list kentry := AxSymExec3B.AX2B.entriesG nabc_52 (fst naxc_52_0) nagl_52 (StartupHSMach.HSM.win (s_know nafs_52) 7 48 (length (s_know nafs_52))) (StartupHSMach.HSM.win (fst (fst nasc_52)) 7 48 (length (s_know nafs_52))).
Local Strategy expand [naen_52_7].
Lemma nawe52_7 : StartupHSMach.HSM.warm_list naen_52_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_52_8 : list kentry := AxSymExec3B.AX2B.entriesG nabc_52 (fst naxc_52_0) nagl_52 (StartupHSMach.HSM.win (s_know nafs_52) 8 48 (length (s_know nafs_52))) (StartupHSMach.HSM.win (fst (fst nasc_52)) 8 48 (length (s_know nafs_52))).
Local Strategy expand [naen_52_8].
Lemma nawe52_8 : StartupHSMach.HSM.warm_list naen_52_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_52_9 : list kentry := AxSymExec3B.AX2B.entriesG nabc_52 (fst naxc_52_0) nagl_52 (StartupHSMach.HSM.win (s_know nafs_52) 9 48 (length (s_know nafs_52))) (StartupHSMach.HSM.win (fst (fst nasc_52)) 9 48 (length (s_know nafs_52))).
Local Strategy expand [naen_52_9].
Lemma nawe52_9 : StartupHSMach.HSM.warm_list naen_52_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_52_10 : list kentry := AxSymExec3B.AX2B.entriesG nabc_52 (fst naxc_52_0) nagl_52 (StartupHSMach.HSM.win (s_know nafs_52) 10 48 (length (s_know nafs_52))) (StartupHSMach.HSM.win (fst (fst nasc_52)) 10 48 (length (s_know nafs_52))).
Local Strategy expand [naen_52_10].
Lemma nawe52_10 : StartupHSMach.HSM.warm_list naen_52_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_52_11 : list kentry := AxSymExec3B.AX2B.entriesG nabc_52 (fst naxc_52_0) nagl_52 (StartupHSMach.HSM.win (s_know nafs_52) 11 48 (length (s_know nafs_52))) (StartupHSMach.HSM.win (fst (fst nasc_52)) 11 48 (length (s_know nafs_52))).
Local Strategy expand [naen_52_11].
Lemma nawe52_11 : StartupHSMach.HSM.warm_list naen_52_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_52_12 : list kentry := AxSymExec3B.AX2B.entriesG nabc_52 (fst naxc_52_0) nagl_52 (StartupHSMach.HSM.win (s_know nafs_52) 12 48 (length (s_know nafs_52))) (StartupHSMach.HSM.win (fst (fst nasc_52)) 12 48 (length (s_know nafs_52))).
Local Strategy expand [naen_52_12].
Lemma nawe52_12 : StartupHSMach.HSM.warm_list naen_52_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_52_13 : list kentry := AxSymExec3B.AX2B.entriesG nabc_52 (fst naxc_52_0) nagl_52 (StartupHSMach.HSM.win (s_know nafs_52) 13 48 (length (s_know nafs_52))) (StartupHSMach.HSM.win (fst (fst nasc_52)) 13 48 (length (s_know nafs_52))).
Local Strategy expand [naen_52_13].
Lemma nawe52_13 : StartupHSMach.HSM.warm_list naen_52_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_52_14 : list kentry := AxSymExec3B.AX2B.entriesG nabc_52 (fst naxc_52_0) nagl_52 (StartupHSMach.HSM.win (s_know nafs_52) 14 48 (length (s_know nafs_52))) (StartupHSMach.HSM.win (fst (fst nasc_52)) 14 48 (length (s_know nafs_52))).
Local Strategy expand [naen_52_14].
Lemma nawe52_14 : StartupHSMach.HSM.warm_list naen_52_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_52_15 : list kentry := AxSymExec3B.AX2B.entriesG nabc_52 (fst naxc_52_0) nagl_52 (StartupHSMach.HSM.win (s_know nafs_52) 15 48 (length (s_know nafs_52))) (StartupHSMach.HSM.win (fst (fst nasc_52)) 15 48 (length (s_know nafs_52))).
Local Strategy expand [naen_52_15].
Lemma nawe52_15 : StartupHSMach.HSM.warm_list naen_52_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_52_16 : list kentry := AxSymExec3B.AX2B.entriesG nabc_52 (fst naxc_52_0) nagl_52 (StartupHSMach.HSM.win (s_know nafs_52) 16 48 (length (s_know nafs_52))) (StartupHSMach.HSM.win (fst (fst nasc_52)) 16 48 (length (s_know nafs_52))).
Local Strategy expand [naen_52_16].
Lemma nawe52_16 : StartupHSMach.HSM.warm_list naen_52_16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_52_17 : list kentry := AxSymExec3B.AX2B.entriesG nabc_52 (fst naxc_52_0) nagl_52 (StartupHSMach.HSM.win (s_know nafs_52) 17 48 (length (s_know nafs_52))) (StartupHSMach.HSM.win (fst (fst nasc_52)) 17 48 (length (s_know nafs_52))).
Local Strategy expand [naen_52_17].
Lemma nawe52_17 : StartupHSMach.HSM.warm_list naen_52_17 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_52_18 : list kentry := AxSymExec3B.AX2B.entriesG nabc_52 (fst naxc_52_0) nagl_52 (StartupHSMach.HSM.win (s_know nafs_52) 18 48 (length (s_know nafs_52))) (StartupHSMach.HSM.win (fst (fst nasc_52)) 18 48 (length (s_know nafs_52))).
Local Strategy expand [naen_52_18].
Lemma nawe52_18 : StartupHSMach.HSM.warm_list naen_52_18 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_52_19 : list kentry := AxSymExec3B.AX2B.entriesG nabc_52 (fst naxc_52_0) nagl_52 (StartupHSMach.HSM.win (s_know nafs_52) 19 48 (length (s_know nafs_52))) (StartupHSMach.HSM.win (fst (fst nasc_52)) 19 48 (length (s_know nafs_52))).
Local Strategy expand [naen_52_19].
Lemma nawe52_19 : StartupHSMach.HSM.warm_list naen_52_19 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_52_20 : list kentry := AxSymExec3B.AX2B.entriesG nabc_52 (fst naxc_52_0) nagl_52 (StartupHSMach.HSM.win (s_know nafs_52) 20 48 (length (s_know nafs_52))) (StartupHSMach.HSM.win (fst (fst nasc_52)) 20 48 (length (s_know nafs_52))).
Local Strategy expand [naen_52_20].
Lemma nawe52_20 : StartupHSMach.HSM.warm_list naen_52_20 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_52_21 : list kentry := AxSymExec3B.AX2B.entriesG nabc_52 (fst naxc_52_0) nagl_52 (StartupHSMach.HSM.win (s_know nafs_52) 21 48 (length (s_know nafs_52))) (StartupHSMach.HSM.win (fst (fst nasc_52)) 21 48 (length (s_know nafs_52))).
Local Strategy expand [naen_52_21].
Lemma nawe52_21 : StartupHSMach.HSM.warm_list naen_52_21 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_52_22 : list kentry := AxSymExec3B.AX2B.entriesG nabc_52 (fst naxc_52_0) nagl_52 (StartupHSMach.HSM.win (s_know nafs_52) 22 48 (length (s_know nafs_52))) (StartupHSMach.HSM.win (fst (fst nasc_52)) 22 48 (length (s_know nafs_52))).
Local Strategy expand [naen_52_22].
Lemma nawe52_22 : StartupHSMach.HSM.warm_list naen_52_22 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_52_23 : list kentry := AxSymExec3B.AX2B.entriesG nabc_52 (fst naxc_52_0) nagl_52 (StartupHSMach.HSM.win (s_know nafs_52) 23 48 (length (s_know nafs_52))) (StartupHSMach.HSM.win (fst (fst nasc_52)) 23 48 (length (s_know nafs_52))).
Local Strategy expand [naen_52_23].
Lemma nawe52_23 : StartupHSMach.HSM.warm_list naen_52_23 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_52_24 : list kentry := AxSymExec3B.AX2B.entriesG nabc_52 (fst naxc_52_0) nagl_52 (StartupHSMach.HSM.win (s_know nafs_52) 24 48 (length (s_know nafs_52))) (StartupHSMach.HSM.win (fst (fst nasc_52)) 24 48 (length (s_know nafs_52))).
Local Strategy expand [naen_52_24].
Lemma nawe52_24 : StartupHSMach.HSM.warm_list naen_52_24 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_52_25 : list kentry := AxSymExec3B.AX2B.entriesG nabc_52 (fst naxc_52_0) nagl_52 (StartupHSMach.HSM.win (s_know nafs_52) 25 48 (length (s_know nafs_52))) (StartupHSMach.HSM.win (fst (fst nasc_52)) 25 48 (length (s_know nafs_52))).
Local Strategy expand [naen_52_25].
Lemma nawe52_25 : StartupHSMach.HSM.warm_list naen_52_25 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_52_26 : list kentry := AxSymExec3B.AX2B.entriesG nabc_52 (fst naxc_52_0) nagl_52 (StartupHSMach.HSM.win (s_know nafs_52) 26 48 (length (s_know nafs_52))) (StartupHSMach.HSM.win (fst (fst nasc_52)) 26 48 (length (s_know nafs_52))).
Local Strategy expand [naen_52_26].
Lemma nawe52_26 : StartupHSMach.HSM.warm_list naen_52_26 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_52_27 : list kentry := AxSymExec3B.AX2B.entriesG nabc_52 (fst naxc_52_0) nagl_52 (StartupHSMach.HSM.win (s_know nafs_52) 27 48 (length (s_know nafs_52))) (StartupHSMach.HSM.win (fst (fst nasc_52)) 27 48 (length (s_know nafs_52))).
Local Strategy expand [naen_52_27].
Lemma nawe52_27 : StartupHSMach.HSM.warm_list naen_52_27 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_52_28 : list kentry := AxSymExec3B.AX2B.entriesG nabc_52 (fst naxc_52_0) nagl_52 (StartupHSMach.HSM.win (s_know nafs_52) 28 48 (length (s_know nafs_52))) (StartupHSMach.HSM.win (fst (fst nasc_52)) 28 48 (length (s_know nafs_52))).
Local Strategy expand [naen_52_28].
Lemma nawe52_28 : StartupHSMach.HSM.warm_list naen_52_28 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_52_29 : list kentry := AxSymExec3B.AX2B.entriesG nabc_52 (fst naxc_52_0) nagl_52 (StartupHSMach.HSM.win (s_know nafs_52) 29 48 (length (s_know nafs_52))) (StartupHSMach.HSM.win (fst (fst nasc_52)) 29 48 (length (s_know nafs_52))).
Local Strategy expand [naen_52_29].
Lemma nawe52_29 : StartupHSMach.HSM.warm_list naen_52_29 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_52_30 : list kentry := AxSymExec3B.AX2B.entriesG nabc_52 (fst naxc_52_0) nagl_52 (StartupHSMach.HSM.win (s_know nafs_52) 30 48 (length (s_know nafs_52))) (StartupHSMach.HSM.win (fst (fst nasc_52)) 30 48 (length (s_know nafs_52))).
Local Strategy expand [naen_52_30].
Lemma nawe52_30 : StartupHSMach.HSM.warm_list naen_52_30 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_52_31 : list kentry := AxSymExec3B.AX2B.entriesG nabc_52 (fst naxc_52_0) nagl_52 (StartupHSMach.HSM.win (s_know nafs_52) 31 48 (length (s_know nafs_52))) (StartupHSMach.HSM.win (fst (fst nasc_52)) 31 48 (length (s_know nafs_52))).
Local Strategy expand [naen_52_31].
Lemma nawe52_31 : StartupHSMach.HSM.warm_list naen_52_31 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_52_32 : list kentry := AxSymExec3B.AX2B.entriesG nabc_52 (fst naxc_52_0) nagl_52 (StartupHSMach.HSM.win (s_know nafs_52) 32 48 (length (s_know nafs_52))) (StartupHSMach.HSM.win (fst (fst nasc_52)) 32 48 (length (s_know nafs_52))).
Local Strategy expand [naen_52_32].
Lemma nawe52_32 : StartupHSMach.HSM.warm_list naen_52_32 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_52_33 : list kentry := AxSymExec3B.AX2B.entriesG nabc_52 (fst naxc_52_0) nagl_52 (StartupHSMach.HSM.win (s_know nafs_52) 33 48 (length (s_know nafs_52))) (StartupHSMach.HSM.win (fst (fst nasc_52)) 33 48 (length (s_know nafs_52))).
Local Strategy expand [naen_52_33].
Lemma nawe52_33 : StartupHSMach.HSM.warm_list naen_52_33 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_52_34 : list kentry := AxSymExec3B.AX2B.entriesG nabc_52 (fst naxc_52_0) nagl_52 (StartupHSMach.HSM.win (s_know nafs_52) 34 48 (length (s_know nafs_52))) (StartupHSMach.HSM.win (fst (fst nasc_52)) 34 48 (length (s_know nafs_52))).
Local Strategy expand [naen_52_34].
Lemma nawe52_34 : StartupHSMach.HSM.warm_list naen_52_34 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_52_35 : list kentry := AxSymExec3B.AX2B.entriesG nabc_52 (fst naxc_52_0) nagl_52 (StartupHSMach.HSM.win (s_know nafs_52) 35 48 (length (s_know nafs_52))) (StartupHSMach.HSM.win (fst (fst nasc_52)) 35 48 (length (s_know nafs_52))).
Local Strategy expand [naen_52_35].
Lemma nawe52_35 : StartupHSMach.HSM.warm_list naen_52_35 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_52_36 : list kentry := AxSymExec3B.AX2B.entriesG nabc_52 (fst naxc_52_0) nagl_52 (StartupHSMach.HSM.win (s_know nafs_52) 36 48 (length (s_know nafs_52))) (StartupHSMach.HSM.win (fst (fst nasc_52)) 36 48 (length (s_know nafs_52))).
Local Strategy expand [naen_52_36].
Lemma nawe52_36 : StartupHSMach.HSM.warm_list naen_52_36 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_52_37 : list kentry := AxSymExec3B.AX2B.entriesG nabc_52 (fst naxc_52_0) nagl_52 (StartupHSMach.HSM.win (s_know nafs_52) 37 48 (length (s_know nafs_52))) (StartupHSMach.HSM.win (fst (fst nasc_52)) 37 48 (length (s_know nafs_52))).
Local Strategy expand [naen_52_37].
Lemma nawe52_37 : StartupHSMach.HSM.warm_list naen_52_37 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_52_38 : list kentry := AxSymExec3B.AX2B.entriesG nabc_52 (fst naxc_52_0) nagl_52 (StartupHSMach.HSM.win (s_know nafs_52) 38 48 (length (s_know nafs_52))) (StartupHSMach.HSM.win (fst (fst nasc_52)) 38 48 (length (s_know nafs_52))).
Local Strategy expand [naen_52_38].
Lemma nawe52_38 : StartupHSMach.HSM.warm_list naen_52_38 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_52_39 : list kentry := AxSymExec3B.AX2B.entriesG nabc_52 (fst naxc_52_0) nagl_52 (StartupHSMach.HSM.win (s_know nafs_52) 39 48 (length (s_know nafs_52))) (StartupHSMach.HSM.win (fst (fst nasc_52)) 39 48 (length (s_know nafs_52))).
Local Strategy expand [naen_52_39].
Lemma nawe52_39 : StartupHSMach.HSM.warm_list naen_52_39 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_52_40 : list kentry := AxSymExec3B.AX2B.entriesG nabc_52 (fst naxc_52_0) nagl_52 (StartupHSMach.HSM.win (s_know nafs_52) 40 48 (length (s_know nafs_52))) (StartupHSMach.HSM.win (fst (fst nasc_52)) 40 48 (length (s_know nafs_52))).
Local Strategy expand [naen_52_40].
Lemma nawe52_40 : StartupHSMach.HSM.warm_list naen_52_40 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_52_41 : list kentry := AxSymExec3B.AX2B.entriesG nabc_52 (fst naxc_52_0) nagl_52 (StartupHSMach.HSM.win (s_know nafs_52) 41 48 (length (s_know nafs_52))) (StartupHSMach.HSM.win (fst (fst nasc_52)) 41 48 (length (s_know nafs_52))).
Local Strategy expand [naen_52_41].
Lemma nawe52_41 : StartupHSMach.HSM.warm_list naen_52_41 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_52_42 : list kentry := AxSymExec3B.AX2B.entriesG nabc_52 (fst naxc_52_0) nagl_52 (StartupHSMach.HSM.win (s_know nafs_52) 42 48 (length (s_know nafs_52))) (StartupHSMach.HSM.win (fst (fst nasc_52)) 42 48 (length (s_know nafs_52))).
Local Strategy expand [naen_52_42].
Lemma nawe52_42 : StartupHSMach.HSM.warm_list naen_52_42 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_52_43 : list kentry := AxSymExec3B.AX2B.entriesG nabc_52 (fst naxc_52_0) nagl_52 (StartupHSMach.HSM.win (s_know nafs_52) 43 48 (length (s_know nafs_52))) (StartupHSMach.HSM.win (fst (fst nasc_52)) 43 48 (length (s_know nafs_52))).
Local Strategy expand [naen_52_43].
Lemma nawe52_43 : StartupHSMach.HSM.warm_list naen_52_43 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_52_44 : list kentry := AxSymExec3B.AX2B.entriesG nabc_52 (fst naxc_52_0) nagl_52 (StartupHSMach.HSM.win (s_know nafs_52) 44 48 (length (s_know nafs_52))) (StartupHSMach.HSM.win (fst (fst nasc_52)) 44 48 (length (s_know nafs_52))).
Local Strategy expand [naen_52_44].
Lemma nawe52_44 : StartupHSMach.HSM.warm_list naen_52_44 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_52_45 : list kentry := AxSymExec3B.AX2B.entriesG nabc_52 (fst naxc_52_0) nagl_52 (StartupHSMach.HSM.win (s_know nafs_52) 45 48 (length (s_know nafs_52))) (StartupHSMach.HSM.win (fst (fst nasc_52)) 45 48 (length (s_know nafs_52))).
Local Strategy expand [naen_52_45].
Lemma nawe52_45 : StartupHSMach.HSM.warm_list naen_52_45 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_52_46 : list kentry := AxSymExec3B.AX2B.entriesG nabc_52 (fst naxc_52_0) nagl_52 (StartupHSMach.HSM.win (s_know nafs_52) 46 48 (length (s_know nafs_52))) (StartupHSMach.HSM.win (fst (fst nasc_52)) 46 48 (length (s_know nafs_52))).
Local Strategy expand [naen_52_46].
Lemma nawe52_46 : StartupHSMach.HSM.warm_list naen_52_46 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_52_47 : list kentry := AxSymExec3B.AX2B.entriesG nabc_52 (fst naxc_52_0) nagl_52 (StartupHSMach.HSM.win (s_know nafs_52) 47 48 (length (s_know nafs_52))) (StartupHSMach.HSM.win (fst (fst nasc_52)) 47 48 (length (s_know nafs_52))).
Local Strategy expand [naen_52_47].
Lemma nawe52_47 : StartupHSMach.HSM.warm_list naen_52_47 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_52 : list kentry := concat [naen_52_0; naen_52_1; naen_52_2; naen_52_3; naen_52_4; naen_52_5; naen_52_6; naen_52_7; naen_52_8; naen_52_9; naen_52_10; naen_52_11; naen_52_12; naen_52_13; naen_52_14; naen_52_15; naen_52_16; naen_52_17; naen_52_18; naen_52_19; naen_52_20; naen_52_21; naen_52_22; naen_52_23; naen_52_24; naen_52_25; naen_52_26; naen_52_27; naen_52_28; naen_52_29; naen_52_30; naen_52_31; naen_52_32; naen_52_33; naen_52_34; naen_52_35; naen_52_36; naen_52_37; naen_52_38; naen_52_39; naen_52_40; naen_52_41; naen_52_42; naen_52_43; naen_52_44; naen_52_45; naen_52_46; naen_52_47].
Local Strategy expand [naen_52].
Lemma naeE52 : AxSymExec3B.AX2B.entriesG nabc_52 (fst naxc_52_0) nagl_52 (s_know nafs_52) (fst (fst nasc_52)) = naen_52.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win nabc_52 (fst naxc_52_0) nagl_52 (s_know nafs_52) (fst (fst nasc_52)) 48 eq_refl). reflexivity. Qed.
Definition nast_52 : acs := StartupHSMach.HSM.cl_mk NX0 nast_51 nafs_52 (StartupHSMach.HSM.cl_kn nafs_52 nalg_52 (StartupHSMach.HSM.cl_sp nabc_52 naxc_52_0) naen_52).
Local Strategy expand [nast_52].
Lemma nawa52 : StartupHSMach.HSM.warm_acs nast_52 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naq_52 : plan := StartupHSMach.HSM.rest 1 naq_51.
Local Strategy expand [naq_52].
Lemma nagE52 : StartupHSMach.HSM.cl_log nafs_52 = nalg_52.
Proof. exact eq_refl. Qed.
Lemma naxF52 : StartupHSMach.HSM.cl_stx nabc_52 nalg_52 = naxc_52_0.
Proof. exact naxE52. Qed.
Lemma nasE52 : StartupHSMach.HSM.cl_scan nabc_52 nafs_52 naxc_52_0 = nasc_52.
Proof. exact eq_refl. Qed.
Lemma nalE52 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd nasc_52)) (fst naxc_52_0) = nagl_52.
Proof. exact eq_refl. Qed.
Lemma naeF52 : StartupHSMach.HSM.cl_en nabc_52 nafs_52 naxc_52_0 (StartupHSMach.HSM.cl_scan nabc_52 nafs_52 naxc_52_0) = naen_52.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite nasE52. rewrite nalE52. exact naeE52. Qed.
Lemma nacc52 : StartupHSRunCut.RCUT.rcut_close NX0 nabc_52 nast_51 nafs_52 = Some nast_52.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts NX0 nabc_52 nast_51 nafs_52). rewrite nagE52. rewrite naxF52. rewrite naeF52. exact eq_refl. Qed.
Lemma nara52 : StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_52 nakx_52 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_51 ++ STOPS BOTH) (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat (StartupHSRunCut.RCUT.rcut_start nast_51) = nal_52_7.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_52_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_52_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_52_3; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_52_4; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_52_5; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_52_6; reflexivity|]. unfold nal_52_7; reflexivity. Qed.
Lemma nabk52 : StartupHSRunCut.RCUT.rcut_bc nast_51 = nabc_52.
Proof. unfold nabc_52. reflexivity. Qed.
Lemma nakk52 : StartupHSRunCut.RCUT.rcut_kx nast_51 = nakx_52.
Proof. unfold nakx_52. reflexivity. Qed.
Lemma naqr52 : naq_51 = PRun (AsanStartupCertNCm.NCM.pr_stops naq_51) (AsanStartupCertNCm.NCM.pr_k naq_51).
Proof. vm_cast_no_check (@eq_refl plan naq_51). Qed.
Lemma nafk52 : fresh_ok NX0 nast_51 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nalq52 : Nat.leb (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae52 : CK 2949 nast_51 naq_51 = CK 2948 nast_52 naq_52.
Proof. pose proof nacc52 as H0. unfold nafs_52 in H0. refine (eq_trans (f_equal (fun p => CK 2949 nast_51 p) naqr52) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2948 nast_51 (AsanStartupCertNCm.NCM.pr_stops naq_51) (AsanStartupCertNCm.NCM.pr_k naq_51) (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat nabc_52 nakx_52 nal_52_7 nast_52 nabk52 nakk52 nafk52 nalq52 nara52 H0) as H. change (AsanStartupCertNCm.NCM.pr_k naq_51) with naq_52 in H. exact H. Qed.
Definition nar_53 : cres := CK 2948 nast_52 (StartupHSMach.HSM.cutl HZ 1 naq_52).
Local Strategy expand [nar_53].
Definition nast_53 : acs := StartupHSMach.HSM.hole_st nar_53 nast_52.
Local Strategy expand [nast_53].
Definition naq_53 : plan := StartupHSMach.HSM.rest 1 naq_52.
Local Strategy expand [naq_53].
Lemma napc53 : nar_53 = CErr 4 (PHandoff HZ) nast_53.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_53)). Qed.
Lemma naln53 : StartupHSMach.HSM.lin 1 naq_52 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae53 : CK 2948 nast_52 naq_52 = CK 2947 nast_53 naq_53.
Proof. pose proof napc53 as H0. unfold nar_53 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2947 2948 None nast_52 naq_52 nast_53 nahz naln53 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_52) with naq_53 in H. exact H. Qed.
Definition nar_54 : cres := CK 2947 nast_53 (StartupHSMach.HSM.cutl HZ 1 naq_53).
Local Strategy expand [nar_54].
Definition nast_54 : acs := StartupHSMach.HSM.hole_st nar_54 nast_53.
Local Strategy expand [nast_54].
Definition naq_54 : plan := StartupHSMach.HSM.rest 1 naq_53.
Local Strategy expand [naq_54].
Lemma napc54 : nar_54 = CErr 4 (PHandoff HZ) nast_54.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_54)). Qed.
Lemma naln54 : StartupHSMach.HSM.lin 1 naq_53 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae54 : CK 2947 nast_53 naq_53 = CK 2946 nast_54 naq_54.
Proof. pose proof napc54 as H0. unfold nar_54 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2946 2947 None nast_53 naq_53 nast_54 nahz naln54 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_53) with naq_54 in H. exact H. Qed.
Definition nar_55 : cres := CK 2946 nast_54 (StartupHSMach.HSM.cutl HZ 1 naq_54).
Local Strategy expand [nar_55].
Definition nast_55 : acs := StartupHSMach.HSM.hole_st nar_55 nast_54.
Local Strategy expand [nast_55].
Definition naq_55 : plan := StartupHSMach.HSM.rest 1 naq_54.
Local Strategy expand [naq_55].
Lemma napc55 : nar_55 = CErr 4 (PHandoff HZ) nast_55.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_55)). Qed.
Lemma naln55 : StartupHSMach.HSM.lin 1 naq_54 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae55 : CK 2946 nast_54 naq_54 = CK 2945 nast_55 naq_55.
Proof. pose proof napc55 as H0. unfold nar_55 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2945 2946 None nast_54 naq_54 nast_55 nahz naln55 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_54) with naq_55 in H. exact H. Qed.
Definition nar_56 : cres := CK 2945 nast_55 (StartupHSMach.HSM.cutl HZ 1 naq_55).
Local Strategy expand [nar_56].
Definition nast_56 : acs := StartupHSMach.HSM.hole_st nar_56 nast_55.
Local Strategy expand [nast_56].
Definition naq_56 : plan := StartupHSMach.HSM.rest 1 naq_55.
Local Strategy expand [naq_56].
Lemma napc56 : nar_56 = CErr 4 (PHandoff HZ) nast_56.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_56)). Qed.
Lemma naln56 : StartupHSMach.HSM.lin 1 naq_55 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae56 : CK 2945 nast_55 naq_55 = CK 2944 nast_56 naq_56.
Proof. pose proof napc56 as H0. unfold nar_56 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2944 2945 None nast_55 naq_55 nast_56 nahz naln56 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_55) with naq_56 in H. exact H. Qed.
Definition nabc_57 := StartupHSRunCut.RCUT.rcut_bc nast_56.
Local Strategy expand [nabc_57].
Definition nakx_57 := StartupHSRunCut.RCUT.rcut_kx nast_56.
Local Strategy expand [nakx_57].
Definition nal_57_1 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_57 nakx_57 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_56 ++ STOPS BOTH) 400 (StartupHSRunCut.RCUT.rcut_start nast_56).
Local Strategy expand [nal_57_1].
Lemma naw57_1 : AsanStartupCertNCm.NCM.warm_rcl nal_57_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_57_2 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_57 nakx_57 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_56 ++ STOPS BOTH) 400 nal_57_1.
Local Strategy expand [nal_57_2].
Lemma naw57_2 : AsanStartupCertNCm.NCM.warm_rcl nal_57_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_57_3 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_57 nakx_57 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_56 ++ STOPS BOTH) 400 nal_57_2.
Local Strategy expand [nal_57_3].
Lemma naw57_3 : AsanStartupCertNCm.NCM.warm_rcl nal_57_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_57_4 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_57 nakx_57 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_56 ++ STOPS BOTH) 400 nal_57_3.
Local Strategy expand [nal_57_4].
Lemma naw57_4 : AsanStartupCertNCm.NCM.warm_rcl nal_57_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_57_5 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_57 nakx_57 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_56 ++ STOPS BOTH) 400 nal_57_4.
Local Strategy expand [nal_57_5].
Lemma naw57_5 : AsanStartupCertNCm.NCM.warm_rcl nal_57_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_57_6 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_57 nakx_57 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_56 ++ STOPS BOTH) 400 nal_57_5.
Local Strategy expand [nal_57_6].
Lemma naw57_6 : AsanStartupCertNCm.NCM.warm_rcl nal_57_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nal_57_7 := StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_57 nakx_57 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_56 ++ STOPS BOTH) 400 nal_57_6.
Local Strategy expand [nal_57_7].
Lemma naw57_7 : AsanStartupCertNCm.NCM.warm_rcl nal_57_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nafs_57 : sym_state := StartupHSRunCut.RCUT.rcut_fin ASEGS nabc_57 nakx_57 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_56 ++ STOPS BOTH) (BF - (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat) nal_57_7.
Local Strategy expand [nafs_57].
Lemma nawf57 : StartupHSMach.HSM.warm_ss nafs_57 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nalg_57 : list sentry := StartupHSMach.HSM.cl_log nafs_57.
Local Strategy expand [nalg_57].
Lemma nawg57 : StartupHSMach.HSM.warm_list nalg_57 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_57_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [naxc_57_8].
Definition naxc_57_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_57 (StartupHSMach.HSM.win nalg_57 7 8 (length nalg_57)) naxc_57_8.
Local Strategy expand [naxc_57_7].
Lemma nawx57_7 : StartupHSMach.HSM.warm_pair naxc_57_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_57_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_57 (StartupHSMach.HSM.win nalg_57 6 8 (length nalg_57)) naxc_57_7.
Local Strategy expand [naxc_57_6].
Lemma nawx57_6 : StartupHSMach.HSM.warm_pair naxc_57_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_57_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_57 (StartupHSMach.HSM.win nalg_57 5 8 (length nalg_57)) naxc_57_6.
Local Strategy expand [naxc_57_5].
Lemma nawx57_5 : StartupHSMach.HSM.warm_pair naxc_57_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_57_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_57 (StartupHSMach.HSM.win nalg_57 4 8 (length nalg_57)) naxc_57_5.
Local Strategy expand [naxc_57_4].
Lemma nawx57_4 : StartupHSMach.HSM.warm_pair naxc_57_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_57_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_57 (StartupHSMach.HSM.win nalg_57 3 8 (length nalg_57)) naxc_57_4.
Local Strategy expand [naxc_57_3].
Lemma nawx57_3 : StartupHSMach.HSM.warm_pair naxc_57_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_57_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_57 (StartupHSMach.HSM.win nalg_57 2 8 (length nalg_57)) naxc_57_3.
Local Strategy expand [naxc_57_2].
Lemma nawx57_2 : StartupHSMach.HSM.warm_pair naxc_57_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_57_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_57 (StartupHSMach.HSM.win nalg_57 1 8 (length nalg_57)) naxc_57_2.
Local Strategy expand [naxc_57_1].
Lemma nawx57_1 : StartupHSMach.HSM.warm_pair naxc_57_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naxc_57_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs nabc_57 (StartupHSMach.HSM.win nalg_57 0 8 (length nalg_57)) naxc_57_1.
Local Strategy expand [naxc_57_0].
Lemma nawx57_0 : StartupHSMach.HSM.warm_pair naxc_57_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma naxE57 : AxSymExec3B.AX2B.mk_stxs nabc_57 nalg_57 AxSymExec3B.AX2B.nt_empty = naxc_57_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win nabc_57 nalg_57 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition nasc_57 := StartupHSMach.HSM.cl_scan nabc_57 nafs_57 naxc_57_0.
Local Strategy expand [nasc_57].
Lemma naws57 : StartupHSMach.HSM.warm_pair nasc_57 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nagl_57 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd nasc_57)) (fst naxc_57_0).
Local Strategy expand [nagl_57].
Lemma nawl57 : AsanStartupCertN2k.N2K.warm_pt nagl_57 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_57_0 : list kentry := AxSymExec3B.AX2B.entriesG nabc_57 (fst naxc_57_0) nagl_57 (StartupHSMach.HSM.win (s_know nafs_57) 0 48 (length (s_know nafs_57))) (StartupHSMach.HSM.win (fst (fst nasc_57)) 0 48 (length (s_know nafs_57))).
Local Strategy expand [naen_57_0].
Lemma nawe57_0 : StartupHSMach.HSM.warm_list naen_57_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_57_1 : list kentry := AxSymExec3B.AX2B.entriesG nabc_57 (fst naxc_57_0) nagl_57 (StartupHSMach.HSM.win (s_know nafs_57) 1 48 (length (s_know nafs_57))) (StartupHSMach.HSM.win (fst (fst nasc_57)) 1 48 (length (s_know nafs_57))).
Local Strategy expand [naen_57_1].
Lemma nawe57_1 : StartupHSMach.HSM.warm_list naen_57_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_57_2 : list kentry := AxSymExec3B.AX2B.entriesG nabc_57 (fst naxc_57_0) nagl_57 (StartupHSMach.HSM.win (s_know nafs_57) 2 48 (length (s_know nafs_57))) (StartupHSMach.HSM.win (fst (fst nasc_57)) 2 48 (length (s_know nafs_57))).
Local Strategy expand [naen_57_2].
Lemma nawe57_2 : StartupHSMach.HSM.warm_list naen_57_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_57_3 : list kentry := AxSymExec3B.AX2B.entriesG nabc_57 (fst naxc_57_0) nagl_57 (StartupHSMach.HSM.win (s_know nafs_57) 3 48 (length (s_know nafs_57))) (StartupHSMach.HSM.win (fst (fst nasc_57)) 3 48 (length (s_know nafs_57))).
Local Strategy expand [naen_57_3].
Lemma nawe57_3 : StartupHSMach.HSM.warm_list naen_57_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_57_4 : list kentry := AxSymExec3B.AX2B.entriesG nabc_57 (fst naxc_57_0) nagl_57 (StartupHSMach.HSM.win (s_know nafs_57) 4 48 (length (s_know nafs_57))) (StartupHSMach.HSM.win (fst (fst nasc_57)) 4 48 (length (s_know nafs_57))).
Local Strategy expand [naen_57_4].
Lemma nawe57_4 : StartupHSMach.HSM.warm_list naen_57_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_57_5 : list kentry := AxSymExec3B.AX2B.entriesG nabc_57 (fst naxc_57_0) nagl_57 (StartupHSMach.HSM.win (s_know nafs_57) 5 48 (length (s_know nafs_57))) (StartupHSMach.HSM.win (fst (fst nasc_57)) 5 48 (length (s_know nafs_57))).
Local Strategy expand [naen_57_5].
Lemma nawe57_5 : StartupHSMach.HSM.warm_list naen_57_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_57_6 : list kentry := AxSymExec3B.AX2B.entriesG nabc_57 (fst naxc_57_0) nagl_57 (StartupHSMach.HSM.win (s_know nafs_57) 6 48 (length (s_know nafs_57))) (StartupHSMach.HSM.win (fst (fst nasc_57)) 6 48 (length (s_know nafs_57))).
Local Strategy expand [naen_57_6].
Lemma nawe57_6 : StartupHSMach.HSM.warm_list naen_57_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_57_7 : list kentry := AxSymExec3B.AX2B.entriesG nabc_57 (fst naxc_57_0) nagl_57 (StartupHSMach.HSM.win (s_know nafs_57) 7 48 (length (s_know nafs_57))) (StartupHSMach.HSM.win (fst (fst nasc_57)) 7 48 (length (s_know nafs_57))).
Local Strategy expand [naen_57_7].
Lemma nawe57_7 : StartupHSMach.HSM.warm_list naen_57_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_57_8 : list kentry := AxSymExec3B.AX2B.entriesG nabc_57 (fst naxc_57_0) nagl_57 (StartupHSMach.HSM.win (s_know nafs_57) 8 48 (length (s_know nafs_57))) (StartupHSMach.HSM.win (fst (fst nasc_57)) 8 48 (length (s_know nafs_57))).
Local Strategy expand [naen_57_8].
Lemma nawe57_8 : StartupHSMach.HSM.warm_list naen_57_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_57_9 : list kentry := AxSymExec3B.AX2B.entriesG nabc_57 (fst naxc_57_0) nagl_57 (StartupHSMach.HSM.win (s_know nafs_57) 9 48 (length (s_know nafs_57))) (StartupHSMach.HSM.win (fst (fst nasc_57)) 9 48 (length (s_know nafs_57))).
Local Strategy expand [naen_57_9].
Lemma nawe57_9 : StartupHSMach.HSM.warm_list naen_57_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_57_10 : list kentry := AxSymExec3B.AX2B.entriesG nabc_57 (fst naxc_57_0) nagl_57 (StartupHSMach.HSM.win (s_know nafs_57) 10 48 (length (s_know nafs_57))) (StartupHSMach.HSM.win (fst (fst nasc_57)) 10 48 (length (s_know nafs_57))).
Local Strategy expand [naen_57_10].
Lemma nawe57_10 : StartupHSMach.HSM.warm_list naen_57_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_57_11 : list kentry := AxSymExec3B.AX2B.entriesG nabc_57 (fst naxc_57_0) nagl_57 (StartupHSMach.HSM.win (s_know nafs_57) 11 48 (length (s_know nafs_57))) (StartupHSMach.HSM.win (fst (fst nasc_57)) 11 48 (length (s_know nafs_57))).
Local Strategy expand [naen_57_11].
Lemma nawe57_11 : StartupHSMach.HSM.warm_list naen_57_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_57_12 : list kentry := AxSymExec3B.AX2B.entriesG nabc_57 (fst naxc_57_0) nagl_57 (StartupHSMach.HSM.win (s_know nafs_57) 12 48 (length (s_know nafs_57))) (StartupHSMach.HSM.win (fst (fst nasc_57)) 12 48 (length (s_know nafs_57))).
Local Strategy expand [naen_57_12].
Lemma nawe57_12 : StartupHSMach.HSM.warm_list naen_57_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_57_13 : list kentry := AxSymExec3B.AX2B.entriesG nabc_57 (fst naxc_57_0) nagl_57 (StartupHSMach.HSM.win (s_know nafs_57) 13 48 (length (s_know nafs_57))) (StartupHSMach.HSM.win (fst (fst nasc_57)) 13 48 (length (s_know nafs_57))).
Local Strategy expand [naen_57_13].
Lemma nawe57_13 : StartupHSMach.HSM.warm_list naen_57_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_57_14 : list kentry := AxSymExec3B.AX2B.entriesG nabc_57 (fst naxc_57_0) nagl_57 (StartupHSMach.HSM.win (s_know nafs_57) 14 48 (length (s_know nafs_57))) (StartupHSMach.HSM.win (fst (fst nasc_57)) 14 48 (length (s_know nafs_57))).
Local Strategy expand [naen_57_14].
Lemma nawe57_14 : StartupHSMach.HSM.warm_list naen_57_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_57_15 : list kentry := AxSymExec3B.AX2B.entriesG nabc_57 (fst naxc_57_0) nagl_57 (StartupHSMach.HSM.win (s_know nafs_57) 15 48 (length (s_know nafs_57))) (StartupHSMach.HSM.win (fst (fst nasc_57)) 15 48 (length (s_know nafs_57))).
Local Strategy expand [naen_57_15].
Lemma nawe57_15 : StartupHSMach.HSM.warm_list naen_57_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_57_16 : list kentry := AxSymExec3B.AX2B.entriesG nabc_57 (fst naxc_57_0) nagl_57 (StartupHSMach.HSM.win (s_know nafs_57) 16 48 (length (s_know nafs_57))) (StartupHSMach.HSM.win (fst (fst nasc_57)) 16 48 (length (s_know nafs_57))).
Local Strategy expand [naen_57_16].
Lemma nawe57_16 : StartupHSMach.HSM.warm_list naen_57_16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_57_17 : list kentry := AxSymExec3B.AX2B.entriesG nabc_57 (fst naxc_57_0) nagl_57 (StartupHSMach.HSM.win (s_know nafs_57) 17 48 (length (s_know nafs_57))) (StartupHSMach.HSM.win (fst (fst nasc_57)) 17 48 (length (s_know nafs_57))).
Local Strategy expand [naen_57_17].
Lemma nawe57_17 : StartupHSMach.HSM.warm_list naen_57_17 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_57_18 : list kentry := AxSymExec3B.AX2B.entriesG nabc_57 (fst naxc_57_0) nagl_57 (StartupHSMach.HSM.win (s_know nafs_57) 18 48 (length (s_know nafs_57))) (StartupHSMach.HSM.win (fst (fst nasc_57)) 18 48 (length (s_know nafs_57))).
Local Strategy expand [naen_57_18].
Lemma nawe57_18 : StartupHSMach.HSM.warm_list naen_57_18 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_57_19 : list kentry := AxSymExec3B.AX2B.entriesG nabc_57 (fst naxc_57_0) nagl_57 (StartupHSMach.HSM.win (s_know nafs_57) 19 48 (length (s_know nafs_57))) (StartupHSMach.HSM.win (fst (fst nasc_57)) 19 48 (length (s_know nafs_57))).
Local Strategy expand [naen_57_19].
Lemma nawe57_19 : StartupHSMach.HSM.warm_list naen_57_19 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_57_20 : list kentry := AxSymExec3B.AX2B.entriesG nabc_57 (fst naxc_57_0) nagl_57 (StartupHSMach.HSM.win (s_know nafs_57) 20 48 (length (s_know nafs_57))) (StartupHSMach.HSM.win (fst (fst nasc_57)) 20 48 (length (s_know nafs_57))).
Local Strategy expand [naen_57_20].
Lemma nawe57_20 : StartupHSMach.HSM.warm_list naen_57_20 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_57_21 : list kentry := AxSymExec3B.AX2B.entriesG nabc_57 (fst naxc_57_0) nagl_57 (StartupHSMach.HSM.win (s_know nafs_57) 21 48 (length (s_know nafs_57))) (StartupHSMach.HSM.win (fst (fst nasc_57)) 21 48 (length (s_know nafs_57))).
Local Strategy expand [naen_57_21].
Lemma nawe57_21 : StartupHSMach.HSM.warm_list naen_57_21 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_57_22 : list kentry := AxSymExec3B.AX2B.entriesG nabc_57 (fst naxc_57_0) nagl_57 (StartupHSMach.HSM.win (s_know nafs_57) 22 48 (length (s_know nafs_57))) (StartupHSMach.HSM.win (fst (fst nasc_57)) 22 48 (length (s_know nafs_57))).
Local Strategy expand [naen_57_22].
Lemma nawe57_22 : StartupHSMach.HSM.warm_list naen_57_22 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_57_23 : list kentry := AxSymExec3B.AX2B.entriesG nabc_57 (fst naxc_57_0) nagl_57 (StartupHSMach.HSM.win (s_know nafs_57) 23 48 (length (s_know nafs_57))) (StartupHSMach.HSM.win (fst (fst nasc_57)) 23 48 (length (s_know nafs_57))).
Local Strategy expand [naen_57_23].
Lemma nawe57_23 : StartupHSMach.HSM.warm_list naen_57_23 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_57_24 : list kentry := AxSymExec3B.AX2B.entriesG nabc_57 (fst naxc_57_0) nagl_57 (StartupHSMach.HSM.win (s_know nafs_57) 24 48 (length (s_know nafs_57))) (StartupHSMach.HSM.win (fst (fst nasc_57)) 24 48 (length (s_know nafs_57))).
Local Strategy expand [naen_57_24].
Lemma nawe57_24 : StartupHSMach.HSM.warm_list naen_57_24 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_57_25 : list kentry := AxSymExec3B.AX2B.entriesG nabc_57 (fst naxc_57_0) nagl_57 (StartupHSMach.HSM.win (s_know nafs_57) 25 48 (length (s_know nafs_57))) (StartupHSMach.HSM.win (fst (fst nasc_57)) 25 48 (length (s_know nafs_57))).
Local Strategy expand [naen_57_25].
Lemma nawe57_25 : StartupHSMach.HSM.warm_list naen_57_25 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_57_26 : list kentry := AxSymExec3B.AX2B.entriesG nabc_57 (fst naxc_57_0) nagl_57 (StartupHSMach.HSM.win (s_know nafs_57) 26 48 (length (s_know nafs_57))) (StartupHSMach.HSM.win (fst (fst nasc_57)) 26 48 (length (s_know nafs_57))).
Local Strategy expand [naen_57_26].
Lemma nawe57_26 : StartupHSMach.HSM.warm_list naen_57_26 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_57_27 : list kentry := AxSymExec3B.AX2B.entriesG nabc_57 (fst naxc_57_0) nagl_57 (StartupHSMach.HSM.win (s_know nafs_57) 27 48 (length (s_know nafs_57))) (StartupHSMach.HSM.win (fst (fst nasc_57)) 27 48 (length (s_know nafs_57))).
Local Strategy expand [naen_57_27].
Lemma nawe57_27 : StartupHSMach.HSM.warm_list naen_57_27 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_57_28 : list kentry := AxSymExec3B.AX2B.entriesG nabc_57 (fst naxc_57_0) nagl_57 (StartupHSMach.HSM.win (s_know nafs_57) 28 48 (length (s_know nafs_57))) (StartupHSMach.HSM.win (fst (fst nasc_57)) 28 48 (length (s_know nafs_57))).
Local Strategy expand [naen_57_28].
Lemma nawe57_28 : StartupHSMach.HSM.warm_list naen_57_28 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_57_29 : list kentry := AxSymExec3B.AX2B.entriesG nabc_57 (fst naxc_57_0) nagl_57 (StartupHSMach.HSM.win (s_know nafs_57) 29 48 (length (s_know nafs_57))) (StartupHSMach.HSM.win (fst (fst nasc_57)) 29 48 (length (s_know nafs_57))).
Local Strategy expand [naen_57_29].
Lemma nawe57_29 : StartupHSMach.HSM.warm_list naen_57_29 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_57_30 : list kentry := AxSymExec3B.AX2B.entriesG nabc_57 (fst naxc_57_0) nagl_57 (StartupHSMach.HSM.win (s_know nafs_57) 30 48 (length (s_know nafs_57))) (StartupHSMach.HSM.win (fst (fst nasc_57)) 30 48 (length (s_know nafs_57))).
Local Strategy expand [naen_57_30].
Lemma nawe57_30 : StartupHSMach.HSM.warm_list naen_57_30 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_57_31 : list kentry := AxSymExec3B.AX2B.entriesG nabc_57 (fst naxc_57_0) nagl_57 (StartupHSMach.HSM.win (s_know nafs_57) 31 48 (length (s_know nafs_57))) (StartupHSMach.HSM.win (fst (fst nasc_57)) 31 48 (length (s_know nafs_57))).
Local Strategy expand [naen_57_31].
Lemma nawe57_31 : StartupHSMach.HSM.warm_list naen_57_31 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_57_32 : list kentry := AxSymExec3B.AX2B.entriesG nabc_57 (fst naxc_57_0) nagl_57 (StartupHSMach.HSM.win (s_know nafs_57) 32 48 (length (s_know nafs_57))) (StartupHSMach.HSM.win (fst (fst nasc_57)) 32 48 (length (s_know nafs_57))).
Local Strategy expand [naen_57_32].
Lemma nawe57_32 : StartupHSMach.HSM.warm_list naen_57_32 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_57_33 : list kentry := AxSymExec3B.AX2B.entriesG nabc_57 (fst naxc_57_0) nagl_57 (StartupHSMach.HSM.win (s_know nafs_57) 33 48 (length (s_know nafs_57))) (StartupHSMach.HSM.win (fst (fst nasc_57)) 33 48 (length (s_know nafs_57))).
Local Strategy expand [naen_57_33].
Lemma nawe57_33 : StartupHSMach.HSM.warm_list naen_57_33 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_57_34 : list kentry := AxSymExec3B.AX2B.entriesG nabc_57 (fst naxc_57_0) nagl_57 (StartupHSMach.HSM.win (s_know nafs_57) 34 48 (length (s_know nafs_57))) (StartupHSMach.HSM.win (fst (fst nasc_57)) 34 48 (length (s_know nafs_57))).
Local Strategy expand [naen_57_34].
Lemma nawe57_34 : StartupHSMach.HSM.warm_list naen_57_34 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_57_35 : list kentry := AxSymExec3B.AX2B.entriesG nabc_57 (fst naxc_57_0) nagl_57 (StartupHSMach.HSM.win (s_know nafs_57) 35 48 (length (s_know nafs_57))) (StartupHSMach.HSM.win (fst (fst nasc_57)) 35 48 (length (s_know nafs_57))).
Local Strategy expand [naen_57_35].
Lemma nawe57_35 : StartupHSMach.HSM.warm_list naen_57_35 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_57_36 : list kentry := AxSymExec3B.AX2B.entriesG nabc_57 (fst naxc_57_0) nagl_57 (StartupHSMach.HSM.win (s_know nafs_57) 36 48 (length (s_know nafs_57))) (StartupHSMach.HSM.win (fst (fst nasc_57)) 36 48 (length (s_know nafs_57))).
Local Strategy expand [naen_57_36].
Lemma nawe57_36 : StartupHSMach.HSM.warm_list naen_57_36 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_57_37 : list kentry := AxSymExec3B.AX2B.entriesG nabc_57 (fst naxc_57_0) nagl_57 (StartupHSMach.HSM.win (s_know nafs_57) 37 48 (length (s_know nafs_57))) (StartupHSMach.HSM.win (fst (fst nasc_57)) 37 48 (length (s_know nafs_57))).
Local Strategy expand [naen_57_37].
Lemma nawe57_37 : StartupHSMach.HSM.warm_list naen_57_37 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_57_38 : list kentry := AxSymExec3B.AX2B.entriesG nabc_57 (fst naxc_57_0) nagl_57 (StartupHSMach.HSM.win (s_know nafs_57) 38 48 (length (s_know nafs_57))) (StartupHSMach.HSM.win (fst (fst nasc_57)) 38 48 (length (s_know nafs_57))).
Local Strategy expand [naen_57_38].
Lemma nawe57_38 : StartupHSMach.HSM.warm_list naen_57_38 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_57_39 : list kentry := AxSymExec3B.AX2B.entriesG nabc_57 (fst naxc_57_0) nagl_57 (StartupHSMach.HSM.win (s_know nafs_57) 39 48 (length (s_know nafs_57))) (StartupHSMach.HSM.win (fst (fst nasc_57)) 39 48 (length (s_know nafs_57))).
Local Strategy expand [naen_57_39].
Lemma nawe57_39 : StartupHSMach.HSM.warm_list naen_57_39 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_57_40 : list kentry := AxSymExec3B.AX2B.entriesG nabc_57 (fst naxc_57_0) nagl_57 (StartupHSMach.HSM.win (s_know nafs_57) 40 48 (length (s_know nafs_57))) (StartupHSMach.HSM.win (fst (fst nasc_57)) 40 48 (length (s_know nafs_57))).
Local Strategy expand [naen_57_40].
Lemma nawe57_40 : StartupHSMach.HSM.warm_list naen_57_40 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_57_41 : list kentry := AxSymExec3B.AX2B.entriesG nabc_57 (fst naxc_57_0) nagl_57 (StartupHSMach.HSM.win (s_know nafs_57) 41 48 (length (s_know nafs_57))) (StartupHSMach.HSM.win (fst (fst nasc_57)) 41 48 (length (s_know nafs_57))).
Local Strategy expand [naen_57_41].
Lemma nawe57_41 : StartupHSMach.HSM.warm_list naen_57_41 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_57_42 : list kentry := AxSymExec3B.AX2B.entriesG nabc_57 (fst naxc_57_0) nagl_57 (StartupHSMach.HSM.win (s_know nafs_57) 42 48 (length (s_know nafs_57))) (StartupHSMach.HSM.win (fst (fst nasc_57)) 42 48 (length (s_know nafs_57))).
Local Strategy expand [naen_57_42].
Lemma nawe57_42 : StartupHSMach.HSM.warm_list naen_57_42 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_57_43 : list kentry := AxSymExec3B.AX2B.entriesG nabc_57 (fst naxc_57_0) nagl_57 (StartupHSMach.HSM.win (s_know nafs_57) 43 48 (length (s_know nafs_57))) (StartupHSMach.HSM.win (fst (fst nasc_57)) 43 48 (length (s_know nafs_57))).
Local Strategy expand [naen_57_43].
Lemma nawe57_43 : StartupHSMach.HSM.warm_list naen_57_43 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_57_44 : list kentry := AxSymExec3B.AX2B.entriesG nabc_57 (fst naxc_57_0) nagl_57 (StartupHSMach.HSM.win (s_know nafs_57) 44 48 (length (s_know nafs_57))) (StartupHSMach.HSM.win (fst (fst nasc_57)) 44 48 (length (s_know nafs_57))).
Local Strategy expand [naen_57_44].
Lemma nawe57_44 : StartupHSMach.HSM.warm_list naen_57_44 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_57_45 : list kentry := AxSymExec3B.AX2B.entriesG nabc_57 (fst naxc_57_0) nagl_57 (StartupHSMach.HSM.win (s_know nafs_57) 45 48 (length (s_know nafs_57))) (StartupHSMach.HSM.win (fst (fst nasc_57)) 45 48 (length (s_know nafs_57))).
Local Strategy expand [naen_57_45].
Lemma nawe57_45 : StartupHSMach.HSM.warm_list naen_57_45 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_57_46 : list kentry := AxSymExec3B.AX2B.entriesG nabc_57 (fst naxc_57_0) nagl_57 (StartupHSMach.HSM.win (s_know nafs_57) 46 48 (length (s_know nafs_57))) (StartupHSMach.HSM.win (fst (fst nasc_57)) 46 48 (length (s_know nafs_57))).
Local Strategy expand [naen_57_46].
Lemma nawe57_46 : StartupHSMach.HSM.warm_list naen_57_46 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_57_47 : list kentry := AxSymExec3B.AX2B.entriesG nabc_57 (fst naxc_57_0) nagl_57 (StartupHSMach.HSM.win (s_know nafs_57) 47 48 (length (s_know nafs_57))) (StartupHSMach.HSM.win (fst (fst nasc_57)) 47 48 (length (s_know nafs_57))).
Local Strategy expand [naen_57_47].
Lemma nawe57_47 : StartupHSMach.HSM.warm_list naen_57_47 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naen_57 : list kentry := concat [naen_57_0; naen_57_1; naen_57_2; naen_57_3; naen_57_4; naen_57_5; naen_57_6; naen_57_7; naen_57_8; naen_57_9; naen_57_10; naen_57_11; naen_57_12; naen_57_13; naen_57_14; naen_57_15; naen_57_16; naen_57_17; naen_57_18; naen_57_19; naen_57_20; naen_57_21; naen_57_22; naen_57_23; naen_57_24; naen_57_25; naen_57_26; naen_57_27; naen_57_28; naen_57_29; naen_57_30; naen_57_31; naen_57_32; naen_57_33; naen_57_34; naen_57_35; naen_57_36; naen_57_37; naen_57_38; naen_57_39; naen_57_40; naen_57_41; naen_57_42; naen_57_43; naen_57_44; naen_57_45; naen_57_46; naen_57_47].
Local Strategy expand [naen_57].
Lemma naeE57 : AxSymExec3B.AX2B.entriesG nabc_57 (fst naxc_57_0) nagl_57 (s_know nafs_57) (fst (fst nasc_57)) = naen_57.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win nabc_57 (fst naxc_57_0) nagl_57 (s_know nafs_57) (fst (fst nasc_57)) 48 eq_refl). reflexivity. Qed.
Definition nast_57 : acs := StartupHSMach.HSM.cl_mk NX0 nast_56 nafs_57 (StartupHSMach.HSM.cl_kn nafs_57 nalg_57 (StartupHSMach.HSM.cl_sp nabc_57 naxc_57_0) naen_57).
Local Strategy expand [nast_57].
Lemma nawa57 : StartupHSMach.HSM.warm_acs nast_57 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition naq_57 : plan := StartupHSMach.HSM.rest 1 naq_56.
Local Strategy expand [naq_57].
Lemma nagE57 : StartupHSMach.HSM.cl_log nafs_57 = nalg_57.
Proof. exact eq_refl. Qed.
Lemma naxF57 : StartupHSMach.HSM.cl_stx nabc_57 nalg_57 = naxc_57_0.
Proof. exact naxE57. Qed.
Lemma nasE57 : StartupHSMach.HSM.cl_scan nabc_57 nafs_57 naxc_57_0 = nasc_57.
Proof. exact eq_refl. Qed.
Lemma nalE57 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd nasc_57)) (fst naxc_57_0) = nagl_57.
Proof. exact eq_refl. Qed.
Lemma naeF57 : StartupHSMach.HSM.cl_en nabc_57 nafs_57 naxc_57_0 (StartupHSMach.HSM.cl_scan nabc_57 nafs_57 naxc_57_0) = naen_57.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite nasE57. rewrite nalE57. exact naeE57. Qed.
Lemma nacc57 : StartupHSRunCut.RCUT.rcut_close NX0 nabc_57 nast_56 nafs_57 = Some nast_57.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts NX0 nabc_57 nast_56 nafs_57). rewrite nagE57. rewrite naxF57. rewrite naeF57. exact eq_refl. Qed.
Lemma nara57 : StartupHSRunCut.RCUT.rcut_steps ASEGS nabc_57 nakx_57 ITv 0 (AsanStartupCertNCm.NCM.pr_stops naq_56 ++ STOPS BOTH) (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat (StartupHSRunCut.RCUT.rcut_start nast_56) = nal_57_7.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_57_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_57_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_57_3; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_57_4; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_57_5; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold nal_57_6; reflexivity|]. unfold nal_57_7; reflexivity. Qed.
Lemma nabk57 : StartupHSRunCut.RCUT.rcut_bc nast_56 = nabc_57.
Proof. unfold nabc_57. reflexivity. Qed.
Lemma nakk57 : StartupHSRunCut.RCUT.rcut_kx nast_56 = nakx_57.
Proof. unfold nakx_57. reflexivity. Qed.
Lemma naqr57 : naq_56 = PRun (AsanStartupCertNCm.NCM.pr_stops naq_56) (AsanStartupCertNCm.NCM.pr_k naq_56).
Proof. vm_cast_no_check (@eq_refl plan naq_56). Qed.
Lemma nafk57 : fresh_ok NX0 nast_56 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nalq57 : Nat.leb (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae57 : CK 2944 nast_56 naq_56 = CK 2943 nast_57 naq_57.
Proof. pose proof nacc57 as H0. unfold nafs_57 in H0. refine (eq_trans (f_equal (fun p => CK 2944 nast_56 p) naqr57) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2943 nast_56 (AsanStartupCertNCm.NCM.pr_stops naq_56) (AsanStartupCertNCm.NCM.pr_k naq_56) (400 + (400 + (400 + (400 + (400 + (400 + (400)))))))%nat nabc_57 nakx_57 nal_57_7 nast_57 nabk57 nakk57 nafk57 nalq57 nara57 H0) as H. change (AsanStartupCertNCm.NCM.pr_k naq_56) with naq_57 in H. exact H. Qed.
Definition nar_58 : cres := CK 2943 nast_57 (StartupHSMach.HSM.cutl HZ 1 naq_57).
Local Strategy expand [nar_58].
Definition nast_58 : acs := StartupHSMach.HSM.hole_st nar_58 nast_57.
Local Strategy expand [nast_58].
Definition naq_58 : plan := StartupHSMach.HSM.rest 1 naq_57.
Local Strategy expand [naq_58].
Lemma napc58 : nar_58 = CErr 4 (PHandoff HZ) nast_58.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_58)). Qed.
Lemma naln58 : StartupHSMach.HSM.lin 1 naq_57 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae58 : CK 2943 nast_57 naq_57 = CK 2942 nast_58 naq_58.
Proof. pose proof napc58 as H0. unfold nar_58 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2942 2943 None nast_57 naq_57 nast_58 nahz naln58 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_57) with naq_58 in H. exact H. Qed.
Definition nar_59 : cres := CK 2942 nast_58 (StartupHSMach.HSM.cutl HZ 1 naq_58).
Local Strategy expand [nar_59].
Definition nast_59 : acs := StartupHSMach.HSM.hole_st nar_59 nast_58.
Local Strategy expand [nast_59].
Definition naq_59 : plan := StartupHSMach.HSM.rest 1 naq_58.
Local Strategy expand [naq_59].
Lemma napc59 : nar_59 = CErr 4 (PHandoff HZ) nast_59.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_59)). Qed.
Lemma naln59 : StartupHSMach.HSM.lin 1 naq_58 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae59 : CK 2942 nast_58 naq_58 = CK 2941 nast_59 naq_59.
Proof. pose proof napc59 as H0. unfold nar_59 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2941 2942 None nast_58 naq_58 nast_59 nahz naln59 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_58) with naq_59 in H. exact H. Qed.
Definition nar_60 : cres := CK 2941 nast_59 (StartupHSMach.HSM.cutl HZ 1 naq_59).
Local Strategy expand [nar_60].
Definition nast_60 : acs := StartupHSMach.HSM.hole_st nar_60 nast_59.
Local Strategy expand [nast_60].
Definition naq_60 : plan := StartupHSMach.HSM.rest 1 naq_59.
Local Strategy expand [naq_60].
Lemma napc60 : nar_60 = CErr 4 (PHandoff HZ) nast_60.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_60)). Qed.
Lemma naln60 : StartupHSMach.HSM.lin 1 naq_59 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae60 : CK 2941 nast_59 naq_59 = CK 2940 nast_60 naq_60.
Proof. pose proof napc60 as H0. unfold nar_60 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2940 2941 None nast_59 naq_59 nast_60 nahz naln60 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_59) with naq_60 in H. exact H. Qed.
Definition nar_61 : cres := CK 2940 nast_60 (StartupHSMach.HSM.cutl HZ 1 naq_60).
Local Strategy expand [nar_61].
Definition nast_61 : acs := StartupHSMach.HSM.hole_st nar_61 nast_60.
Local Strategy expand [nast_61].
Definition naq_61 : plan := StartupHSMach.HSM.rest 1 naq_60.
Local Strategy expand [naq_61].
Lemma napc61 : nar_61 = CErr 4 (PHandoff HZ) nast_61.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_61)). Qed.
Lemma naln61 : StartupHSMach.HSM.lin 1 naq_60 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae61 : CK 2940 nast_60 naq_60 = CK 2939 nast_61 naq_61.
Proof. pose proof napc61 as H0. unfold nar_61 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2939 2940 None nast_60 naq_60 nast_61 nahz naln61 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_60) with naq_61 in H. exact H. Qed.
Definition nar_62 : cres := CK 2939 nast_61 (StartupHSMach.HSM.cutl HZ 1 naq_61).
Local Strategy expand [nar_62].
Definition nast_62 : acs := StartupHSMach.HSM.hole_st nar_62 nast_61.
Local Strategy expand [nast_62].
Definition naq_62 : plan := StartupHSMach.HSM.rest 1 naq_61.
Local Strategy expand [naq_62].
Lemma napc62 : nar_62 = CErr 4 (PHandoff HZ) nast_62.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_62)). Qed.
Lemma naln62 : StartupHSMach.HSM.lin 1 naq_61 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae62 : CK 2939 nast_61 naq_61 = CK 2938 nast_62 naq_62.
Proof. pose proof napc62 as H0. unfold nar_62 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2938 2939 None nast_61 naq_61 nast_62 nahz naln62 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_61) with naq_62 in H. exact H. Qed.
Definition nar_63 : cres := CK 2938 nast_62 (StartupHSMach.HSM.cutl HZ 1 naq_62).
Local Strategy expand [nar_63].
Definition nast_63 : acs := StartupHSMach.HSM.hole_st nar_63 nast_62.
Local Strategy expand [nast_63].
Definition naq_63 : plan := StartupHSMach.HSM.rest 1 naq_62.
Local Strategy expand [naq_63].
Lemma napc63 : nar_63 = CErr 4 (PHandoff HZ) nast_63.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) nast_63)). Qed.
Lemma naln63 : StartupHSMach.HSM.lin 1 naq_62 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nae63 : CK 2938 nast_62 naq_62 = CK 2937 nast_63 naq_63.
Proof. pose proof napc63 as H0. unfold nar_63 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2937 2938 None nast_62 naq_62 nast_63 nahz naln63 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 naq_62) with naq_63 in H. exact H. Qed.
Definition nadsp_64 : sprep := StartupHSMach.HSM.dr_sp nast_63 naq_63.
Local Strategy expand [nadsp_64].
Lemma nawp64 : StartupHSMach.HSM.warm_sp nadsp_64 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nadp_64_0 : list kentry := StartupHSMach.HSM.dr_part nast_63 naq_63 nadsp_64 0 4.
Local Strategy expand [nadp_64_0].
Lemma nawd64_0 : StartupHSMach.HSM.warm_list nadp_64_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nadp_64_1 : list kentry := StartupHSMach.HSM.dr_part nast_63 naq_63 nadsp_64 1 4.
Local Strategy expand [nadp_64_1].
Lemma nawd64_1 : StartupHSMach.HSM.warm_list nadp_64_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nadp_64_2 : list kentry := StartupHSMach.HSM.dr_part nast_63 naq_63 nadsp_64 2 4.
Local Strategy expand [nadp_64_2].
Lemma nawd64_2 : StartupHSMach.HSM.warm_list nadp_64_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nadp_64_3 : list kentry := StartupHSMach.HSM.dr_part nast_63 naq_63 nadsp_64 3 4.
Local Strategy expand [nadp_64_3].
Lemma nawd64_3 : StartupHSMach.HSM.warm_list nadp_64_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nast_64 : acs := StartupHSMach.HSM.dr_fin nast_63 [nadp_64_0; nadp_64_1; nadp_64_2; nadp_64_3].
Local Strategy expand [nast_64].
Definition naq_64 : plan := StartupHSMach.HSM.rest 1 naq_63.
Local Strategy expand [naq_64].
Lemma nadq64 : naq_63 = PDropRange (StartupHSMach.HSM.dr_b naq_63) (StartupHSMach.HSM.dr_n naq_63) naq_64.
Proof. vm_cast_no_check (@eq_refl plan naq_63). Qed.
Lemma nae64 : CK 2937 nast_63 naq_63 = CK 2936 nast_64 naq_64.
Proof. refine (eq_trans (f_equal (fun p => CK 2937 nast_63 p) nadq64) _). refine (eq_trans (AsanStartupCertNAk.NAK.check_drop ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2936 nast_63 (StartupHSMach.HSM.dr_b naq_63) (StartupHSMach.HSM.dr_n naq_63) naq_64) _). exact (f_equal (fun s => CK 2936 s naq_64) (AsanStartupCertNAk.NAK.drop_ok nast_63 naq_63 (StartupHSMach.HSM.dr_b naq_63) (StartupHSMach.HSM.dr_n naq_63) naq_64 4 nadq64 eq_refl)). Qed.
Lemma nahq1 : naq_64 = PHandoff (StartupHSMach.HSM.leaf_h naq_64).
Proof. vm_cast_no_check (@eq_refl plan naq_64). Qed.
Definition nach_1 : acs := StartupHSMach.HSM.opt_st (HSr (StartupHSMach.HSM.leaf_h naq_64)) nast_64.
Local Strategy expand [nach_1].
Lemma nahh1 : HSr (StartupHSMach.HSM.leaf_h naq_64) = Some nach_1.
Proof. vm_cast_no_check (@eq_refl (option acs) (Some nach_1)). Qed.
Lemma nahp1 : StartupHSMach.HSM.ent_pre nast_64 (Some nach_1) = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw1_0 : StartupHSMach.HSM.ent_win nast_64 (Some nach_1) 0 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw1_1 : StartupHSMach.HSM.ent_win nast_64 (Some nach_1) 1 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw1_2 : StartupHSMach.HSM.ent_win nast_64 (Some nach_1) 2 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw1_3 : StartupHSMach.HSM.ent_win nast_64 (Some nach_1) 3 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw1_4 : StartupHSMach.HSM.ent_win nast_64 (Some nach_1) 4 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw1_5 : StartupHSMach.HSM.ent_win nast_64 (Some nach_1) 5 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw1_6 : StartupHSMach.HSM.ent_win nast_64 (Some nach_1) 6 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw1_7 : StartupHSMach.HSM.ent_win nast_64 (Some nach_1) 7 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw1_8 : StartupHSMach.HSM.ent_win nast_64 (Some nach_1) 8 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw1_9 : StartupHSMach.HSM.ent_win nast_64 (Some nach_1) 9 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw1_10 : StartupHSMach.HSM.ent_win nast_64 (Some nach_1) 10 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw1_11 : StartupHSMach.HSM.ent_win nast_64 (Some nach_1) 11 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw1_12 : StartupHSMach.HSM.ent_win nast_64 (Some nach_1) 12 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw1_13 : StartupHSMach.HSM.ent_win nast_64 (Some nach_1) 13 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw1_14 : StartupHSMach.HSM.ent_win nast_64 (Some nach_1) 14 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nahw1_15 : StartupHSMach.HSM.ent_win nast_64 (Some nach_1) 15 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma naha1 : forallb (fun b => b) (map (fun i => StartupHSMach.HSM.ent_win nast_64 (Some nach_1) i 16) (seq 0 16)) = true.
Proof. cbn [seq map forallb]. rewrite nahw1_0, nahw1_1, nahw1_2, nahw1_3, nahw1_4, nahw1_5, nahw1_6, nahw1_7, nahw1_8, nahw1_9, nahw1_10, nahw1_11, nahw1_12, nahw1_13, nahw1_14, nahw1_15. reflexivity. Qed.
Lemma nalf1 : CK 2936 nast_64 naq_64 = COk (AsanStartupCertNCm.NCM.lf_sh naq_64).
Proof. refine (eq_trans (f_equal (fun p => CK 2936 nast_64 p) nahq1) _). refine (eq_trans (AsanStartupCertN2k.N2K.leaf_ok ASEGS ITv BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2935 nast_64 (StartupHSMach.HSM.leaf_h naq_64) nach_1 16 eq_refl nahh1 nahp1 naha1) _). vm_cast_no_check (@eq_refl cres (COk (AsanStartupCertNCm.NCM.lf_sh naq_64))). Qed.
Lemma napt_T : CK 3000 nast_0 naq_0 = COk (AsanStartupCertNCm.NCM.lf_sh naq_64).
Proof. exact (eq_trans nae1 (eq_trans nae2 (eq_trans nae3 (eq_trans nae4 (eq_trans nae5 (eq_trans nae6 (eq_trans nae7 (eq_trans nae8 (eq_trans nae9 (eq_trans nae10 (eq_trans nae11 (eq_trans nae12 (eq_trans nae13 (eq_trans nae14 (eq_trans nae15 (eq_trans nae16 (eq_trans nae17 (eq_trans nae18 (eq_trans nae19 (eq_trans nae20 (eq_trans nae21 (eq_trans nae22 (eq_trans nae23 (eq_trans nae24 (eq_trans nae25 (eq_trans nae26 (eq_trans nae27 (eq_trans nae28 (eq_trans nae29 (eq_trans nae30 (eq_trans nae31 (eq_trans nae32 (eq_trans nae33 (eq_trans nae34 (eq_trans nae35 (eq_trans nae36 (eq_trans nae37 (eq_trans nae38 (eq_trans nae39 (eq_trans nae40 (eq_trans nae41 (eq_trans nae42 (eq_trans nae43 (eq_trans nae44 (eq_trans nae45 (eq_trans nae46 (eq_trans nae47 (eq_trans nae48 (eq_trans nae49 (eq_trans nae50 (eq_trans nae51 (eq_trans nae52 (eq_trans nae53 (eq_trans nae54 (eq_trans nae55 (eq_trans nae56 (eq_trans nae57 (eq_trans nae58 (eq_trans nae59 (eq_trans nae60 (eq_trans nae61 (eq_trans nae62 (eq_trans nae63 (eq_trans nae64 nalf1)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))). Qed.
Definition nash_f : shape := (AsanStartupCertNCm.NCM.lf_sh naq_64).
Local Strategy expand [nash_f].
Lemma nashE_f : nash_f = shapeA.
Proof. vm_cast_no_check (@eq_refl shape shapeA). Qed.
Lemma certAT_f : check ASEGS AHS.IT0n BOTH NX0 LIMIT_T (XNS ASEGS BOTH NX0 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0
  (AHC.HSA false) 0 400048 3000 None (both_init false) startup_plan = COk shapeA.
Proof.
  rewrite <- StartupHSTabs.HST.IT0v_eq. change (both_init false) with nast_0. change startup_plan with naq_0.
  fold StartupHSMach.HSM.BFUEL. rewrite <- nashE_f. exact napt_T.
Qed.
