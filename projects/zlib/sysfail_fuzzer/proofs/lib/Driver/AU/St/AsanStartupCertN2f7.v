(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require AxSymExec3B.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import AsanPlanCore AsanPlan StartupPlan2Asan AsanHoleStates AsanHSChains.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require StartupHSMach StartupHSTab2_4 StartupHSRunCut AsanStartupCertNCm AsanStartupCertN2k.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require AsanStartupCertN2f1 AsanStartupCertN2f2 AsanStartupCertN2f3 AsanStartupCertN2f4 AsanStartupCertN2f5 AsanStartupCertN2f6.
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

Definition n2r_769 : cres := CK 2834 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanStartupCertN2f6.n2xs_6 (StartupHSMach.HSM.cutl HZ 2 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanStartupCertN2f6.n2xq_6).
Local Strategy expand [n2r_769].
Definition n2st_769 : acs := StartupHSMach.HSM.hole_st n2r_769 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanStartupCertN2f6.n2xs_6.
Local Strategy expand [n2st_769].
Definition n2q_769 : plan := StartupHSMach.HSM.rest 2 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanStartupCertN2f6.n2xq_6.
Local Strategy expand [n2q_769].
Lemma n2pc769 : n2r_769 = CErr 4 (PHandoff HZ) n2st_769.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_769)). Qed.
Lemma n2ln769 : StartupHSMach.HSM.lin 2 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanStartupCertN2f6.n2xq_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e769 : CK 2834 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanStartupCertN2f6.n2xs_6 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanStartupCertN2f6.n2xq_6 = CK 2832 n2st_769 n2q_769.
Proof. pose proof n2pc769 as H0. unfold n2r_769 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2832 2834 None OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanStartupCertN2f6.n2xs_6 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanStartupCertN2f6.n2xq_6 n2st_769 hz2 n2ln769 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanStartupCertN2f6.n2xq_6) with n2q_769 in H. exact H. Qed.
Definition n2r_771 : cres := CK 2832 n2st_769 (StartupHSMach.HSM.cutl HZ 2 n2q_769).
Local Strategy expand [n2r_771].
Definition n2st_771 : acs := StartupHSMach.HSM.hole_st n2r_771 n2st_769.
Local Strategy expand [n2st_771].
Definition n2q_771 : plan := StartupHSMach.HSM.rest 2 n2q_769.
Local Strategy expand [n2q_771].
Lemma n2pc771 : n2r_771 = CErr 4 (PHandoff HZ) n2st_771.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_771)). Qed.
Lemma n2ln771 : StartupHSMach.HSM.lin 2 n2q_769 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e771 : CK 2832 n2st_769 n2q_769 = CK 2830 n2st_771 n2q_771.
Proof. pose proof n2pc771 as H0. unfold n2r_771 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2830 2832 None n2st_769 n2q_769 n2st_771 hz2 n2ln771 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_769) with n2q_771 in H. exact H. Qed.
Definition n2r_773 : cres := CK 2830 n2st_771 (StartupHSMach.HSM.cutl HZ 2 n2q_771).
Local Strategy expand [n2r_773].
Definition n2st_773 : acs := StartupHSMach.HSM.hole_st n2r_773 n2st_771.
Local Strategy expand [n2st_773].
Definition n2q_773 : plan := StartupHSMach.HSM.rest 2 n2q_771.
Local Strategy expand [n2q_773].
Lemma n2pc773 : n2r_773 = CErr 4 (PHandoff HZ) n2st_773.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_773)). Qed.
Lemma n2ln773 : StartupHSMach.HSM.lin 2 n2q_771 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e773 : CK 2830 n2st_771 n2q_771 = CK 2828 n2st_773 n2q_773.
Proof. pose proof n2pc773 as H0. unfold n2r_773 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2828 2830 None n2st_771 n2q_771 n2st_773 hz2 n2ln773 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_771) with n2q_773 in H. exact H. Qed.
Definition n2r_775 : cres := CK 2828 n2st_773 (StartupHSMach.HSM.cutl HZ 2 n2q_773).
Local Strategy expand [n2r_775].
Definition n2st_775 : acs := StartupHSMach.HSM.hole_st n2r_775 n2st_773.
Local Strategy expand [n2st_775].
Definition n2q_775 : plan := StartupHSMach.HSM.rest 2 n2q_773.
Local Strategy expand [n2q_775].
Lemma n2pc775 : n2r_775 = CErr 4 (PHandoff HZ) n2st_775.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_775)). Qed.
Lemma n2ln775 : StartupHSMach.HSM.lin 2 n2q_773 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e775 : CK 2828 n2st_773 n2q_773 = CK 2826 n2st_775 n2q_775.
Proof. pose proof n2pc775 as H0. unfold n2r_775 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2826 2828 None n2st_773 n2q_773 n2st_775 hz2 n2ln775 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_773) with n2q_775 in H. exact H. Qed.
Definition n2r_777 : cres := CK 2826 n2st_775 (StartupHSMach.HSM.cutl HZ 2 n2q_775).
Local Strategy expand [n2r_777].
Definition n2st_777 : acs := StartupHSMach.HSM.hole_st n2r_777 n2st_775.
Local Strategy expand [n2st_777].
Definition n2q_777 : plan := StartupHSMach.HSM.rest 2 n2q_775.
Local Strategy expand [n2q_777].
Lemma n2pc777 : n2r_777 = CErr 4 (PHandoff HZ) n2st_777.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_777)). Qed.
Lemma n2ln777 : StartupHSMach.HSM.lin 2 n2q_775 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e777 : CK 2826 n2st_775 n2q_775 = CK 2824 n2st_777 n2q_777.
Proof. pose proof n2pc777 as H0. unfold n2r_777 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2824 2826 None n2st_775 n2q_775 n2st_777 hz2 n2ln777 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_775) with n2q_777 in H. exact H. Qed.
Definition n2r_779 : cres := CK 2824 n2st_777 (StartupHSMach.HSM.cutl HZ 2 n2q_777).
Local Strategy expand [n2r_779].
Definition n2st_779 : acs := StartupHSMach.HSM.hole_st n2r_779 n2st_777.
Local Strategy expand [n2st_779].
Definition n2q_779 : plan := StartupHSMach.HSM.rest 2 n2q_777.
Local Strategy expand [n2q_779].
Lemma n2pc779 : n2r_779 = CErr 4 (PHandoff HZ) n2st_779.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_779)). Qed.
Lemma n2ln779 : StartupHSMach.HSM.lin 2 n2q_777 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e779 : CK 2824 n2st_777 n2q_777 = CK 2822 n2st_779 n2q_779.
Proof. pose proof n2pc779 as H0. unfold n2r_779 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2822 2824 None n2st_777 n2q_777 n2st_779 hz2 n2ln779 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_777) with n2q_779 in H. exact H. Qed.
Definition n2r_781 : cres := CK 2822 n2st_779 (StartupHSMach.HSM.cutl HZ 2 n2q_779).
Local Strategy expand [n2r_781].
Definition n2st_781 : acs := StartupHSMach.HSM.hole_st n2r_781 n2st_779.
Local Strategy expand [n2st_781].
Definition n2q_781 : plan := StartupHSMach.HSM.rest 2 n2q_779.
Local Strategy expand [n2q_781].
Lemma n2pc781 : n2r_781 = CErr 4 (PHandoff HZ) n2st_781.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_781)). Qed.
Lemma n2ln781 : StartupHSMach.HSM.lin 2 n2q_779 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e781 : CK 2822 n2st_779 n2q_779 = CK 2820 n2st_781 n2q_781.
Proof. pose proof n2pc781 as H0. unfold n2r_781 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2820 2822 None n2st_779 n2q_779 n2st_781 hz2 n2ln781 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_779) with n2q_781 in H. exact H. Qed.
Definition n2r_783 : cres := CK 2820 n2st_781 (StartupHSMach.HSM.cutl HZ 2 n2q_781).
Local Strategy expand [n2r_783].
Definition n2st_783 : acs := StartupHSMach.HSM.hole_st n2r_783 n2st_781.
Local Strategy expand [n2st_783].
Definition n2q_783 : plan := StartupHSMach.HSM.rest 2 n2q_781.
Local Strategy expand [n2q_783].
Lemma n2pc783 : n2r_783 = CErr 4 (PHandoff HZ) n2st_783.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_783)). Qed.
Lemma n2ln783 : StartupHSMach.HSM.lin 2 n2q_781 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e783 : CK 2820 n2st_781 n2q_781 = CK 2818 n2st_783 n2q_783.
Proof. pose proof n2pc783 as H0. unfold n2r_783 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2818 2820 None n2st_781 n2q_781 n2st_783 hz2 n2ln783 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_781) with n2q_783 in H. exact H. Qed.
Definition n2r_785 : cres := CK 2818 n2st_783 (StartupHSMach.HSM.cutl HZ 2 n2q_783).
Local Strategy expand [n2r_785].
Definition n2st_785 : acs := StartupHSMach.HSM.hole_st n2r_785 n2st_783.
Local Strategy expand [n2st_785].
Definition n2q_785 : plan := StartupHSMach.HSM.rest 2 n2q_783.
Local Strategy expand [n2q_785].
Lemma n2pc785 : n2r_785 = CErr 4 (PHandoff HZ) n2st_785.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_785)). Qed.
Lemma n2ln785 : StartupHSMach.HSM.lin 2 n2q_783 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e785 : CK 2818 n2st_783 n2q_783 = CK 2816 n2st_785 n2q_785.
Proof. pose proof n2pc785 as H0. unfold n2r_785 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2816 2818 None n2st_783 n2q_783 n2st_785 hz2 n2ln785 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_783) with n2q_785 in H. exact H. Qed.
Definition n2r_787 : cres := CK 2816 n2st_785 (StartupHSMach.HSM.cutl HZ 2 n2q_785).
Local Strategy expand [n2r_787].
Definition n2st_787 : acs := StartupHSMach.HSM.hole_st n2r_787 n2st_785.
Local Strategy expand [n2st_787].
Definition n2q_787 : plan := StartupHSMach.HSM.rest 2 n2q_785.
Local Strategy expand [n2q_787].
Lemma n2pc787 : n2r_787 = CErr 4 (PHandoff HZ) n2st_787.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_787)). Qed.
Lemma n2ln787 : StartupHSMach.HSM.lin 2 n2q_785 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e787 : CK 2816 n2st_785 n2q_785 = CK 2814 n2st_787 n2q_787.
Proof. pose proof n2pc787 as H0. unfold n2r_787 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2814 2816 None n2st_785 n2q_785 n2st_787 hz2 n2ln787 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_785) with n2q_787 in H. exact H. Qed.
Definition n2r_789 : cres := CK 2814 n2st_787 (StartupHSMach.HSM.cutl HZ 2 n2q_787).
Local Strategy expand [n2r_789].
Definition n2st_789 : acs := StartupHSMach.HSM.hole_st n2r_789 n2st_787.
Local Strategy expand [n2st_789].
Definition n2q_789 : plan := StartupHSMach.HSM.rest 2 n2q_787.
Local Strategy expand [n2q_789].
Lemma n2pc789 : n2r_789 = CErr 4 (PHandoff HZ) n2st_789.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_789)). Qed.
Lemma n2ln789 : StartupHSMach.HSM.lin 2 n2q_787 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e789 : CK 2814 n2st_787 n2q_787 = CK 2812 n2st_789 n2q_789.
Proof. pose proof n2pc789 as H0. unfold n2r_789 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2812 2814 None n2st_787 n2q_787 n2st_789 hz2 n2ln789 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_787) with n2q_789 in H. exact H. Qed.
Definition n2r_791 : cres := CK 2812 n2st_789 (StartupHSMach.HSM.cutl HZ 2 n2q_789).
Local Strategy expand [n2r_791].
Definition n2st_791 : acs := StartupHSMach.HSM.hole_st n2r_791 n2st_789.
Local Strategy expand [n2st_791].
Definition n2q_791 : plan := StartupHSMach.HSM.rest 2 n2q_789.
Local Strategy expand [n2q_791].
Lemma n2pc791 : n2r_791 = CErr 4 (PHandoff HZ) n2st_791.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_791)). Qed.
Lemma n2ln791 : StartupHSMach.HSM.lin 2 n2q_789 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e791 : CK 2812 n2st_789 n2q_789 = CK 2810 n2st_791 n2q_791.
Proof. pose proof n2pc791 as H0. unfold n2r_791 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2810 2812 None n2st_789 n2q_789 n2st_791 hz2 n2ln791 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_789) with n2q_791 in H. exact H. Qed.
Definition n2r_793 : cres := CK 2810 n2st_791 (StartupHSMach.HSM.cutl HZ 2 n2q_791).
Local Strategy expand [n2r_793].
Definition n2st_793 : acs := StartupHSMach.HSM.hole_st n2r_793 n2st_791.
Local Strategy expand [n2st_793].
Definition n2q_793 : plan := StartupHSMach.HSM.rest 2 n2q_791.
Local Strategy expand [n2q_793].
Lemma n2pc793 : n2r_793 = CErr 4 (PHandoff HZ) n2st_793.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_793)). Qed.
Lemma n2ln793 : StartupHSMach.HSM.lin 2 n2q_791 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e793 : CK 2810 n2st_791 n2q_791 = CK 2808 n2st_793 n2q_793.
Proof. pose proof n2pc793 as H0. unfold n2r_793 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2808 2810 None n2st_791 n2q_791 n2st_793 hz2 n2ln793 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_791) with n2q_793 in H. exact H. Qed.
Definition n2r_795 : cres := CK 2808 n2st_793 (StartupHSMach.HSM.cutl HZ 2 n2q_793).
Local Strategy expand [n2r_795].
Definition n2st_795 : acs := StartupHSMach.HSM.hole_st n2r_795 n2st_793.
Local Strategy expand [n2st_795].
Definition n2q_795 : plan := StartupHSMach.HSM.rest 2 n2q_793.
Local Strategy expand [n2q_795].
Lemma n2pc795 : n2r_795 = CErr 4 (PHandoff HZ) n2st_795.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_795)). Qed.
Lemma n2ln795 : StartupHSMach.HSM.lin 2 n2q_793 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e795 : CK 2808 n2st_793 n2q_793 = CK 2806 n2st_795 n2q_795.
Proof. pose proof n2pc795 as H0. unfold n2r_795 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2806 2808 None n2st_793 n2q_793 n2st_795 hz2 n2ln795 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_793) with n2q_795 in H. exact H. Qed.
Definition n2r_797 : cres := CK 2806 n2st_795 (StartupHSMach.HSM.cutl HZ 2 n2q_795).
Local Strategy expand [n2r_797].
Definition n2st_797 : acs := StartupHSMach.HSM.hole_st n2r_797 n2st_795.
Local Strategy expand [n2st_797].
Definition n2q_797 : plan := StartupHSMach.HSM.rest 2 n2q_795.
Local Strategy expand [n2q_797].
Lemma n2pc797 : n2r_797 = CErr 4 (PHandoff HZ) n2st_797.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_797)). Qed.
Lemma n2ln797 : StartupHSMach.HSM.lin 2 n2q_795 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e797 : CK 2806 n2st_795 n2q_795 = CK 2804 n2st_797 n2q_797.
Proof. pose proof n2pc797 as H0. unfold n2r_797 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2804 2806 None n2st_795 n2q_795 n2st_797 hz2 n2ln797 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_795) with n2q_797 in H. exact H. Qed.
Definition n2r_799 : cres := CK 2804 n2st_797 (StartupHSMach.HSM.cutl HZ 2 n2q_797).
Local Strategy expand [n2r_799].
Definition n2st_799 : acs := StartupHSMach.HSM.hole_st n2r_799 n2st_797.
Local Strategy expand [n2st_799].
Definition n2q_799 : plan := StartupHSMach.HSM.rest 2 n2q_797.
Local Strategy expand [n2q_799].
Lemma n2pc799 : n2r_799 = CErr 4 (PHandoff HZ) n2st_799.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_799)). Qed.
Lemma n2ln799 : StartupHSMach.HSM.lin 2 n2q_797 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e799 : CK 2804 n2st_797 n2q_797 = CK 2802 n2st_799 n2q_799.
Proof. pose proof n2pc799 as H0. unfold n2r_799 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2802 2804 None n2st_797 n2q_797 n2st_799 hz2 n2ln799 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_797) with n2q_799 in H. exact H. Qed.
Definition n2r_801 : cres := CK 2802 n2st_799 (StartupHSMach.HSM.cutl HZ 2 n2q_799).
Local Strategy expand [n2r_801].
Definition n2st_801 : acs := StartupHSMach.HSM.hole_st n2r_801 n2st_799.
Local Strategy expand [n2st_801].
Definition n2q_801 : plan := StartupHSMach.HSM.rest 2 n2q_799.
Local Strategy expand [n2q_801].
Lemma n2pc801 : n2r_801 = CErr 4 (PHandoff HZ) n2st_801.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_801)). Qed.
Lemma n2ln801 : StartupHSMach.HSM.lin 2 n2q_799 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e801 : CK 2802 n2st_799 n2q_799 = CK 2800 n2st_801 n2q_801.
Proof. pose proof n2pc801 as H0. unfold n2r_801 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2800 2802 None n2st_799 n2q_799 n2st_801 hz2 n2ln801 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_799) with n2q_801 in H. exact H. Qed.
Definition n2r_803 : cres := CK 2800 n2st_801 (StartupHSMach.HSM.cutl HZ 2 n2q_801).
Local Strategy expand [n2r_803].
Definition n2st_803 : acs := StartupHSMach.HSM.hole_st n2r_803 n2st_801.
Local Strategy expand [n2st_803].
Definition n2q_803 : plan := StartupHSMach.HSM.rest 2 n2q_801.
Local Strategy expand [n2q_803].
Lemma n2pc803 : n2r_803 = CErr 4 (PHandoff HZ) n2st_803.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_803)). Qed.
Lemma n2ln803 : StartupHSMach.HSM.lin 2 n2q_801 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e803 : CK 2800 n2st_801 n2q_801 = CK 2798 n2st_803 n2q_803.
Proof. pose proof n2pc803 as H0. unfold n2r_803 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2798 2800 None n2st_801 n2q_801 n2st_803 hz2 n2ln803 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_801) with n2q_803 in H. exact H. Qed.
Definition n2r_805 : cres := CK 2798 n2st_803 (StartupHSMach.HSM.cutl HZ 2 n2q_803).
Local Strategy expand [n2r_805].
Definition n2st_805 : acs := StartupHSMach.HSM.hole_st n2r_805 n2st_803.
Local Strategy expand [n2st_805].
Definition n2q_805 : plan := StartupHSMach.HSM.rest 2 n2q_803.
Local Strategy expand [n2q_805].
Lemma n2pc805 : n2r_805 = CErr 4 (PHandoff HZ) n2st_805.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_805)). Qed.
Lemma n2ln805 : StartupHSMach.HSM.lin 2 n2q_803 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e805 : CK 2798 n2st_803 n2q_803 = CK 2796 n2st_805 n2q_805.
Proof. pose proof n2pc805 as H0. unfold n2r_805 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2796 2798 None n2st_803 n2q_803 n2st_805 hz2 n2ln805 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_803) with n2q_805 in H. exact H. Qed.
Definition n2r_807 : cres := CK 2796 n2st_805 (StartupHSMach.HSM.cutl HZ 2 n2q_805).
Local Strategy expand [n2r_807].
Definition n2st_807 : acs := StartupHSMach.HSM.hole_st n2r_807 n2st_805.
Local Strategy expand [n2st_807].
Definition n2q_807 : plan := StartupHSMach.HSM.rest 2 n2q_805.
Local Strategy expand [n2q_807].
Lemma n2pc807 : n2r_807 = CErr 4 (PHandoff HZ) n2st_807.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_807)). Qed.
Lemma n2ln807 : StartupHSMach.HSM.lin 2 n2q_805 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e807 : CK 2796 n2st_805 n2q_805 = CK 2794 n2st_807 n2q_807.
Proof. pose proof n2pc807 as H0. unfold n2r_807 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2794 2796 None n2st_805 n2q_805 n2st_807 hz2 n2ln807 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_805) with n2q_807 in H. exact H. Qed.
Definition n2r_809 : cres := CK 2794 n2st_807 (StartupHSMach.HSM.cutl HZ 2 n2q_807).
Local Strategy expand [n2r_809].
Definition n2st_809 : acs := StartupHSMach.HSM.hole_st n2r_809 n2st_807.
Local Strategy expand [n2st_809].
Definition n2q_809 : plan := StartupHSMach.HSM.rest 2 n2q_807.
Local Strategy expand [n2q_809].
Lemma n2pc809 : n2r_809 = CErr 4 (PHandoff HZ) n2st_809.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_809)). Qed.
Lemma n2ln809 : StartupHSMach.HSM.lin 2 n2q_807 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e809 : CK 2794 n2st_807 n2q_807 = CK 2792 n2st_809 n2q_809.
Proof. pose proof n2pc809 as H0. unfold n2r_809 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2792 2794 None n2st_807 n2q_807 n2st_809 hz2 n2ln809 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_807) with n2q_809 in H. exact H. Qed.
Definition n2r_811 : cres := CK 2792 n2st_809 (StartupHSMach.HSM.cutl HZ 2 n2q_809).
Local Strategy expand [n2r_811].
Definition n2st_811 : acs := StartupHSMach.HSM.hole_st n2r_811 n2st_809.
Local Strategy expand [n2st_811].
Definition n2q_811 : plan := StartupHSMach.HSM.rest 2 n2q_809.
Local Strategy expand [n2q_811].
Lemma n2pc811 : n2r_811 = CErr 4 (PHandoff HZ) n2st_811.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_811)). Qed.
Lemma n2ln811 : StartupHSMach.HSM.lin 2 n2q_809 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e811 : CK 2792 n2st_809 n2q_809 = CK 2790 n2st_811 n2q_811.
Proof. pose proof n2pc811 as H0. unfold n2r_811 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2790 2792 None n2st_809 n2q_809 n2st_811 hz2 n2ln811 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_809) with n2q_811 in H. exact H. Qed.
Definition n2r_813 : cres := CK 2790 n2st_811 (StartupHSMach.HSM.cutl HZ 2 n2q_811).
Local Strategy expand [n2r_813].
Definition n2st_813 : acs := StartupHSMach.HSM.hole_st n2r_813 n2st_811.
Local Strategy expand [n2st_813].
Definition n2q_813 : plan := StartupHSMach.HSM.rest 2 n2q_811.
Local Strategy expand [n2q_813].
Lemma n2pc813 : n2r_813 = CErr 4 (PHandoff HZ) n2st_813.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_813)). Qed.
Lemma n2ln813 : StartupHSMach.HSM.lin 2 n2q_811 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e813 : CK 2790 n2st_811 n2q_811 = CK 2788 n2st_813 n2q_813.
Proof. pose proof n2pc813 as H0. unfold n2r_813 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2788 2790 None n2st_811 n2q_811 n2st_813 hz2 n2ln813 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_811) with n2q_813 in H. exact H. Qed.
Definition n2r_815 : cres := CK 2788 n2st_813 (StartupHSMach.HSM.cutl HZ 2 n2q_813).
Local Strategy expand [n2r_815].
Definition n2st_815 : acs := StartupHSMach.HSM.hole_st n2r_815 n2st_813.
Local Strategy expand [n2st_815].
Definition n2q_815 : plan := StartupHSMach.HSM.rest 2 n2q_813.
Local Strategy expand [n2q_815].
Lemma n2pc815 : n2r_815 = CErr 4 (PHandoff HZ) n2st_815.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_815)). Qed.
Lemma n2ln815 : StartupHSMach.HSM.lin 2 n2q_813 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e815 : CK 2788 n2st_813 n2q_813 = CK 2786 n2st_815 n2q_815.
Proof. pose proof n2pc815 as H0. unfold n2r_815 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2786 2788 None n2st_813 n2q_813 n2st_815 hz2 n2ln815 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_813) with n2q_815 in H. exact H. Qed.
Definition n2r_817 : cres := CK 2786 n2st_815 (StartupHSMach.HSM.cutl HZ 2 n2q_815).
Local Strategy expand [n2r_817].
Definition n2st_817 : acs := StartupHSMach.HSM.hole_st n2r_817 n2st_815.
Local Strategy expand [n2st_817].
Definition n2q_817 : plan := StartupHSMach.HSM.rest 2 n2q_815.
Local Strategy expand [n2q_817].
Lemma n2pc817 : n2r_817 = CErr 4 (PHandoff HZ) n2st_817.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_817)). Qed.
Lemma n2ln817 : StartupHSMach.HSM.lin 2 n2q_815 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e817 : CK 2786 n2st_815 n2q_815 = CK 2784 n2st_817 n2q_817.
Proof. pose proof n2pc817 as H0. unfold n2r_817 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2784 2786 None n2st_815 n2q_815 n2st_817 hz2 n2ln817 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_815) with n2q_817 in H. exact H. Qed.
Definition n2r_818 : cres := CK 2784 n2st_817 (StartupHSMach.HSM.cutl HZ 1 n2q_817).
Local Strategy expand [n2r_818].
Definition n2st_818 : acs := StartupHSMach.HSM.hole_st n2r_818 n2st_817.
Local Strategy expand [n2st_818].
Definition n2q_818 : plan := StartupHSMach.HSM.rest 1 n2q_817.
Local Strategy expand [n2q_818].
Lemma n2pc818 : n2r_818 = CErr 4 (PHandoff HZ) n2st_818.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_818)). Qed.
Lemma n2ln818 : StartupHSMach.HSM.lin 1 n2q_817 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e818 : CK 2784 n2st_817 n2q_817 = CK 2783 n2st_818 n2q_818.
Proof. pose proof n2pc818 as H0. unfold n2r_818 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2783 2784 None n2st_817 n2q_817 n2st_818 hz2 n2ln818 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_817) with n2q_818 in H. exact H. Qed.
Definition n2r_819 : cres := CK 2783 n2st_818 (StartupHSMach.HSM.cutl HZ 1 n2q_818).
Local Strategy expand [n2r_819].
Definition n2st_819 : acs := StartupHSMach.HSM.hole_st n2r_819 n2st_818.
Local Strategy expand [n2st_819].
Definition n2q_819 : plan := StartupHSMach.HSM.rest 1 n2q_818.
Local Strategy expand [n2q_819].
Lemma n2pc819 : n2r_819 = CErr 4 (PHandoff HZ) n2st_819.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_819)). Qed.
Lemma n2ln819 : StartupHSMach.HSM.lin 1 n2q_818 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e819 : CK 2783 n2st_818 n2q_818 = CK 2782 n2st_819 n2q_819.
Proof. pose proof n2pc819 as H0. unfold n2r_819 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2782 2783 None n2st_818 n2q_818 n2st_819 hz2 n2ln819 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_818) with n2q_819 in H. exact H. Qed.
Definition n2r_820 : cres := CK 2782 n2st_819 (StartupHSMach.HSM.cutl HZ 1 n2q_819).
Local Strategy expand [n2r_820].
Definition n2st_820 : acs := StartupHSMach.HSM.hole_st n2r_820 n2st_819.
Local Strategy expand [n2st_820].
Definition n2q_820 : plan := StartupHSMach.HSM.rest 1 n2q_819.
Local Strategy expand [n2q_820].
Lemma n2pc820 : n2r_820 = CErr 4 (PHandoff HZ) n2st_820.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_820)). Qed.
Lemma n2ln820 : StartupHSMach.HSM.lin 1 n2q_819 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e820 : CK 2782 n2st_819 n2q_819 = CK 2781 n2st_820 n2q_820.
Proof. pose proof n2pc820 as H0. unfold n2r_820 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2781 2782 None n2st_819 n2q_819 n2st_820 hz2 n2ln820 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_819) with n2q_820 in H. exact H. Qed.
Definition n2r_821 : cres := CK 2781 n2st_820 (StartupHSMach.HSM.cutl HZ 1 n2q_820).
Local Strategy expand [n2r_821].
Definition n2st_821 : acs := StartupHSMach.HSM.hole_st n2r_821 n2st_820.
Local Strategy expand [n2st_821].
Definition n2q_821 : plan := StartupHSMach.HSM.rest 1 n2q_820.
Local Strategy expand [n2q_821].
Lemma n2pc821 : n2r_821 = CErr 4 (PHandoff HZ) n2st_821.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_821)). Qed.
Lemma n2ln821 : StartupHSMach.HSM.lin 1 n2q_820 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e821 : CK 2781 n2st_820 n2q_820 = CK 2780 n2st_821 n2q_821.
Proof. pose proof n2pc821 as H0. unfold n2r_821 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2780 2781 None n2st_820 n2q_820 n2st_821 hz2 n2ln821 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_820) with n2q_821 in H. exact H. Qed.
Definition n2r_822 : cres := CK 2780 n2st_821 (StartupHSMach.HSM.cutl HZ 1 n2q_821).
Local Strategy expand [n2r_822].
Definition n2st_822 : acs := StartupHSMach.HSM.hole_st n2r_822 n2st_821.
Local Strategy expand [n2st_822].
Definition n2q_822 : plan := StartupHSMach.HSM.rest 1 n2q_821.
Local Strategy expand [n2q_822].
Lemma n2pc822 : n2r_822 = CErr 4 (PHandoff HZ) n2st_822.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_822)). Qed.
Lemma n2ln822 : StartupHSMach.HSM.lin 1 n2q_821 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e822 : CK 2780 n2st_821 n2q_821 = CK 2779 n2st_822 n2q_822.
Proof. pose proof n2pc822 as H0. unfold n2r_822 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2779 2780 None n2st_821 n2q_821 n2st_822 hz2 n2ln822 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_821) with n2q_822 in H. exact H. Qed.
Definition n2r_823 : cres := CK 2779 n2st_822 (StartupHSMach.HSM.cutl HZ 1 n2q_822).
Local Strategy expand [n2r_823].
Definition n2st_823 : acs := StartupHSMach.HSM.hole_st n2r_823 n2st_822.
Local Strategy expand [n2st_823].
Definition n2q_823 : plan := StartupHSMach.HSM.rest 1 n2q_822.
Local Strategy expand [n2q_823].
Lemma n2pc823 : n2r_823 = CErr 4 (PHandoff HZ) n2st_823.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_823)). Qed.
Lemma n2ln823 : StartupHSMach.HSM.lin 1 n2q_822 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e823 : CK 2779 n2st_822 n2q_822 = CK 2778 n2st_823 n2q_823.
Proof. pose proof n2pc823 as H0. unfold n2r_823 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2778 2779 None n2st_822 n2q_822 n2st_823 hz2 n2ln823 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_822) with n2q_823 in H. exact H. Qed.
Definition n2r_824 : cres := CK 2778 n2st_823 (StartupHSMach.HSM.cutl HZ 1 n2q_823).
Local Strategy expand [n2r_824].
Definition n2st_824 : acs := StartupHSMach.HSM.hole_st n2r_824 n2st_823.
Local Strategy expand [n2st_824].
Definition n2q_824 : plan := StartupHSMach.HSM.rest 1 n2q_823.
Local Strategy expand [n2q_824].
Lemma n2pc824 : n2r_824 = CErr 4 (PHandoff HZ) n2st_824.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_824)). Qed.
Lemma n2ln824 : StartupHSMach.HSM.lin 1 n2q_823 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e824 : CK 2778 n2st_823 n2q_823 = CK 2777 n2st_824 n2q_824.
Proof. pose proof n2pc824 as H0. unfold n2r_824 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2777 2778 None n2st_823 n2q_823 n2st_824 hz2 n2ln824 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_823) with n2q_824 in H. exact H. Qed.
Definition n2r_825 : cres := CK 2777 n2st_824 (StartupHSMach.HSM.cutl HZ 1 n2q_824).
Local Strategy expand [n2r_825].
Definition n2st_825 : acs := StartupHSMach.HSM.hole_st n2r_825 n2st_824.
Local Strategy expand [n2st_825].
Definition n2q_825 : plan := StartupHSMach.HSM.rest 1 n2q_824.
Local Strategy expand [n2q_825].
Lemma n2pc825 : n2r_825 = CErr 4 (PHandoff HZ) n2st_825.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_825)). Qed.
Lemma n2ln825 : StartupHSMach.HSM.lin 1 n2q_824 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e825 : CK 2777 n2st_824 n2q_824 = CK 2776 n2st_825 n2q_825.
Proof. pose proof n2pc825 as H0. unfold n2r_825 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2776 2777 None n2st_824 n2q_824 n2st_825 hz2 n2ln825 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_824) with n2q_825 in H. exact H. Qed.
Definition n2r_826 : cres := CK 2776 n2st_825 (StartupHSMach.HSM.cutl HZ 1 n2q_825).
Local Strategy expand [n2r_826].
Definition n2st_826 : acs := StartupHSMach.HSM.hole_st n2r_826 n2st_825.
Local Strategy expand [n2st_826].
Definition n2q_826 : plan := StartupHSMach.HSM.rest 1 n2q_825.
Local Strategy expand [n2q_826].
Lemma n2pc826 : n2r_826 = CErr 4 (PHandoff HZ) n2st_826.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_826)). Qed.
Lemma n2ln826 : StartupHSMach.HSM.lin 1 n2q_825 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e826 : CK 2776 n2st_825 n2q_825 = CK 2775 n2st_826 n2q_826.
Proof. pose proof n2pc826 as H0. unfold n2r_826 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2775 2776 None n2st_825 n2q_825 n2st_826 hz2 n2ln826 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_825) with n2q_826 in H. exact H. Qed.
Definition n2r_827 : cres := CK 2775 n2st_826 (StartupHSMach.HSM.cutl HZ 1 n2q_826).
Local Strategy expand [n2r_827].
Definition n2st_827 : acs := StartupHSMach.HSM.hole_st n2r_827 n2st_826.
Local Strategy expand [n2st_827].
Definition n2q_827 : plan := StartupHSMach.HSM.rest 1 n2q_826.
Local Strategy expand [n2q_827].
Lemma n2pc827 : n2r_827 = CErr 4 (PHandoff HZ) n2st_827.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_827)). Qed.
Lemma n2ln827 : StartupHSMach.HSM.lin 1 n2q_826 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e827 : CK 2775 n2st_826 n2q_826 = CK 2774 n2st_827 n2q_827.
Proof. pose proof n2pc827 as H0. unfold n2r_827 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2774 2775 None n2st_826 n2q_826 n2st_827 hz2 n2ln827 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_826) with n2q_827 in H. exact H. Qed.
Definition n2r_828 : cres := CK 2774 n2st_827 (StartupHSMach.HSM.cutl HZ 1 n2q_827).
Local Strategy expand [n2r_828].
Definition n2st_828 : acs := StartupHSMach.HSM.hole_st n2r_828 n2st_827.
Local Strategy expand [n2st_828].
Definition n2q_828 : plan := StartupHSMach.HSM.rest 1 n2q_827.
Local Strategy expand [n2q_828].
Lemma n2pc828 : n2r_828 = CErr 4 (PHandoff HZ) n2st_828.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_828)). Qed.
Lemma n2ln828 : StartupHSMach.HSM.lin 1 n2q_827 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e828 : CK 2774 n2st_827 n2q_827 = CK 2773 n2st_828 n2q_828.
Proof. pose proof n2pc828 as H0. unfold n2r_828 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2773 2774 None n2st_827 n2q_827 n2st_828 hz2 n2ln828 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_827) with n2q_828 in H. exact H. Qed.
Definition n2r_829 : cres := CK 2773 n2st_828 (StartupHSMach.HSM.cutl HZ 1 n2q_828).
Local Strategy expand [n2r_829].
Definition n2st_829 : acs := StartupHSMach.HSM.hole_st n2r_829 n2st_828.
Local Strategy expand [n2st_829].
Definition n2q_829 : plan := StartupHSMach.HSM.rest 1 n2q_828.
Local Strategy expand [n2q_829].
Lemma n2pc829 : n2r_829 = CErr 4 (PHandoff HZ) n2st_829.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_829)). Qed.
Lemma n2ln829 : StartupHSMach.HSM.lin 1 n2q_828 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e829 : CK 2773 n2st_828 n2q_828 = CK 2772 n2st_829 n2q_829.
Proof. pose proof n2pc829 as H0. unfold n2r_829 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2772 2773 None n2st_828 n2q_828 n2st_829 hz2 n2ln829 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_828) with n2q_829 in H. exact H. Qed.
Definition n2r_830 : cres := CK 2772 n2st_829 (StartupHSMach.HSM.cutl HZ 1 n2q_829).
Local Strategy expand [n2r_830].
Definition n2st_830 : acs := StartupHSMach.HSM.hole_st n2r_830 n2st_829.
Local Strategy expand [n2st_830].
Definition n2q_830 : plan := StartupHSMach.HSM.rest 1 n2q_829.
Local Strategy expand [n2q_830].
Lemma n2pc830 : n2r_830 = CErr 4 (PHandoff HZ) n2st_830.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_830)). Qed.
Lemma n2ln830 : StartupHSMach.HSM.lin 1 n2q_829 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e830 : CK 2772 n2st_829 n2q_829 = CK 2771 n2st_830 n2q_830.
Proof. pose proof n2pc830 as H0. unfold n2r_830 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2771 2772 None n2st_829 n2q_829 n2st_830 hz2 n2ln830 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_829) with n2q_830 in H. exact H. Qed.
Definition n2r_831 : cres := CK 2771 n2st_830 (StartupHSMach.HSM.cutl HZ 1 n2q_830).
Local Strategy expand [n2r_831].
Definition n2st_831 : acs := StartupHSMach.HSM.hole_st n2r_831 n2st_830.
Local Strategy expand [n2st_831].
Definition n2q_831 : plan := StartupHSMach.HSM.rest 1 n2q_830.
Local Strategy expand [n2q_831].
Lemma n2pc831 : n2r_831 = CErr 4 (PHandoff HZ) n2st_831.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_831)). Qed.
Lemma n2ln831 : StartupHSMach.HSM.lin 1 n2q_830 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e831 : CK 2771 n2st_830 n2q_830 = CK 2770 n2st_831 n2q_831.
Proof. pose proof n2pc831 as H0. unfold n2r_831 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2770 2771 None n2st_830 n2q_830 n2st_831 hz2 n2ln831 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_830) with n2q_831 in H. exact H. Qed.
Definition n2r_832 : cres := CK 2770 n2st_831 (StartupHSMach.HSM.cutl HZ 1 n2q_831).
Local Strategy expand [n2r_832].
Definition n2st_832 : acs := StartupHSMach.HSM.hole_st n2r_832 n2st_831.
Local Strategy expand [n2st_832].
Definition n2q_832 : plan := StartupHSMach.HSM.rest 1 n2q_831.
Local Strategy expand [n2q_832].
Lemma n2pc832 : n2r_832 = CErr 4 (PHandoff HZ) n2st_832.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_832)). Qed.
Lemma n2ln832 : StartupHSMach.HSM.lin 1 n2q_831 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e832 : CK 2770 n2st_831 n2q_831 = CK 2769 n2st_832 n2q_832.
Proof. pose proof n2pc832 as H0. unfold n2r_832 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2769 2770 None n2st_831 n2q_831 n2st_832 hz2 n2ln832 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_831) with n2q_832 in H. exact H. Qed.
Definition n2r_833 : cres := CK 2769 n2st_832 (StartupHSMach.HSM.cutl HZ 1 n2q_832).
Local Strategy expand [n2r_833].
Definition n2st_833 : acs := StartupHSMach.HSM.hole_st n2r_833 n2st_832.
Local Strategy expand [n2st_833].
Definition n2q_833 : plan := StartupHSMach.HSM.rest 1 n2q_832.
Local Strategy expand [n2q_833].
Lemma n2pc833 : n2r_833 = CErr 4 (PHandoff HZ) n2st_833.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_833)). Qed.
Lemma n2ln833 : StartupHSMach.HSM.lin 1 n2q_832 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e833 : CK 2769 n2st_832 n2q_832 = CK 2768 n2st_833 n2q_833.
Proof. pose proof n2pc833 as H0. unfold n2r_833 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2768 2769 None n2st_832 n2q_832 n2st_833 hz2 n2ln833 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_832) with n2q_833 in H. exact H. Qed.
Definition n2r_834 : cres := CK 2768 n2st_833 (StartupHSMach.HSM.cutl HZ 1 n2q_833).
Local Strategy expand [n2r_834].
Definition n2st_834 : acs := StartupHSMach.HSM.hole_st n2r_834 n2st_833.
Local Strategy expand [n2st_834].
Definition n2q_834 : plan := StartupHSMach.HSM.rest 1 n2q_833.
Local Strategy expand [n2q_834].
Lemma n2pc834 : n2r_834 = CErr 4 (PHandoff HZ) n2st_834.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_834)). Qed.
Lemma n2ln834 : StartupHSMach.HSM.lin 1 n2q_833 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e834 : CK 2768 n2st_833 n2q_833 = CK 2767 n2st_834 n2q_834.
Proof. pose proof n2pc834 as H0. unfold n2r_834 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2767 2768 None n2st_833 n2q_833 n2st_834 hz2 n2ln834 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_833) with n2q_834 in H. exact H. Qed.
Definition n2r_835 : cres := CK 2767 n2st_834 (StartupHSMach.HSM.cutl HZ 1 n2q_834).
Local Strategy expand [n2r_835].
Definition n2st_835 : acs := StartupHSMach.HSM.hole_st n2r_835 n2st_834.
Local Strategy expand [n2st_835].
Definition n2q_835 : plan := StartupHSMach.HSM.rest 1 n2q_834.
Local Strategy expand [n2q_835].
Lemma n2pc835 : n2r_835 = CErr 4 (PHandoff HZ) n2st_835.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_835)). Qed.
Lemma n2ln835 : StartupHSMach.HSM.lin 1 n2q_834 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e835 : CK 2767 n2st_834 n2q_834 = CK 2766 n2st_835 n2q_835.
Proof. pose proof n2pc835 as H0. unfold n2r_835 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2766 2767 None n2st_834 n2q_834 n2st_835 hz2 n2ln835 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_834) with n2q_835 in H. exact H. Qed.
Definition n2r_836 : cres := CK 2766 n2st_835 (StartupHSMach.HSM.cutl HZ 1 n2q_835).
Local Strategy expand [n2r_836].
Definition n2st_836 : acs := StartupHSMach.HSM.hole_st n2r_836 n2st_835.
Local Strategy expand [n2st_836].
Definition n2q_836 : plan := StartupHSMach.HSM.rest 1 n2q_835.
Local Strategy expand [n2q_836].
Lemma n2pc836 : n2r_836 = CErr 4 (PHandoff HZ) n2st_836.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_836)). Qed.
Lemma n2ln836 : StartupHSMach.HSM.lin 1 n2q_835 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e836 : CK 2766 n2st_835 n2q_835 = CK 2765 n2st_836 n2q_836.
Proof. pose proof n2pc836 as H0. unfold n2r_836 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2765 2766 None n2st_835 n2q_835 n2st_836 hz2 n2ln836 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_835) with n2q_836 in H. exact H. Qed.
Definition n2r_837 : cres := CK 2765 n2st_836 (StartupHSMach.HSM.cutl HZ 1 n2q_836).
Local Strategy expand [n2r_837].
Definition n2st_837 : acs := StartupHSMach.HSM.hole_st n2r_837 n2st_836.
Local Strategy expand [n2st_837].
Definition n2q_837 : plan := StartupHSMach.HSM.rest 1 n2q_836.
Local Strategy expand [n2q_837].
Lemma n2pc837 : n2r_837 = CErr 4 (PHandoff HZ) n2st_837.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_837)). Qed.
Lemma n2ln837 : StartupHSMach.HSM.lin 1 n2q_836 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e837 : CK 2765 n2st_836 n2q_836 = CK 2764 n2st_837 n2q_837.
Proof. pose proof n2pc837 as H0. unfold n2r_837 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2764 2765 None n2st_836 n2q_836 n2st_837 hz2 n2ln837 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_836) with n2q_837 in H. exact H. Qed.
Definition n2r_838 : cres := CK 2764 n2st_837 (StartupHSMach.HSM.cutl HZ 1 n2q_837).
Local Strategy expand [n2r_838].
Definition n2st_838 : acs := StartupHSMach.HSM.hole_st n2r_838 n2st_837.
Local Strategy expand [n2st_838].
Definition n2q_838 : plan := StartupHSMach.HSM.rest 1 n2q_837.
Local Strategy expand [n2q_838].
Lemma n2pc838 : n2r_838 = CErr 4 (PHandoff HZ) n2st_838.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_838)). Qed.
Lemma n2ln838 : StartupHSMach.HSM.lin 1 n2q_837 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e838 : CK 2764 n2st_837 n2q_837 = CK 2763 n2st_838 n2q_838.
Proof. pose proof n2pc838 as H0. unfold n2r_838 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2763 2764 None n2st_837 n2q_837 n2st_838 hz2 n2ln838 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_837) with n2q_838 in H. exact H. Qed.
Definition n2r_839 : cres := CK 2763 n2st_838 (StartupHSMach.HSM.cutl HZ 1 n2q_838).
Local Strategy expand [n2r_839].
Definition n2st_839 : acs := StartupHSMach.HSM.hole_st n2r_839 n2st_838.
Local Strategy expand [n2st_839].
Definition n2q_839 : plan := StartupHSMach.HSM.rest 1 n2q_838.
Local Strategy expand [n2q_839].
Lemma n2pc839 : n2r_839 = CErr 4 (PHandoff HZ) n2st_839.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_839)). Qed.
Lemma n2ln839 : StartupHSMach.HSM.lin 1 n2q_838 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e839 : CK 2763 n2st_838 n2q_838 = CK 2762 n2st_839 n2q_839.
Proof. pose proof n2pc839 as H0. unfold n2r_839 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2762 2763 None n2st_838 n2q_838 n2st_839 hz2 n2ln839 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_838) with n2q_839 in H. exact H. Qed.
Definition n2r_840 : cres := CK 2762 n2st_839 (StartupHSMach.HSM.cutl HZ 1 n2q_839).
Local Strategy expand [n2r_840].
Definition n2st_840 : acs := StartupHSMach.HSM.hole_st n2r_840 n2st_839.
Local Strategy expand [n2st_840].
Definition n2q_840 : plan := StartupHSMach.HSM.rest 1 n2q_839.
Local Strategy expand [n2q_840].
Lemma n2pc840 : n2r_840 = CErr 4 (PHandoff HZ) n2st_840.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_840)). Qed.
Lemma n2ln840 : StartupHSMach.HSM.lin 1 n2q_839 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e840 : CK 2762 n2st_839 n2q_839 = CK 2761 n2st_840 n2q_840.
Proof. pose proof n2pc840 as H0. unfold n2r_840 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2761 2762 None n2st_839 n2q_839 n2st_840 hz2 n2ln840 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_839) with n2q_840 in H. exact H. Qed.
Definition n2r_841 : cres := CK 2761 n2st_840 (StartupHSMach.HSM.cutl HZ 1 n2q_840).
Local Strategy expand [n2r_841].
Definition n2st_841 : acs := StartupHSMach.HSM.hole_st n2r_841 n2st_840.
Local Strategy expand [n2st_841].
Definition n2q_841 : plan := StartupHSMach.HSM.rest 1 n2q_840.
Local Strategy expand [n2q_841].
Lemma n2pc841 : n2r_841 = CErr 4 (PHandoff HZ) n2st_841.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_841)). Qed.
Lemma n2ln841 : StartupHSMach.HSM.lin 1 n2q_840 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e841 : CK 2761 n2st_840 n2q_840 = CK 2760 n2st_841 n2q_841.
Proof. pose proof n2pc841 as H0. unfold n2r_841 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2760 2761 None n2st_840 n2q_840 n2st_841 hz2 n2ln841 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_840) with n2q_841 in H. exact H. Qed.
Definition n2r_842 : cres := CK 2760 n2st_841 (StartupHSMach.HSM.cutl HZ 1 n2q_841).
Local Strategy expand [n2r_842].
Definition n2st_842 : acs := StartupHSMach.HSM.hole_st n2r_842 n2st_841.
Local Strategy expand [n2st_842].
Definition n2q_842 : plan := StartupHSMach.HSM.rest 1 n2q_841.
Local Strategy expand [n2q_842].
Lemma n2pc842 : n2r_842 = CErr 4 (PHandoff HZ) n2st_842.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_842)). Qed.
Lemma n2ln842 : StartupHSMach.HSM.lin 1 n2q_841 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e842 : CK 2760 n2st_841 n2q_841 = CK 2759 n2st_842 n2q_842.
Proof. pose proof n2pc842 as H0. unfold n2r_842 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2759 2760 None n2st_841 n2q_841 n2st_842 hz2 n2ln842 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_841) with n2q_842 in H. exact H. Qed.
Definition n2r_844 : cres := CK 2759 n2st_842 (StartupHSMach.HSM.cutl HZ 2 n2q_842).
Local Strategy expand [n2r_844].
Definition n2st_844 : acs := StartupHSMach.HSM.hole_st n2r_844 n2st_842.
Local Strategy expand [n2st_844].
Definition n2q_844 : plan := StartupHSMach.HSM.rest 2 n2q_842.
Local Strategy expand [n2q_844].
Lemma n2pc844 : n2r_844 = CErr 4 (PHandoff HZ) n2st_844.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_844)). Qed.
Lemma n2ln844 : StartupHSMach.HSM.lin 2 n2q_842 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e844 : CK 2759 n2st_842 n2q_842 = CK 2757 n2st_844 n2q_844.
Proof. pose proof n2pc844 as H0. unfold n2r_844 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2757 2759 None n2st_842 n2q_842 n2st_844 hz2 n2ln844 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_842) with n2q_844 in H. exact H. Qed.
Definition n2r_845 : cres := CK 2757 n2st_844 (StartupHSMach.HSM.cutl HZ 1 n2q_844).
Local Strategy expand [n2r_845].
Definition n2st_845 : acs := StartupHSMach.HSM.hole_st n2r_845 n2st_844.
Local Strategy expand [n2st_845].
Definition n2q_845 : plan := StartupHSMach.HSM.rest 1 n2q_844.
Local Strategy expand [n2q_845].
Lemma n2pc845 : n2r_845 = CErr 4 (PHandoff HZ) n2st_845.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_845)). Qed.
Lemma n2ln845 : StartupHSMach.HSM.lin 1 n2q_844 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e845 : CK 2757 n2st_844 n2q_844 = CK 2756 n2st_845 n2q_845.
Proof. pose proof n2pc845 as H0. unfold n2r_845 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2756 2757 None n2st_844 n2q_844 n2st_845 hz2 n2ln845 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_844) with n2q_845 in H. exact H. Qed.
Definition n2r_847 : cres := CK 2756 n2st_845 (StartupHSMach.HSM.cutl HZ 2 n2q_845).
Local Strategy expand [n2r_847].
Definition n2st_847 : acs := StartupHSMach.HSM.hole_st n2r_847 n2st_845.
Local Strategy expand [n2st_847].
Definition n2q_847 : plan := StartupHSMach.HSM.rest 2 n2q_845.
Local Strategy expand [n2q_847].
Lemma n2pc847 : n2r_847 = CErr 4 (PHandoff HZ) n2st_847.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_847)). Qed.
Lemma n2ln847 : StartupHSMach.HSM.lin 2 n2q_845 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e847 : CK 2756 n2st_845 n2q_845 = CK 2754 n2st_847 n2q_847.
Proof. pose proof n2pc847 as H0. unfold n2r_847 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2754 2756 None n2st_845 n2q_845 n2st_847 hz2 n2ln847 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_845) with n2q_847 in H. exact H. Qed.
Definition n2r_848 : cres := CK 2754 n2st_847 (StartupHSMach.HSM.cutl HZ 1 n2q_847).
Local Strategy expand [n2r_848].
Definition n2st_848 : acs := StartupHSMach.HSM.hole_st n2r_848 n2st_847.
Local Strategy expand [n2st_848].
Definition n2q_848 : plan := StartupHSMach.HSM.rest 1 n2q_847.
Local Strategy expand [n2q_848].
Lemma n2pc848 : n2r_848 = CErr 4 (PHandoff HZ) n2st_848.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_848)). Qed.
Lemma n2ln848 : StartupHSMach.HSM.lin 1 n2q_847 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e848 : CK 2754 n2st_847 n2q_847 = CK 2753 n2st_848 n2q_848.
Proof. pose proof n2pc848 as H0. unfold n2r_848 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2753 2754 None n2st_847 n2q_847 n2st_848 hz2 n2ln848 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_847) with n2q_848 in H. exact H. Qed.
Definition n2r_849 : cres := CK 2753 n2st_848 (StartupHSMach.HSM.cutl HZ 1 n2q_848).
Local Strategy expand [n2r_849].
Definition n2st_849 : acs := StartupHSMach.HSM.hole_st n2r_849 n2st_848.
Local Strategy expand [n2st_849].
Definition n2q_849 : plan := StartupHSMach.HSM.rest 1 n2q_848.
Local Strategy expand [n2q_849].
Lemma n2pc849 : n2r_849 = CErr 4 (PHandoff HZ) n2st_849.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_849)). Qed.
Lemma n2ln849 : StartupHSMach.HSM.lin 1 n2q_848 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e849 : CK 2753 n2st_848 n2q_848 = CK 2752 n2st_849 n2q_849.
Proof. pose proof n2pc849 as H0. unfold n2r_849 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2752 2753 None n2st_848 n2q_848 n2st_849 hz2 n2ln849 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_848) with n2q_849 in H. exact H. Qed.
Definition n2r_851 : cres := CK 2752 n2st_849 (StartupHSMach.HSM.cutl HZ 2 n2q_849).
Local Strategy expand [n2r_851].
Definition n2st_851 : acs := StartupHSMach.HSM.hole_st n2r_851 n2st_849.
Local Strategy expand [n2st_851].
Definition n2q_851 : plan := StartupHSMach.HSM.rest 2 n2q_849.
Local Strategy expand [n2q_851].
Lemma n2pc851 : n2r_851 = CErr 4 (PHandoff HZ) n2st_851.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_851)). Qed.
Lemma n2ln851 : StartupHSMach.HSM.lin 2 n2q_849 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e851 : CK 2752 n2st_849 n2q_849 = CK 2750 n2st_851 n2q_851.
Proof. pose proof n2pc851 as H0. unfold n2r_851 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2750 2752 None n2st_849 n2q_849 n2st_851 hz2 n2ln851 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_849) with n2q_851 in H. exact H. Qed.
Definition n2r_853 : cres := CK 2750 n2st_851 (StartupHSMach.HSM.cutl HZ 2 n2q_851).
Local Strategy expand [n2r_853].
Definition n2st_853 : acs := StartupHSMach.HSM.hole_st n2r_853 n2st_851.
Local Strategy expand [n2st_853].
Definition n2q_853 : plan := StartupHSMach.HSM.rest 2 n2q_851.
Local Strategy expand [n2q_853].
Lemma n2pc853 : n2r_853 = CErr 4 (PHandoff HZ) n2st_853.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_853)). Qed.
Lemma n2ln853 : StartupHSMach.HSM.lin 2 n2q_851 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e853 : CK 2750 n2st_851 n2q_851 = CK 2748 n2st_853 n2q_853.
Proof. pose proof n2pc853 as H0. unfold n2r_853 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2748 2750 None n2st_851 n2q_851 n2st_853 hz2 n2ln853 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_851) with n2q_853 in H. exact H. Qed.
Definition n2r_854 : cres := CK 2748 n2st_853 (StartupHSMach.HSM.cutl HZ 1 n2q_853).
Local Strategy expand [n2r_854].
Definition n2st_854 : acs := StartupHSMach.HSM.hole_st n2r_854 n2st_853.
Local Strategy expand [n2st_854].
Definition n2q_854 : plan := StartupHSMach.HSM.rest 1 n2q_853.
Local Strategy expand [n2q_854].
Lemma n2pc854 : n2r_854 = CErr 4 (PHandoff HZ) n2st_854.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_854)). Qed.
Lemma n2ln854 : StartupHSMach.HSM.lin 1 n2q_853 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e854 : CK 2748 n2st_853 n2q_853 = CK 2747 n2st_854 n2q_854.
Proof. pose proof n2pc854 as H0. unfold n2r_854 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2747 2748 None n2st_853 n2q_853 n2st_854 hz2 n2ln854 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_853) with n2q_854 in H. exact H. Qed.
Definition n2r_855 : cres := CK 2747 n2st_854 (StartupHSMach.HSM.cutl HZ 1 n2q_854).
Local Strategy expand [n2r_855].
Definition n2st_855 : acs := StartupHSMach.HSM.hole_st n2r_855 n2st_854.
Local Strategy expand [n2st_855].
Definition n2q_855 : plan := StartupHSMach.HSM.rest 1 n2q_854.
Local Strategy expand [n2q_855].
Lemma n2pc855 : n2r_855 = CErr 4 (PHandoff HZ) n2st_855.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_855)). Qed.
Lemma n2ln855 : StartupHSMach.HSM.lin 1 n2q_854 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e855 : CK 2747 n2st_854 n2q_854 = CK 2746 n2st_855 n2q_855.
Proof. pose proof n2pc855 as H0. unfold n2r_855 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2746 2747 None n2st_854 n2q_854 n2st_855 hz2 n2ln855 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_854) with n2q_855 in H. exact H. Qed.
Definition n2r_856 : cres := CK 2746 n2st_855 (StartupHSMach.HSM.cutl HZ 1 n2q_855).
Local Strategy expand [n2r_856].
Definition n2st_856 : acs := StartupHSMach.HSM.hole_st n2r_856 n2st_855.
Local Strategy expand [n2st_856].
Definition n2q_856 : plan := StartupHSMach.HSM.rest 1 n2q_855.
Local Strategy expand [n2q_856].
Lemma n2pc856 : n2r_856 = CErr 4 (PHandoff HZ) n2st_856.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_856)). Qed.
Lemma n2ln856 : StartupHSMach.HSM.lin 1 n2q_855 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e856 : CK 2746 n2st_855 n2q_855 = CK 2745 n2st_856 n2q_856.
Proof. pose proof n2pc856 as H0. unfold n2r_856 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2745 2746 None n2st_855 n2q_855 n2st_856 hz2 n2ln856 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_855) with n2q_856 in H. exact H. Qed.
Definition n2r_857 : cres := CK 2745 n2st_856 (StartupHSMach.HSM.cutl HZ 1 n2q_856).
Local Strategy expand [n2r_857].
Definition n2st_857 : acs := StartupHSMach.HSM.hole_st n2r_857 n2st_856.
Local Strategy expand [n2st_857].
Definition n2q_857 : plan := StartupHSMach.HSM.rest 1 n2q_856.
Local Strategy expand [n2q_857].
Lemma n2pc857 : n2r_857 = CErr 4 (PHandoff HZ) n2st_857.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_857)). Qed.
Lemma n2ln857 : StartupHSMach.HSM.lin 1 n2q_856 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e857 : CK 2745 n2st_856 n2q_856 = CK 2744 n2st_857 n2q_857.
Proof. pose proof n2pc857 as H0. unfold n2r_857 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2744 2745 None n2st_856 n2q_856 n2st_857 hz2 n2ln857 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_856) with n2q_857 in H. exact H. Qed.
Definition n2r_858 : cres := CK 2744 n2st_857 (StartupHSMach.HSM.cutl HZ 1 n2q_857).
Local Strategy expand [n2r_858].
Definition n2st_858 : acs := StartupHSMach.HSM.hole_st n2r_858 n2st_857.
Local Strategy expand [n2st_858].
Definition n2q_858 : plan := StartupHSMach.HSM.rest 1 n2q_857.
Local Strategy expand [n2q_858].
Lemma n2pc858 : n2r_858 = CErr 4 (PHandoff HZ) n2st_858.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_858)). Qed.
Lemma n2ln858 : StartupHSMach.HSM.lin 1 n2q_857 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e858 : CK 2744 n2st_857 n2q_857 = CK 2743 n2st_858 n2q_858.
Proof. pose proof n2pc858 as H0. unfold n2r_858 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2743 2744 None n2st_857 n2q_857 n2st_858 hz2 n2ln858 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_857) with n2q_858 in H. exact H. Qed.
Definition n2r_860 : cres := CK 2743 n2st_858 (StartupHSMach.HSM.cutl HZ 2 n2q_858).
Local Strategy expand [n2r_860].
Definition n2st_860 : acs := StartupHSMach.HSM.hole_st n2r_860 n2st_858.
Local Strategy expand [n2st_860].
Definition n2q_860 : plan := StartupHSMach.HSM.rest 2 n2q_858.
Local Strategy expand [n2q_860].
Lemma n2pc860 : n2r_860 = CErr 4 (PHandoff HZ) n2st_860.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_860)). Qed.
Lemma n2ln860 : StartupHSMach.HSM.lin 2 n2q_858 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e860 : CK 2743 n2st_858 n2q_858 = CK 2741 n2st_860 n2q_860.
Proof. pose proof n2pc860 as H0. unfold n2r_860 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2741 2743 None n2st_858 n2q_858 n2st_860 hz2 n2ln860 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_858) with n2q_860 in H. exact H. Qed.
Definition n2r_861 : cres := CK 2741 n2st_860 (StartupHSMach.HSM.cutl HZ 1 n2q_860).
Local Strategy expand [n2r_861].
Definition n2st_861 : acs := StartupHSMach.HSM.hole_st n2r_861 n2st_860.
Local Strategy expand [n2st_861].
Definition n2q_861 : plan := StartupHSMach.HSM.rest 1 n2q_860.
Local Strategy expand [n2q_861].
Lemma n2pc861 : n2r_861 = CErr 4 (PHandoff HZ) n2st_861.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_861)). Qed.
Lemma n2ln861 : StartupHSMach.HSM.lin 1 n2q_860 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e861 : CK 2741 n2st_860 n2q_860 = CK 2740 n2st_861 n2q_861.
Proof. pose proof n2pc861 as H0. unfold n2r_861 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2740 2741 None n2st_860 n2q_860 n2st_861 hz2 n2ln861 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_860) with n2q_861 in H. exact H. Qed.
Definition n2r_862 : cres := CK 2740 n2st_861 (StartupHSMach.HSM.cutl HZ 1 n2q_861).
Local Strategy expand [n2r_862].
Definition n2st_862 : acs := StartupHSMach.HSM.hole_st n2r_862 n2st_861.
Local Strategy expand [n2st_862].
Definition n2q_862 : plan := StartupHSMach.HSM.rest 1 n2q_861.
Local Strategy expand [n2q_862].
Lemma n2pc862 : n2r_862 = CErr 4 (PHandoff HZ) n2st_862.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_862)). Qed.
Lemma n2ln862 : StartupHSMach.HSM.lin 1 n2q_861 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e862 : CK 2740 n2st_861 n2q_861 = CK 2739 n2st_862 n2q_862.
Proof. pose proof n2pc862 as H0. unfold n2r_862 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2739 2740 None n2st_861 n2q_861 n2st_862 hz2 n2ln862 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_861) with n2q_862 in H. exact H. Qed.
Definition n2r_863 : cres := CK 2739 n2st_862 (StartupHSMach.HSM.cutl HZ 1 n2q_862).
Local Strategy expand [n2r_863].
Definition n2st_863 : acs := StartupHSMach.HSM.hole_st n2r_863 n2st_862.
Local Strategy expand [n2st_863].
Definition n2q_863 : plan := StartupHSMach.HSM.rest 1 n2q_862.
Local Strategy expand [n2q_863].
Lemma n2pc863 : n2r_863 = CErr 4 (PHandoff HZ) n2st_863.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_863)). Qed.
Lemma n2ln863 : StartupHSMach.HSM.lin 1 n2q_862 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e863 : CK 2739 n2st_862 n2q_862 = CK 2738 n2st_863 n2q_863.
Proof. pose proof n2pc863 as H0. unfold n2r_863 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2738 2739 None n2st_862 n2q_862 n2st_863 hz2 n2ln863 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_862) with n2q_863 in H. exact H. Qed.
Definition n2r_864 : cres := CK 2738 n2st_863 (StartupHSMach.HSM.cutl HZ 1 n2q_863).
Local Strategy expand [n2r_864].
Definition n2st_864 : acs := StartupHSMach.HSM.hole_st n2r_864 n2st_863.
Local Strategy expand [n2st_864].
Definition n2q_864 : plan := StartupHSMach.HSM.rest 1 n2q_863.
Local Strategy expand [n2q_864].
Lemma n2pc864 : n2r_864 = CErr 4 (PHandoff HZ) n2st_864.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_864)). Qed.
Lemma n2ln864 : StartupHSMach.HSM.lin 1 n2q_863 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e864 : CK 2738 n2st_863 n2q_863 = CK 2737 n2st_864 n2q_864.
Proof. pose proof n2pc864 as H0. unfold n2r_864 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2737 2738 None n2st_863 n2q_863 n2st_864 hz2 n2ln864 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_863) with n2q_864 in H. exact H. Qed.
Definition n2r_865 : cres := CK 2737 n2st_864 (StartupHSMach.HSM.cutl HZ 1 n2q_864).
Local Strategy expand [n2r_865].
Definition n2st_865 : acs := StartupHSMach.HSM.hole_st n2r_865 n2st_864.
Local Strategy expand [n2st_865].
Definition n2q_865 : plan := StartupHSMach.HSM.rest 1 n2q_864.
Local Strategy expand [n2q_865].
Lemma n2pc865 : n2r_865 = CErr 4 (PHandoff HZ) n2st_865.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_865)). Qed.
Lemma n2ln865 : StartupHSMach.HSM.lin 1 n2q_864 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e865 : CK 2737 n2st_864 n2q_864 = CK 2736 n2st_865 n2q_865.
Proof. pose proof n2pc865 as H0. unfold n2r_865 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2736 2737 None n2st_864 n2q_864 n2st_865 hz2 n2ln865 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_864) with n2q_865 in H. exact H. Qed.
Definition n2r_866 : cres := CK 2736 n2st_865 (StartupHSMach.HSM.cutl HZ 1 n2q_865).
Local Strategy expand [n2r_866].
Definition n2st_866 : acs := StartupHSMach.HSM.hole_st n2r_866 n2st_865.
Local Strategy expand [n2st_866].
Definition n2q_866 : plan := StartupHSMach.HSM.rest 1 n2q_865.
Local Strategy expand [n2q_866].
Lemma n2pc866 : n2r_866 = CErr 4 (PHandoff HZ) n2st_866.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_866)). Qed.
Lemma n2ln866 : StartupHSMach.HSM.lin 1 n2q_865 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e866 : CK 2736 n2st_865 n2q_865 = CK 2735 n2st_866 n2q_866.
Proof. pose proof n2pc866 as H0. unfold n2r_866 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2735 2736 None n2st_865 n2q_865 n2st_866 hz2 n2ln866 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_865) with n2q_866 in H. exact H. Qed.
Definition n2r_867 : cres := CK 2735 n2st_866 (StartupHSMach.HSM.cutl HZ 1 n2q_866).
Local Strategy expand [n2r_867].
Definition n2st_867 : acs := StartupHSMach.HSM.hole_st n2r_867 n2st_866.
Local Strategy expand [n2st_867].
Definition n2q_867 : plan := StartupHSMach.HSM.rest 1 n2q_866.
Local Strategy expand [n2q_867].
Lemma n2pc867 : n2r_867 = CErr 4 (PHandoff HZ) n2st_867.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_867)). Qed.
Lemma n2ln867 : StartupHSMach.HSM.lin 1 n2q_866 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e867 : CK 2735 n2st_866 n2q_866 = CK 2734 n2st_867 n2q_867.
Proof. pose proof n2pc867 as H0. unfold n2r_867 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2734 2735 None n2st_866 n2q_866 n2st_867 hz2 n2ln867 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_866) with n2q_867 in H. exact H. Qed.
Definition n2r_868 : cres := CK 2734 n2st_867 (StartupHSMach.HSM.cutl HZ 1 n2q_867).
Local Strategy expand [n2r_868].
Definition n2st_868 : acs := StartupHSMach.HSM.hole_st n2r_868 n2st_867.
Local Strategy expand [n2st_868].
Definition n2q_868 : plan := StartupHSMach.HSM.rest 1 n2q_867.
Local Strategy expand [n2q_868].
Lemma n2pc868 : n2r_868 = CErr 4 (PHandoff HZ) n2st_868.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_868)). Qed.
Lemma n2ln868 : StartupHSMach.HSM.lin 1 n2q_867 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e868 : CK 2734 n2st_867 n2q_867 = CK 2733 n2st_868 n2q_868.
Proof. pose proof n2pc868 as H0. unfold n2r_868 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2733 2734 None n2st_867 n2q_867 n2st_868 hz2 n2ln868 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_867) with n2q_868 in H. exact H. Qed.
Definition n2r_869 : cres := CK 2733 n2st_868 (StartupHSMach.HSM.cutl HZ 1 n2q_868).
Local Strategy expand [n2r_869].
Definition n2st_869 : acs := StartupHSMach.HSM.hole_st n2r_869 n2st_868.
Local Strategy expand [n2st_869].
Definition n2q_869 : plan := StartupHSMach.HSM.rest 1 n2q_868.
Local Strategy expand [n2q_869].
Lemma n2pc869 : n2r_869 = CErr 4 (PHandoff HZ) n2st_869.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_869)). Qed.
Lemma n2ln869 : StartupHSMach.HSM.lin 1 n2q_868 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e869 : CK 2733 n2st_868 n2q_868 = CK 2732 n2st_869 n2q_869.
Proof. pose proof n2pc869 as H0. unfold n2r_869 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2732 2733 None n2st_868 n2q_868 n2st_869 hz2 n2ln869 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_868) with n2q_869 in H. exact H. Qed.
Definition n2r_870 : cres := CK 2732 n2st_869 (StartupHSMach.HSM.cutl HZ 1 n2q_869).
Local Strategy expand [n2r_870].
Definition n2st_870 : acs := StartupHSMach.HSM.hole_st n2r_870 n2st_869.
Local Strategy expand [n2st_870].
Definition n2q_870 : plan := StartupHSMach.HSM.rest 1 n2q_869.
Local Strategy expand [n2q_870].
Lemma n2pc870 : n2r_870 = CErr 4 (PHandoff HZ) n2st_870.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_870)). Qed.
Lemma n2ln870 : StartupHSMach.HSM.lin 1 n2q_869 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e870 : CK 2732 n2st_869 n2q_869 = CK 2731 n2st_870 n2q_870.
Proof. pose proof n2pc870 as H0. unfold n2r_870 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2731 2732 None n2st_869 n2q_869 n2st_870 hz2 n2ln870 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_869) with n2q_870 in H. exact H. Qed.
Definition n2r_871 : cres := CK 2731 n2st_870 (StartupHSMach.HSM.cutl HZ 1 n2q_870).
Local Strategy expand [n2r_871].
Definition n2st_871 : acs := StartupHSMach.HSM.hole_st n2r_871 n2st_870.
Local Strategy expand [n2st_871].
Definition n2q_871 : plan := StartupHSMach.HSM.rest 1 n2q_870.
Local Strategy expand [n2q_871].
Lemma n2pc871 : n2r_871 = CErr 4 (PHandoff HZ) n2st_871.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_871)). Qed.
Lemma n2ln871 : StartupHSMach.HSM.lin 1 n2q_870 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e871 : CK 2731 n2st_870 n2q_870 = CK 2730 n2st_871 n2q_871.
Proof. pose proof n2pc871 as H0. unfold n2r_871 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2730 2731 None n2st_870 n2q_870 n2st_871 hz2 n2ln871 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_870) with n2q_871 in H. exact H. Qed.
Definition n2r_872 : cres := CK 2730 n2st_871 (StartupHSMach.HSM.cutl HZ 1 n2q_871).
Local Strategy expand [n2r_872].
Definition n2st_872 : acs := StartupHSMach.HSM.hole_st n2r_872 n2st_871.
Local Strategy expand [n2st_872].
Definition n2q_872 : plan := StartupHSMach.HSM.rest 1 n2q_871.
Local Strategy expand [n2q_872].
Lemma n2pc872 : n2r_872 = CErr 4 (PHandoff HZ) n2st_872.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_872)). Qed.
Lemma n2ln872 : StartupHSMach.HSM.lin 1 n2q_871 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e872 : CK 2730 n2st_871 n2q_871 = CK 2729 n2st_872 n2q_872.
Proof. pose proof n2pc872 as H0. unfold n2r_872 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2729 2730 None n2st_871 n2q_871 n2st_872 hz2 n2ln872 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_871) with n2q_872 in H. exact H. Qed.
Definition n2r_873 : cres := CK 2729 n2st_872 (StartupHSMach.HSM.cutl HZ 1 n2q_872).
Local Strategy expand [n2r_873].
Definition n2st_873 : acs := StartupHSMach.HSM.hole_st n2r_873 n2st_872.
Local Strategy expand [n2st_873].
Definition n2q_873 : plan := StartupHSMach.HSM.rest 1 n2q_872.
Local Strategy expand [n2q_873].
Lemma n2pc873 : n2r_873 = CErr 4 (PHandoff HZ) n2st_873.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_873)). Qed.
Lemma n2ln873 : StartupHSMach.HSM.lin 1 n2q_872 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e873 : CK 2729 n2st_872 n2q_872 = CK 2728 n2st_873 n2q_873.
Proof. pose proof n2pc873 as H0. unfold n2r_873 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2728 2729 None n2st_872 n2q_872 n2st_873 hz2 n2ln873 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_872) with n2q_873 in H. exact H. Qed.
Definition n2r_874 : cres := CK 2728 n2st_873 (StartupHSMach.HSM.cutl HZ 1 n2q_873).
Local Strategy expand [n2r_874].
Definition n2st_874 : acs := StartupHSMach.HSM.hole_st n2r_874 n2st_873.
Local Strategy expand [n2st_874].
Definition n2q_874 : plan := StartupHSMach.HSM.rest 1 n2q_873.
Local Strategy expand [n2q_874].
Lemma n2pc874 : n2r_874 = CErr 4 (PHandoff HZ) n2st_874.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_874)). Qed.
Lemma n2ln874 : StartupHSMach.HSM.lin 1 n2q_873 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e874 : CK 2728 n2st_873 n2q_873 = CK 2727 n2st_874 n2q_874.
Proof. pose proof n2pc874 as H0. unfold n2r_874 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2727 2728 None n2st_873 n2q_873 n2st_874 hz2 n2ln874 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_873) with n2q_874 in H. exact H. Qed.
Definition n2r_875 : cres := CK 2727 n2st_874 (StartupHSMach.HSM.cutl HZ 1 n2q_874).
Local Strategy expand [n2r_875].
Definition n2st_875 : acs := StartupHSMach.HSM.hole_st n2r_875 n2st_874.
Local Strategy expand [n2st_875].
Definition n2q_875 : plan := StartupHSMach.HSM.rest 1 n2q_874.
Local Strategy expand [n2q_875].
Lemma n2pc875 : n2r_875 = CErr 4 (PHandoff HZ) n2st_875.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_875)). Qed.
Lemma n2ln875 : StartupHSMach.HSM.lin 1 n2q_874 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e875 : CK 2727 n2st_874 n2q_874 = CK 2726 n2st_875 n2q_875.
Proof. pose proof n2pc875 as H0. unfold n2r_875 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2726 2727 None n2st_874 n2q_874 n2st_875 hz2 n2ln875 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_874) with n2q_875 in H. exact H. Qed.
Definition n2r_876 : cres := CK 2726 n2st_875 (StartupHSMach.HSM.cutl HZ 1 n2q_875).
Local Strategy expand [n2r_876].
Definition n2st_876 : acs := StartupHSMach.HSM.hole_st n2r_876 n2st_875.
Local Strategy expand [n2st_876].
Definition n2q_876 : plan := StartupHSMach.HSM.rest 1 n2q_875.
Local Strategy expand [n2q_876].
Lemma n2pc876 : n2r_876 = CErr 4 (PHandoff HZ) n2st_876.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_876)). Qed.
Lemma n2ln876 : StartupHSMach.HSM.lin 1 n2q_875 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e876 : CK 2726 n2st_875 n2q_875 = CK 2725 n2st_876 n2q_876.
Proof. pose proof n2pc876 as H0. unfold n2r_876 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2725 2726 None n2st_875 n2q_875 n2st_876 hz2 n2ln876 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_875) with n2q_876 in H. exact H. Qed.
Definition n2r_878 : cres := CK 2725 n2st_876 (StartupHSMach.HSM.cutl HZ 2 n2q_876).
Local Strategy expand [n2r_878].
Definition n2st_878 : acs := StartupHSMach.HSM.hole_st n2r_878 n2st_876.
Local Strategy expand [n2st_878].
Definition n2q_878 : plan := StartupHSMach.HSM.rest 2 n2q_876.
Local Strategy expand [n2q_878].
Lemma n2pc878 : n2r_878 = CErr 4 (PHandoff HZ) n2st_878.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_878)). Qed.
Lemma n2ln878 : StartupHSMach.HSM.lin 2 n2q_876 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e878 : CK 2725 n2st_876 n2q_876 = CK 2723 n2st_878 n2q_878.
Proof. pose proof n2pc878 as H0. unfold n2r_878 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2723 2725 None n2st_876 n2q_876 n2st_878 hz2 n2ln878 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_876) with n2q_878 in H. exact H. Qed.
Definition n2r_879 : cres := CK 2723 n2st_878 (StartupHSMach.HSM.cutl HZ 1 n2q_878).
Local Strategy expand [n2r_879].
Definition n2st_879 : acs := StartupHSMach.HSM.hole_st n2r_879 n2st_878.
Local Strategy expand [n2st_879].
Definition n2q_879 : plan := StartupHSMach.HSM.rest 1 n2q_878.
Local Strategy expand [n2q_879].
Lemma n2pc879 : n2r_879 = CErr 4 (PHandoff HZ) n2st_879.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_879)). Qed.
Lemma n2ln879 : StartupHSMach.HSM.lin 1 n2q_878 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e879 : CK 2723 n2st_878 n2q_878 = CK 2722 n2st_879 n2q_879.
Proof. pose proof n2pc879 as H0. unfold n2r_879 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2722 2723 None n2st_878 n2q_878 n2st_879 hz2 n2ln879 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_878) with n2q_879 in H. exact H. Qed.
Definition n2r_880 : cres := CK 2722 n2st_879 (StartupHSMach.HSM.cutl HZ 1 n2q_879).
Local Strategy expand [n2r_880].
Definition n2st_880 : acs := StartupHSMach.HSM.hole_st n2r_880 n2st_879.
Local Strategy expand [n2st_880].
Definition n2q_880 : plan := StartupHSMach.HSM.rest 1 n2q_879.
Local Strategy expand [n2q_880].
Lemma n2pc880 : n2r_880 = CErr 4 (PHandoff HZ) n2st_880.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_880)). Qed.
Lemma n2ln880 : StartupHSMach.HSM.lin 1 n2q_879 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e880 : CK 2722 n2st_879 n2q_879 = CK 2721 n2st_880 n2q_880.
Proof. pose proof n2pc880 as H0. unfold n2r_880 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2721 2722 None n2st_879 n2q_879 n2st_880 hz2 n2ln880 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_879) with n2q_880 in H. exact H. Qed.
Definition n2r_881 : cres := CK 2721 n2st_880 (StartupHSMach.HSM.cutl HZ 1 n2q_880).
Local Strategy expand [n2r_881].
Definition n2st_881 : acs := StartupHSMach.HSM.hole_st n2r_881 n2st_880.
Local Strategy expand [n2st_881].
Definition n2q_881 : plan := StartupHSMach.HSM.rest 1 n2q_880.
Local Strategy expand [n2q_881].
Lemma n2pc881 : n2r_881 = CErr 4 (PHandoff HZ) n2st_881.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_881)). Qed.
Lemma n2ln881 : StartupHSMach.HSM.lin 1 n2q_880 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e881 : CK 2721 n2st_880 n2q_880 = CK 2720 n2st_881 n2q_881.
Proof. pose proof n2pc881 as H0. unfold n2r_881 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2720 2721 None n2st_880 n2q_880 n2st_881 hz2 n2ln881 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_880) with n2q_881 in H. exact H. Qed.
Definition n2r_882 : cres := CK 2720 n2st_881 (StartupHSMach.HSM.cutl HZ 1 n2q_881).
Local Strategy expand [n2r_882].
Definition n2st_882 : acs := StartupHSMach.HSM.hole_st n2r_882 n2st_881.
Local Strategy expand [n2st_882].
Definition n2q_882 : plan := StartupHSMach.HSM.rest 1 n2q_881.
Local Strategy expand [n2q_882].
Lemma n2pc882 : n2r_882 = CErr 4 (PHandoff HZ) n2st_882.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_882)). Qed.
Lemma n2ln882 : StartupHSMach.HSM.lin 1 n2q_881 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e882 : CK 2720 n2st_881 n2q_881 = CK 2719 n2st_882 n2q_882.
Proof. pose proof n2pc882 as H0. unfold n2r_882 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2719 2720 None n2st_881 n2q_881 n2st_882 hz2 n2ln882 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_881) with n2q_882 in H. exact H. Qed.
Definition n2r_883 : cres := CK 2719 n2st_882 (StartupHSMach.HSM.cutl HZ 1 n2q_882).
Local Strategy expand [n2r_883].
Definition n2st_883 : acs := StartupHSMach.HSM.hole_st n2r_883 n2st_882.
Local Strategy expand [n2st_883].
Definition n2q_883 : plan := StartupHSMach.HSM.rest 1 n2q_882.
Local Strategy expand [n2q_883].
Lemma n2pc883 : n2r_883 = CErr 4 (PHandoff HZ) n2st_883.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_883)). Qed.
Lemma n2ln883 : StartupHSMach.HSM.lin 1 n2q_882 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e883 : CK 2719 n2st_882 n2q_882 = CK 2718 n2st_883 n2q_883.
Proof. pose proof n2pc883 as H0. unfold n2r_883 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2718 2719 None n2st_882 n2q_882 n2st_883 hz2 n2ln883 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_882) with n2q_883 in H. exact H. Qed.
Definition n2r_884 : cres := CK 2718 n2st_883 (StartupHSMach.HSM.cutl HZ 1 n2q_883).
Local Strategy expand [n2r_884].
Definition n2st_884 : acs := StartupHSMach.HSM.hole_st n2r_884 n2st_883.
Local Strategy expand [n2st_884].
Definition n2q_884 : plan := StartupHSMach.HSM.rest 1 n2q_883.
Local Strategy expand [n2q_884].
Lemma n2pc884 : n2r_884 = CErr 4 (PHandoff HZ) n2st_884.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_884)). Qed.
Lemma n2ln884 : StartupHSMach.HSM.lin 1 n2q_883 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e884 : CK 2718 n2st_883 n2q_883 = CK 2717 n2st_884 n2q_884.
Proof. pose proof n2pc884 as H0. unfold n2r_884 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2717 2718 None n2st_883 n2q_883 n2st_884 hz2 n2ln884 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_883) with n2q_884 in H. exact H. Qed.
Definition n2r_885 : cres := CK 2717 n2st_884 (StartupHSMach.HSM.cutl HZ 1 n2q_884).
Local Strategy expand [n2r_885].
Definition n2st_885 : acs := StartupHSMach.HSM.hole_st n2r_885 n2st_884.
Local Strategy expand [n2st_885].
Definition n2q_885 : plan := StartupHSMach.HSM.rest 1 n2q_884.
Local Strategy expand [n2q_885].
Lemma n2pc885 : n2r_885 = CErr 4 (PHandoff HZ) n2st_885.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_885)). Qed.
Lemma n2ln885 : StartupHSMach.HSM.lin 1 n2q_884 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e885 : CK 2717 n2st_884 n2q_884 = CK 2716 n2st_885 n2q_885.
Proof. pose proof n2pc885 as H0. unfold n2r_885 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2716 2717 None n2st_884 n2q_884 n2st_885 hz2 n2ln885 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_884) with n2q_885 in H. exact H. Qed.
Definition n2r_886 : cres := CK 2716 n2st_885 (StartupHSMach.HSM.cutl HZ 1 n2q_885).
Local Strategy expand [n2r_886].
Definition n2st_886 : acs := StartupHSMach.HSM.hole_st n2r_886 n2st_885.
Local Strategy expand [n2st_886].
Definition n2q_886 : plan := StartupHSMach.HSM.rest 1 n2q_885.
Local Strategy expand [n2q_886].
Lemma n2pc886 : n2r_886 = CErr 4 (PHandoff HZ) n2st_886.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_886)). Qed.
Lemma n2ln886 : StartupHSMach.HSM.lin 1 n2q_885 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e886 : CK 2716 n2st_885 n2q_885 = CK 2715 n2st_886 n2q_886.
Proof. pose proof n2pc886 as H0. unfold n2r_886 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2715 2716 None n2st_885 n2q_885 n2st_886 hz2 n2ln886 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_885) with n2q_886 in H. exact H. Qed.
Definition n2r_887 : cres := CK 2715 n2st_886 (StartupHSMach.HSM.cutl HZ 1 n2q_886).
Local Strategy expand [n2r_887].
Definition n2st_887 : acs := StartupHSMach.HSM.hole_st n2r_887 n2st_886.
Local Strategy expand [n2st_887].
Definition n2q_887 : plan := StartupHSMach.HSM.rest 1 n2q_886.
Local Strategy expand [n2q_887].
Lemma n2pc887 : n2r_887 = CErr 4 (PHandoff HZ) n2st_887.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_887)). Qed.
Lemma n2ln887 : StartupHSMach.HSM.lin 1 n2q_886 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e887 : CK 2715 n2st_886 n2q_886 = CK 2714 n2st_887 n2q_887.
Proof. pose proof n2pc887 as H0. unfold n2r_887 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2714 2715 None n2st_886 n2q_886 n2st_887 hz2 n2ln887 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_886) with n2q_887 in H. exact H. Qed.
Definition n2r_888 : cres := CK 2714 n2st_887 (StartupHSMach.HSM.cutl HZ 1 n2q_887).
Local Strategy expand [n2r_888].
Definition n2st_888 : acs := StartupHSMach.HSM.hole_st n2r_888 n2st_887.
Local Strategy expand [n2st_888].
Definition n2q_888 : plan := StartupHSMach.HSM.rest 1 n2q_887.
Local Strategy expand [n2q_888].
Lemma n2pc888 : n2r_888 = CErr 4 (PHandoff HZ) n2st_888.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_888)). Qed.
Lemma n2ln888 : StartupHSMach.HSM.lin 1 n2q_887 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e888 : CK 2714 n2st_887 n2q_887 = CK 2713 n2st_888 n2q_888.
Proof. pose proof n2pc888 as H0. unfold n2r_888 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2713 2714 None n2st_887 n2q_887 n2st_888 hz2 n2ln888 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_887) with n2q_888 in H. exact H. Qed.
Definition n2r_889 : cres := CK 2713 n2st_888 (StartupHSMach.HSM.cutl HZ 1 n2q_888).
Local Strategy expand [n2r_889].
Definition n2st_889 : acs := StartupHSMach.HSM.hole_st n2r_889 n2st_888.
Local Strategy expand [n2st_889].
Definition n2q_889 : plan := StartupHSMach.HSM.rest 1 n2q_888.
Local Strategy expand [n2q_889].
Lemma n2pc889 : n2r_889 = CErr 4 (PHandoff HZ) n2st_889.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_889)). Qed.
Lemma n2ln889 : StartupHSMach.HSM.lin 1 n2q_888 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e889 : CK 2713 n2st_888 n2q_888 = CK 2712 n2st_889 n2q_889.
Proof. pose proof n2pc889 as H0. unfold n2r_889 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2712 2713 None n2st_888 n2q_888 n2st_889 hz2 n2ln889 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_888) with n2q_889 in H. exact H. Qed.
Definition n2r_890 : cres := CK 2712 n2st_889 (StartupHSMach.HSM.cutl HZ 1 n2q_889).
Local Strategy expand [n2r_890].
Definition n2st_890 : acs := StartupHSMach.HSM.hole_st n2r_890 n2st_889.
Local Strategy expand [n2st_890].
Definition n2q_890 : plan := StartupHSMach.HSM.rest 1 n2q_889.
Local Strategy expand [n2q_890].
Lemma n2pc890 : n2r_890 = CErr 4 (PHandoff HZ) n2st_890.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_890)). Qed.
Lemma n2ln890 : StartupHSMach.HSM.lin 1 n2q_889 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e890 : CK 2712 n2st_889 n2q_889 = CK 2711 n2st_890 n2q_890.
Proof. pose proof n2pc890 as H0. unfold n2r_890 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2711 2712 None n2st_889 n2q_889 n2st_890 hz2 n2ln890 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_889) with n2q_890 in H. exact H. Qed.
Definition n2r_891 : cres := CK 2711 n2st_890 (StartupHSMach.HSM.cutl HZ 1 n2q_890).
Local Strategy expand [n2r_891].
Definition n2st_891 : acs := StartupHSMach.HSM.hole_st n2r_891 n2st_890.
Local Strategy expand [n2st_891].
Definition n2q_891 : plan := StartupHSMach.HSM.rest 1 n2q_890.
Local Strategy expand [n2q_891].
Lemma n2pc891 : n2r_891 = CErr 4 (PHandoff HZ) n2st_891.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_891)). Qed.
Lemma n2ln891 : StartupHSMach.HSM.lin 1 n2q_890 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e891 : CK 2711 n2st_890 n2q_890 = CK 2710 n2st_891 n2q_891.
Proof. pose proof n2pc891 as H0. unfold n2r_891 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2710 2711 None n2st_890 n2q_890 n2st_891 hz2 n2ln891 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_890) with n2q_891 in H. exact H. Qed.
Definition n2r_892 : cres := CK 2710 n2st_891 (StartupHSMach.HSM.cutl HZ 1 n2q_891).
Local Strategy expand [n2r_892].
Definition n2st_892 : acs := StartupHSMach.HSM.hole_st n2r_892 n2st_891.
Local Strategy expand [n2st_892].
Definition n2q_892 : plan := StartupHSMach.HSM.rest 1 n2q_891.
Local Strategy expand [n2q_892].
Lemma n2pc892 : n2r_892 = CErr 4 (PHandoff HZ) n2st_892.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_892)). Qed.
Lemma n2ln892 : StartupHSMach.HSM.lin 1 n2q_891 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e892 : CK 2710 n2st_891 n2q_891 = CK 2709 n2st_892 n2q_892.
Proof. pose proof n2pc892 as H0. unfold n2r_892 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2709 2710 None n2st_891 n2q_891 n2st_892 hz2 n2ln892 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_891) with n2q_892 in H. exact H. Qed.
Definition n2r_893 : cres := CK 2709 n2st_892 (StartupHSMach.HSM.cutl HZ 1 n2q_892).
Local Strategy expand [n2r_893].
Definition n2st_893 : acs := StartupHSMach.HSM.hole_st n2r_893 n2st_892.
Local Strategy expand [n2st_893].
Definition n2q_893 : plan := StartupHSMach.HSM.rest 1 n2q_892.
Local Strategy expand [n2q_893].
Lemma n2pc893 : n2r_893 = CErr 4 (PHandoff HZ) n2st_893.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_893)). Qed.
Lemma n2ln893 : StartupHSMach.HSM.lin 1 n2q_892 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e893 : CK 2709 n2st_892 n2q_892 = CK 2708 n2st_893 n2q_893.
Proof. pose proof n2pc893 as H0. unfold n2r_893 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2708 2709 None n2st_892 n2q_892 n2st_893 hz2 n2ln893 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_892) with n2q_893 in H. exact H. Qed.
Definition n2r_894 : cres := CK 2708 n2st_893 (StartupHSMach.HSM.cutl HZ 1 n2q_893).
Local Strategy expand [n2r_894].
Definition n2st_894 : acs := StartupHSMach.HSM.hole_st n2r_894 n2st_893.
Local Strategy expand [n2st_894].
Definition n2q_894 : plan := StartupHSMach.HSM.rest 1 n2q_893.
Local Strategy expand [n2q_894].
Lemma n2pc894 : n2r_894 = CErr 4 (PHandoff HZ) n2st_894.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_894)). Qed.
Lemma n2ln894 : StartupHSMach.HSM.lin 1 n2q_893 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e894 : CK 2708 n2st_893 n2q_893 = CK 2707 n2st_894 n2q_894.
Proof. pose proof n2pc894 as H0. unfold n2r_894 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2707 2708 None n2st_893 n2q_893 n2st_894 hz2 n2ln894 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_893) with n2q_894 in H. exact H. Qed.
Definition n2r_895 : cres := CK 2707 n2st_894 (StartupHSMach.HSM.cutl HZ 1 n2q_894).
Local Strategy expand [n2r_895].
Definition n2st_895 : acs := StartupHSMach.HSM.hole_st n2r_895 n2st_894.
Local Strategy expand [n2st_895].
Definition n2q_895 : plan := StartupHSMach.HSM.rest 1 n2q_894.
Local Strategy expand [n2q_895].
Lemma n2pc895 : n2r_895 = CErr 4 (PHandoff HZ) n2st_895.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_895)). Qed.
Lemma n2ln895 : StartupHSMach.HSM.lin 1 n2q_894 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e895 : CK 2707 n2st_894 n2q_894 = CK 2706 n2st_895 n2q_895.
Proof. pose proof n2pc895 as H0. unfold n2r_895 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2706 2707 None n2st_894 n2q_894 n2st_895 hz2 n2ln895 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_894) with n2q_895 in H. exact H. Qed.
Definition n2r_896 : cres := CK 2706 n2st_895 (StartupHSMach.HSM.cutl HZ 1 n2q_895).
Local Strategy expand [n2r_896].
Definition n2st_896 : acs := StartupHSMach.HSM.hole_st n2r_896 n2st_895.
Local Strategy expand [n2st_896].
Definition n2q_896 : plan := StartupHSMach.HSM.rest 1 n2q_895.
Local Strategy expand [n2q_896].
Lemma n2pc896 : n2r_896 = CErr 4 (PHandoff HZ) n2st_896.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_896)). Qed.
Lemma n2ln896 : StartupHSMach.HSM.lin 1 n2q_895 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e896 : CK 2706 n2st_895 n2q_895 = CK 2705 n2st_896 n2q_896.
Proof. pose proof n2pc896 as H0. unfold n2r_896 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2705 2706 None n2st_895 n2q_895 n2st_896 hz2 n2ln896 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_895) with n2q_896 in H. exact H. Qed.
Definition n2r_897 : cres := CK 2705 n2st_896 (StartupHSMach.HSM.cutl HZ 1 n2q_896).
Local Strategy expand [n2r_897].
Definition n2st_897 : acs := StartupHSMach.HSM.hole_st n2r_897 n2st_896.
Local Strategy expand [n2st_897].
Definition n2q_897 : plan := StartupHSMach.HSM.rest 1 n2q_896.
Local Strategy expand [n2q_897].
Lemma n2pc897 : n2r_897 = CErr 4 (PHandoff HZ) n2st_897.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_897)). Qed.
Lemma n2ln897 : StartupHSMach.HSM.lin 1 n2q_896 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e897 : CK 2705 n2st_896 n2q_896 = CK 2704 n2st_897 n2q_897.
Proof. pose proof n2pc897 as H0. unfold n2r_897 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2704 2705 None n2st_896 n2q_896 n2st_897 hz2 n2ln897 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_896) with n2q_897 in H. exact H. Qed.
Definition n2r_898 : cres := CK 2704 n2st_897 (StartupHSMach.HSM.cutl HZ 1 n2q_897).
Local Strategy expand [n2r_898].
Definition n2st_898 : acs := StartupHSMach.HSM.hole_st n2r_898 n2st_897.
Local Strategy expand [n2st_898].
Definition n2q_898 : plan := StartupHSMach.HSM.rest 1 n2q_897.
Local Strategy expand [n2q_898].
Lemma n2pc898 : n2r_898 = CErr 4 (PHandoff HZ) n2st_898.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_898)). Qed.
Lemma n2ln898 : StartupHSMach.HSM.lin 1 n2q_897 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e898 : CK 2704 n2st_897 n2q_897 = CK 2703 n2st_898 n2q_898.
Proof. pose proof n2pc898 as H0. unfold n2r_898 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2703 2704 None n2st_897 n2q_897 n2st_898 hz2 n2ln898 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_897) with n2q_898 in H. exact H. Qed.
Definition n2r_899 : cres := CK 2703 n2st_898 (StartupHSMach.HSM.cutl HZ 1 n2q_898).
Local Strategy expand [n2r_899].
Definition n2st_899 : acs := StartupHSMach.HSM.hole_st n2r_899 n2st_898.
Local Strategy expand [n2st_899].
Definition n2q_899 : plan := StartupHSMach.HSM.rest 1 n2q_898.
Local Strategy expand [n2q_899].
Lemma n2pc899 : n2r_899 = CErr 4 (PHandoff HZ) n2st_899.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_899)). Qed.
Lemma n2ln899 : StartupHSMach.HSM.lin 1 n2q_898 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e899 : CK 2703 n2st_898 n2q_898 = CK 2702 n2st_899 n2q_899.
Proof. pose proof n2pc899 as H0. unfold n2r_899 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2702 2703 None n2st_898 n2q_898 n2st_899 hz2 n2ln899 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_898) with n2q_899 in H. exact H. Qed.
Definition n2r_900 : cres := CK 2702 n2st_899 (StartupHSMach.HSM.cutl HZ 1 n2q_899).
Local Strategy expand [n2r_900].
Definition n2st_900 : acs := StartupHSMach.HSM.hole_st n2r_900 n2st_899.
Local Strategy expand [n2st_900].
Definition n2q_900 : plan := StartupHSMach.HSM.rest 1 n2q_899.
Local Strategy expand [n2q_900].
Lemma n2pc900 : n2r_900 = CErr 4 (PHandoff HZ) n2st_900.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_900)). Qed.
Lemma n2ln900 : StartupHSMach.HSM.lin 1 n2q_899 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e900 : CK 2702 n2st_899 n2q_899 = CK 2701 n2st_900 n2q_900.
Proof. pose proof n2pc900 as H0. unfold n2r_900 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2701 2702 None n2st_899 n2q_899 n2st_900 hz2 n2ln900 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_899) with n2q_900 in H. exact H. Qed.
Definition n2r_901 : cres := CK 2701 n2st_900 (StartupHSMach.HSM.cutl HZ 1 n2q_900).
Local Strategy expand [n2r_901].
Definition n2st_901 : acs := StartupHSMach.HSM.hole_st n2r_901 n2st_900.
Local Strategy expand [n2st_901].
Definition n2q_901 : plan := StartupHSMach.HSM.rest 1 n2q_900.
Local Strategy expand [n2q_901].
Lemma n2pc901 : n2r_901 = CErr 4 (PHandoff HZ) n2st_901.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_901)). Qed.
Lemma n2ln901 : StartupHSMach.HSM.lin 1 n2q_900 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e901 : CK 2701 n2st_900 n2q_900 = CK 2700 n2st_901 n2q_901.
Proof. pose proof n2pc901 as H0. unfold n2r_901 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2700 2701 None n2st_900 n2q_900 n2st_901 hz2 n2ln901 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_900) with n2q_901 in H. exact H. Qed.
Definition n2r_902 : cres := CK 2700 n2st_901 (StartupHSMach.HSM.cutl HZ 1 n2q_901).
Local Strategy expand [n2r_902].
Definition n2st_902 : acs := StartupHSMach.HSM.hole_st n2r_902 n2st_901.
Local Strategy expand [n2st_902].
Definition n2q_902 : plan := StartupHSMach.HSM.rest 1 n2q_901.
Local Strategy expand [n2q_902].
Lemma n2pc902 : n2r_902 = CErr 4 (PHandoff HZ) n2st_902.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_902)). Qed.
Lemma n2ln902 : StartupHSMach.HSM.lin 1 n2q_901 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e902 : CK 2700 n2st_901 n2q_901 = CK 2699 n2st_902 n2q_902.
Proof. pose proof n2pc902 as H0. unfold n2r_902 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2699 2700 None n2st_901 n2q_901 n2st_902 hz2 n2ln902 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_901) with n2q_902 in H. exact H. Qed.
Definition n2r_903 : cres := CK 2699 n2st_902 (StartupHSMach.HSM.cutl HZ 1 n2q_902).
Local Strategy expand [n2r_903].
Definition n2st_903 : acs := StartupHSMach.HSM.hole_st n2r_903 n2st_902.
Local Strategy expand [n2st_903].
Definition n2q_903 : plan := StartupHSMach.HSM.rest 1 n2q_902.
Local Strategy expand [n2q_903].
Lemma n2pc903 : n2r_903 = CErr 4 (PHandoff HZ) n2st_903.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_903)). Qed.
Lemma n2ln903 : StartupHSMach.HSM.lin 1 n2q_902 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e903 : CK 2699 n2st_902 n2q_902 = CK 2698 n2st_903 n2q_903.
Proof. pose proof n2pc903 as H0. unfold n2r_903 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2698 2699 None n2st_902 n2q_902 n2st_903 hz2 n2ln903 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_902) with n2q_903 in H. exact H. Qed.
Definition n2r_904 : cres := CK 2698 n2st_903 (StartupHSMach.HSM.cutl HZ 1 n2q_903).
Local Strategy expand [n2r_904].
Definition n2st_904 : acs := StartupHSMach.HSM.hole_st n2r_904 n2st_903.
Local Strategy expand [n2st_904].
Definition n2q_904 : plan := StartupHSMach.HSM.rest 1 n2q_903.
Local Strategy expand [n2q_904].
Lemma n2pc904 : n2r_904 = CErr 4 (PHandoff HZ) n2st_904.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_904)). Qed.
Lemma n2ln904 : StartupHSMach.HSM.lin 1 n2q_903 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e904 : CK 2698 n2st_903 n2q_903 = CK 2697 n2st_904 n2q_904.
Proof. pose proof n2pc904 as H0. unfold n2r_904 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2697 2698 None n2st_903 n2q_903 n2st_904 hz2 n2ln904 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_903) with n2q_904 in H. exact H. Qed.
Definition n2r_905 : cres := CK 2697 n2st_904 (StartupHSMach.HSM.cutl HZ 1 n2q_904).
Local Strategy expand [n2r_905].
Definition n2st_905 : acs := StartupHSMach.HSM.hole_st n2r_905 n2st_904.
Local Strategy expand [n2st_905].
Definition n2q_905 : plan := StartupHSMach.HSM.rest 1 n2q_904.
Local Strategy expand [n2q_905].
Lemma n2pc905 : n2r_905 = CErr 4 (PHandoff HZ) n2st_905.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_905)). Qed.
Lemma n2ln905 : StartupHSMach.HSM.lin 1 n2q_904 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e905 : CK 2697 n2st_904 n2q_904 = CK 2696 n2st_905 n2q_905.
Proof. pose proof n2pc905 as H0. unfold n2r_905 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2696 2697 None n2st_904 n2q_904 n2st_905 hz2 n2ln905 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_904) with n2q_905 in H. exact H. Qed.
Definition n2r_906 : cres := CK 2696 n2st_905 (StartupHSMach.HSM.cutl HZ 1 n2q_905).
Local Strategy expand [n2r_906].
Definition n2st_906 : acs := StartupHSMach.HSM.hole_st n2r_906 n2st_905.
Local Strategy expand [n2st_906].
Definition n2q_906 : plan := StartupHSMach.HSM.rest 1 n2q_905.
Local Strategy expand [n2q_906].
Lemma n2pc906 : n2r_906 = CErr 4 (PHandoff HZ) n2st_906.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_906)). Qed.
Lemma n2ln906 : StartupHSMach.HSM.lin 1 n2q_905 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e906 : CK 2696 n2st_905 n2q_905 = CK 2695 n2st_906 n2q_906.
Proof. pose proof n2pc906 as H0. unfold n2r_906 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2695 2696 None n2st_905 n2q_905 n2st_906 hz2 n2ln906 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_905) with n2q_906 in H. exact H. Qed.
Definition n2r_907 : cres := CK 2695 n2st_906 (StartupHSMach.HSM.cutl HZ 1 n2q_906).
Local Strategy expand [n2r_907].
Definition n2st_907 : acs := StartupHSMach.HSM.hole_st n2r_907 n2st_906.
Local Strategy expand [n2st_907].
Definition n2q_907 : plan := StartupHSMach.HSM.rest 1 n2q_906.
Local Strategy expand [n2q_907].
Lemma n2pc907 : n2r_907 = CErr 4 (PHandoff HZ) n2st_907.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_907)). Qed.
Lemma n2ln907 : StartupHSMach.HSM.lin 1 n2q_906 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e907 : CK 2695 n2st_906 n2q_906 = CK 2694 n2st_907 n2q_907.
Proof. pose proof n2pc907 as H0. unfold n2r_907 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2694 2695 None n2st_906 n2q_906 n2st_907 hz2 n2ln907 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_906) with n2q_907 in H. exact H. Qed.
Definition n2r_908 : cres := CK 2694 n2st_907 (StartupHSMach.HSM.cutl HZ 1 n2q_907).
Local Strategy expand [n2r_908].
Definition n2st_908 : acs := StartupHSMach.HSM.hole_st n2r_908 n2st_907.
Local Strategy expand [n2st_908].
Definition n2q_908 : plan := StartupHSMach.HSM.rest 1 n2q_907.
Local Strategy expand [n2q_908].
Lemma n2pc908 : n2r_908 = CErr 4 (PHandoff HZ) n2st_908.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_908)). Qed.
Lemma n2ln908 : StartupHSMach.HSM.lin 1 n2q_907 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e908 : CK 2694 n2st_907 n2q_907 = CK 2693 n2st_908 n2q_908.
Proof. pose proof n2pc908 as H0. unfold n2r_908 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2693 2694 None n2st_907 n2q_907 n2st_908 hz2 n2ln908 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_907) with n2q_908 in H. exact H. Qed.
Definition n2r_909 : cres := CK 2693 n2st_908 (StartupHSMach.HSM.cutl HZ 1 n2q_908).
Local Strategy expand [n2r_909].
Definition n2st_909 : acs := StartupHSMach.HSM.hole_st n2r_909 n2st_908.
Local Strategy expand [n2st_909].
Definition n2q_909 : plan := StartupHSMach.HSM.rest 1 n2q_908.
Local Strategy expand [n2q_909].
Lemma n2pc909 : n2r_909 = CErr 4 (PHandoff HZ) n2st_909.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_909)). Qed.
Lemma n2ln909 : StartupHSMach.HSM.lin 1 n2q_908 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e909 : CK 2693 n2st_908 n2q_908 = CK 2692 n2st_909 n2q_909.
Proof. pose proof n2pc909 as H0. unfold n2r_909 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2692 2693 None n2st_908 n2q_908 n2st_909 hz2 n2ln909 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_908) with n2q_909 in H. exact H. Qed.
Definition n2r_910 : cres := CK 2692 n2st_909 (StartupHSMach.HSM.cutl HZ 1 n2q_909).
Local Strategy expand [n2r_910].
Definition n2st_910 : acs := StartupHSMach.HSM.hole_st n2r_910 n2st_909.
Local Strategy expand [n2st_910].
Definition n2q_910 : plan := StartupHSMach.HSM.rest 1 n2q_909.
Local Strategy expand [n2q_910].
Lemma n2pc910 : n2r_910 = CErr 4 (PHandoff HZ) n2st_910.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_910)). Qed.
Lemma n2ln910 : StartupHSMach.HSM.lin 1 n2q_909 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e910 : CK 2692 n2st_909 n2q_909 = CK 2691 n2st_910 n2q_910.
Proof. pose proof n2pc910 as H0. unfold n2r_910 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2691 2692 None n2st_909 n2q_909 n2st_910 hz2 n2ln910 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_909) with n2q_910 in H. exact H. Qed.
Definition n2r_911 : cres := CK 2691 n2st_910 (StartupHSMach.HSM.cutl HZ 1 n2q_910).
Local Strategy expand [n2r_911].
Definition n2st_911 : acs := StartupHSMach.HSM.hole_st n2r_911 n2st_910.
Local Strategy expand [n2st_911].
Definition n2q_911 : plan := StartupHSMach.HSM.rest 1 n2q_910.
Local Strategy expand [n2q_911].
Lemma n2pc911 : n2r_911 = CErr 4 (PHandoff HZ) n2st_911.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_911)). Qed.
Lemma n2ln911 : StartupHSMach.HSM.lin 1 n2q_910 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e911 : CK 2691 n2st_910 n2q_910 = CK 2690 n2st_911 n2q_911.
Proof. pose proof n2pc911 as H0. unfold n2r_911 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2690 2691 None n2st_910 n2q_910 n2st_911 hz2 n2ln911 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_910) with n2q_911 in H. exact H. Qed.
Definition n2r_912 : cres := CK 2690 n2st_911 (StartupHSMach.HSM.cutl HZ 1 n2q_911).
Local Strategy expand [n2r_912].
Definition n2st_912 : acs := StartupHSMach.HSM.hole_st n2r_912 n2st_911.
Local Strategy expand [n2st_912].
Definition n2q_912 : plan := StartupHSMach.HSM.rest 1 n2q_911.
Local Strategy expand [n2q_912].
Lemma n2pc912 : n2r_912 = CErr 4 (PHandoff HZ) n2st_912.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_912)). Qed.
Lemma n2ln912 : StartupHSMach.HSM.lin 1 n2q_911 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e912 : CK 2690 n2st_911 n2q_911 = CK 2689 n2st_912 n2q_912.
Proof. pose proof n2pc912 as H0. unfold n2r_912 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2689 2690 None n2st_911 n2q_911 n2st_912 hz2 n2ln912 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_911) with n2q_912 in H. exact H. Qed.
Definition n2r_914 : cres := CK 2689 n2st_912 (StartupHSMach.HSM.cutl HZ 2 n2q_912).
Local Strategy expand [n2r_914].
Definition n2st_914 : acs := StartupHSMach.HSM.hole_st n2r_914 n2st_912.
Local Strategy expand [n2st_914].
Definition n2q_914 : plan := StartupHSMach.HSM.rest 2 n2q_912.
Local Strategy expand [n2q_914].
Lemma n2pc914 : n2r_914 = CErr 4 (PHandoff HZ) n2st_914.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_914)). Qed.
Lemma n2ln914 : StartupHSMach.HSM.lin 2 n2q_912 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e914 : CK 2689 n2st_912 n2q_912 = CK 2687 n2st_914 n2q_914.
Proof. pose proof n2pc914 as H0. unfold n2r_914 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2687 2689 None n2st_912 n2q_912 n2st_914 hz2 n2ln914 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_912) with n2q_914 in H. exact H. Qed.
Definition n2r_915 : cres := CK 2687 n2st_914 (StartupHSMach.HSM.cutl HZ 1 n2q_914).
Local Strategy expand [n2r_915].
Definition n2st_915 : acs := StartupHSMach.HSM.hole_st n2r_915 n2st_914.
Local Strategy expand [n2st_915].
Definition n2q_915 : plan := StartupHSMach.HSM.rest 1 n2q_914.
Local Strategy expand [n2q_915].
Lemma n2pc915 : n2r_915 = CErr 4 (PHandoff HZ) n2st_915.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_915)). Qed.
Lemma n2ln915 : StartupHSMach.HSM.lin 1 n2q_914 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e915 : CK 2687 n2st_914 n2q_914 = CK 2686 n2st_915 n2q_915.
Proof. pose proof n2pc915 as H0. unfold n2r_915 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2686 2687 None n2st_914 n2q_914 n2st_915 hz2 n2ln915 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_914) with n2q_915 in H. exact H. Qed.
Definition n2r_916 : cres := CK 2686 n2st_915 (StartupHSMach.HSM.cutl HZ 1 n2q_915).
Local Strategy expand [n2r_916].
Definition n2st_916 : acs := StartupHSMach.HSM.hole_st n2r_916 n2st_915.
Local Strategy expand [n2st_916].
Definition n2q_916 : plan := StartupHSMach.HSM.rest 1 n2q_915.
Local Strategy expand [n2q_916].
Lemma n2pc916 : n2r_916 = CErr 4 (PHandoff HZ) n2st_916.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_916)). Qed.
Lemma n2ln916 : StartupHSMach.HSM.lin 1 n2q_915 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e916 : CK 2686 n2st_915 n2q_915 = CK 2685 n2st_916 n2q_916.
Proof. pose proof n2pc916 as H0. unfold n2r_916 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2685 2686 None n2st_915 n2q_915 n2st_916 hz2 n2ln916 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_915) with n2q_916 in H. exact H. Qed.
Definition n2r_918 : cres := CK 2685 n2st_916 (StartupHSMach.HSM.cutl HZ 2 n2q_916).
Local Strategy expand [n2r_918].
Definition n2st_918 : acs := StartupHSMach.HSM.hole_st n2r_918 n2st_916.
Local Strategy expand [n2st_918].
Definition n2q_918 : plan := StartupHSMach.HSM.rest 2 n2q_916.
Local Strategy expand [n2q_918].
Lemma n2pc918 : n2r_918 = CErr 4 (PHandoff HZ) n2st_918.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_918)). Qed.
Lemma n2ln918 : StartupHSMach.HSM.lin 2 n2q_916 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e918 : CK 2685 n2st_916 n2q_916 = CK 2683 n2st_918 n2q_918.
Proof. pose proof n2pc918 as H0. unfold n2r_918 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2683 2685 None n2st_916 n2q_916 n2st_918 hz2 n2ln918 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_916) with n2q_918 in H. exact H. Qed.
Definition n2r_919 : cres := CK 2683 n2st_918 (StartupHSMach.HSM.cutl HZ 1 n2q_918).
Local Strategy expand [n2r_919].
Definition n2st_919 : acs := StartupHSMach.HSM.hole_st n2r_919 n2st_918.
Local Strategy expand [n2st_919].
Definition n2q_919 : plan := StartupHSMach.HSM.rest 1 n2q_918.
Local Strategy expand [n2q_919].
Lemma n2pc919 : n2r_919 = CErr 4 (PHandoff HZ) n2st_919.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_919)). Qed.
Lemma n2ln919 : StartupHSMach.HSM.lin 1 n2q_918 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e919 : CK 2683 n2st_918 n2q_918 = CK 2682 n2st_919 n2q_919.
Proof. pose proof n2pc919 as H0. unfold n2r_919 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2682 2683 None n2st_918 n2q_918 n2st_919 hz2 n2ln919 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_918) with n2q_919 in H. exact H. Qed.
Definition n2r_920 : cres := CK 2682 n2st_919 (StartupHSMach.HSM.cutl HZ 1 n2q_919).
Local Strategy expand [n2r_920].
Definition n2st_920 : acs := StartupHSMach.HSM.hole_st n2r_920 n2st_919.
Local Strategy expand [n2st_920].
Definition n2q_920 : plan := StartupHSMach.HSM.rest 1 n2q_919.
Local Strategy expand [n2q_920].
Lemma n2pc920 : n2r_920 = CErr 4 (PHandoff HZ) n2st_920.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_920)). Qed.
Lemma n2ln920 : StartupHSMach.HSM.lin 1 n2q_919 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e920 : CK 2682 n2st_919 n2q_919 = CK 2681 n2st_920 n2q_920.
Proof. pose proof n2pc920 as H0. unfold n2r_920 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2681 2682 None n2st_919 n2q_919 n2st_920 hz2 n2ln920 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_919) with n2q_920 in H. exact H. Qed.
Definition n2r_921 : cres := CK 2681 n2st_920 (StartupHSMach.HSM.cutl HZ 1 n2q_920).
Local Strategy expand [n2r_921].
Definition n2st_921 : acs := StartupHSMach.HSM.hole_st n2r_921 n2st_920.
Local Strategy expand [n2st_921].
Definition n2q_921 : plan := StartupHSMach.HSM.rest 1 n2q_920.
Local Strategy expand [n2q_921].
Lemma n2pc921 : n2r_921 = CErr 4 (PHandoff HZ) n2st_921.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_921)). Qed.
Lemma n2ln921 : StartupHSMach.HSM.lin 1 n2q_920 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e921 : CK 2681 n2st_920 n2q_920 = CK 2680 n2st_921 n2q_921.
Proof. pose proof n2pc921 as H0. unfold n2r_921 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2680 2681 None n2st_920 n2q_920 n2st_921 hz2 n2ln921 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_920) with n2q_921 in H. exact H. Qed.
Definition n2r_922 : cres := CK 2680 n2st_921 (StartupHSMach.HSM.cutl HZ 1 n2q_921).
Local Strategy expand [n2r_922].
Definition n2st_922 : acs := StartupHSMach.HSM.hole_st n2r_922 n2st_921.
Local Strategy expand [n2st_922].
Definition n2q_922 : plan := StartupHSMach.HSM.rest 1 n2q_921.
Local Strategy expand [n2q_922].
Lemma n2pc922 : n2r_922 = CErr 4 (PHandoff HZ) n2st_922.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_922)). Qed.
Lemma n2ln922 : StartupHSMach.HSM.lin 1 n2q_921 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e922 : CK 2680 n2st_921 n2q_921 = CK 2679 n2st_922 n2q_922.
Proof. pose proof n2pc922 as H0. unfold n2r_922 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2679 2680 None n2st_921 n2q_921 n2st_922 hz2 n2ln922 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_921) with n2q_922 in H. exact H. Qed.
Definition n2r_923 : cres := CK 2679 n2st_922 (StartupHSMach.HSM.cutl HZ 1 n2q_922).
Local Strategy expand [n2r_923].
Definition n2st_923 : acs := StartupHSMach.HSM.hole_st n2r_923 n2st_922.
Local Strategy expand [n2st_923].
Definition n2q_923 : plan := StartupHSMach.HSM.rest 1 n2q_922.
Local Strategy expand [n2q_923].
Lemma n2pc923 : n2r_923 = CErr 4 (PHandoff HZ) n2st_923.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_923)). Qed.
Lemma n2ln923 : StartupHSMach.HSM.lin 1 n2q_922 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e923 : CK 2679 n2st_922 n2q_922 = CK 2678 n2st_923 n2q_923.
Proof. pose proof n2pc923 as H0. unfold n2r_923 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2678 2679 None n2st_922 n2q_922 n2st_923 hz2 n2ln923 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_922) with n2q_923 in H. exact H. Qed.
Definition n2r_924 : cres := CK 2678 n2st_923 (StartupHSMach.HSM.cutl HZ 1 n2q_923).
Local Strategy expand [n2r_924].
Definition n2st_924 : acs := StartupHSMach.HSM.hole_st n2r_924 n2st_923.
Local Strategy expand [n2st_924].
Definition n2q_924 : plan := StartupHSMach.HSM.rest 1 n2q_923.
Local Strategy expand [n2q_924].
Lemma n2pc924 : n2r_924 = CErr 4 (PHandoff HZ) n2st_924.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_924)). Qed.
Lemma n2ln924 : StartupHSMach.HSM.lin 1 n2q_923 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e924 : CK 2678 n2st_923 n2q_923 = CK 2677 n2st_924 n2q_924.
Proof. pose proof n2pc924 as H0. unfold n2r_924 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2677 2678 None n2st_923 n2q_923 n2st_924 hz2 n2ln924 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_923) with n2q_924 in H. exact H. Qed.
Definition n2r_926 : cres := CK 2677 n2st_924 (StartupHSMach.HSM.cutl HZ 2 n2q_924).
Local Strategy expand [n2r_926].
Definition n2st_926 : acs := StartupHSMach.HSM.hole_st n2r_926 n2st_924.
Local Strategy expand [n2st_926].
Definition n2q_926 : plan := StartupHSMach.HSM.rest 2 n2q_924.
Local Strategy expand [n2q_926].
Lemma n2pc926 : n2r_926 = CErr 4 (PHandoff HZ) n2st_926.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_926)). Qed.
Lemma n2ln926 : StartupHSMach.HSM.lin 2 n2q_924 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e926 : CK 2677 n2st_924 n2q_924 = CK 2675 n2st_926 n2q_926.
Proof. pose proof n2pc926 as H0. unfold n2r_926 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2675 2677 None n2st_924 n2q_924 n2st_926 hz2 n2ln926 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_924) with n2q_926 in H. exact H. Qed.
Definition n2r_927 : cres := CK 2675 n2st_926 (StartupHSMach.HSM.cutl HZ 1 n2q_926).
Local Strategy expand [n2r_927].
Definition n2st_927 : acs := StartupHSMach.HSM.hole_st n2r_927 n2st_926.
Local Strategy expand [n2st_927].
Definition n2q_927 : plan := StartupHSMach.HSM.rest 1 n2q_926.
Local Strategy expand [n2q_927].
Lemma n2pc927 : n2r_927 = CErr 4 (PHandoff HZ) n2st_927.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_927)). Qed.
Lemma n2ln927 : StartupHSMach.HSM.lin 1 n2q_926 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e927 : CK 2675 n2st_926 n2q_926 = CK 2674 n2st_927 n2q_927.
Proof. pose proof n2pc927 as H0. unfold n2r_927 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2674 2675 None n2st_926 n2q_926 n2st_927 hz2 n2ln927 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_926) with n2q_927 in H. exact H. Qed.
Definition n2r_928 : cres := CK 2674 n2st_927 (StartupHSMach.HSM.cutl HZ 1 n2q_927).
Local Strategy expand [n2r_928].
Definition n2st_928 : acs := StartupHSMach.HSM.hole_st n2r_928 n2st_927.
Local Strategy expand [n2st_928].
Definition n2q_928 : plan := StartupHSMach.HSM.rest 1 n2q_927.
Local Strategy expand [n2q_928].
Lemma n2pc928 : n2r_928 = CErr 4 (PHandoff HZ) n2st_928.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_928)). Qed.
Lemma n2ln928 : StartupHSMach.HSM.lin 1 n2q_927 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e928 : CK 2674 n2st_927 n2q_927 = CK 2673 n2st_928 n2q_928.
Proof. pose proof n2pc928 as H0. unfold n2r_928 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2673 2674 None n2st_927 n2q_927 n2st_928 hz2 n2ln928 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_927) with n2q_928 in H. exact H. Qed.
Definition n2xz_7 : acs := Eval vm_compute in StartupHSMach.HSM.kn_set_exact n2st_928 [].
Definition n2xk_7_0 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_928) 0 8 (length (kn n2st_928)).
Definition n2xk_7_1 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_928) 1 8 (length (kn n2st_928)).
Definition n2xk_7_2 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_928) 2 8 (length (kn n2st_928)).
Definition n2xk_7_3 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_928) 3 8 (length (kn n2st_928)).
Definition n2xk_7_4 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_928) 4 8 (length (kn n2st_928)).
Definition n2xk_7_5 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_928) 5 8 (length (kn n2st_928)).
Definition n2xk_7_6 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_928) 6 8 (length (kn n2st_928)).
Definition n2xk_7_7 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_928) 7 8 (length (kn n2st_928)).
Definition n2xs_7 : acs := StartupHSMach.HSM.kn_set_exact n2xz_7 (concat [n2xk_7_0; n2xk_7_1; n2xk_7_2; n2xk_7_3; n2xk_7_4; n2xk_7_5; n2xk_7_6; n2xk_7_7]).
Definition n2xq_7 : plan := Eval vm_compute in n2q_928.
Lemma n2xsE_7 : n2st_928 = n2xs_7.
Proof. vm_cast_no_check (@eq_refl acs n2xs_7). Qed.
Lemma n2xqE_7 : n2q_928 = n2xq_7.
Proof. vm_cast_no_check (@eq_refl plan n2xq_7). Qed.
Lemma n2xe_7 : CK 2673 n2st_928 n2q_928 = CK 2673 n2xs_7 n2xq_7.
Proof. exact (f_equal2 (fun s q => CK 2673 s q) n2xsE_7 n2xqE_7). Qed.
