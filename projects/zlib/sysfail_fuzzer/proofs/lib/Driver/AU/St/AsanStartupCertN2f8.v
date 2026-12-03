(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require AxSymExec3B.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import AsanPlanCore AsanPlan StartupPlan2Asan AsanHoleStates AsanHSChains.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require StartupHSMach StartupHSTab2_4 StartupHSRunCut AsanStartupCertNCm AsanStartupCertN2k.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require AsanStartupCertN2f1 AsanStartupCertN2f2 AsanStartupCertN2f3 AsanStartupCertN2f4 AsanStartupCertN2f5 AsanStartupCertN2f6 AsanStartupCertN2f7.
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

Definition n2r_930 : cres := CK 2673 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanStartupCertN2f7.n2xs_7 (StartupHSMach.HSM.cutl HZ 2 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanStartupCertN2f7.n2xq_7).
Local Strategy expand [n2r_930].
Definition n2st_930 : acs := StartupHSMach.HSM.hole_st n2r_930 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanStartupCertN2f7.n2xs_7.
Local Strategy expand [n2st_930].
Definition n2q_930 : plan := StartupHSMach.HSM.rest 2 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanStartupCertN2f7.n2xq_7.
Local Strategy expand [n2q_930].
Lemma n2pc930 : n2r_930 = CErr 4 (PHandoff HZ) n2st_930.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_930)). Qed.
Lemma n2ln930 : StartupHSMach.HSM.lin 2 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanStartupCertN2f7.n2xq_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e930 : CK 2673 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanStartupCertN2f7.n2xs_7 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanStartupCertN2f7.n2xq_7 = CK 2671 n2st_930 n2q_930.
Proof. pose proof n2pc930 as H0. unfold n2r_930 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2671 2673 None OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanStartupCertN2f7.n2xs_7 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanStartupCertN2f7.n2xq_7 n2st_930 hz2 n2ln930 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanStartupCertN2f7.n2xq_7) with n2q_930 in H. exact H. Qed.
Definition n2r_931 : cres := CK 2671 n2st_930 (StartupHSMach.HSM.cutl HZ 1 n2q_930).
Local Strategy expand [n2r_931].
Definition n2st_931 : acs := StartupHSMach.HSM.hole_st n2r_931 n2st_930.
Local Strategy expand [n2st_931].
Definition n2q_931 : plan := StartupHSMach.HSM.rest 1 n2q_930.
Local Strategy expand [n2q_931].
Lemma n2pc931 : n2r_931 = CErr 4 (PHandoff HZ) n2st_931.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_931)). Qed.
Lemma n2ln931 : StartupHSMach.HSM.lin 1 n2q_930 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e931 : CK 2671 n2st_930 n2q_930 = CK 2670 n2st_931 n2q_931.
Proof. pose proof n2pc931 as H0. unfold n2r_931 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2670 2671 None n2st_930 n2q_930 n2st_931 hz2 n2ln931 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_930) with n2q_931 in H. exact H. Qed.
Definition n2r_932 : cres := CK 2670 n2st_931 (StartupHSMach.HSM.cutl HZ 1 n2q_931).
Local Strategy expand [n2r_932].
Definition n2st_932 : acs := StartupHSMach.HSM.hole_st n2r_932 n2st_931.
Local Strategy expand [n2st_932].
Definition n2q_932 : plan := StartupHSMach.HSM.rest 1 n2q_931.
Local Strategy expand [n2q_932].
Lemma n2pc932 : n2r_932 = CErr 4 (PHandoff HZ) n2st_932.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_932)). Qed.
Lemma n2ln932 : StartupHSMach.HSM.lin 1 n2q_931 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e932 : CK 2670 n2st_931 n2q_931 = CK 2669 n2st_932 n2q_932.
Proof. pose proof n2pc932 as H0. unfold n2r_932 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2669 2670 None n2st_931 n2q_931 n2st_932 hz2 n2ln932 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_931) with n2q_932 in H. exact H. Qed.
Definition n2r_933 : cres := CK 2669 n2st_932 (StartupHSMach.HSM.cutl HZ 1 n2q_932).
Local Strategy expand [n2r_933].
Definition n2st_933 : acs := StartupHSMach.HSM.hole_st n2r_933 n2st_932.
Local Strategy expand [n2st_933].
Definition n2q_933 : plan := StartupHSMach.HSM.rest 1 n2q_932.
Local Strategy expand [n2q_933].
Lemma n2pc933 : n2r_933 = CErr 4 (PHandoff HZ) n2st_933.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_933)). Qed.
Lemma n2ln933 : StartupHSMach.HSM.lin 1 n2q_932 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e933 : CK 2669 n2st_932 n2q_932 = CK 2668 n2st_933 n2q_933.
Proof. pose proof n2pc933 as H0. unfold n2r_933 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2668 2669 None n2st_932 n2q_932 n2st_933 hz2 n2ln933 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_932) with n2q_933 in H. exact H. Qed.
Definition n2r_935 : cres := CK 2668 n2st_933 (StartupHSMach.HSM.cutl HZ 2 n2q_933).
Local Strategy expand [n2r_935].
Definition n2st_935 : acs := StartupHSMach.HSM.hole_st n2r_935 n2st_933.
Local Strategy expand [n2st_935].
Definition n2q_935 : plan := StartupHSMach.HSM.rest 2 n2q_933.
Local Strategy expand [n2q_935].
Lemma n2pc935 : n2r_935 = CErr 4 (PHandoff HZ) n2st_935.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_935)). Qed.
Lemma n2ln935 : StartupHSMach.HSM.lin 2 n2q_933 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e935 : CK 2668 n2st_933 n2q_933 = CK 2666 n2st_935 n2q_935.
Proof. pose proof n2pc935 as H0. unfold n2r_935 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2666 2668 None n2st_933 n2q_933 n2st_935 hz2 n2ln935 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_933) with n2q_935 in H. exact H. Qed.
Definition n2r_936 : cres := CK 2666 n2st_935 (StartupHSMach.HSM.cutl HZ 1 n2q_935).
Local Strategy expand [n2r_936].
Definition n2st_936 : acs := StartupHSMach.HSM.hole_st n2r_936 n2st_935.
Local Strategy expand [n2st_936].
Definition n2q_936 : plan := StartupHSMach.HSM.rest 1 n2q_935.
Local Strategy expand [n2q_936].
Lemma n2pc936 : n2r_936 = CErr 4 (PHandoff HZ) n2st_936.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_936)). Qed.
Lemma n2ln936 : StartupHSMach.HSM.lin 1 n2q_935 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e936 : CK 2666 n2st_935 n2q_935 = CK 2665 n2st_936 n2q_936.
Proof. pose proof n2pc936 as H0. unfold n2r_936 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2665 2666 None n2st_935 n2q_935 n2st_936 hz2 n2ln936 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_935) with n2q_936 in H. exact H. Qed.
Definition n2r_937 : cres := CK 2665 n2st_936 (StartupHSMach.HSM.cutl HZ 1 n2q_936).
Local Strategy expand [n2r_937].
Definition n2st_937 : acs := StartupHSMach.HSM.hole_st n2r_937 n2st_936.
Local Strategy expand [n2st_937].
Definition n2q_937 : plan := StartupHSMach.HSM.rest 1 n2q_936.
Local Strategy expand [n2q_937].
Lemma n2pc937 : n2r_937 = CErr 4 (PHandoff HZ) n2st_937.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_937)). Qed.
Lemma n2ln937 : StartupHSMach.HSM.lin 1 n2q_936 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e937 : CK 2665 n2st_936 n2q_936 = CK 2664 n2st_937 n2q_937.
Proof. pose proof n2pc937 as H0. unfold n2r_937 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2664 2665 None n2st_936 n2q_936 n2st_937 hz2 n2ln937 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_936) with n2q_937 in H. exact H. Qed.
Definition n2r_938 : cres := CK 2664 n2st_937 (StartupHSMach.HSM.cutl HZ 1 n2q_937).
Local Strategy expand [n2r_938].
Definition n2st_938 : acs := StartupHSMach.HSM.hole_st n2r_938 n2st_937.
Local Strategy expand [n2st_938].
Definition n2q_938 : plan := StartupHSMach.HSM.rest 1 n2q_937.
Local Strategy expand [n2q_938].
Lemma n2pc938 : n2r_938 = CErr 4 (PHandoff HZ) n2st_938.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_938)). Qed.
Lemma n2ln938 : StartupHSMach.HSM.lin 1 n2q_937 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e938 : CK 2664 n2st_937 n2q_937 = CK 2663 n2st_938 n2q_938.
Proof. pose proof n2pc938 as H0. unfold n2r_938 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2663 2664 None n2st_937 n2q_937 n2st_938 hz2 n2ln938 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_937) with n2q_938 in H. exact H. Qed.
Definition n2r_940 : cres := CK 2663 n2st_938 (StartupHSMach.HSM.cutl HZ 2 n2q_938).
Local Strategy expand [n2r_940].
Definition n2st_940 : acs := StartupHSMach.HSM.hole_st n2r_940 n2st_938.
Local Strategy expand [n2st_940].
Definition n2q_940 : plan := StartupHSMach.HSM.rest 2 n2q_938.
Local Strategy expand [n2q_940].
Lemma n2pc940 : n2r_940 = CErr 4 (PHandoff HZ) n2st_940.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_940)). Qed.
Lemma n2ln940 : StartupHSMach.HSM.lin 2 n2q_938 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e940 : CK 2663 n2st_938 n2q_938 = CK 2661 n2st_940 n2q_940.
Proof. pose proof n2pc940 as H0. unfold n2r_940 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2661 2663 None n2st_938 n2q_938 n2st_940 hz2 n2ln940 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_938) with n2q_940 in H. exact H. Qed.
Definition n2r_941 : cres := CK 2661 n2st_940 (StartupHSMach.HSM.cutl HZ 1 n2q_940).
Local Strategy expand [n2r_941].
Definition n2st_941 : acs := StartupHSMach.HSM.hole_st n2r_941 n2st_940.
Local Strategy expand [n2st_941].
Definition n2q_941 : plan := StartupHSMach.HSM.rest 1 n2q_940.
Local Strategy expand [n2q_941].
Lemma n2pc941 : n2r_941 = CErr 4 (PHandoff HZ) n2st_941.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_941)). Qed.
Lemma n2ln941 : StartupHSMach.HSM.lin 1 n2q_940 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e941 : CK 2661 n2st_940 n2q_940 = CK 2660 n2st_941 n2q_941.
Proof. pose proof n2pc941 as H0. unfold n2r_941 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2660 2661 None n2st_940 n2q_940 n2st_941 hz2 n2ln941 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_940) with n2q_941 in H. exact H. Qed.
Definition n2r_942 : cres := CK 2660 n2st_941 (StartupHSMach.HSM.cutl HZ 1 n2q_941).
Local Strategy expand [n2r_942].
Definition n2st_942 : acs := StartupHSMach.HSM.hole_st n2r_942 n2st_941.
Local Strategy expand [n2st_942].
Definition n2q_942 : plan := StartupHSMach.HSM.rest 1 n2q_941.
Local Strategy expand [n2q_942].
Lemma n2pc942 : n2r_942 = CErr 4 (PHandoff HZ) n2st_942.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_942)). Qed.
Lemma n2ln942 : StartupHSMach.HSM.lin 1 n2q_941 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e942 : CK 2660 n2st_941 n2q_941 = CK 2659 n2st_942 n2q_942.
Proof. pose proof n2pc942 as H0. unfold n2r_942 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2659 2660 None n2st_941 n2q_941 n2st_942 hz2 n2ln942 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_941) with n2q_942 in H. exact H. Qed.
Definition n2r_943 : cres := CK 2659 n2st_942 (StartupHSMach.HSM.cutl HZ 1 n2q_942).
Local Strategy expand [n2r_943].
Definition n2st_943 : acs := StartupHSMach.HSM.hole_st n2r_943 n2st_942.
Local Strategy expand [n2st_943].
Definition n2q_943 : plan := StartupHSMach.HSM.rest 1 n2q_942.
Local Strategy expand [n2q_943].
Lemma n2pc943 : n2r_943 = CErr 4 (PHandoff HZ) n2st_943.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_943)). Qed.
Lemma n2ln943 : StartupHSMach.HSM.lin 1 n2q_942 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e943 : CK 2659 n2st_942 n2q_942 = CK 2658 n2st_943 n2q_943.
Proof. pose proof n2pc943 as H0. unfold n2r_943 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2658 2659 None n2st_942 n2q_942 n2st_943 hz2 n2ln943 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_942) with n2q_943 in H. exact H. Qed.
Definition n2r_944 : cres := CK 2658 n2st_943 (StartupHSMach.HSM.cutl HZ 1 n2q_943).
Local Strategy expand [n2r_944].
Definition n2st_944 : acs := StartupHSMach.HSM.hole_st n2r_944 n2st_943.
Local Strategy expand [n2st_944].
Definition n2q_944 : plan := StartupHSMach.HSM.rest 1 n2q_943.
Local Strategy expand [n2q_944].
Lemma n2pc944 : n2r_944 = CErr 4 (PHandoff HZ) n2st_944.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_944)). Qed.
Lemma n2ln944 : StartupHSMach.HSM.lin 1 n2q_943 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e944 : CK 2658 n2st_943 n2q_943 = CK 2657 n2st_944 n2q_944.
Proof. pose proof n2pc944 as H0. unfold n2r_944 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2657 2658 None n2st_943 n2q_943 n2st_944 hz2 n2ln944 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_943) with n2q_944 in H. exact H. Qed.
Definition n2r_945 : cres := CK 2657 n2st_944 (StartupHSMach.HSM.cutl HZ 1 n2q_944).
Local Strategy expand [n2r_945].
Definition n2st_945 : acs := StartupHSMach.HSM.hole_st n2r_945 n2st_944.
Local Strategy expand [n2st_945].
Definition n2q_945 : plan := StartupHSMach.HSM.rest 1 n2q_944.
Local Strategy expand [n2q_945].
Lemma n2pc945 : n2r_945 = CErr 4 (PHandoff HZ) n2st_945.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_945)). Qed.
Lemma n2ln945 : StartupHSMach.HSM.lin 1 n2q_944 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e945 : CK 2657 n2st_944 n2q_944 = CK 2656 n2st_945 n2q_945.
Proof. pose proof n2pc945 as H0. unfold n2r_945 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2656 2657 None n2st_944 n2q_944 n2st_945 hz2 n2ln945 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_944) with n2q_945 in H. exact H. Qed.
Definition n2r_946 : cres := CK 2656 n2st_945 (StartupHSMach.HSM.cutl HZ 1 n2q_945).
Local Strategy expand [n2r_946].
Definition n2st_946 : acs := StartupHSMach.HSM.hole_st n2r_946 n2st_945.
Local Strategy expand [n2st_946].
Definition n2q_946 : plan := StartupHSMach.HSM.rest 1 n2q_945.
Local Strategy expand [n2q_946].
Lemma n2pc946 : n2r_946 = CErr 4 (PHandoff HZ) n2st_946.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_946)). Qed.
Lemma n2ln946 : StartupHSMach.HSM.lin 1 n2q_945 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e946 : CK 2656 n2st_945 n2q_945 = CK 2655 n2st_946 n2q_946.
Proof. pose proof n2pc946 as H0. unfold n2r_946 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2655 2656 None n2st_945 n2q_945 n2st_946 hz2 n2ln946 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_945) with n2q_946 in H. exact H. Qed.
Definition n2r_948 : cres := CK 2655 n2st_946 (StartupHSMach.HSM.cutl HZ 2 n2q_946).
Local Strategy expand [n2r_948].
Definition n2st_948 : acs := StartupHSMach.HSM.hole_st n2r_948 n2st_946.
Local Strategy expand [n2st_948].
Definition n2q_948 : plan := StartupHSMach.HSM.rest 2 n2q_946.
Local Strategy expand [n2q_948].
Lemma n2pc948 : n2r_948 = CErr 4 (PHandoff HZ) n2st_948.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_948)). Qed.
Lemma n2ln948 : StartupHSMach.HSM.lin 2 n2q_946 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e948 : CK 2655 n2st_946 n2q_946 = CK 2653 n2st_948 n2q_948.
Proof. pose proof n2pc948 as H0. unfold n2r_948 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2653 2655 None n2st_946 n2q_946 n2st_948 hz2 n2ln948 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_946) with n2q_948 in H. exact H. Qed.
Definition n2r_949 : cres := CK 2653 n2st_948 (StartupHSMach.HSM.cutl HZ 1 n2q_948).
Local Strategy expand [n2r_949].
Definition n2st_949 : acs := StartupHSMach.HSM.hole_st n2r_949 n2st_948.
Local Strategy expand [n2st_949].
Definition n2q_949 : plan := StartupHSMach.HSM.rest 1 n2q_948.
Local Strategy expand [n2q_949].
Lemma n2pc949 : n2r_949 = CErr 4 (PHandoff HZ) n2st_949.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_949)). Qed.
Lemma n2ln949 : StartupHSMach.HSM.lin 1 n2q_948 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e949 : CK 2653 n2st_948 n2q_948 = CK 2652 n2st_949 n2q_949.
Proof. pose proof n2pc949 as H0. unfold n2r_949 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2652 2653 None n2st_948 n2q_948 n2st_949 hz2 n2ln949 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_948) with n2q_949 in H. exact H. Qed.
Definition n2r_950 : cres := CK 2652 n2st_949 (StartupHSMach.HSM.cutl HZ 1 n2q_949).
Local Strategy expand [n2r_950].
Definition n2st_950 : acs := StartupHSMach.HSM.hole_st n2r_950 n2st_949.
Local Strategy expand [n2st_950].
Definition n2q_950 : plan := StartupHSMach.HSM.rest 1 n2q_949.
Local Strategy expand [n2q_950].
Lemma n2pc950 : n2r_950 = CErr 4 (PHandoff HZ) n2st_950.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_950)). Qed.
Lemma n2ln950 : StartupHSMach.HSM.lin 1 n2q_949 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e950 : CK 2652 n2st_949 n2q_949 = CK 2651 n2st_950 n2q_950.
Proof. pose proof n2pc950 as H0. unfold n2r_950 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2651 2652 None n2st_949 n2q_949 n2st_950 hz2 n2ln950 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_949) with n2q_950 in H. exact H. Qed.
Definition n2r_952 : cres := CK 2651 n2st_950 (StartupHSMach.HSM.cutl HZ 2 n2q_950).
Local Strategy expand [n2r_952].
Definition n2st_952 : acs := StartupHSMach.HSM.hole_st n2r_952 n2st_950.
Local Strategy expand [n2st_952].
Definition n2q_952 : plan := StartupHSMach.HSM.rest 2 n2q_950.
Local Strategy expand [n2q_952].
Lemma n2pc952 : n2r_952 = CErr 4 (PHandoff HZ) n2st_952.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_952)). Qed.
Lemma n2ln952 : StartupHSMach.HSM.lin 2 n2q_950 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e952 : CK 2651 n2st_950 n2q_950 = CK 2649 n2st_952 n2q_952.
Proof. pose proof n2pc952 as H0. unfold n2r_952 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2649 2651 None n2st_950 n2q_950 n2st_952 hz2 n2ln952 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_950) with n2q_952 in H. exact H. Qed.
Definition n2r_953 : cres := CK 2649 n2st_952 (StartupHSMach.HSM.cutl HZ 1 n2q_952).
Local Strategy expand [n2r_953].
Definition n2st_953 : acs := StartupHSMach.HSM.hole_st n2r_953 n2st_952.
Local Strategy expand [n2st_953].
Definition n2q_953 : plan := StartupHSMach.HSM.rest 1 n2q_952.
Local Strategy expand [n2q_953].
Lemma n2pc953 : n2r_953 = CErr 4 (PHandoff HZ) n2st_953.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_953)). Qed.
Lemma n2ln953 : StartupHSMach.HSM.lin 1 n2q_952 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e953 : CK 2649 n2st_952 n2q_952 = CK 2648 n2st_953 n2q_953.
Proof. pose proof n2pc953 as H0. unfold n2r_953 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2648 2649 None n2st_952 n2q_952 n2st_953 hz2 n2ln953 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_952) with n2q_953 in H. exact H. Qed.
Definition n2r_954 : cres := CK 2648 n2st_953 (StartupHSMach.HSM.cutl HZ 1 n2q_953).
Local Strategy expand [n2r_954].
Definition n2st_954 : acs := StartupHSMach.HSM.hole_st n2r_954 n2st_953.
Local Strategy expand [n2st_954].
Definition n2q_954 : plan := StartupHSMach.HSM.rest 1 n2q_953.
Local Strategy expand [n2q_954].
Lemma n2pc954 : n2r_954 = CErr 4 (PHandoff HZ) n2st_954.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_954)). Qed.
Lemma n2ln954 : StartupHSMach.HSM.lin 1 n2q_953 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e954 : CK 2648 n2st_953 n2q_953 = CK 2647 n2st_954 n2q_954.
Proof. pose proof n2pc954 as H0. unfold n2r_954 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2647 2648 None n2st_953 n2q_953 n2st_954 hz2 n2ln954 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_953) with n2q_954 in H. exact H. Qed.
Definition n2r_955 : cres := CK 2647 n2st_954 (StartupHSMach.HSM.cutl HZ 1 n2q_954).
Local Strategy expand [n2r_955].
Definition n2st_955 : acs := StartupHSMach.HSM.hole_st n2r_955 n2st_954.
Local Strategy expand [n2st_955].
Definition n2q_955 : plan := StartupHSMach.HSM.rest 1 n2q_954.
Local Strategy expand [n2q_955].
Lemma n2pc955 : n2r_955 = CErr 4 (PHandoff HZ) n2st_955.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_955)). Qed.
Lemma n2ln955 : StartupHSMach.HSM.lin 1 n2q_954 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e955 : CK 2647 n2st_954 n2q_954 = CK 2646 n2st_955 n2q_955.
Proof. pose proof n2pc955 as H0. unfold n2r_955 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2646 2647 None n2st_954 n2q_954 n2st_955 hz2 n2ln955 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_954) with n2q_955 in H. exact H. Qed.
Definition n2r_956 : cres := CK 2646 n2st_955 (StartupHSMach.HSM.cutl HZ 1 n2q_955).
Local Strategy expand [n2r_956].
Definition n2st_956 : acs := StartupHSMach.HSM.hole_st n2r_956 n2st_955.
Local Strategy expand [n2st_956].
Definition n2q_956 : plan := StartupHSMach.HSM.rest 1 n2q_955.
Local Strategy expand [n2q_956].
Lemma n2pc956 : n2r_956 = CErr 4 (PHandoff HZ) n2st_956.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_956)). Qed.
Lemma n2ln956 : StartupHSMach.HSM.lin 1 n2q_955 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e956 : CK 2646 n2st_955 n2q_955 = CK 2645 n2st_956 n2q_956.
Proof. pose proof n2pc956 as H0. unfold n2r_956 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2645 2646 None n2st_955 n2q_955 n2st_956 hz2 n2ln956 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_955) with n2q_956 in H. exact H. Qed.
Definition n2r_957 : cres := CK 2645 n2st_956 (StartupHSMach.HSM.cutl HZ 1 n2q_956).
Local Strategy expand [n2r_957].
Definition n2st_957 : acs := StartupHSMach.HSM.hole_st n2r_957 n2st_956.
Local Strategy expand [n2st_957].
Definition n2q_957 : plan := StartupHSMach.HSM.rest 1 n2q_956.
Local Strategy expand [n2q_957].
Lemma n2pc957 : n2r_957 = CErr 4 (PHandoff HZ) n2st_957.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_957)). Qed.
Lemma n2ln957 : StartupHSMach.HSM.lin 1 n2q_956 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e957 : CK 2645 n2st_956 n2q_956 = CK 2644 n2st_957 n2q_957.
Proof. pose proof n2pc957 as H0. unfold n2r_957 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2644 2645 None n2st_956 n2q_956 n2st_957 hz2 n2ln957 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_956) with n2q_957 in H. exact H. Qed.
Definition n2r_958 : cres := CK 2644 n2st_957 (StartupHSMach.HSM.cutl HZ 1 n2q_957).
Local Strategy expand [n2r_958].
Definition n2st_958 : acs := StartupHSMach.HSM.hole_st n2r_958 n2st_957.
Local Strategy expand [n2st_958].
Definition n2q_958 : plan := StartupHSMach.HSM.rest 1 n2q_957.
Local Strategy expand [n2q_958].
Lemma n2pc958 : n2r_958 = CErr 4 (PHandoff HZ) n2st_958.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_958)). Qed.
Lemma n2ln958 : StartupHSMach.HSM.lin 1 n2q_957 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e958 : CK 2644 n2st_957 n2q_957 = CK 2643 n2st_958 n2q_958.
Proof. pose proof n2pc958 as H0. unfold n2r_958 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2643 2644 None n2st_957 n2q_957 n2st_958 hz2 n2ln958 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_957) with n2q_958 in H. exact H. Qed.
Definition n2r_959 : cres := CK 2643 n2st_958 (StartupHSMach.HSM.cutl HZ 1 n2q_958).
Local Strategy expand [n2r_959].
Definition n2st_959 : acs := StartupHSMach.HSM.hole_st n2r_959 n2st_958.
Local Strategy expand [n2st_959].
Definition n2q_959 : plan := StartupHSMach.HSM.rest 1 n2q_958.
Local Strategy expand [n2q_959].
Lemma n2pc959 : n2r_959 = CErr 4 (PHandoff HZ) n2st_959.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_959)). Qed.
Lemma n2ln959 : StartupHSMach.HSM.lin 1 n2q_958 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e959 : CK 2643 n2st_958 n2q_958 = CK 2642 n2st_959 n2q_959.
Proof. pose proof n2pc959 as H0. unfold n2r_959 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2642 2643 None n2st_958 n2q_958 n2st_959 hz2 n2ln959 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_958) with n2q_959 in H. exact H. Qed.
Definition n2r_960 : cres := CK 2642 n2st_959 (StartupHSMach.HSM.cutl HZ 1 n2q_959).
Local Strategy expand [n2r_960].
Definition n2st_960 : acs := StartupHSMach.HSM.hole_st n2r_960 n2st_959.
Local Strategy expand [n2st_960].
Definition n2q_960 : plan := StartupHSMach.HSM.rest 1 n2q_959.
Local Strategy expand [n2q_960].
Lemma n2pc960 : n2r_960 = CErr 4 (PHandoff HZ) n2st_960.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_960)). Qed.
Lemma n2ln960 : StartupHSMach.HSM.lin 1 n2q_959 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e960 : CK 2642 n2st_959 n2q_959 = CK 2641 n2st_960 n2q_960.
Proof. pose proof n2pc960 as H0. unfold n2r_960 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2641 2642 None n2st_959 n2q_959 n2st_960 hz2 n2ln960 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_959) with n2q_960 in H. exact H. Qed.
Definition n2r_961 : cres := CK 2641 n2st_960 (StartupHSMach.HSM.cutl HZ 1 n2q_960).
Local Strategy expand [n2r_961].
Definition n2st_961 : acs := StartupHSMach.HSM.hole_st n2r_961 n2st_960.
Local Strategy expand [n2st_961].
Definition n2q_961 : plan := StartupHSMach.HSM.rest 1 n2q_960.
Local Strategy expand [n2q_961].
Lemma n2pc961 : n2r_961 = CErr 4 (PHandoff HZ) n2st_961.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_961)). Qed.
Lemma n2ln961 : StartupHSMach.HSM.lin 1 n2q_960 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e961 : CK 2641 n2st_960 n2q_960 = CK 2640 n2st_961 n2q_961.
Proof. pose proof n2pc961 as H0. unfold n2r_961 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2640 2641 None n2st_960 n2q_960 n2st_961 hz2 n2ln961 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_960) with n2q_961 in H. exact H. Qed.
Definition n2r_962 : cres := CK 2640 n2st_961 (StartupHSMach.HSM.cutl HZ 1 n2q_961).
Local Strategy expand [n2r_962].
Definition n2st_962 : acs := StartupHSMach.HSM.hole_st n2r_962 n2st_961.
Local Strategy expand [n2st_962].
Definition n2q_962 : plan := StartupHSMach.HSM.rest 1 n2q_961.
Local Strategy expand [n2q_962].
Lemma n2pc962 : n2r_962 = CErr 4 (PHandoff HZ) n2st_962.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_962)). Qed.
Lemma n2ln962 : StartupHSMach.HSM.lin 1 n2q_961 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e962 : CK 2640 n2st_961 n2q_961 = CK 2639 n2st_962 n2q_962.
Proof. pose proof n2pc962 as H0. unfold n2r_962 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2639 2640 None n2st_961 n2q_961 n2st_962 hz2 n2ln962 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_961) with n2q_962 in H. exact H. Qed.
Definition n2r_963 : cres := CK 2639 n2st_962 (StartupHSMach.HSM.cutl HZ 1 n2q_962).
Local Strategy expand [n2r_963].
Definition n2st_963 : acs := StartupHSMach.HSM.hole_st n2r_963 n2st_962.
Local Strategy expand [n2st_963].
Definition n2q_963 : plan := StartupHSMach.HSM.rest 1 n2q_962.
Local Strategy expand [n2q_963].
Lemma n2pc963 : n2r_963 = CErr 4 (PHandoff HZ) n2st_963.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_963)). Qed.
Lemma n2ln963 : StartupHSMach.HSM.lin 1 n2q_962 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e963 : CK 2639 n2st_962 n2q_962 = CK 2638 n2st_963 n2q_963.
Proof. pose proof n2pc963 as H0. unfold n2r_963 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2638 2639 None n2st_962 n2q_962 n2st_963 hz2 n2ln963 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_962) with n2q_963 in H. exact H. Qed.
Definition n2r_964 : cres := CK 2638 n2st_963 (StartupHSMach.HSM.cutl HZ 1 n2q_963).
Local Strategy expand [n2r_964].
Definition n2st_964 : acs := StartupHSMach.HSM.hole_st n2r_964 n2st_963.
Local Strategy expand [n2st_964].
Definition n2q_964 : plan := StartupHSMach.HSM.rest 1 n2q_963.
Local Strategy expand [n2q_964].
Lemma n2pc964 : n2r_964 = CErr 4 (PHandoff HZ) n2st_964.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_964)). Qed.
Lemma n2ln964 : StartupHSMach.HSM.lin 1 n2q_963 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e964 : CK 2638 n2st_963 n2q_963 = CK 2637 n2st_964 n2q_964.
Proof. pose proof n2pc964 as H0. unfold n2r_964 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2637 2638 None n2st_963 n2q_963 n2st_964 hz2 n2ln964 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_963) with n2q_964 in H. exact H. Qed.
Definition n2r_965 : cres := CK 2637 n2st_964 (StartupHSMach.HSM.cutl HZ 1 n2q_964).
Local Strategy expand [n2r_965].
Definition n2st_965 : acs := StartupHSMach.HSM.hole_st n2r_965 n2st_964.
Local Strategy expand [n2st_965].
Definition n2q_965 : plan := StartupHSMach.HSM.rest 1 n2q_964.
Local Strategy expand [n2q_965].
Lemma n2pc965 : n2r_965 = CErr 4 (PHandoff HZ) n2st_965.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_965)). Qed.
Lemma n2ln965 : StartupHSMach.HSM.lin 1 n2q_964 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e965 : CK 2637 n2st_964 n2q_964 = CK 2636 n2st_965 n2q_965.
Proof. pose proof n2pc965 as H0. unfold n2r_965 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2636 2637 None n2st_964 n2q_964 n2st_965 hz2 n2ln965 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_964) with n2q_965 in H. exact H. Qed.
Definition n2r_966 : cres := CK 2636 n2st_965 (StartupHSMach.HSM.cutl HZ 1 n2q_965).
Local Strategy expand [n2r_966].
Definition n2st_966 : acs := StartupHSMach.HSM.hole_st n2r_966 n2st_965.
Local Strategy expand [n2st_966].
Definition n2q_966 : plan := StartupHSMach.HSM.rest 1 n2q_965.
Local Strategy expand [n2q_966].
Lemma n2pc966 : n2r_966 = CErr 4 (PHandoff HZ) n2st_966.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_966)). Qed.
Lemma n2ln966 : StartupHSMach.HSM.lin 1 n2q_965 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e966 : CK 2636 n2st_965 n2q_965 = CK 2635 n2st_966 n2q_966.
Proof. pose proof n2pc966 as H0. unfold n2r_966 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2635 2636 None n2st_965 n2q_965 n2st_966 hz2 n2ln966 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_965) with n2q_966 in H. exact H. Qed.
Definition n2r_967 : cres := CK 2635 n2st_966 (StartupHSMach.HSM.cutl HZ 1 n2q_966).
Local Strategy expand [n2r_967].
Definition n2st_967 : acs := StartupHSMach.HSM.hole_st n2r_967 n2st_966.
Local Strategy expand [n2st_967].
Definition n2q_967 : plan := StartupHSMach.HSM.rest 1 n2q_966.
Local Strategy expand [n2q_967].
Lemma n2pc967 : n2r_967 = CErr 4 (PHandoff HZ) n2st_967.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_967)). Qed.
Lemma n2ln967 : StartupHSMach.HSM.lin 1 n2q_966 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e967 : CK 2635 n2st_966 n2q_966 = CK 2634 n2st_967 n2q_967.
Proof. pose proof n2pc967 as H0. unfold n2r_967 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2634 2635 None n2st_966 n2q_966 n2st_967 hz2 n2ln967 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_966) with n2q_967 in H. exact H. Qed.
Definition n2r_968 : cres := CK 2634 n2st_967 (StartupHSMach.HSM.cutl HZ 1 n2q_967).
Local Strategy expand [n2r_968].
Definition n2st_968 : acs := StartupHSMach.HSM.hole_st n2r_968 n2st_967.
Local Strategy expand [n2st_968].
Definition n2q_968 : plan := StartupHSMach.HSM.rest 1 n2q_967.
Local Strategy expand [n2q_968].
Lemma n2pc968 : n2r_968 = CErr 4 (PHandoff HZ) n2st_968.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_968)). Qed.
Lemma n2ln968 : StartupHSMach.HSM.lin 1 n2q_967 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e968 : CK 2634 n2st_967 n2q_967 = CK 2633 n2st_968 n2q_968.
Proof. pose proof n2pc968 as H0. unfold n2r_968 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2633 2634 None n2st_967 n2q_967 n2st_968 hz2 n2ln968 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_967) with n2q_968 in H. exact H. Qed.
Definition n2r_969 : cres := CK 2633 n2st_968 (StartupHSMach.HSM.cutl HZ 1 n2q_968).
Local Strategy expand [n2r_969].
Definition n2st_969 : acs := StartupHSMach.HSM.hole_st n2r_969 n2st_968.
Local Strategy expand [n2st_969].
Definition n2q_969 : plan := StartupHSMach.HSM.rest 1 n2q_968.
Local Strategy expand [n2q_969].
Lemma n2pc969 : n2r_969 = CErr 4 (PHandoff HZ) n2st_969.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_969)). Qed.
Lemma n2ln969 : StartupHSMach.HSM.lin 1 n2q_968 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e969 : CK 2633 n2st_968 n2q_968 = CK 2632 n2st_969 n2q_969.
Proof. pose proof n2pc969 as H0. unfold n2r_969 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2632 2633 None n2st_968 n2q_968 n2st_969 hz2 n2ln969 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_968) with n2q_969 in H. exact H. Qed.
Definition n2r_970 : cres := CK 2632 n2st_969 (StartupHSMach.HSM.cutl HZ 1 n2q_969).
Local Strategy expand [n2r_970].
Definition n2st_970 : acs := StartupHSMach.HSM.hole_st n2r_970 n2st_969.
Local Strategy expand [n2st_970].
Definition n2q_970 : plan := StartupHSMach.HSM.rest 1 n2q_969.
Local Strategy expand [n2q_970].
Lemma n2pc970 : n2r_970 = CErr 4 (PHandoff HZ) n2st_970.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_970)). Qed.
Lemma n2ln970 : StartupHSMach.HSM.lin 1 n2q_969 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e970 : CK 2632 n2st_969 n2q_969 = CK 2631 n2st_970 n2q_970.
Proof. pose proof n2pc970 as H0. unfold n2r_970 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2631 2632 None n2st_969 n2q_969 n2st_970 hz2 n2ln970 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_969) with n2q_970 in H. exact H. Qed.
Definition n2r_971 : cres := CK 2631 n2st_970 (StartupHSMach.HSM.cutl HZ 1 n2q_970).
Local Strategy expand [n2r_971].
Definition n2st_971 : acs := StartupHSMach.HSM.hole_st n2r_971 n2st_970.
Local Strategy expand [n2st_971].
Definition n2q_971 : plan := StartupHSMach.HSM.rest 1 n2q_970.
Local Strategy expand [n2q_971].
Lemma n2pc971 : n2r_971 = CErr 4 (PHandoff HZ) n2st_971.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_971)). Qed.
Lemma n2ln971 : StartupHSMach.HSM.lin 1 n2q_970 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e971 : CK 2631 n2st_970 n2q_970 = CK 2630 n2st_971 n2q_971.
Proof. pose proof n2pc971 as H0. unfold n2r_971 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2630 2631 None n2st_970 n2q_970 n2st_971 hz2 n2ln971 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_970) with n2q_971 in H. exact H. Qed.
Definition n2r_972 : cres := CK 2630 n2st_971 (StartupHSMach.HSM.cutl HZ 1 n2q_971).
Local Strategy expand [n2r_972].
Definition n2st_972 : acs := StartupHSMach.HSM.hole_st n2r_972 n2st_971.
Local Strategy expand [n2st_972].
Definition n2q_972 : plan := StartupHSMach.HSM.rest 1 n2q_971.
Local Strategy expand [n2q_972].
Lemma n2pc972 : n2r_972 = CErr 4 (PHandoff HZ) n2st_972.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_972)). Qed.
Lemma n2ln972 : StartupHSMach.HSM.lin 1 n2q_971 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e972 : CK 2630 n2st_971 n2q_971 = CK 2629 n2st_972 n2q_972.
Proof. pose proof n2pc972 as H0. unfold n2r_972 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2629 2630 None n2st_971 n2q_971 n2st_972 hz2 n2ln972 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_971) with n2q_972 in H. exact H. Qed.
Definition n2r_973 : cres := CK 2629 n2st_972 (StartupHSMach.HSM.cutl HZ 1 n2q_972).
Local Strategy expand [n2r_973].
Definition n2st_973 : acs := StartupHSMach.HSM.hole_st n2r_973 n2st_972.
Local Strategy expand [n2st_973].
Definition n2q_973 : plan := StartupHSMach.HSM.rest 1 n2q_972.
Local Strategy expand [n2q_973].
Lemma n2pc973 : n2r_973 = CErr 4 (PHandoff HZ) n2st_973.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_973)). Qed.
Lemma n2ln973 : StartupHSMach.HSM.lin 1 n2q_972 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e973 : CK 2629 n2st_972 n2q_972 = CK 2628 n2st_973 n2q_973.
Proof. pose proof n2pc973 as H0. unfold n2r_973 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2628 2629 None n2st_972 n2q_972 n2st_973 hz2 n2ln973 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_972) with n2q_973 in H. exact H. Qed.
Definition n2r_974 : cres := CK 2628 n2st_973 (StartupHSMach.HSM.cutl HZ 1 n2q_973).
Local Strategy expand [n2r_974].
Definition n2st_974 : acs := StartupHSMach.HSM.hole_st n2r_974 n2st_973.
Local Strategy expand [n2st_974].
Definition n2q_974 : plan := StartupHSMach.HSM.rest 1 n2q_973.
Local Strategy expand [n2q_974].
Lemma n2pc974 : n2r_974 = CErr 4 (PHandoff HZ) n2st_974.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_974)). Qed.
Lemma n2ln974 : StartupHSMach.HSM.lin 1 n2q_973 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e974 : CK 2628 n2st_973 n2q_973 = CK 2627 n2st_974 n2q_974.
Proof. pose proof n2pc974 as H0. unfold n2r_974 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2627 2628 None n2st_973 n2q_973 n2st_974 hz2 n2ln974 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_973) with n2q_974 in H. exact H. Qed.
Definition n2r_975 : cres := CK 2627 n2st_974 (StartupHSMach.HSM.cutl HZ 1 n2q_974).
Local Strategy expand [n2r_975].
Definition n2st_975 : acs := StartupHSMach.HSM.hole_st n2r_975 n2st_974.
Local Strategy expand [n2st_975].
Definition n2q_975 : plan := StartupHSMach.HSM.rest 1 n2q_974.
Local Strategy expand [n2q_975].
Lemma n2pc975 : n2r_975 = CErr 4 (PHandoff HZ) n2st_975.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_975)). Qed.
Lemma n2ln975 : StartupHSMach.HSM.lin 1 n2q_974 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e975 : CK 2627 n2st_974 n2q_974 = CK 2626 n2st_975 n2q_975.
Proof. pose proof n2pc975 as H0. unfold n2r_975 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2626 2627 None n2st_974 n2q_974 n2st_975 hz2 n2ln975 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_974) with n2q_975 in H. exact H. Qed.
Definition n2r_976 : cres := CK 2626 n2st_975 (StartupHSMach.HSM.cutl HZ 1 n2q_975).
Local Strategy expand [n2r_976].
Definition n2st_976 : acs := StartupHSMach.HSM.hole_st n2r_976 n2st_975.
Local Strategy expand [n2st_976].
Definition n2q_976 : plan := StartupHSMach.HSM.rest 1 n2q_975.
Local Strategy expand [n2q_976].
Lemma n2pc976 : n2r_976 = CErr 4 (PHandoff HZ) n2st_976.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_976)). Qed.
Lemma n2ln976 : StartupHSMach.HSM.lin 1 n2q_975 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e976 : CK 2626 n2st_975 n2q_975 = CK 2625 n2st_976 n2q_976.
Proof. pose proof n2pc976 as H0. unfold n2r_976 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2625 2626 None n2st_975 n2q_975 n2st_976 hz2 n2ln976 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_975) with n2q_976 in H. exact H. Qed.
Definition n2r_977 : cres := CK 2625 n2st_976 (StartupHSMach.HSM.cutl HZ 1 n2q_976).
Local Strategy expand [n2r_977].
Definition n2st_977 : acs := StartupHSMach.HSM.hole_st n2r_977 n2st_976.
Local Strategy expand [n2st_977].
Definition n2q_977 : plan := StartupHSMach.HSM.rest 1 n2q_976.
Local Strategy expand [n2q_977].
Lemma n2pc977 : n2r_977 = CErr 4 (PHandoff HZ) n2st_977.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_977)). Qed.
Lemma n2ln977 : StartupHSMach.HSM.lin 1 n2q_976 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e977 : CK 2625 n2st_976 n2q_976 = CK 2624 n2st_977 n2q_977.
Proof. pose proof n2pc977 as H0. unfold n2r_977 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2624 2625 None n2st_976 n2q_976 n2st_977 hz2 n2ln977 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_976) with n2q_977 in H. exact H. Qed.
Definition n2r_978 : cres := CK 2624 n2st_977 (StartupHSMach.HSM.cutl HZ 1 n2q_977).
Local Strategy expand [n2r_978].
Definition n2st_978 : acs := StartupHSMach.HSM.hole_st n2r_978 n2st_977.
Local Strategy expand [n2st_978].
Definition n2q_978 : plan := StartupHSMach.HSM.rest 1 n2q_977.
Local Strategy expand [n2q_978].
Lemma n2pc978 : n2r_978 = CErr 4 (PHandoff HZ) n2st_978.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_978)). Qed.
Lemma n2ln978 : StartupHSMach.HSM.lin 1 n2q_977 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e978 : CK 2624 n2st_977 n2q_977 = CK 2623 n2st_978 n2q_978.
Proof. pose proof n2pc978 as H0. unfold n2r_978 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2623 2624 None n2st_977 n2q_977 n2st_978 hz2 n2ln978 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_977) with n2q_978 in H. exact H. Qed.
Definition n2r_979 : cres := CK 2623 n2st_978 (StartupHSMach.HSM.cutl HZ 1 n2q_978).
Local Strategy expand [n2r_979].
Definition n2st_979 : acs := StartupHSMach.HSM.hole_st n2r_979 n2st_978.
Local Strategy expand [n2st_979].
Definition n2q_979 : plan := StartupHSMach.HSM.rest 1 n2q_978.
Local Strategy expand [n2q_979].
Lemma n2pc979 : n2r_979 = CErr 4 (PHandoff HZ) n2st_979.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_979)). Qed.
Lemma n2ln979 : StartupHSMach.HSM.lin 1 n2q_978 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e979 : CK 2623 n2st_978 n2q_978 = CK 2622 n2st_979 n2q_979.
Proof. pose proof n2pc979 as H0. unfold n2r_979 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2622 2623 None n2st_978 n2q_978 n2st_979 hz2 n2ln979 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_978) with n2q_979 in H. exact H. Qed.
Definition n2r_980 : cres := CK 2622 n2st_979 (StartupHSMach.HSM.cutl HZ 1 n2q_979).
Local Strategy expand [n2r_980].
Definition n2st_980 : acs := StartupHSMach.HSM.hole_st n2r_980 n2st_979.
Local Strategy expand [n2st_980].
Definition n2q_980 : plan := StartupHSMach.HSM.rest 1 n2q_979.
Local Strategy expand [n2q_980].
Lemma n2pc980 : n2r_980 = CErr 4 (PHandoff HZ) n2st_980.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_980)). Qed.
Lemma n2ln980 : StartupHSMach.HSM.lin 1 n2q_979 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e980 : CK 2622 n2st_979 n2q_979 = CK 2621 n2st_980 n2q_980.
Proof. pose proof n2pc980 as H0. unfold n2r_980 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2621 2622 None n2st_979 n2q_979 n2st_980 hz2 n2ln980 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_979) with n2q_980 in H. exact H. Qed.
Definition n2r_981 : cres := CK 2621 n2st_980 (StartupHSMach.HSM.cutl HZ 1 n2q_980).
Local Strategy expand [n2r_981].
Definition n2st_981 : acs := StartupHSMach.HSM.hole_st n2r_981 n2st_980.
Local Strategy expand [n2st_981].
Definition n2q_981 : plan := StartupHSMach.HSM.rest 1 n2q_980.
Local Strategy expand [n2q_981].
Lemma n2pc981 : n2r_981 = CErr 4 (PHandoff HZ) n2st_981.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_981)). Qed.
Lemma n2ln981 : StartupHSMach.HSM.lin 1 n2q_980 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e981 : CK 2621 n2st_980 n2q_980 = CK 2620 n2st_981 n2q_981.
Proof. pose proof n2pc981 as H0. unfold n2r_981 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2620 2621 None n2st_980 n2q_980 n2st_981 hz2 n2ln981 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_980) with n2q_981 in H. exact H. Qed.
Definition n2r_982 : cres := CK 2620 n2st_981 (StartupHSMach.HSM.cutl HZ 1 n2q_981).
Local Strategy expand [n2r_982].
Definition n2st_982 : acs := StartupHSMach.HSM.hole_st n2r_982 n2st_981.
Local Strategy expand [n2st_982].
Definition n2q_982 : plan := StartupHSMach.HSM.rest 1 n2q_981.
Local Strategy expand [n2q_982].
Lemma n2pc982 : n2r_982 = CErr 4 (PHandoff HZ) n2st_982.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_982)). Qed.
Lemma n2ln982 : StartupHSMach.HSM.lin 1 n2q_981 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e982 : CK 2620 n2st_981 n2q_981 = CK 2619 n2st_982 n2q_982.
Proof. pose proof n2pc982 as H0. unfold n2r_982 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2619 2620 None n2st_981 n2q_981 n2st_982 hz2 n2ln982 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_981) with n2q_982 in H. exact H. Qed.
Definition n2r_983 : cres := CK 2619 n2st_982 (StartupHSMach.HSM.cutl HZ 1 n2q_982).
Local Strategy expand [n2r_983].
Definition n2st_983 : acs := StartupHSMach.HSM.hole_st n2r_983 n2st_982.
Local Strategy expand [n2st_983].
Definition n2q_983 : plan := StartupHSMach.HSM.rest 1 n2q_982.
Local Strategy expand [n2q_983].
Lemma n2pc983 : n2r_983 = CErr 4 (PHandoff HZ) n2st_983.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_983)). Qed.
Lemma n2ln983 : StartupHSMach.HSM.lin 1 n2q_982 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e983 : CK 2619 n2st_982 n2q_982 = CK 2618 n2st_983 n2q_983.
Proof. pose proof n2pc983 as H0. unfold n2r_983 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2618 2619 None n2st_982 n2q_982 n2st_983 hz2 n2ln983 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_982) with n2q_983 in H. exact H. Qed.
Definition n2r_984 : cres := CK 2618 n2st_983 (StartupHSMach.HSM.cutl HZ 1 n2q_983).
Local Strategy expand [n2r_984].
Definition n2st_984 : acs := StartupHSMach.HSM.hole_st n2r_984 n2st_983.
Local Strategy expand [n2st_984].
Definition n2q_984 : plan := StartupHSMach.HSM.rest 1 n2q_983.
Local Strategy expand [n2q_984].
Lemma n2pc984 : n2r_984 = CErr 4 (PHandoff HZ) n2st_984.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_984)). Qed.
Lemma n2ln984 : StartupHSMach.HSM.lin 1 n2q_983 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e984 : CK 2618 n2st_983 n2q_983 = CK 2617 n2st_984 n2q_984.
Proof. pose proof n2pc984 as H0. unfold n2r_984 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2617 2618 None n2st_983 n2q_983 n2st_984 hz2 n2ln984 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_983) with n2q_984 in H. exact H. Qed.
Definition n2r_985 : cres := CK 2617 n2st_984 (StartupHSMach.HSM.cutl HZ 1 n2q_984).
Local Strategy expand [n2r_985].
Definition n2st_985 : acs := StartupHSMach.HSM.hole_st n2r_985 n2st_984.
Local Strategy expand [n2st_985].
Definition n2q_985 : plan := StartupHSMach.HSM.rest 1 n2q_984.
Local Strategy expand [n2q_985].
Lemma n2pc985 : n2r_985 = CErr 4 (PHandoff HZ) n2st_985.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_985)). Qed.
Lemma n2ln985 : StartupHSMach.HSM.lin 1 n2q_984 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e985 : CK 2617 n2st_984 n2q_984 = CK 2616 n2st_985 n2q_985.
Proof. pose proof n2pc985 as H0. unfold n2r_985 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2616 2617 None n2st_984 n2q_984 n2st_985 hz2 n2ln985 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_984) with n2q_985 in H. exact H. Qed.
Definition n2r_986 : cres := CK 2616 n2st_985 (StartupHSMach.HSM.cutl HZ 1 n2q_985).
Local Strategy expand [n2r_986].
Definition n2st_986 : acs := StartupHSMach.HSM.hole_st n2r_986 n2st_985.
Local Strategy expand [n2st_986].
Definition n2q_986 : plan := StartupHSMach.HSM.rest 1 n2q_985.
Local Strategy expand [n2q_986].
Lemma n2pc986 : n2r_986 = CErr 4 (PHandoff HZ) n2st_986.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_986)). Qed.
Lemma n2ln986 : StartupHSMach.HSM.lin 1 n2q_985 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e986 : CK 2616 n2st_985 n2q_985 = CK 2615 n2st_986 n2q_986.
Proof. pose proof n2pc986 as H0. unfold n2r_986 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2615 2616 None n2st_985 n2q_985 n2st_986 hz2 n2ln986 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_985) with n2q_986 in H. exact H. Qed.
Definition n2r_987 : cres := CK 2615 n2st_986 (StartupHSMach.HSM.cutl HZ 1 n2q_986).
Local Strategy expand [n2r_987].
Definition n2st_987 : acs := StartupHSMach.HSM.hole_st n2r_987 n2st_986.
Local Strategy expand [n2st_987].
Definition n2q_987 : plan := StartupHSMach.HSM.rest 1 n2q_986.
Local Strategy expand [n2q_987].
Lemma n2pc987 : n2r_987 = CErr 4 (PHandoff HZ) n2st_987.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_987)). Qed.
Lemma n2ln987 : StartupHSMach.HSM.lin 1 n2q_986 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e987 : CK 2615 n2st_986 n2q_986 = CK 2614 n2st_987 n2q_987.
Proof. pose proof n2pc987 as H0. unfold n2r_987 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2614 2615 None n2st_986 n2q_986 n2st_987 hz2 n2ln987 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_986) with n2q_987 in H. exact H. Qed.
Definition n2r_988 : cres := CK 2614 n2st_987 (StartupHSMach.HSM.cutl HZ 1 n2q_987).
Local Strategy expand [n2r_988].
Definition n2st_988 : acs := StartupHSMach.HSM.hole_st n2r_988 n2st_987.
Local Strategy expand [n2st_988].
Definition n2q_988 : plan := StartupHSMach.HSM.rest 1 n2q_987.
Local Strategy expand [n2q_988].
Lemma n2pc988 : n2r_988 = CErr 4 (PHandoff HZ) n2st_988.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_988)). Qed.
Lemma n2ln988 : StartupHSMach.HSM.lin 1 n2q_987 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e988 : CK 2614 n2st_987 n2q_987 = CK 2613 n2st_988 n2q_988.
Proof. pose proof n2pc988 as H0. unfold n2r_988 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2613 2614 None n2st_987 n2q_987 n2st_988 hz2 n2ln988 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_987) with n2q_988 in H. exact H. Qed.
Definition n2r_989 : cres := CK 2613 n2st_988 (StartupHSMach.HSM.cutl HZ 1 n2q_988).
Local Strategy expand [n2r_989].
Definition n2st_989 : acs := StartupHSMach.HSM.hole_st n2r_989 n2st_988.
Local Strategy expand [n2st_989].
Definition n2q_989 : plan := StartupHSMach.HSM.rest 1 n2q_988.
Local Strategy expand [n2q_989].
Lemma n2pc989 : n2r_989 = CErr 4 (PHandoff HZ) n2st_989.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_989)). Qed.
Lemma n2ln989 : StartupHSMach.HSM.lin 1 n2q_988 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e989 : CK 2613 n2st_988 n2q_988 = CK 2612 n2st_989 n2q_989.
Proof. pose proof n2pc989 as H0. unfold n2r_989 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2612 2613 None n2st_988 n2q_988 n2st_989 hz2 n2ln989 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_988) with n2q_989 in H. exact H. Qed.
Definition n2r_990 : cres := CK 2612 n2st_989 (StartupHSMach.HSM.cutl HZ 1 n2q_989).
Local Strategy expand [n2r_990].
Definition n2st_990 : acs := StartupHSMach.HSM.hole_st n2r_990 n2st_989.
Local Strategy expand [n2st_990].
Definition n2q_990 : plan := StartupHSMach.HSM.rest 1 n2q_989.
Local Strategy expand [n2q_990].
Lemma n2pc990 : n2r_990 = CErr 4 (PHandoff HZ) n2st_990.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_990)). Qed.
Lemma n2ln990 : StartupHSMach.HSM.lin 1 n2q_989 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e990 : CK 2612 n2st_989 n2q_989 = CK 2611 n2st_990 n2q_990.
Proof. pose proof n2pc990 as H0. unfold n2r_990 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2611 2612 None n2st_989 n2q_989 n2st_990 hz2 n2ln990 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_989) with n2q_990 in H. exact H. Qed.
Definition n2r_991 : cres := CK 2611 n2st_990 (StartupHSMach.HSM.cutl HZ 1 n2q_990).
Local Strategy expand [n2r_991].
Definition n2st_991 : acs := StartupHSMach.HSM.hole_st n2r_991 n2st_990.
Local Strategy expand [n2st_991].
Definition n2q_991 : plan := StartupHSMach.HSM.rest 1 n2q_990.
Local Strategy expand [n2q_991].
Lemma n2pc991 : n2r_991 = CErr 4 (PHandoff HZ) n2st_991.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_991)). Qed.
Lemma n2ln991 : StartupHSMach.HSM.lin 1 n2q_990 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e991 : CK 2611 n2st_990 n2q_990 = CK 2610 n2st_991 n2q_991.
Proof. pose proof n2pc991 as H0. unfold n2r_991 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2610 2611 None n2st_990 n2q_990 n2st_991 hz2 n2ln991 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_990) with n2q_991 in H. exact H. Qed.
Definition n2r_992 : cres := CK 2610 n2st_991 (StartupHSMach.HSM.cutl HZ 1 n2q_991).
Local Strategy expand [n2r_992].
Definition n2st_992 : acs := StartupHSMach.HSM.hole_st n2r_992 n2st_991.
Local Strategy expand [n2st_992].
Definition n2q_992 : plan := StartupHSMach.HSM.rest 1 n2q_991.
Local Strategy expand [n2q_992].
Lemma n2pc992 : n2r_992 = CErr 4 (PHandoff HZ) n2st_992.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_992)). Qed.
Lemma n2ln992 : StartupHSMach.HSM.lin 1 n2q_991 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e992 : CK 2610 n2st_991 n2q_991 = CK 2609 n2st_992 n2q_992.
Proof. pose proof n2pc992 as H0. unfold n2r_992 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2609 2610 None n2st_991 n2q_991 n2st_992 hz2 n2ln992 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_991) with n2q_992 in H. exact H. Qed.
Definition n2r_993 : cres := CK 2609 n2st_992 (StartupHSMach.HSM.cutl HZ 1 n2q_992).
Local Strategy expand [n2r_993].
Definition n2st_993 : acs := StartupHSMach.HSM.hole_st n2r_993 n2st_992.
Local Strategy expand [n2st_993].
Definition n2q_993 : plan := StartupHSMach.HSM.rest 1 n2q_992.
Local Strategy expand [n2q_993].
Lemma n2pc993 : n2r_993 = CErr 4 (PHandoff HZ) n2st_993.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_993)). Qed.
Lemma n2ln993 : StartupHSMach.HSM.lin 1 n2q_992 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e993 : CK 2609 n2st_992 n2q_992 = CK 2608 n2st_993 n2q_993.
Proof. pose proof n2pc993 as H0. unfold n2r_993 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2608 2609 None n2st_992 n2q_992 n2st_993 hz2 n2ln993 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_992) with n2q_993 in H. exact H. Qed.
Definition n2r_994 : cres := CK 2608 n2st_993 (StartupHSMach.HSM.cutl HZ 1 n2q_993).
Local Strategy expand [n2r_994].
Definition n2st_994 : acs := StartupHSMach.HSM.hole_st n2r_994 n2st_993.
Local Strategy expand [n2st_994].
Definition n2q_994 : plan := StartupHSMach.HSM.rest 1 n2q_993.
Local Strategy expand [n2q_994].
Lemma n2pc994 : n2r_994 = CErr 4 (PHandoff HZ) n2st_994.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_994)). Qed.
Lemma n2ln994 : StartupHSMach.HSM.lin 1 n2q_993 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e994 : CK 2608 n2st_993 n2q_993 = CK 2607 n2st_994 n2q_994.
Proof. pose proof n2pc994 as H0. unfold n2r_994 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2607 2608 None n2st_993 n2q_993 n2st_994 hz2 n2ln994 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_993) with n2q_994 in H. exact H. Qed.
Definition n2r_995 : cres := CK 2607 n2st_994 (StartupHSMach.HSM.cutl HZ 1 n2q_994).
Local Strategy expand [n2r_995].
Definition n2st_995 : acs := StartupHSMach.HSM.hole_st n2r_995 n2st_994.
Local Strategy expand [n2st_995].
Definition n2q_995 : plan := StartupHSMach.HSM.rest 1 n2q_994.
Local Strategy expand [n2q_995].
Lemma n2pc995 : n2r_995 = CErr 4 (PHandoff HZ) n2st_995.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_995)). Qed.
Lemma n2ln995 : StartupHSMach.HSM.lin 1 n2q_994 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e995 : CK 2607 n2st_994 n2q_994 = CK 2606 n2st_995 n2q_995.
Proof. pose proof n2pc995 as H0. unfold n2r_995 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2606 2607 None n2st_994 n2q_994 n2st_995 hz2 n2ln995 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_994) with n2q_995 in H. exact H. Qed.
Definition n2r_996 : cres := CK 2606 n2st_995 (StartupHSMach.HSM.cutl HZ 1 n2q_995).
Local Strategy expand [n2r_996].
Definition n2st_996 : acs := StartupHSMach.HSM.hole_st n2r_996 n2st_995.
Local Strategy expand [n2st_996].
Definition n2q_996 : plan := StartupHSMach.HSM.rest 1 n2q_995.
Local Strategy expand [n2q_996].
Lemma n2pc996 : n2r_996 = CErr 4 (PHandoff HZ) n2st_996.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_996)). Qed.
Lemma n2ln996 : StartupHSMach.HSM.lin 1 n2q_995 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e996 : CK 2606 n2st_995 n2q_995 = CK 2605 n2st_996 n2q_996.
Proof. pose proof n2pc996 as H0. unfold n2r_996 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2605 2606 None n2st_995 n2q_995 n2st_996 hz2 n2ln996 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_995) with n2q_996 in H. exact H. Qed.
Definition n2r_997 : cres := CK 2605 n2st_996 (StartupHSMach.HSM.cutl HZ 1 n2q_996).
Local Strategy expand [n2r_997].
Definition n2st_997 : acs := StartupHSMach.HSM.hole_st n2r_997 n2st_996.
Local Strategy expand [n2st_997].
Definition n2q_997 : plan := StartupHSMach.HSM.rest 1 n2q_996.
Local Strategy expand [n2q_997].
Lemma n2pc997 : n2r_997 = CErr 4 (PHandoff HZ) n2st_997.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_997)). Qed.
Lemma n2ln997 : StartupHSMach.HSM.lin 1 n2q_996 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e997 : CK 2605 n2st_996 n2q_996 = CK 2604 n2st_997 n2q_997.
Proof. pose proof n2pc997 as H0. unfold n2r_997 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2604 2605 None n2st_996 n2q_996 n2st_997 hz2 n2ln997 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_996) with n2q_997 in H. exact H. Qed.
Definition n2r_998 : cres := CK 2604 n2st_997 (StartupHSMach.HSM.cutl HZ 1 n2q_997).
Local Strategy expand [n2r_998].
Definition n2st_998 : acs := StartupHSMach.HSM.hole_st n2r_998 n2st_997.
Local Strategy expand [n2st_998].
Definition n2q_998 : plan := StartupHSMach.HSM.rest 1 n2q_997.
Local Strategy expand [n2q_998].
Lemma n2pc998 : n2r_998 = CErr 4 (PHandoff HZ) n2st_998.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_998)). Qed.
Lemma n2ln998 : StartupHSMach.HSM.lin 1 n2q_997 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e998 : CK 2604 n2st_997 n2q_997 = CK 2603 n2st_998 n2q_998.
Proof. pose proof n2pc998 as H0. unfold n2r_998 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2603 2604 None n2st_997 n2q_997 n2st_998 hz2 n2ln998 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_997) with n2q_998 in H. exact H. Qed.
Definition n2r_999 : cres := CK 2603 n2st_998 (StartupHSMach.HSM.cutl HZ 1 n2q_998).
Local Strategy expand [n2r_999].
Definition n2st_999 : acs := StartupHSMach.HSM.hole_st n2r_999 n2st_998.
Local Strategy expand [n2st_999].
Definition n2q_999 : plan := StartupHSMach.HSM.rest 1 n2q_998.
Local Strategy expand [n2q_999].
Lemma n2pc999 : n2r_999 = CErr 4 (PHandoff HZ) n2st_999.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_999)). Qed.
Lemma n2ln999 : StartupHSMach.HSM.lin 1 n2q_998 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e999 : CK 2603 n2st_998 n2q_998 = CK 2602 n2st_999 n2q_999.
Proof. pose proof n2pc999 as H0. unfold n2r_999 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2602 2603 None n2st_998 n2q_998 n2st_999 hz2 n2ln999 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_998) with n2q_999 in H. exact H. Qed.
Definition n2r_1000 : cres := CK 2602 n2st_999 (StartupHSMach.HSM.cutl HZ 1 n2q_999).
Local Strategy expand [n2r_1000].
Definition n2st_1000 : acs := StartupHSMach.HSM.hole_st n2r_1000 n2st_999.
Local Strategy expand [n2st_1000].
Definition n2q_1000 : plan := StartupHSMach.HSM.rest 1 n2q_999.
Local Strategy expand [n2q_1000].
Lemma n2pc1000 : n2r_1000 = CErr 4 (PHandoff HZ) n2st_1000.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1000)). Qed.
Lemma n2ln1000 : StartupHSMach.HSM.lin 1 n2q_999 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1000 : CK 2602 n2st_999 n2q_999 = CK 2601 n2st_1000 n2q_1000.
Proof. pose proof n2pc1000 as H0. unfold n2r_1000 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2601 2602 None n2st_999 n2q_999 n2st_1000 hz2 n2ln1000 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_999) with n2q_1000 in H. exact H. Qed.
Definition n2r_1001 : cres := CK 2601 n2st_1000 (StartupHSMach.HSM.cutl HZ 1 n2q_1000).
Local Strategy expand [n2r_1001].
Definition n2st_1001 : acs := StartupHSMach.HSM.hole_st n2r_1001 n2st_1000.
Local Strategy expand [n2st_1001].
Definition n2q_1001 : plan := StartupHSMach.HSM.rest 1 n2q_1000.
Local Strategy expand [n2q_1001].
Lemma n2pc1001 : n2r_1001 = CErr 4 (PHandoff HZ) n2st_1001.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1001)). Qed.
Lemma n2ln1001 : StartupHSMach.HSM.lin 1 n2q_1000 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1001 : CK 2601 n2st_1000 n2q_1000 = CK 2600 n2st_1001 n2q_1001.
Proof. pose proof n2pc1001 as H0. unfold n2r_1001 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2600 2601 None n2st_1000 n2q_1000 n2st_1001 hz2 n2ln1001 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1000) with n2q_1001 in H. exact H. Qed.
Definition n2r_1002 : cres := CK 2600 n2st_1001 (StartupHSMach.HSM.cutl HZ 1 n2q_1001).
Local Strategy expand [n2r_1002].
Definition n2st_1002 : acs := StartupHSMach.HSM.hole_st n2r_1002 n2st_1001.
Local Strategy expand [n2st_1002].
Definition n2q_1002 : plan := StartupHSMach.HSM.rest 1 n2q_1001.
Local Strategy expand [n2q_1002].
Lemma n2pc1002 : n2r_1002 = CErr 4 (PHandoff HZ) n2st_1002.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1002)). Qed.
Lemma n2ln1002 : StartupHSMach.HSM.lin 1 n2q_1001 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1002 : CK 2600 n2st_1001 n2q_1001 = CK 2599 n2st_1002 n2q_1002.
Proof. pose proof n2pc1002 as H0. unfold n2r_1002 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2599 2600 None n2st_1001 n2q_1001 n2st_1002 hz2 n2ln1002 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1001) with n2q_1002 in H. exact H. Qed.
Definition n2r_1003 : cres := CK 2599 n2st_1002 (StartupHSMach.HSM.cutl HZ 1 n2q_1002).
Local Strategy expand [n2r_1003].
Definition n2st_1003 : acs := StartupHSMach.HSM.hole_st n2r_1003 n2st_1002.
Local Strategy expand [n2st_1003].
Definition n2q_1003 : plan := StartupHSMach.HSM.rest 1 n2q_1002.
Local Strategy expand [n2q_1003].
Lemma n2pc1003 : n2r_1003 = CErr 4 (PHandoff HZ) n2st_1003.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1003)). Qed.
Lemma n2ln1003 : StartupHSMach.HSM.lin 1 n2q_1002 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1003 : CK 2599 n2st_1002 n2q_1002 = CK 2598 n2st_1003 n2q_1003.
Proof. pose proof n2pc1003 as H0. unfold n2r_1003 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2598 2599 None n2st_1002 n2q_1002 n2st_1003 hz2 n2ln1003 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1002) with n2q_1003 in H. exact H. Qed.
Definition n2r_1004 : cres := CK 2598 n2st_1003 (StartupHSMach.HSM.cutl HZ 1 n2q_1003).
Local Strategy expand [n2r_1004].
Definition n2st_1004 : acs := StartupHSMach.HSM.hole_st n2r_1004 n2st_1003.
Local Strategy expand [n2st_1004].
Definition n2q_1004 : plan := StartupHSMach.HSM.rest 1 n2q_1003.
Local Strategy expand [n2q_1004].
Lemma n2pc1004 : n2r_1004 = CErr 4 (PHandoff HZ) n2st_1004.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1004)). Qed.
Lemma n2ln1004 : StartupHSMach.HSM.lin 1 n2q_1003 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1004 : CK 2598 n2st_1003 n2q_1003 = CK 2597 n2st_1004 n2q_1004.
Proof. pose proof n2pc1004 as H0. unfold n2r_1004 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2597 2598 None n2st_1003 n2q_1003 n2st_1004 hz2 n2ln1004 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1003) with n2q_1004 in H. exact H. Qed.
Definition n2r_1005 : cres := CK 2597 n2st_1004 (StartupHSMach.HSM.cutl HZ 1 n2q_1004).
Local Strategy expand [n2r_1005].
Definition n2st_1005 : acs := StartupHSMach.HSM.hole_st n2r_1005 n2st_1004.
Local Strategy expand [n2st_1005].
Definition n2q_1005 : plan := StartupHSMach.HSM.rest 1 n2q_1004.
Local Strategy expand [n2q_1005].
Lemma n2pc1005 : n2r_1005 = CErr 4 (PHandoff HZ) n2st_1005.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1005)). Qed.
Lemma n2ln1005 : StartupHSMach.HSM.lin 1 n2q_1004 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1005 : CK 2597 n2st_1004 n2q_1004 = CK 2596 n2st_1005 n2q_1005.
Proof. pose proof n2pc1005 as H0. unfold n2r_1005 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2596 2597 None n2st_1004 n2q_1004 n2st_1005 hz2 n2ln1005 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1004) with n2q_1005 in H. exact H. Qed.
Definition n2r_1006 : cres := CK 2596 n2st_1005 (StartupHSMach.HSM.cutl HZ 1 n2q_1005).
Local Strategy expand [n2r_1006].
Definition n2st_1006 : acs := StartupHSMach.HSM.hole_st n2r_1006 n2st_1005.
Local Strategy expand [n2st_1006].
Definition n2q_1006 : plan := StartupHSMach.HSM.rest 1 n2q_1005.
Local Strategy expand [n2q_1006].
Lemma n2pc1006 : n2r_1006 = CErr 4 (PHandoff HZ) n2st_1006.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1006)). Qed.
Lemma n2ln1006 : StartupHSMach.HSM.lin 1 n2q_1005 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1006 : CK 2596 n2st_1005 n2q_1005 = CK 2595 n2st_1006 n2q_1006.
Proof. pose proof n2pc1006 as H0. unfold n2r_1006 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2595 2596 None n2st_1005 n2q_1005 n2st_1006 hz2 n2ln1006 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1005) with n2q_1006 in H. exact H. Qed.
Definition n2r_1007 : cres := CK 2595 n2st_1006 (StartupHSMach.HSM.cutl HZ 1 n2q_1006).
Local Strategy expand [n2r_1007].
Definition n2st_1007 : acs := StartupHSMach.HSM.hole_st n2r_1007 n2st_1006.
Local Strategy expand [n2st_1007].
Definition n2q_1007 : plan := StartupHSMach.HSM.rest 1 n2q_1006.
Local Strategy expand [n2q_1007].
Lemma n2pc1007 : n2r_1007 = CErr 4 (PHandoff HZ) n2st_1007.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1007)). Qed.
Lemma n2ln1007 : StartupHSMach.HSM.lin 1 n2q_1006 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1007 : CK 2595 n2st_1006 n2q_1006 = CK 2594 n2st_1007 n2q_1007.
Proof. pose proof n2pc1007 as H0. unfold n2r_1007 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2594 2595 None n2st_1006 n2q_1006 n2st_1007 hz2 n2ln1007 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1006) with n2q_1007 in H. exact H. Qed.
Definition n2r_1008 : cres := CK 2594 n2st_1007 (StartupHSMach.HSM.cutl HZ 1 n2q_1007).
Local Strategy expand [n2r_1008].
Definition n2st_1008 : acs := StartupHSMach.HSM.hole_st n2r_1008 n2st_1007.
Local Strategy expand [n2st_1008].
Definition n2q_1008 : plan := StartupHSMach.HSM.rest 1 n2q_1007.
Local Strategy expand [n2q_1008].
Lemma n2pc1008 : n2r_1008 = CErr 4 (PHandoff HZ) n2st_1008.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1008)). Qed.
Lemma n2ln1008 : StartupHSMach.HSM.lin 1 n2q_1007 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1008 : CK 2594 n2st_1007 n2q_1007 = CK 2593 n2st_1008 n2q_1008.
Proof. pose proof n2pc1008 as H0. unfold n2r_1008 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2593 2594 None n2st_1007 n2q_1007 n2st_1008 hz2 n2ln1008 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1007) with n2q_1008 in H. exact H. Qed.
Definition n2r_1009 : cres := CK 2593 n2st_1008 (StartupHSMach.HSM.cutl HZ 1 n2q_1008).
Local Strategy expand [n2r_1009].
Definition n2st_1009 : acs := StartupHSMach.HSM.hole_st n2r_1009 n2st_1008.
Local Strategy expand [n2st_1009].
Definition n2q_1009 : plan := StartupHSMach.HSM.rest 1 n2q_1008.
Local Strategy expand [n2q_1009].
Lemma n2pc1009 : n2r_1009 = CErr 4 (PHandoff HZ) n2st_1009.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1009)). Qed.
Lemma n2ln1009 : StartupHSMach.HSM.lin 1 n2q_1008 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1009 : CK 2593 n2st_1008 n2q_1008 = CK 2592 n2st_1009 n2q_1009.
Proof. pose proof n2pc1009 as H0. unfold n2r_1009 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2592 2593 None n2st_1008 n2q_1008 n2st_1009 hz2 n2ln1009 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1008) with n2q_1009 in H. exact H. Qed.
Definition n2r_1010 : cres := CK 2592 n2st_1009 (StartupHSMach.HSM.cutl HZ 1 n2q_1009).
Local Strategy expand [n2r_1010].
Definition n2st_1010 : acs := StartupHSMach.HSM.hole_st n2r_1010 n2st_1009.
Local Strategy expand [n2st_1010].
Definition n2q_1010 : plan := StartupHSMach.HSM.rest 1 n2q_1009.
Local Strategy expand [n2q_1010].
Lemma n2pc1010 : n2r_1010 = CErr 4 (PHandoff HZ) n2st_1010.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1010)). Qed.
Lemma n2ln1010 : StartupHSMach.HSM.lin 1 n2q_1009 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1010 : CK 2592 n2st_1009 n2q_1009 = CK 2591 n2st_1010 n2q_1010.
Proof. pose proof n2pc1010 as H0. unfold n2r_1010 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2591 2592 None n2st_1009 n2q_1009 n2st_1010 hz2 n2ln1010 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1009) with n2q_1010 in H. exact H. Qed.
Definition n2r_1011 : cres := CK 2591 n2st_1010 (StartupHSMach.HSM.cutl HZ 1 n2q_1010).
Local Strategy expand [n2r_1011].
Definition n2st_1011 : acs := StartupHSMach.HSM.hole_st n2r_1011 n2st_1010.
Local Strategy expand [n2st_1011].
Definition n2q_1011 : plan := StartupHSMach.HSM.rest 1 n2q_1010.
Local Strategy expand [n2q_1011].
Lemma n2pc1011 : n2r_1011 = CErr 4 (PHandoff HZ) n2st_1011.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1011)). Qed.
Lemma n2ln1011 : StartupHSMach.HSM.lin 1 n2q_1010 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1011 : CK 2591 n2st_1010 n2q_1010 = CK 2590 n2st_1011 n2q_1011.
Proof. pose proof n2pc1011 as H0. unfold n2r_1011 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2590 2591 None n2st_1010 n2q_1010 n2st_1011 hz2 n2ln1011 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1010) with n2q_1011 in H. exact H. Qed.
Definition n2r_1012 : cres := CK 2590 n2st_1011 (StartupHSMach.HSM.cutl HZ 1 n2q_1011).
Local Strategy expand [n2r_1012].
Definition n2st_1012 : acs := StartupHSMach.HSM.hole_st n2r_1012 n2st_1011.
Local Strategy expand [n2st_1012].
Definition n2q_1012 : plan := StartupHSMach.HSM.rest 1 n2q_1011.
Local Strategy expand [n2q_1012].
Lemma n2pc1012 : n2r_1012 = CErr 4 (PHandoff HZ) n2st_1012.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1012)). Qed.
Lemma n2ln1012 : StartupHSMach.HSM.lin 1 n2q_1011 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1012 : CK 2590 n2st_1011 n2q_1011 = CK 2589 n2st_1012 n2q_1012.
Proof. pose proof n2pc1012 as H0. unfold n2r_1012 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2589 2590 None n2st_1011 n2q_1011 n2st_1012 hz2 n2ln1012 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1011) with n2q_1012 in H. exact H. Qed.
Definition n2r_1013 : cres := CK 2589 n2st_1012 (StartupHSMach.HSM.cutl HZ 1 n2q_1012).
Local Strategy expand [n2r_1013].
Definition n2st_1013 : acs := StartupHSMach.HSM.hole_st n2r_1013 n2st_1012.
Local Strategy expand [n2st_1013].
Definition n2q_1013 : plan := StartupHSMach.HSM.rest 1 n2q_1012.
Local Strategy expand [n2q_1013].
Lemma n2pc1013 : n2r_1013 = CErr 4 (PHandoff HZ) n2st_1013.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1013)). Qed.
Lemma n2ln1013 : StartupHSMach.HSM.lin 1 n2q_1012 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1013 : CK 2589 n2st_1012 n2q_1012 = CK 2588 n2st_1013 n2q_1013.
Proof. pose proof n2pc1013 as H0. unfold n2r_1013 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2588 2589 None n2st_1012 n2q_1012 n2st_1013 hz2 n2ln1013 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1012) with n2q_1013 in H. exact H. Qed.
Definition n2r_1014 : cres := CK 2588 n2st_1013 (StartupHSMach.HSM.cutl HZ 1 n2q_1013).
Local Strategy expand [n2r_1014].
Definition n2st_1014 : acs := StartupHSMach.HSM.hole_st n2r_1014 n2st_1013.
Local Strategy expand [n2st_1014].
Definition n2q_1014 : plan := StartupHSMach.HSM.rest 1 n2q_1013.
Local Strategy expand [n2q_1014].
Lemma n2pc1014 : n2r_1014 = CErr 4 (PHandoff HZ) n2st_1014.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1014)). Qed.
Lemma n2ln1014 : StartupHSMach.HSM.lin 1 n2q_1013 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1014 : CK 2588 n2st_1013 n2q_1013 = CK 2587 n2st_1014 n2q_1014.
Proof. pose proof n2pc1014 as H0. unfold n2r_1014 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2587 2588 None n2st_1013 n2q_1013 n2st_1014 hz2 n2ln1014 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1013) with n2q_1014 in H. exact H. Qed.
Definition n2r_1015 : cres := CK 2587 n2st_1014 (StartupHSMach.HSM.cutl HZ 1 n2q_1014).
Local Strategy expand [n2r_1015].
Definition n2st_1015 : acs := StartupHSMach.HSM.hole_st n2r_1015 n2st_1014.
Local Strategy expand [n2st_1015].
Definition n2q_1015 : plan := StartupHSMach.HSM.rest 1 n2q_1014.
Local Strategy expand [n2q_1015].
Lemma n2pc1015 : n2r_1015 = CErr 4 (PHandoff HZ) n2st_1015.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1015)). Qed.
Lemma n2ln1015 : StartupHSMach.HSM.lin 1 n2q_1014 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1015 : CK 2587 n2st_1014 n2q_1014 = CK 2586 n2st_1015 n2q_1015.
Proof. pose proof n2pc1015 as H0. unfold n2r_1015 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2586 2587 None n2st_1014 n2q_1014 n2st_1015 hz2 n2ln1015 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1014) with n2q_1015 in H. exact H. Qed.
Definition n2r_1016 : cres := CK 2586 n2st_1015 (StartupHSMach.HSM.cutl HZ 1 n2q_1015).
Local Strategy expand [n2r_1016].
Definition n2st_1016 : acs := StartupHSMach.HSM.hole_st n2r_1016 n2st_1015.
Local Strategy expand [n2st_1016].
Definition n2q_1016 : plan := StartupHSMach.HSM.rest 1 n2q_1015.
Local Strategy expand [n2q_1016].
Lemma n2pc1016 : n2r_1016 = CErr 4 (PHandoff HZ) n2st_1016.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1016)). Qed.
Lemma n2ln1016 : StartupHSMach.HSM.lin 1 n2q_1015 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1016 : CK 2586 n2st_1015 n2q_1015 = CK 2585 n2st_1016 n2q_1016.
Proof. pose proof n2pc1016 as H0. unfold n2r_1016 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2585 2586 None n2st_1015 n2q_1015 n2st_1016 hz2 n2ln1016 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1015) with n2q_1016 in H. exact H. Qed.
Definition n2r_1017 : cres := CK 2585 n2st_1016 (StartupHSMach.HSM.cutl HZ 1 n2q_1016).
Local Strategy expand [n2r_1017].
Definition n2st_1017 : acs := StartupHSMach.HSM.hole_st n2r_1017 n2st_1016.
Local Strategy expand [n2st_1017].
Definition n2q_1017 : plan := StartupHSMach.HSM.rest 1 n2q_1016.
Local Strategy expand [n2q_1017].
Lemma n2pc1017 : n2r_1017 = CErr 4 (PHandoff HZ) n2st_1017.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1017)). Qed.
Lemma n2ln1017 : StartupHSMach.HSM.lin 1 n2q_1016 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1017 : CK 2585 n2st_1016 n2q_1016 = CK 2584 n2st_1017 n2q_1017.
Proof. pose proof n2pc1017 as H0. unfold n2r_1017 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2584 2585 None n2st_1016 n2q_1016 n2st_1017 hz2 n2ln1017 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1016) with n2q_1017 in H. exact H. Qed.
Definition n2r_1018 : cres := CK 2584 n2st_1017 (StartupHSMach.HSM.cutl HZ 1 n2q_1017).
Local Strategy expand [n2r_1018].
Definition n2st_1018 : acs := StartupHSMach.HSM.hole_st n2r_1018 n2st_1017.
Local Strategy expand [n2st_1018].
Definition n2q_1018 : plan := StartupHSMach.HSM.rest 1 n2q_1017.
Local Strategy expand [n2q_1018].
Lemma n2pc1018 : n2r_1018 = CErr 4 (PHandoff HZ) n2st_1018.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1018)). Qed.
Lemma n2ln1018 : StartupHSMach.HSM.lin 1 n2q_1017 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1018 : CK 2584 n2st_1017 n2q_1017 = CK 2583 n2st_1018 n2q_1018.
Proof. pose proof n2pc1018 as H0. unfold n2r_1018 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2583 2584 None n2st_1017 n2q_1017 n2st_1018 hz2 n2ln1018 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1017) with n2q_1018 in H. exact H. Qed.
Definition n2r_1019 : cres := CK 2583 n2st_1018 (StartupHSMach.HSM.cutl HZ 1 n2q_1018).
Local Strategy expand [n2r_1019].
Definition n2st_1019 : acs := StartupHSMach.HSM.hole_st n2r_1019 n2st_1018.
Local Strategy expand [n2st_1019].
Definition n2q_1019 : plan := StartupHSMach.HSM.rest 1 n2q_1018.
Local Strategy expand [n2q_1019].
Lemma n2pc1019 : n2r_1019 = CErr 4 (PHandoff HZ) n2st_1019.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1019)). Qed.
Lemma n2ln1019 : StartupHSMach.HSM.lin 1 n2q_1018 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1019 : CK 2583 n2st_1018 n2q_1018 = CK 2582 n2st_1019 n2q_1019.
Proof. pose proof n2pc1019 as H0. unfold n2r_1019 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2582 2583 None n2st_1018 n2q_1018 n2st_1019 hz2 n2ln1019 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1018) with n2q_1019 in H. exact H. Qed.
Definition n2r_1020 : cres := CK 2582 n2st_1019 (StartupHSMach.HSM.cutl HZ 1 n2q_1019).
Local Strategy expand [n2r_1020].
Definition n2st_1020 : acs := StartupHSMach.HSM.hole_st n2r_1020 n2st_1019.
Local Strategy expand [n2st_1020].
Definition n2q_1020 : plan := StartupHSMach.HSM.rest 1 n2q_1019.
Local Strategy expand [n2q_1020].
Lemma n2pc1020 : n2r_1020 = CErr 4 (PHandoff HZ) n2st_1020.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1020)). Qed.
Lemma n2ln1020 : StartupHSMach.HSM.lin 1 n2q_1019 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1020 : CK 2582 n2st_1019 n2q_1019 = CK 2581 n2st_1020 n2q_1020.
Proof. pose proof n2pc1020 as H0. unfold n2r_1020 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2581 2582 None n2st_1019 n2q_1019 n2st_1020 hz2 n2ln1020 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1019) with n2q_1020 in H. exact H. Qed.
Definition n2r_1021 : cres := CK 2581 n2st_1020 (StartupHSMach.HSM.cutl HZ 1 n2q_1020).
Local Strategy expand [n2r_1021].
Definition n2st_1021 : acs := StartupHSMach.HSM.hole_st n2r_1021 n2st_1020.
Local Strategy expand [n2st_1021].
Definition n2q_1021 : plan := StartupHSMach.HSM.rest 1 n2q_1020.
Local Strategy expand [n2q_1021].
Lemma n2pc1021 : n2r_1021 = CErr 4 (PHandoff HZ) n2st_1021.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1021)). Qed.
Lemma n2ln1021 : StartupHSMach.HSM.lin 1 n2q_1020 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1021 : CK 2581 n2st_1020 n2q_1020 = CK 2580 n2st_1021 n2q_1021.
Proof. pose proof n2pc1021 as H0. unfold n2r_1021 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2580 2581 None n2st_1020 n2q_1020 n2st_1021 hz2 n2ln1021 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1020) with n2q_1021 in H. exact H. Qed.
Definition n2r_1022 : cres := CK 2580 n2st_1021 (StartupHSMach.HSM.cutl HZ 1 n2q_1021).
Local Strategy expand [n2r_1022].
Definition n2st_1022 : acs := StartupHSMach.HSM.hole_st n2r_1022 n2st_1021.
Local Strategy expand [n2st_1022].
Definition n2q_1022 : plan := StartupHSMach.HSM.rest 1 n2q_1021.
Local Strategy expand [n2q_1022].
Lemma n2pc1022 : n2r_1022 = CErr 4 (PHandoff HZ) n2st_1022.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1022)). Qed.
Lemma n2ln1022 : StartupHSMach.HSM.lin 1 n2q_1021 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1022 : CK 2580 n2st_1021 n2q_1021 = CK 2579 n2st_1022 n2q_1022.
Proof. pose proof n2pc1022 as H0. unfold n2r_1022 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2579 2580 None n2st_1021 n2q_1021 n2st_1022 hz2 n2ln1022 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1021) with n2q_1022 in H. exact H. Qed.
Definition n2r_1023 : cres := CK 2579 n2st_1022 (StartupHSMach.HSM.cutl HZ 1 n2q_1022).
Local Strategy expand [n2r_1023].
Definition n2st_1023 : acs := StartupHSMach.HSM.hole_st n2r_1023 n2st_1022.
Local Strategy expand [n2st_1023].
Definition n2q_1023 : plan := StartupHSMach.HSM.rest 1 n2q_1022.
Local Strategy expand [n2q_1023].
Lemma n2pc1023 : n2r_1023 = CErr 4 (PHandoff HZ) n2st_1023.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1023)). Qed.
Lemma n2ln1023 : StartupHSMach.HSM.lin 1 n2q_1022 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1023 : CK 2579 n2st_1022 n2q_1022 = CK 2578 n2st_1023 n2q_1023.
Proof. pose proof n2pc1023 as H0. unfold n2r_1023 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2578 2579 None n2st_1022 n2q_1022 n2st_1023 hz2 n2ln1023 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1022) with n2q_1023 in H. exact H. Qed.
Definition n2r_1024 : cres := CK 2578 n2st_1023 (StartupHSMach.HSM.cutl HZ 1 n2q_1023).
Local Strategy expand [n2r_1024].
Definition n2st_1024 : acs := StartupHSMach.HSM.hole_st n2r_1024 n2st_1023.
Local Strategy expand [n2st_1024].
Definition n2q_1024 : plan := StartupHSMach.HSM.rest 1 n2q_1023.
Local Strategy expand [n2q_1024].
Lemma n2pc1024 : n2r_1024 = CErr 4 (PHandoff HZ) n2st_1024.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1024)). Qed.
Lemma n2ln1024 : StartupHSMach.HSM.lin 1 n2q_1023 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1024 : CK 2578 n2st_1023 n2q_1023 = CK 2577 n2st_1024 n2q_1024.
Proof. pose proof n2pc1024 as H0. unfold n2r_1024 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2577 2578 None n2st_1023 n2q_1023 n2st_1024 hz2 n2ln1024 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1023) with n2q_1024 in H. exact H. Qed.
Definition n2r_1025 : cres := CK 2577 n2st_1024 (StartupHSMach.HSM.cutl HZ 1 n2q_1024).
Local Strategy expand [n2r_1025].
Definition n2st_1025 : acs := StartupHSMach.HSM.hole_st n2r_1025 n2st_1024.
Local Strategy expand [n2st_1025].
Definition n2q_1025 : plan := StartupHSMach.HSM.rest 1 n2q_1024.
Local Strategy expand [n2q_1025].
Lemma n2pc1025 : n2r_1025 = CErr 4 (PHandoff HZ) n2st_1025.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1025)). Qed.
Lemma n2ln1025 : StartupHSMach.HSM.lin 1 n2q_1024 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1025 : CK 2577 n2st_1024 n2q_1024 = CK 2576 n2st_1025 n2q_1025.
Proof. pose proof n2pc1025 as H0. unfold n2r_1025 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2576 2577 None n2st_1024 n2q_1024 n2st_1025 hz2 n2ln1025 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1024) with n2q_1025 in H. exact H. Qed.
Definition n2r_1026 : cres := CK 2576 n2st_1025 (StartupHSMach.HSM.cutl HZ 1 n2q_1025).
Local Strategy expand [n2r_1026].
Definition n2st_1026 : acs := StartupHSMach.HSM.hole_st n2r_1026 n2st_1025.
Local Strategy expand [n2st_1026].
Definition n2q_1026 : plan := StartupHSMach.HSM.rest 1 n2q_1025.
Local Strategy expand [n2q_1026].
Lemma n2pc1026 : n2r_1026 = CErr 4 (PHandoff HZ) n2st_1026.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1026)). Qed.
Lemma n2ln1026 : StartupHSMach.HSM.lin 1 n2q_1025 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1026 : CK 2576 n2st_1025 n2q_1025 = CK 2575 n2st_1026 n2q_1026.
Proof. pose proof n2pc1026 as H0. unfold n2r_1026 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2575 2576 None n2st_1025 n2q_1025 n2st_1026 hz2 n2ln1026 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1025) with n2q_1026 in H. exact H. Qed.
Definition n2r_1027 : cres := CK 2575 n2st_1026 (StartupHSMach.HSM.cutl HZ 1 n2q_1026).
Local Strategy expand [n2r_1027].
Definition n2st_1027 : acs := StartupHSMach.HSM.hole_st n2r_1027 n2st_1026.
Local Strategy expand [n2st_1027].
Definition n2q_1027 : plan := StartupHSMach.HSM.rest 1 n2q_1026.
Local Strategy expand [n2q_1027].
Lemma n2pc1027 : n2r_1027 = CErr 4 (PHandoff HZ) n2st_1027.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1027)). Qed.
Lemma n2ln1027 : StartupHSMach.HSM.lin 1 n2q_1026 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1027 : CK 2575 n2st_1026 n2q_1026 = CK 2574 n2st_1027 n2q_1027.
Proof. pose proof n2pc1027 as H0. unfold n2r_1027 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2574 2575 None n2st_1026 n2q_1026 n2st_1027 hz2 n2ln1027 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1026) with n2q_1027 in H. exact H. Qed.
Definition n2r_1028 : cres := CK 2574 n2st_1027 (StartupHSMach.HSM.cutl HZ 1 n2q_1027).
Local Strategy expand [n2r_1028].
Definition n2st_1028 : acs := StartupHSMach.HSM.hole_st n2r_1028 n2st_1027.
Local Strategy expand [n2st_1028].
Definition n2q_1028 : plan := StartupHSMach.HSM.rest 1 n2q_1027.
Local Strategy expand [n2q_1028].
Lemma n2pc1028 : n2r_1028 = CErr 4 (PHandoff HZ) n2st_1028.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1028)). Qed.
Lemma n2ln1028 : StartupHSMach.HSM.lin 1 n2q_1027 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1028 : CK 2574 n2st_1027 n2q_1027 = CK 2573 n2st_1028 n2q_1028.
Proof. pose proof n2pc1028 as H0. unfold n2r_1028 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2573 2574 None n2st_1027 n2q_1027 n2st_1028 hz2 n2ln1028 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1027) with n2q_1028 in H. exact H. Qed.
Definition n2r_1029 : cres := CK 2573 n2st_1028 (StartupHSMach.HSM.cutl HZ 1 n2q_1028).
Local Strategy expand [n2r_1029].
Definition n2st_1029 : acs := StartupHSMach.HSM.hole_st n2r_1029 n2st_1028.
Local Strategy expand [n2st_1029].
Definition n2q_1029 : plan := StartupHSMach.HSM.rest 1 n2q_1028.
Local Strategy expand [n2q_1029].
Lemma n2pc1029 : n2r_1029 = CErr 4 (PHandoff HZ) n2st_1029.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1029)). Qed.
Lemma n2ln1029 : StartupHSMach.HSM.lin 1 n2q_1028 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1029 : CK 2573 n2st_1028 n2q_1028 = CK 2572 n2st_1029 n2q_1029.
Proof. pose proof n2pc1029 as H0. unfold n2r_1029 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2572 2573 None n2st_1028 n2q_1028 n2st_1029 hz2 n2ln1029 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1028) with n2q_1029 in H. exact H. Qed.
Definition n2r_1030 : cres := CK 2572 n2st_1029 (StartupHSMach.HSM.cutl HZ 1 n2q_1029).
Local Strategy expand [n2r_1030].
Definition n2st_1030 : acs := StartupHSMach.HSM.hole_st n2r_1030 n2st_1029.
Local Strategy expand [n2st_1030].
Definition n2q_1030 : plan := StartupHSMach.HSM.rest 1 n2q_1029.
Local Strategy expand [n2q_1030].
Lemma n2pc1030 : n2r_1030 = CErr 4 (PHandoff HZ) n2st_1030.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1030)). Qed.
Lemma n2ln1030 : StartupHSMach.HSM.lin 1 n2q_1029 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1030 : CK 2572 n2st_1029 n2q_1029 = CK 2571 n2st_1030 n2q_1030.
Proof. pose proof n2pc1030 as H0. unfold n2r_1030 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2571 2572 None n2st_1029 n2q_1029 n2st_1030 hz2 n2ln1030 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1029) with n2q_1030 in H. exact H. Qed.
Definition n2r_1031 : cres := CK 2571 n2st_1030 (StartupHSMach.HSM.cutl HZ 1 n2q_1030).
Local Strategy expand [n2r_1031].
Definition n2st_1031 : acs := StartupHSMach.HSM.hole_st n2r_1031 n2st_1030.
Local Strategy expand [n2st_1031].
Definition n2q_1031 : plan := StartupHSMach.HSM.rest 1 n2q_1030.
Local Strategy expand [n2q_1031].
Lemma n2pc1031 : n2r_1031 = CErr 4 (PHandoff HZ) n2st_1031.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1031)). Qed.
Lemma n2ln1031 : StartupHSMach.HSM.lin 1 n2q_1030 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1031 : CK 2571 n2st_1030 n2q_1030 = CK 2570 n2st_1031 n2q_1031.
Proof. pose proof n2pc1031 as H0. unfold n2r_1031 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2570 2571 None n2st_1030 n2q_1030 n2st_1031 hz2 n2ln1031 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1030) with n2q_1031 in H. exact H. Qed.
Definition n2r_1032 : cres := CK 2570 n2st_1031 (StartupHSMach.HSM.cutl HZ 1 n2q_1031).
Local Strategy expand [n2r_1032].
Definition n2st_1032 : acs := StartupHSMach.HSM.hole_st n2r_1032 n2st_1031.
Local Strategy expand [n2st_1032].
Definition n2q_1032 : plan := StartupHSMach.HSM.rest 1 n2q_1031.
Local Strategy expand [n2q_1032].
Lemma n2pc1032 : n2r_1032 = CErr 4 (PHandoff HZ) n2st_1032.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1032)). Qed.
Lemma n2ln1032 : StartupHSMach.HSM.lin 1 n2q_1031 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1032 : CK 2570 n2st_1031 n2q_1031 = CK 2569 n2st_1032 n2q_1032.
Proof. pose proof n2pc1032 as H0. unfold n2r_1032 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2569 2570 None n2st_1031 n2q_1031 n2st_1032 hz2 n2ln1032 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1031) with n2q_1032 in H. exact H. Qed.
Definition n2r_1033 : cres := CK 2569 n2st_1032 (StartupHSMach.HSM.cutl HZ 1 n2q_1032).
Local Strategy expand [n2r_1033].
Definition n2st_1033 : acs := StartupHSMach.HSM.hole_st n2r_1033 n2st_1032.
Local Strategy expand [n2st_1033].
Definition n2q_1033 : plan := StartupHSMach.HSM.rest 1 n2q_1032.
Local Strategy expand [n2q_1033].
Lemma n2pc1033 : n2r_1033 = CErr 4 (PHandoff HZ) n2st_1033.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1033)). Qed.
Lemma n2ln1033 : StartupHSMach.HSM.lin 1 n2q_1032 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1033 : CK 2569 n2st_1032 n2q_1032 = CK 2568 n2st_1033 n2q_1033.
Proof. pose proof n2pc1033 as H0. unfold n2r_1033 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2568 2569 None n2st_1032 n2q_1032 n2st_1033 hz2 n2ln1033 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1032) with n2q_1033 in H. exact H. Qed.
Definition n2r_1034 : cres := CK 2568 n2st_1033 (StartupHSMach.HSM.cutl HZ 1 n2q_1033).
Local Strategy expand [n2r_1034].
Definition n2st_1034 : acs := StartupHSMach.HSM.hole_st n2r_1034 n2st_1033.
Local Strategy expand [n2st_1034].
Definition n2q_1034 : plan := StartupHSMach.HSM.rest 1 n2q_1033.
Local Strategy expand [n2q_1034].
Lemma n2pc1034 : n2r_1034 = CErr 4 (PHandoff HZ) n2st_1034.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1034)). Qed.
Lemma n2ln1034 : StartupHSMach.HSM.lin 1 n2q_1033 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1034 : CK 2568 n2st_1033 n2q_1033 = CK 2567 n2st_1034 n2q_1034.
Proof. pose proof n2pc1034 as H0. unfold n2r_1034 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2567 2568 None n2st_1033 n2q_1033 n2st_1034 hz2 n2ln1034 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1033) with n2q_1034 in H. exact H. Qed.
Definition n2r_1035 : cres := CK 2567 n2st_1034 (StartupHSMach.HSM.cutl HZ 1 n2q_1034).
Local Strategy expand [n2r_1035].
Definition n2st_1035 : acs := StartupHSMach.HSM.hole_st n2r_1035 n2st_1034.
Local Strategy expand [n2st_1035].
Definition n2q_1035 : plan := StartupHSMach.HSM.rest 1 n2q_1034.
Local Strategy expand [n2q_1035].
Lemma n2pc1035 : n2r_1035 = CErr 4 (PHandoff HZ) n2st_1035.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1035)). Qed.
Lemma n2ln1035 : StartupHSMach.HSM.lin 1 n2q_1034 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1035 : CK 2567 n2st_1034 n2q_1034 = CK 2566 n2st_1035 n2q_1035.
Proof. pose proof n2pc1035 as H0. unfold n2r_1035 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2566 2567 None n2st_1034 n2q_1034 n2st_1035 hz2 n2ln1035 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1034) with n2q_1035 in H. exact H. Qed.
Definition n2r_1036 : cres := CK 2566 n2st_1035 (StartupHSMach.HSM.cutl HZ 1 n2q_1035).
Local Strategy expand [n2r_1036].
Definition n2st_1036 : acs := StartupHSMach.HSM.hole_st n2r_1036 n2st_1035.
Local Strategy expand [n2st_1036].
Definition n2q_1036 : plan := StartupHSMach.HSM.rest 1 n2q_1035.
Local Strategy expand [n2q_1036].
Lemma n2pc1036 : n2r_1036 = CErr 4 (PHandoff HZ) n2st_1036.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1036)). Qed.
Lemma n2ln1036 : StartupHSMach.HSM.lin 1 n2q_1035 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1036 : CK 2566 n2st_1035 n2q_1035 = CK 2565 n2st_1036 n2q_1036.
Proof. pose proof n2pc1036 as H0. unfold n2r_1036 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2565 2566 None n2st_1035 n2q_1035 n2st_1036 hz2 n2ln1036 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1035) with n2q_1036 in H. exact H. Qed.
Definition n2r_1037 : cres := CK 2565 n2st_1036 (StartupHSMach.HSM.cutl HZ 1 n2q_1036).
Local Strategy expand [n2r_1037].
Definition n2st_1037 : acs := StartupHSMach.HSM.hole_st n2r_1037 n2st_1036.
Local Strategy expand [n2st_1037].
Definition n2q_1037 : plan := StartupHSMach.HSM.rest 1 n2q_1036.
Local Strategy expand [n2q_1037].
Lemma n2pc1037 : n2r_1037 = CErr 4 (PHandoff HZ) n2st_1037.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1037)). Qed.
Lemma n2ln1037 : StartupHSMach.HSM.lin 1 n2q_1036 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1037 : CK 2565 n2st_1036 n2q_1036 = CK 2564 n2st_1037 n2q_1037.
Proof. pose proof n2pc1037 as H0. unfold n2r_1037 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2564 2565 None n2st_1036 n2q_1036 n2st_1037 hz2 n2ln1037 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1036) with n2q_1037 in H. exact H. Qed.
Definition n2r_1038 : cres := CK 2564 n2st_1037 (StartupHSMach.HSM.cutl HZ 1 n2q_1037).
Local Strategy expand [n2r_1038].
Definition n2st_1038 : acs := StartupHSMach.HSM.hole_st n2r_1038 n2st_1037.
Local Strategy expand [n2st_1038].
Definition n2q_1038 : plan := StartupHSMach.HSM.rest 1 n2q_1037.
Local Strategy expand [n2q_1038].
Lemma n2pc1038 : n2r_1038 = CErr 4 (PHandoff HZ) n2st_1038.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1038)). Qed.
Lemma n2ln1038 : StartupHSMach.HSM.lin 1 n2q_1037 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1038 : CK 2564 n2st_1037 n2q_1037 = CK 2563 n2st_1038 n2q_1038.
Proof. pose proof n2pc1038 as H0. unfold n2r_1038 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2563 2564 None n2st_1037 n2q_1037 n2st_1038 hz2 n2ln1038 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1037) with n2q_1038 in H. exact H. Qed.
Definition n2r_1039 : cres := CK 2563 n2st_1038 (StartupHSMach.HSM.cutl HZ 1 n2q_1038).
Local Strategy expand [n2r_1039].
Definition n2st_1039 : acs := StartupHSMach.HSM.hole_st n2r_1039 n2st_1038.
Local Strategy expand [n2st_1039].
Definition n2q_1039 : plan := StartupHSMach.HSM.rest 1 n2q_1038.
Local Strategy expand [n2q_1039].
Lemma n2pc1039 : n2r_1039 = CErr 4 (PHandoff HZ) n2st_1039.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1039)). Qed.
Lemma n2ln1039 : StartupHSMach.HSM.lin 1 n2q_1038 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1039 : CK 2563 n2st_1038 n2q_1038 = CK 2562 n2st_1039 n2q_1039.
Proof. pose proof n2pc1039 as H0. unfold n2r_1039 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2562 2563 None n2st_1038 n2q_1038 n2st_1039 hz2 n2ln1039 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1038) with n2q_1039 in H. exact H. Qed.
Definition n2r_1040 : cres := CK 2562 n2st_1039 (StartupHSMach.HSM.cutl HZ 1 n2q_1039).
Local Strategy expand [n2r_1040].
Definition n2st_1040 : acs := StartupHSMach.HSM.hole_st n2r_1040 n2st_1039.
Local Strategy expand [n2st_1040].
Definition n2q_1040 : plan := StartupHSMach.HSM.rest 1 n2q_1039.
Local Strategy expand [n2q_1040].
Lemma n2pc1040 : n2r_1040 = CErr 4 (PHandoff HZ) n2st_1040.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1040)). Qed.
Lemma n2ln1040 : StartupHSMach.HSM.lin 1 n2q_1039 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1040 : CK 2562 n2st_1039 n2q_1039 = CK 2561 n2st_1040 n2q_1040.
Proof. pose proof n2pc1040 as H0. unfold n2r_1040 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2561 2562 None n2st_1039 n2q_1039 n2st_1040 hz2 n2ln1040 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1039) with n2q_1040 in H. exact H. Qed.
Definition n2r_1041 : cres := CK 2561 n2st_1040 (StartupHSMach.HSM.cutl HZ 1 n2q_1040).
Local Strategy expand [n2r_1041].
Definition n2st_1041 : acs := StartupHSMach.HSM.hole_st n2r_1041 n2st_1040.
Local Strategy expand [n2st_1041].
Definition n2q_1041 : plan := StartupHSMach.HSM.rest 1 n2q_1040.
Local Strategy expand [n2q_1041].
Lemma n2pc1041 : n2r_1041 = CErr 4 (PHandoff HZ) n2st_1041.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1041)). Qed.
Lemma n2ln1041 : StartupHSMach.HSM.lin 1 n2q_1040 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1041 : CK 2561 n2st_1040 n2q_1040 = CK 2560 n2st_1041 n2q_1041.
Proof. pose proof n2pc1041 as H0. unfold n2r_1041 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2560 2561 None n2st_1040 n2q_1040 n2st_1041 hz2 n2ln1041 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1040) with n2q_1041 in H. exact H. Qed.
Definition n2r_1042 : cres := CK 2560 n2st_1041 (StartupHSMach.HSM.cutl HZ 1 n2q_1041).
Local Strategy expand [n2r_1042].
Definition n2st_1042 : acs := StartupHSMach.HSM.hole_st n2r_1042 n2st_1041.
Local Strategy expand [n2st_1042].
Definition n2q_1042 : plan := StartupHSMach.HSM.rest 1 n2q_1041.
Local Strategy expand [n2q_1042].
Lemma n2pc1042 : n2r_1042 = CErr 4 (PHandoff HZ) n2st_1042.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1042)). Qed.
Lemma n2ln1042 : StartupHSMach.HSM.lin 1 n2q_1041 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1042 : CK 2560 n2st_1041 n2q_1041 = CK 2559 n2st_1042 n2q_1042.
Proof. pose proof n2pc1042 as H0. unfold n2r_1042 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2559 2560 None n2st_1041 n2q_1041 n2st_1042 hz2 n2ln1042 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1041) with n2q_1042 in H. exact H. Qed.
Definition n2r_1043 : cres := CK 2559 n2st_1042 (StartupHSMach.HSM.cutl HZ 1 n2q_1042).
Local Strategy expand [n2r_1043].
Definition n2st_1043 : acs := StartupHSMach.HSM.hole_st n2r_1043 n2st_1042.
Local Strategy expand [n2st_1043].
Definition n2q_1043 : plan := StartupHSMach.HSM.rest 1 n2q_1042.
Local Strategy expand [n2q_1043].
Lemma n2pc1043 : n2r_1043 = CErr 4 (PHandoff HZ) n2st_1043.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1043)). Qed.
Lemma n2ln1043 : StartupHSMach.HSM.lin 1 n2q_1042 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1043 : CK 2559 n2st_1042 n2q_1042 = CK 2558 n2st_1043 n2q_1043.
Proof. pose proof n2pc1043 as H0. unfold n2r_1043 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2558 2559 None n2st_1042 n2q_1042 n2st_1043 hz2 n2ln1043 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1042) with n2q_1043 in H. exact H. Qed.
Definition n2r_1044 : cres := CK 2558 n2st_1043 (StartupHSMach.HSM.cutl HZ 1 n2q_1043).
Local Strategy expand [n2r_1044].
Definition n2st_1044 : acs := StartupHSMach.HSM.hole_st n2r_1044 n2st_1043.
Local Strategy expand [n2st_1044].
Definition n2q_1044 : plan := StartupHSMach.HSM.rest 1 n2q_1043.
Local Strategy expand [n2q_1044].
Lemma n2pc1044 : n2r_1044 = CErr 4 (PHandoff HZ) n2st_1044.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1044)). Qed.
Lemma n2ln1044 : StartupHSMach.HSM.lin 1 n2q_1043 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1044 : CK 2558 n2st_1043 n2q_1043 = CK 2557 n2st_1044 n2q_1044.
Proof. pose proof n2pc1044 as H0. unfold n2r_1044 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2557 2558 None n2st_1043 n2q_1043 n2st_1044 hz2 n2ln1044 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1043) with n2q_1044 in H. exact H. Qed.
Definition n2r_1045 : cres := CK 2557 n2st_1044 (StartupHSMach.HSM.cutl HZ 1 n2q_1044).
Local Strategy expand [n2r_1045].
Definition n2st_1045 : acs := StartupHSMach.HSM.hole_st n2r_1045 n2st_1044.
Local Strategy expand [n2st_1045].
Definition n2q_1045 : plan := StartupHSMach.HSM.rest 1 n2q_1044.
Local Strategy expand [n2q_1045].
Lemma n2pc1045 : n2r_1045 = CErr 4 (PHandoff HZ) n2st_1045.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1045)). Qed.
Lemma n2ln1045 : StartupHSMach.HSM.lin 1 n2q_1044 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1045 : CK 2557 n2st_1044 n2q_1044 = CK 2556 n2st_1045 n2q_1045.
Proof. pose proof n2pc1045 as H0. unfold n2r_1045 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2556 2557 None n2st_1044 n2q_1044 n2st_1045 hz2 n2ln1045 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1044) with n2q_1045 in H. exact H. Qed.
Definition n2r_1046 : cres := CK 2556 n2st_1045 (StartupHSMach.HSM.cutl HZ 1 n2q_1045).
Local Strategy expand [n2r_1046].
Definition n2st_1046 : acs := StartupHSMach.HSM.hole_st n2r_1046 n2st_1045.
Local Strategy expand [n2st_1046].
Definition n2q_1046 : plan := StartupHSMach.HSM.rest 1 n2q_1045.
Local Strategy expand [n2q_1046].
Lemma n2pc1046 : n2r_1046 = CErr 4 (PHandoff HZ) n2st_1046.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1046)). Qed.
Lemma n2ln1046 : StartupHSMach.HSM.lin 1 n2q_1045 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1046 : CK 2556 n2st_1045 n2q_1045 = CK 2555 n2st_1046 n2q_1046.
Proof. pose proof n2pc1046 as H0. unfold n2r_1046 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2555 2556 None n2st_1045 n2q_1045 n2st_1046 hz2 n2ln1046 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1045) with n2q_1046 in H. exact H. Qed.
Definition n2r_1047 : cres := CK 2555 n2st_1046 (StartupHSMach.HSM.cutl HZ 1 n2q_1046).
Local Strategy expand [n2r_1047].
Definition n2st_1047 : acs := StartupHSMach.HSM.hole_st n2r_1047 n2st_1046.
Local Strategy expand [n2st_1047].
Definition n2q_1047 : plan := StartupHSMach.HSM.rest 1 n2q_1046.
Local Strategy expand [n2q_1047].
Lemma n2pc1047 : n2r_1047 = CErr 4 (PHandoff HZ) n2st_1047.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1047)). Qed.
Lemma n2ln1047 : StartupHSMach.HSM.lin 1 n2q_1046 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1047 : CK 2555 n2st_1046 n2q_1046 = CK 2554 n2st_1047 n2q_1047.
Proof. pose proof n2pc1047 as H0. unfold n2r_1047 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2554 2555 None n2st_1046 n2q_1046 n2st_1047 hz2 n2ln1047 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1046) with n2q_1047 in H. exact H. Qed.
Definition n2r_1048 : cres := CK 2554 n2st_1047 (StartupHSMach.HSM.cutl HZ 1 n2q_1047).
Local Strategy expand [n2r_1048].
Definition n2st_1048 : acs := StartupHSMach.HSM.hole_st n2r_1048 n2st_1047.
Local Strategy expand [n2st_1048].
Definition n2q_1048 : plan := StartupHSMach.HSM.rest 1 n2q_1047.
Local Strategy expand [n2q_1048].
Lemma n2pc1048 : n2r_1048 = CErr 4 (PHandoff HZ) n2st_1048.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1048)). Qed.
Lemma n2ln1048 : StartupHSMach.HSM.lin 1 n2q_1047 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1048 : CK 2554 n2st_1047 n2q_1047 = CK 2553 n2st_1048 n2q_1048.
Proof. pose proof n2pc1048 as H0. unfold n2r_1048 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2553 2554 None n2st_1047 n2q_1047 n2st_1048 hz2 n2ln1048 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1047) with n2q_1048 in H. exact H. Qed.
Definition n2r_1049 : cres := CK 2553 n2st_1048 (StartupHSMach.HSM.cutl HZ 1 n2q_1048).
Local Strategy expand [n2r_1049].
Definition n2st_1049 : acs := StartupHSMach.HSM.hole_st n2r_1049 n2st_1048.
Local Strategy expand [n2st_1049].
Definition n2q_1049 : plan := StartupHSMach.HSM.rest 1 n2q_1048.
Local Strategy expand [n2q_1049].
Lemma n2pc1049 : n2r_1049 = CErr 4 (PHandoff HZ) n2st_1049.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1049)). Qed.
Lemma n2ln1049 : StartupHSMach.HSM.lin 1 n2q_1048 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1049 : CK 2553 n2st_1048 n2q_1048 = CK 2552 n2st_1049 n2q_1049.
Proof. pose proof n2pc1049 as H0. unfold n2r_1049 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2552 2553 None n2st_1048 n2q_1048 n2st_1049 hz2 n2ln1049 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1048) with n2q_1049 in H. exact H. Qed.
Definition n2r_1050 : cres := CK 2552 n2st_1049 (StartupHSMach.HSM.cutl HZ 1 n2q_1049).
Local Strategy expand [n2r_1050].
Definition n2st_1050 : acs := StartupHSMach.HSM.hole_st n2r_1050 n2st_1049.
Local Strategy expand [n2st_1050].
Definition n2q_1050 : plan := StartupHSMach.HSM.rest 1 n2q_1049.
Local Strategy expand [n2q_1050].
Lemma n2pc1050 : n2r_1050 = CErr 4 (PHandoff HZ) n2st_1050.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1050)). Qed.
Lemma n2ln1050 : StartupHSMach.HSM.lin 1 n2q_1049 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1050 : CK 2552 n2st_1049 n2q_1049 = CK 2551 n2st_1050 n2q_1050.
Proof. pose proof n2pc1050 as H0. unfold n2r_1050 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2551 2552 None n2st_1049 n2q_1049 n2st_1050 hz2 n2ln1050 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1049) with n2q_1050 in H. exact H. Qed.
Definition n2r_1051 : cres := CK 2551 n2st_1050 (StartupHSMach.HSM.cutl HZ 1 n2q_1050).
Local Strategy expand [n2r_1051].
Definition n2st_1051 : acs := StartupHSMach.HSM.hole_st n2r_1051 n2st_1050.
Local Strategy expand [n2st_1051].
Definition n2q_1051 : plan := StartupHSMach.HSM.rest 1 n2q_1050.
Local Strategy expand [n2q_1051].
Lemma n2pc1051 : n2r_1051 = CErr 4 (PHandoff HZ) n2st_1051.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1051)). Qed.
Lemma n2ln1051 : StartupHSMach.HSM.lin 1 n2q_1050 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1051 : CK 2551 n2st_1050 n2q_1050 = CK 2550 n2st_1051 n2q_1051.
Proof. pose proof n2pc1051 as H0. unfold n2r_1051 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2550 2551 None n2st_1050 n2q_1050 n2st_1051 hz2 n2ln1051 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1050) with n2q_1051 in H. exact H. Qed.
Definition n2r_1052 : cres := CK 2550 n2st_1051 (StartupHSMach.HSM.cutl HZ 1 n2q_1051).
Local Strategy expand [n2r_1052].
Definition n2st_1052 : acs := StartupHSMach.HSM.hole_st n2r_1052 n2st_1051.
Local Strategy expand [n2st_1052].
Definition n2q_1052 : plan := StartupHSMach.HSM.rest 1 n2q_1051.
Local Strategy expand [n2q_1052].
Lemma n2pc1052 : n2r_1052 = CErr 4 (PHandoff HZ) n2st_1052.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1052)). Qed.
Lemma n2ln1052 : StartupHSMach.HSM.lin 1 n2q_1051 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1052 : CK 2550 n2st_1051 n2q_1051 = CK 2549 n2st_1052 n2q_1052.
Proof. pose proof n2pc1052 as H0. unfold n2r_1052 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2549 2550 None n2st_1051 n2q_1051 n2st_1052 hz2 n2ln1052 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1051) with n2q_1052 in H. exact H. Qed.
Definition n2r_1053 : cres := CK 2549 n2st_1052 (StartupHSMach.HSM.cutl HZ 1 n2q_1052).
Local Strategy expand [n2r_1053].
Definition n2st_1053 : acs := StartupHSMach.HSM.hole_st n2r_1053 n2st_1052.
Local Strategy expand [n2st_1053].
Definition n2q_1053 : plan := StartupHSMach.HSM.rest 1 n2q_1052.
Local Strategy expand [n2q_1053].
Lemma n2pc1053 : n2r_1053 = CErr 4 (PHandoff HZ) n2st_1053.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1053)). Qed.
Lemma n2ln1053 : StartupHSMach.HSM.lin 1 n2q_1052 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1053 : CK 2549 n2st_1052 n2q_1052 = CK 2548 n2st_1053 n2q_1053.
Proof. pose proof n2pc1053 as H0. unfold n2r_1053 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2548 2549 None n2st_1052 n2q_1052 n2st_1053 hz2 n2ln1053 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1052) with n2q_1053 in H. exact H. Qed.
Definition n2r_1054 : cres := CK 2548 n2st_1053 (StartupHSMach.HSM.cutl HZ 1 n2q_1053).
Local Strategy expand [n2r_1054].
Definition n2st_1054 : acs := StartupHSMach.HSM.hole_st n2r_1054 n2st_1053.
Local Strategy expand [n2st_1054].
Definition n2q_1054 : plan := StartupHSMach.HSM.rest 1 n2q_1053.
Local Strategy expand [n2q_1054].
Lemma n2pc1054 : n2r_1054 = CErr 4 (PHandoff HZ) n2st_1054.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1054)). Qed.
Lemma n2ln1054 : StartupHSMach.HSM.lin 1 n2q_1053 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1054 : CK 2548 n2st_1053 n2q_1053 = CK 2547 n2st_1054 n2q_1054.
Proof. pose proof n2pc1054 as H0. unfold n2r_1054 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2547 2548 None n2st_1053 n2q_1053 n2st_1054 hz2 n2ln1054 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1053) with n2q_1054 in H. exact H. Qed.
Definition n2r_1055 : cres := CK 2547 n2st_1054 (StartupHSMach.HSM.cutl HZ 1 n2q_1054).
Local Strategy expand [n2r_1055].
Definition n2st_1055 : acs := StartupHSMach.HSM.hole_st n2r_1055 n2st_1054.
Local Strategy expand [n2st_1055].
Definition n2q_1055 : plan := StartupHSMach.HSM.rest 1 n2q_1054.
Local Strategy expand [n2q_1055].
Lemma n2pc1055 : n2r_1055 = CErr 4 (PHandoff HZ) n2st_1055.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1055)). Qed.
Lemma n2ln1055 : StartupHSMach.HSM.lin 1 n2q_1054 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1055 : CK 2547 n2st_1054 n2q_1054 = CK 2546 n2st_1055 n2q_1055.
Proof. pose proof n2pc1055 as H0. unfold n2r_1055 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2546 2547 None n2st_1054 n2q_1054 n2st_1055 hz2 n2ln1055 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1054) with n2q_1055 in H. exact H. Qed.
Definition n2r_1056 : cres := CK 2546 n2st_1055 (StartupHSMach.HSM.cutl HZ 1 n2q_1055).
Local Strategy expand [n2r_1056].
Definition n2st_1056 : acs := StartupHSMach.HSM.hole_st n2r_1056 n2st_1055.
Local Strategy expand [n2st_1056].
Definition n2q_1056 : plan := StartupHSMach.HSM.rest 1 n2q_1055.
Local Strategy expand [n2q_1056].
Lemma n2pc1056 : n2r_1056 = CErr 4 (PHandoff HZ) n2st_1056.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1056)). Qed.
Lemma n2ln1056 : StartupHSMach.HSM.lin 1 n2q_1055 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1056 : CK 2546 n2st_1055 n2q_1055 = CK 2545 n2st_1056 n2q_1056.
Proof. pose proof n2pc1056 as H0. unfold n2r_1056 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2545 2546 None n2st_1055 n2q_1055 n2st_1056 hz2 n2ln1056 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1055) with n2q_1056 in H. exact H. Qed.
Definition n2r_1057 : cres := CK 2545 n2st_1056 (StartupHSMach.HSM.cutl HZ 1 n2q_1056).
Local Strategy expand [n2r_1057].
Definition n2st_1057 : acs := StartupHSMach.HSM.hole_st n2r_1057 n2st_1056.
Local Strategy expand [n2st_1057].
Definition n2q_1057 : plan := StartupHSMach.HSM.rest 1 n2q_1056.
Local Strategy expand [n2q_1057].
Lemma n2pc1057 : n2r_1057 = CErr 4 (PHandoff HZ) n2st_1057.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1057)). Qed.
Lemma n2ln1057 : StartupHSMach.HSM.lin 1 n2q_1056 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1057 : CK 2545 n2st_1056 n2q_1056 = CK 2544 n2st_1057 n2q_1057.
Proof. pose proof n2pc1057 as H0. unfold n2r_1057 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2544 2545 None n2st_1056 n2q_1056 n2st_1057 hz2 n2ln1057 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1056) with n2q_1057 in H. exact H. Qed.
Definition n2r_1058 : cres := CK 2544 n2st_1057 (StartupHSMach.HSM.cutl HZ 1 n2q_1057).
Local Strategy expand [n2r_1058].
Definition n2st_1058 : acs := StartupHSMach.HSM.hole_st n2r_1058 n2st_1057.
Local Strategy expand [n2st_1058].
Definition n2q_1058 : plan := StartupHSMach.HSM.rest 1 n2q_1057.
Local Strategy expand [n2q_1058].
Lemma n2pc1058 : n2r_1058 = CErr 4 (PHandoff HZ) n2st_1058.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1058)). Qed.
Lemma n2ln1058 : StartupHSMach.HSM.lin 1 n2q_1057 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1058 : CK 2544 n2st_1057 n2q_1057 = CK 2543 n2st_1058 n2q_1058.
Proof. pose proof n2pc1058 as H0. unfold n2r_1058 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2543 2544 None n2st_1057 n2q_1057 n2st_1058 hz2 n2ln1058 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1057) with n2q_1058 in H. exact H. Qed.
Definition n2r_1059 : cres := CK 2543 n2st_1058 (StartupHSMach.HSM.cutl HZ 1 n2q_1058).
Local Strategy expand [n2r_1059].
Definition n2st_1059 : acs := StartupHSMach.HSM.hole_st n2r_1059 n2st_1058.
Local Strategy expand [n2st_1059].
Definition n2q_1059 : plan := StartupHSMach.HSM.rest 1 n2q_1058.
Local Strategy expand [n2q_1059].
Lemma n2pc1059 : n2r_1059 = CErr 4 (PHandoff HZ) n2st_1059.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1059)). Qed.
Lemma n2ln1059 : StartupHSMach.HSM.lin 1 n2q_1058 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1059 : CK 2543 n2st_1058 n2q_1058 = CK 2542 n2st_1059 n2q_1059.
Proof. pose proof n2pc1059 as H0. unfold n2r_1059 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2542 2543 None n2st_1058 n2q_1058 n2st_1059 hz2 n2ln1059 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1058) with n2q_1059 in H. exact H. Qed.
Definition n2r_1060 : cres := CK 2542 n2st_1059 (StartupHSMach.HSM.cutl HZ 1 n2q_1059).
Local Strategy expand [n2r_1060].
Definition n2st_1060 : acs := StartupHSMach.HSM.hole_st n2r_1060 n2st_1059.
Local Strategy expand [n2st_1060].
Definition n2q_1060 : plan := StartupHSMach.HSM.rest 1 n2q_1059.
Local Strategy expand [n2q_1060].
Lemma n2pc1060 : n2r_1060 = CErr 4 (PHandoff HZ) n2st_1060.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1060)). Qed.
Lemma n2ln1060 : StartupHSMach.HSM.lin 1 n2q_1059 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1060 : CK 2542 n2st_1059 n2q_1059 = CK 2541 n2st_1060 n2q_1060.
Proof. pose proof n2pc1060 as H0. unfold n2r_1060 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2541 2542 None n2st_1059 n2q_1059 n2st_1060 hz2 n2ln1060 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1059) with n2q_1060 in H. exact H. Qed.
Definition n2r_1061 : cres := CK 2541 n2st_1060 (StartupHSMach.HSM.cutl HZ 1 n2q_1060).
Local Strategy expand [n2r_1061].
Definition n2st_1061 : acs := StartupHSMach.HSM.hole_st n2r_1061 n2st_1060.
Local Strategy expand [n2st_1061].
Definition n2q_1061 : plan := StartupHSMach.HSM.rest 1 n2q_1060.
Local Strategy expand [n2q_1061].
Lemma n2pc1061 : n2r_1061 = CErr 4 (PHandoff HZ) n2st_1061.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1061)). Qed.
Lemma n2ln1061 : StartupHSMach.HSM.lin 1 n2q_1060 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1061 : CK 2541 n2st_1060 n2q_1060 = CK 2540 n2st_1061 n2q_1061.
Proof. pose proof n2pc1061 as H0. unfold n2r_1061 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2540 2541 None n2st_1060 n2q_1060 n2st_1061 hz2 n2ln1061 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1060) with n2q_1061 in H. exact H. Qed.
Definition n2r_1062 : cres := CK 2540 n2st_1061 (StartupHSMach.HSM.cutl HZ 1 n2q_1061).
Local Strategy expand [n2r_1062].
Definition n2st_1062 : acs := StartupHSMach.HSM.hole_st n2r_1062 n2st_1061.
Local Strategy expand [n2st_1062].
Definition n2q_1062 : plan := StartupHSMach.HSM.rest 1 n2q_1061.
Local Strategy expand [n2q_1062].
Lemma n2pc1062 : n2r_1062 = CErr 4 (PHandoff HZ) n2st_1062.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1062)). Qed.
Lemma n2ln1062 : StartupHSMach.HSM.lin 1 n2q_1061 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1062 : CK 2540 n2st_1061 n2q_1061 = CK 2539 n2st_1062 n2q_1062.
Proof. pose proof n2pc1062 as H0. unfold n2r_1062 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2539 2540 None n2st_1061 n2q_1061 n2st_1062 hz2 n2ln1062 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1061) with n2q_1062 in H. exact H. Qed.
Definition n2r_1063 : cres := CK 2539 n2st_1062 (StartupHSMach.HSM.cutl HZ 1 n2q_1062).
Local Strategy expand [n2r_1063].
Definition n2st_1063 : acs := StartupHSMach.HSM.hole_st n2r_1063 n2st_1062.
Local Strategy expand [n2st_1063].
Definition n2q_1063 : plan := StartupHSMach.HSM.rest 1 n2q_1062.
Local Strategy expand [n2q_1063].
Lemma n2pc1063 : n2r_1063 = CErr 4 (PHandoff HZ) n2st_1063.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1063)). Qed.
Lemma n2ln1063 : StartupHSMach.HSM.lin 1 n2q_1062 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1063 : CK 2539 n2st_1062 n2q_1062 = CK 2538 n2st_1063 n2q_1063.
Proof. pose proof n2pc1063 as H0. unfold n2r_1063 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2538 2539 None n2st_1062 n2q_1062 n2st_1063 hz2 n2ln1063 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1062) with n2q_1063 in H. exact H. Qed.
Definition n2r_1064 : cres := CK 2538 n2st_1063 (StartupHSMach.HSM.cutl HZ 1 n2q_1063).
Local Strategy expand [n2r_1064].
Definition n2st_1064 : acs := StartupHSMach.HSM.hole_st n2r_1064 n2st_1063.
Local Strategy expand [n2st_1064].
Definition n2q_1064 : plan := StartupHSMach.HSM.rest 1 n2q_1063.
Local Strategy expand [n2q_1064].
Lemma n2pc1064 : n2r_1064 = CErr 4 (PHandoff HZ) n2st_1064.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1064)). Qed.
Lemma n2ln1064 : StartupHSMach.HSM.lin 1 n2q_1063 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1064 : CK 2538 n2st_1063 n2q_1063 = CK 2537 n2st_1064 n2q_1064.
Proof. pose proof n2pc1064 as H0. unfold n2r_1064 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2537 2538 None n2st_1063 n2q_1063 n2st_1064 hz2 n2ln1064 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1063) with n2q_1064 in H. exact H. Qed.
Definition n2r_1065 : cres := CK 2537 n2st_1064 (StartupHSMach.HSM.cutl HZ 1 n2q_1064).
Local Strategy expand [n2r_1065].
Definition n2st_1065 : acs := StartupHSMach.HSM.hole_st n2r_1065 n2st_1064.
Local Strategy expand [n2st_1065].
Definition n2q_1065 : plan := StartupHSMach.HSM.rest 1 n2q_1064.
Local Strategy expand [n2q_1065].
Lemma n2pc1065 : n2r_1065 = CErr 4 (PHandoff HZ) n2st_1065.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1065)). Qed.
Lemma n2ln1065 : StartupHSMach.HSM.lin 1 n2q_1064 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1065 : CK 2537 n2st_1064 n2q_1064 = CK 2536 n2st_1065 n2q_1065.
Proof. pose proof n2pc1065 as H0. unfold n2r_1065 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2536 2537 None n2st_1064 n2q_1064 n2st_1065 hz2 n2ln1065 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1064) with n2q_1065 in H. exact H. Qed.
Definition n2r_1066 : cres := CK 2536 n2st_1065 (StartupHSMach.HSM.cutl HZ 1 n2q_1065).
Local Strategy expand [n2r_1066].
Definition n2st_1066 : acs := StartupHSMach.HSM.hole_st n2r_1066 n2st_1065.
Local Strategy expand [n2st_1066].
Definition n2q_1066 : plan := StartupHSMach.HSM.rest 1 n2q_1065.
Local Strategy expand [n2q_1066].
Lemma n2pc1066 : n2r_1066 = CErr 4 (PHandoff HZ) n2st_1066.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1066)). Qed.
Lemma n2ln1066 : StartupHSMach.HSM.lin 1 n2q_1065 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1066 : CK 2536 n2st_1065 n2q_1065 = CK 2535 n2st_1066 n2q_1066.
Proof. pose proof n2pc1066 as H0. unfold n2r_1066 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2535 2536 None n2st_1065 n2q_1065 n2st_1066 hz2 n2ln1066 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1065) with n2q_1066 in H. exact H. Qed.
Definition n2r_1067 : cres := CK 2535 n2st_1066 (StartupHSMach.HSM.cutl HZ 1 n2q_1066).
Local Strategy expand [n2r_1067].
Definition n2st_1067 : acs := StartupHSMach.HSM.hole_st n2r_1067 n2st_1066.
Local Strategy expand [n2st_1067].
Definition n2q_1067 : plan := StartupHSMach.HSM.rest 1 n2q_1066.
Local Strategy expand [n2q_1067].
Lemma n2pc1067 : n2r_1067 = CErr 4 (PHandoff HZ) n2st_1067.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1067)). Qed.
Lemma n2ln1067 : StartupHSMach.HSM.lin 1 n2q_1066 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1067 : CK 2535 n2st_1066 n2q_1066 = CK 2534 n2st_1067 n2q_1067.
Proof. pose proof n2pc1067 as H0. unfold n2r_1067 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2534 2535 None n2st_1066 n2q_1066 n2st_1067 hz2 n2ln1067 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1066) with n2q_1067 in H. exact H. Qed.
Definition n2r_1068 : cres := CK 2534 n2st_1067 (StartupHSMach.HSM.cutl HZ 1 n2q_1067).
Local Strategy expand [n2r_1068].
Definition n2st_1068 : acs := StartupHSMach.HSM.hole_st n2r_1068 n2st_1067.
Local Strategy expand [n2st_1068].
Definition n2q_1068 : plan := StartupHSMach.HSM.rest 1 n2q_1067.
Local Strategy expand [n2q_1068].
Lemma n2pc1068 : n2r_1068 = CErr 4 (PHandoff HZ) n2st_1068.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1068)). Qed.
Lemma n2ln1068 : StartupHSMach.HSM.lin 1 n2q_1067 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1068 : CK 2534 n2st_1067 n2q_1067 = CK 2533 n2st_1068 n2q_1068.
Proof. pose proof n2pc1068 as H0. unfold n2r_1068 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2533 2534 None n2st_1067 n2q_1067 n2st_1068 hz2 n2ln1068 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1067) with n2q_1068 in H. exact H. Qed.
Definition n2r_1069 : cres := CK 2533 n2st_1068 (StartupHSMach.HSM.cutl HZ 1 n2q_1068).
Local Strategy expand [n2r_1069].
Definition n2st_1069 : acs := StartupHSMach.HSM.hole_st n2r_1069 n2st_1068.
Local Strategy expand [n2st_1069].
Definition n2q_1069 : plan := StartupHSMach.HSM.rest 1 n2q_1068.
Local Strategy expand [n2q_1069].
Lemma n2pc1069 : n2r_1069 = CErr 4 (PHandoff HZ) n2st_1069.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1069)). Qed.
Lemma n2ln1069 : StartupHSMach.HSM.lin 1 n2q_1068 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1069 : CK 2533 n2st_1068 n2q_1068 = CK 2532 n2st_1069 n2q_1069.
Proof. pose proof n2pc1069 as H0. unfold n2r_1069 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2532 2533 None n2st_1068 n2q_1068 n2st_1069 hz2 n2ln1069 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1068) with n2q_1069 in H. exact H. Qed.
Definition n2r_1070 : cres := CK 2532 n2st_1069 (StartupHSMach.HSM.cutl HZ 1 n2q_1069).
Local Strategy expand [n2r_1070].
Definition n2st_1070 : acs := StartupHSMach.HSM.hole_st n2r_1070 n2st_1069.
Local Strategy expand [n2st_1070].
Definition n2q_1070 : plan := StartupHSMach.HSM.rest 1 n2q_1069.
Local Strategy expand [n2q_1070].
Lemma n2pc1070 : n2r_1070 = CErr 4 (PHandoff HZ) n2st_1070.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1070)). Qed.
Lemma n2ln1070 : StartupHSMach.HSM.lin 1 n2q_1069 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1070 : CK 2532 n2st_1069 n2q_1069 = CK 2531 n2st_1070 n2q_1070.
Proof. pose proof n2pc1070 as H0. unfold n2r_1070 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2531 2532 None n2st_1069 n2q_1069 n2st_1070 hz2 n2ln1070 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1069) with n2q_1070 in H. exact H. Qed.
Definition n2r_1071 : cres := CK 2531 n2st_1070 (StartupHSMach.HSM.cutl HZ 1 n2q_1070).
Local Strategy expand [n2r_1071].
Definition n2st_1071 : acs := StartupHSMach.HSM.hole_st n2r_1071 n2st_1070.
Local Strategy expand [n2st_1071].
Definition n2q_1071 : plan := StartupHSMach.HSM.rest 1 n2q_1070.
Local Strategy expand [n2q_1071].
Lemma n2pc1071 : n2r_1071 = CErr 4 (PHandoff HZ) n2st_1071.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1071)). Qed.
Lemma n2ln1071 : StartupHSMach.HSM.lin 1 n2q_1070 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1071 : CK 2531 n2st_1070 n2q_1070 = CK 2530 n2st_1071 n2q_1071.
Proof. pose proof n2pc1071 as H0. unfold n2r_1071 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2530 2531 None n2st_1070 n2q_1070 n2st_1071 hz2 n2ln1071 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1070) with n2q_1071 in H. exact H. Qed.
Definition n2r_1072 : cres := CK 2530 n2st_1071 (StartupHSMach.HSM.cutl HZ 1 n2q_1071).
Local Strategy expand [n2r_1072].
Definition n2st_1072 : acs := StartupHSMach.HSM.hole_st n2r_1072 n2st_1071.
Local Strategy expand [n2st_1072].
Definition n2q_1072 : plan := StartupHSMach.HSM.rest 1 n2q_1071.
Local Strategy expand [n2q_1072].
Lemma n2pc1072 : n2r_1072 = CErr 4 (PHandoff HZ) n2st_1072.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1072)). Qed.
Lemma n2ln1072 : StartupHSMach.HSM.lin 1 n2q_1071 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1072 : CK 2530 n2st_1071 n2q_1071 = CK 2529 n2st_1072 n2q_1072.
Proof. pose proof n2pc1072 as H0. unfold n2r_1072 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2529 2530 None n2st_1071 n2q_1071 n2st_1072 hz2 n2ln1072 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1071) with n2q_1072 in H. exact H. Qed.
Definition n2r_1073 : cres := CK 2529 n2st_1072 (StartupHSMach.HSM.cutl HZ 1 n2q_1072).
Local Strategy expand [n2r_1073].
Definition n2st_1073 : acs := StartupHSMach.HSM.hole_st n2r_1073 n2st_1072.
Local Strategy expand [n2st_1073].
Definition n2q_1073 : plan := StartupHSMach.HSM.rest 1 n2q_1072.
Local Strategy expand [n2q_1073].
Lemma n2pc1073 : n2r_1073 = CErr 4 (PHandoff HZ) n2st_1073.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1073)). Qed.
Lemma n2ln1073 : StartupHSMach.HSM.lin 1 n2q_1072 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1073 : CK 2529 n2st_1072 n2q_1072 = CK 2528 n2st_1073 n2q_1073.
Proof. pose proof n2pc1073 as H0. unfold n2r_1073 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2528 2529 None n2st_1072 n2q_1072 n2st_1073 hz2 n2ln1073 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1072) with n2q_1073 in H. exact H. Qed.
Definition n2r_1074 : cres := CK 2528 n2st_1073 (StartupHSMach.HSM.cutl HZ 1 n2q_1073).
Local Strategy expand [n2r_1074].
Definition n2st_1074 : acs := StartupHSMach.HSM.hole_st n2r_1074 n2st_1073.
Local Strategy expand [n2st_1074].
Definition n2q_1074 : plan := StartupHSMach.HSM.rest 1 n2q_1073.
Local Strategy expand [n2q_1074].
Lemma n2pc1074 : n2r_1074 = CErr 4 (PHandoff HZ) n2st_1074.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_1074)). Qed.
Lemma n2ln1074 : StartupHSMach.HSM.lin 1 n2q_1073 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e1074 : CK 2528 n2st_1073 n2q_1073 = CK 2527 n2st_1074 n2q_1074.
Proof. pose proof n2pc1074 as H0. unfold n2r_1074 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2527 2528 None n2st_1073 n2q_1073 n2st_1074 hz2 n2ln1074 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_1073) with n2q_1074 in H. exact H. Qed.
Definition n2xz_8 : acs := Eval vm_compute in StartupHSMach.HSM.kn_set_exact n2st_1074 [].
Definition n2xk_8_0 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_1074) 0 8 (length (kn n2st_1074)).
Definition n2xk_8_1 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_1074) 1 8 (length (kn n2st_1074)).
Definition n2xk_8_2 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_1074) 2 8 (length (kn n2st_1074)).
Definition n2xk_8_3 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_1074) 3 8 (length (kn n2st_1074)).
Definition n2xk_8_4 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_1074) 4 8 (length (kn n2st_1074)).
Definition n2xk_8_5 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_1074) 5 8 (length (kn n2st_1074)).
Definition n2xk_8_6 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_1074) 6 8 (length (kn n2st_1074)).
Definition n2xk_8_7 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_1074) 7 8 (length (kn n2st_1074)).
Definition n2xs_8 : acs := StartupHSMach.HSM.kn_set_exact n2xz_8 (concat [n2xk_8_0; n2xk_8_1; n2xk_8_2; n2xk_8_3; n2xk_8_4; n2xk_8_5; n2xk_8_6; n2xk_8_7]).
Definition n2xq_8 : plan := Eval vm_compute in n2q_1074.
Lemma n2xsE_8 : n2st_1074 = n2xs_8.
Proof. vm_cast_no_check (@eq_refl acs n2xs_8). Qed.
Lemma n2xqE_8 : n2q_1074 = n2xq_8.
Proof. vm_cast_no_check (@eq_refl plan n2xq_8). Qed.
Lemma n2xe_8 : CK 2527 n2st_1074 n2q_1074 = CK 2527 n2xs_8 n2xq_8.
Proof. exact (f_equal2 (fun s q => CK 2527 s q) n2xsE_8 n2xqE_8). Qed.
