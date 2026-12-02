(* SPDX-License-Identifier: MIT *)
(* AsanStartupCertNCfT's run (the target-limit twin: the same check at LIMIT_T) on the ASan+UBSan image for CONFIG_RSEQ = false (stage C, startup_plan_segB), checked in the kernel piece by
   piece: every piece state is a plain Definition and every piece lemma is about the piece's own constant, so each piece
   is computed once; the pieces are joined by StartupHSMach.cut_step / check_split_*, AsanStartupCertNCm.split_both_c
   and StartupHSRunCut.rcut_prun_step. cert_f is AsanStartupCertNCT's statement with the computed shape sh_f. *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require AxSymExec3B.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlanCore. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import StartupPlanAsan. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanHoleStates. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanHSChains.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require StartupHSMach StartupHSRunCut AsanStartupCertNCm AsanStartupCertN2k.
Import ListNotations. Import AX2. Import AP. Import AHS.
Open Scope Z_scope.

Local Notation HZ := StartupHSMach.HSM.HZ.
Local Notation ITv := ITCn.
Local Notation HSr := (AHC.HSC false).
(* chk's step budget (AsanHoleStates.chk's bfuel, a nat count, not an address), StartupHSMach's named constant *)
Local Notation BF := StartupHSMach.HSM.BFUEL.
Local Notation LIMIT_T := LinuxProcessSemantics.LinuxProcessSem.State.target_alloc_limit.
Definition ncxnsT (id : nat) (args : list expr) (cs : acs) : option acs :=
  match id, args with
  | 1%nat, [b; ELit n] => c_wjoin 344 cs b n
  | 2%nat, [EVar v] => c_bandhi cs v
  | 3%nat, [b; n] => vis_add BOTH LIMIT_T cs b n (kimg_clip BOTH (kn cs))
  | 4%nat, [] => c_brkvar 344 cs
  | _, _ => None
  end.
Local Notation CK F cs p := (check SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF F None cs p).

Definition ncwarm : bool := Eval vm_compute in AsanStartupCertNCm.NCM.is_some (itab_lookup ITv 0).
Lemma nchz : HSr HZ = None.
Proof. vm_cast_no_check (@eq_refl (option acs) None). Qed.

Definition ncst_0 : acs := AHC.stC false.
Local Strategy expand [ncst_0].
Definition ncq_0 : plan := startup_plan_segB.
Local Strategy expand [ncq_0].
Definition ncer_1 : option (Z * Z) := erange (kn ncst_0) (AsanStartupCertNCm.NCM.sp_e ncq_0).
Local Strategy expand [ncer_1].
Lemma ncsq1 : ncq_0 = PSplit (AsanStartupCertNCm.NCM.sp_e ncq_0) (AsanStartupCertNCm.NCM.sp_mid ncq_0) (AsanStartupCertNCm.NCM.sp_k1 ncq_0) (AsanStartupCertNCm.NCM.sp_k2 ncq_0).
Proof. vm_cast_no_check (@eq_refl plan ncq_0). Qed.
Lemma ncsv1 : expr_vars_lt 344 (AsanStartupCertNCm.NCM.sp_e ncq_0) = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma ncsr1 : erange (kn ncst_0) (AsanStartupCertNCm.NCM.sp_e ncq_0) = Some ((AsanStartupCertNCm.NCM.lo_of ncer_1), (AsanStartupCertNCm.NCM.hi_of ncer_1)).
Proof. vm_cast_no_check (@eq_refl (option (Z * Z)) ncer_1). Qed.
Definition ncsa_1 : acs := set_kn ncst_0 (KRange (AsanStartupCertNCm.NCM.sp_e ncq_0) (AsanStartupCertNCm.NCM.lo_of ncer_1) (AsanStartupCertNCm.NCM.sp_mid ncq_0) :: kn ncst_0).
Local Strategy expand [ncsa_1].
Definition ncsb_1 : acs := set_kn ncst_0 (KRange (AsanStartupCertNCm.NCM.sp_e ncq_0) ((AsanStartupCertNCm.NCM.sp_mid ncq_0) + 1) (AsanStartupCertNCm.NCM.hi_of ncer_1) :: kn ncst_0).
Local Strategy expand [ncsb_1].
Lemma ncsm1 : (Z.leb (AsanStartupCertNCm.NCM.lo_of ncer_1) (AsanStartupCertNCm.NCM.sp_mid ncq_0) && Z.ltb (AsanStartupCertNCm.NCM.sp_mid ncq_0) (AsanStartupCertNCm.NCM.hi_of ncer_1))%bool = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma ncsp1 : CK 3000 ncst_0 ncq_0 = AsanStartupCertNCm.NCM.comb (AsanStartupCertNCm.NCM.sp_e ncq_0) (AsanStartupCertNCm.NCM.sp_mid ncq_0) (CK 2999 ncsa_1 (AsanStartupCertNCm.NCM.sp_k1 ncq_0)) (CK 2999 ncsb_1 (AsanStartupCertNCm.NCM.sp_k2 ncq_0)).
Proof. refine (eq_trans (f_equal (fun p => CK 3000 ncst_0 p) ncsq1) _). refine (eq_trans (AsanStartupCertNCm.NCM.split_both_c SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF 2999 None ncst_0 (AsanStartupCertNCm.NCM.sp_e ncq_0) (AsanStartupCertNCm.NCM.sp_mid ncq_0) (AsanStartupCertNCm.NCM.sp_k1 ncq_0) (AsanStartupCertNCm.NCM.sp_k2 ncq_0) (AsanStartupCertNCm.NCM.lo_of ncer_1) (AsanStartupCertNCm.NCM.hi_of ncer_1) eq_refl ncsv1 ncsr1 ncsm1) _). unfold ncsa_1, ncsb_1. reflexivity. Qed.
Definition ncr_1 : cres := CK 2999 ncsa_1 (StartupHSMach.HSM.cutl HZ 1 (AsanStartupCertNCm.NCM.sp_k1 ncq_0)).
Local Strategy expand [ncr_1].
Definition ncst_1 : acs := StartupHSMach.HSM.hole_st ncr_1 ncsa_1.
Local Strategy expand [ncst_1].
Definition ncq_1 : plan := StartupHSMach.HSM.rest 1 (AsanStartupCertNCm.NCM.sp_k1 ncq_0).
Local Strategy expand [ncq_1].
Lemma ncpc1 : ncr_1 = CErr 4 (PHandoff HZ) ncst_1.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_1)). Qed.
Lemma ncln1 : StartupHSMach.HSM.lin 1 (AsanStartupCertNCm.NCM.sp_k1 ncq_0) = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce1 : CK 2999 ncsa_1 (AsanStartupCertNCm.NCM.sp_k1 ncq_0) = CK 2998 ncst_1 ncq_1.
Proof. pose proof ncpc1 as H0. unfold ncr_1 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2998 2999 None ncsa_1 (AsanStartupCertNCm.NCM.sp_k1 ncq_0) ncst_1 nchz ncln1 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 (AsanStartupCertNCm.NCM.sp_k1 ncq_0)) with ncq_1 in H. exact H. Qed.
Definition ncr_2 : cres := CK 2998 ncst_1 (StartupHSMach.HSM.cutl HZ 1 ncq_1).
Local Strategy expand [ncr_2].
Definition ncst_2 : acs := StartupHSMach.HSM.hole_st ncr_2 ncst_1.
Local Strategy expand [ncst_2].
Definition ncq_2 : plan := StartupHSMach.HSM.rest 1 ncq_1.
Local Strategy expand [ncq_2].
Lemma ncpc2 : ncr_2 = CErr 4 (PHandoff HZ) ncst_2.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_2)). Qed.
Lemma ncln2 : StartupHSMach.HSM.lin 1 ncq_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce2 : CK 2998 ncst_1 ncq_1 = CK 2997 ncst_2 ncq_2.
Proof. pose proof ncpc2 as H0. unfold ncr_2 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2997 2998 None ncst_1 ncq_1 ncst_2 nchz ncln2 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_1) with ncq_2 in H. exact H. Qed.
Definition ncr_3 : cres := CK 2997 ncst_2 (StartupHSMach.HSM.cutl HZ 1 ncq_2).
Local Strategy expand [ncr_3].
Definition ncst_3 : acs := StartupHSMach.HSM.hole_st ncr_3 ncst_2.
Local Strategy expand [ncst_3].
Definition ncq_3 : plan := StartupHSMach.HSM.rest 1 ncq_2.
Local Strategy expand [ncq_3].
Lemma ncpc3 : ncr_3 = CErr 4 (PHandoff HZ) ncst_3.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_3)). Qed.
Lemma ncln3 : StartupHSMach.HSM.lin 1 ncq_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce3 : CK 2997 ncst_2 ncq_2 = CK 2996 ncst_3 ncq_3.
Proof. pose proof ncpc3 as H0. unfold ncr_3 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2996 2997 None ncst_2 ncq_2 ncst_3 nchz ncln3 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_2) with ncq_3 in H. exact H. Qed.
Definition ncr_4 : cres := CK 2996 ncst_3 (StartupHSMach.HSM.cutl HZ 1 ncq_3).
Local Strategy expand [ncr_4].
Definition ncst_4 : acs := StartupHSMach.HSM.hole_st ncr_4 ncst_3.
Local Strategy expand [ncst_4].
Definition ncq_4 : plan := StartupHSMach.HSM.rest 1 ncq_3.
Local Strategy expand [ncq_4].
Lemma ncpc4 : ncr_4 = CErr 4 (PHandoff HZ) ncst_4.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_4)). Qed.
Lemma ncln4 : StartupHSMach.HSM.lin 1 ncq_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce4 : CK 2996 ncst_3 ncq_3 = CK 2995 ncst_4 ncq_4.
Proof. pose proof ncpc4 as H0. unfold ncr_4 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2995 2996 None ncst_3 ncq_3 ncst_4 nchz ncln4 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_3) with ncq_4 in H. exact H. Qed.
Definition ncr_5 : cres := CK 2995 ncst_4 (StartupHSMach.HSM.cutl HZ 1 ncq_4).
Local Strategy expand [ncr_5].
Definition ncst_5 : acs := StartupHSMach.HSM.hole_st ncr_5 ncst_4.
Local Strategy expand [ncst_5].
Definition ncq_5 : plan := StartupHSMach.HSM.rest 1 ncq_4.
Local Strategy expand [ncq_5].
Lemma ncpc5 : ncr_5 = CErr 4 (PHandoff HZ) ncst_5.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_5)). Qed.
Lemma ncln5 : StartupHSMach.HSM.lin 1 ncq_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce5 : CK 2995 ncst_4 ncq_4 = CK 2994 ncst_5 ncq_5.
Proof. pose proof ncpc5 as H0. unfold ncr_5 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2994 2995 None ncst_4 ncq_4 ncst_5 nchz ncln5 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_4) with ncq_5 in H. exact H. Qed.
Definition ncr_6 : cres := CK 2994 ncst_5 (StartupHSMach.HSM.cutl HZ 1 ncq_5).
Local Strategy expand [ncr_6].
Definition ncst_6 : acs := StartupHSMach.HSM.hole_st ncr_6 ncst_5.
Local Strategy expand [ncst_6].
Definition ncq_6 : plan := StartupHSMach.HSM.rest 1 ncq_5.
Local Strategy expand [ncq_6].
Lemma ncpc6 : ncr_6 = CErr 4 (PHandoff HZ) ncst_6.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_6)). Qed.
Lemma ncln6 : StartupHSMach.HSM.lin 1 ncq_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce6 : CK 2994 ncst_5 ncq_5 = CK 2993 ncst_6 ncq_6.
Proof. pose proof ncpc6 as H0. unfold ncr_6 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2993 2994 None ncst_5 ncq_5 ncst_6 nchz ncln6 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_5) with ncq_6 in H. exact H. Qed.
Definition ncr_7 : cres := CK 2993 ncst_6 (StartupHSMach.HSM.cutl HZ 1 ncq_6).
Local Strategy expand [ncr_7].
Definition ncst_7 : acs := StartupHSMach.HSM.hole_st ncr_7 ncst_6.
Local Strategy expand [ncst_7].
Definition ncq_7 : plan := StartupHSMach.HSM.rest 1 ncq_6.
Local Strategy expand [ncq_7].
Lemma ncpc7 : ncr_7 = CErr 4 (PHandoff HZ) ncst_7.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_7)). Qed.
Lemma ncln7 : StartupHSMach.HSM.lin 1 ncq_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce7 : CK 2993 ncst_6 ncq_6 = CK 2992 ncst_7 ncq_7.
Proof. pose proof ncpc7 as H0. unfold ncr_7 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2992 2993 None ncst_6 ncq_6 ncst_7 nchz ncln7 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_6) with ncq_7 in H. exact H. Qed.
Definition ncr_8 : cres := CK 2992 ncst_7 (StartupHSMach.HSM.cutl HZ 1 ncq_7).
Local Strategy expand [ncr_8].
Definition ncst_8 : acs := StartupHSMach.HSM.hole_st ncr_8 ncst_7.
Local Strategy expand [ncst_8].
Definition ncq_8 : plan := StartupHSMach.HSM.rest 1 ncq_7.
Local Strategy expand [ncq_8].
Lemma ncpc8 : ncr_8 = CErr 4 (PHandoff HZ) ncst_8.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_8)). Qed.
Lemma ncln8 : StartupHSMach.HSM.lin 1 ncq_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce8 : CK 2992 ncst_7 ncq_7 = CK 2991 ncst_8 ncq_8.
Proof. pose proof ncpc8 as H0. unfold ncr_8 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2991 2992 None ncst_7 ncq_7 ncst_8 nchz ncln8 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_7) with ncq_8 in H. exact H. Qed.
Definition ncr_9 : cres := CK 2991 ncst_8 (StartupHSMach.HSM.cutl HZ 1 ncq_8).
Local Strategy expand [ncr_9].
Definition ncst_9 : acs := StartupHSMach.HSM.hole_st ncr_9 ncst_8.
Local Strategy expand [ncst_9].
Definition ncq_9 : plan := StartupHSMach.HSM.rest 1 ncq_8.
Local Strategy expand [ncq_9].
Lemma ncpc9 : ncr_9 = CErr 4 (PHandoff HZ) ncst_9.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_9)). Qed.
Lemma ncln9 : StartupHSMach.HSM.lin 1 ncq_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce9 : CK 2991 ncst_8 ncq_8 = CK 2990 ncst_9 ncq_9.
Proof. pose proof ncpc9 as H0. unfold ncr_9 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2990 2991 None ncst_8 ncq_8 ncst_9 nchz ncln9 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_8) with ncq_9 in H. exact H. Qed.
Definition ncr_10 : cres := CK 2990 ncst_9 (StartupHSMach.HSM.cutl HZ 1 ncq_9).
Local Strategy expand [ncr_10].
Definition ncst_10 : acs := StartupHSMach.HSM.hole_st ncr_10 ncst_9.
Local Strategy expand [ncst_10].
Definition ncq_10 : plan := StartupHSMach.HSM.rest 1 ncq_9.
Local Strategy expand [ncq_10].
Lemma ncpc10 : ncr_10 = CErr 4 (PHandoff HZ) ncst_10.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_10)). Qed.
Lemma ncln10 : StartupHSMach.HSM.lin 1 ncq_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce10 : CK 2990 ncst_9 ncq_9 = CK 2989 ncst_10 ncq_10.
Proof. pose proof ncpc10 as H0. unfold ncr_10 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2989 2990 None ncst_9 ncq_9 ncst_10 nchz ncln10 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_9) with ncq_10 in H. exact H. Qed.
Definition ncr_11 : cres := CK 2989 ncst_10 (StartupHSMach.HSM.cutl HZ 1 ncq_10).
Local Strategy expand [ncr_11].
Definition ncst_11 : acs := StartupHSMach.HSM.hole_st ncr_11 ncst_10.
Local Strategy expand [ncst_11].
Definition ncq_11 : plan := StartupHSMach.HSM.rest 1 ncq_10.
Local Strategy expand [ncq_11].
Lemma ncpc11 : ncr_11 = CErr 4 (PHandoff HZ) ncst_11.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_11)). Qed.
Lemma ncln11 : StartupHSMach.HSM.lin 1 ncq_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce11 : CK 2989 ncst_10 ncq_10 = CK 2988 ncst_11 ncq_11.
Proof. pose proof ncpc11 as H0. unfold ncr_11 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2988 2989 None ncst_10 ncq_10 ncst_11 nchz ncln11 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_10) with ncq_11 in H. exact H. Qed.
Definition ncbc_12 := StartupHSRunCut.RCUT.rcut_bc ncst_11.
Local Strategy expand [ncbc_12].
Definition nckx_12 := StartupHSRunCut.RCUT.rcut_kx ncst_11.
Local Strategy expand [nckx_12].
Definition ncl_12_1 := StartupHSRunCut.RCUT.rcut_steps SEGS ncbc_12 nckx_12 ITv 0 (AsanStartupCertNCm.NCM.pr_stops ncq_11 ++ STOPS BOTH) 500 (StartupHSRunCut.RCUT.rcut_start ncst_11).
Local Strategy expand [ncl_12_1].
Lemma ncw12_1 : AsanStartupCertNCm.NCM.warm_rcl ncl_12_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncl_12_2 := StartupHSRunCut.RCUT.rcut_steps SEGS ncbc_12 nckx_12 ITv 0 (AsanStartupCertNCm.NCM.pr_stops ncq_11 ++ STOPS BOTH) 10 ncl_12_1.
Local Strategy expand [ncl_12_2].
Lemma ncw12_2 : AsanStartupCertNCm.NCM.warm_rcl ncl_12_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncl_12_3 := StartupHSRunCut.RCUT.rcut_steps SEGS ncbc_12 nckx_12 ITv 0 (AsanStartupCertNCm.NCM.pr_stops ncq_11 ++ STOPS BOTH) 10 ncl_12_2.
Local Strategy expand [ncl_12_3].
Lemma ncw12_3 : AsanStartupCertNCm.NCM.warm_rcl ncl_12_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncl_12_4 := StartupHSRunCut.RCUT.rcut_steps SEGS ncbc_12 nckx_12 ITv 0 (AsanStartupCertNCm.NCM.pr_stops ncq_11 ++ STOPS BOTH) 10 ncl_12_3.
Local Strategy expand [ncl_12_4].
Lemma ncw12_4 : AsanStartupCertNCm.NCM.warm_rcl ncl_12_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncl_12_5 := StartupHSRunCut.RCUT.rcut_steps SEGS ncbc_12 nckx_12 ITv 0 (AsanStartupCertNCm.NCM.pr_stops ncq_11 ++ STOPS BOTH) 10 ncl_12_4.
Local Strategy expand [ncl_12_5].
Lemma ncw12_5 : AsanStartupCertNCm.NCM.warm_rcl ncl_12_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncl_12_6 := StartupHSRunCut.RCUT.rcut_steps SEGS ncbc_12 nckx_12 ITv 0 (AsanStartupCertNCm.NCM.pr_stops ncq_11 ++ STOPS BOTH) 10 ncl_12_5.
Local Strategy expand [ncl_12_6].
Lemma ncw12_6 : AsanStartupCertNCm.NCM.warm_rcl ncl_12_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncl_12_7 := StartupHSRunCut.RCUT.rcut_steps SEGS ncbc_12 nckx_12 ITv 0 (AsanStartupCertNCm.NCM.pr_stops ncq_11 ++ STOPS BOTH) 10 ncl_12_6.
Local Strategy expand [ncl_12_7].
Lemma ncw12_7 : AsanStartupCertNCm.NCM.warm_rcl ncl_12_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncl_12_8 := StartupHSRunCut.RCUT.rcut_steps SEGS ncbc_12 nckx_12 ITv 0 (AsanStartupCertNCm.NCM.pr_stops ncq_11 ++ STOPS BOTH) 10 ncl_12_7.
Local Strategy expand [ncl_12_8].
Lemma ncw12_8 : AsanStartupCertNCm.NCM.warm_rcl ncl_12_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncl_12_9 := StartupHSRunCut.RCUT.rcut_steps SEGS ncbc_12 nckx_12 ITv 0 (AsanStartupCertNCm.NCM.pr_stops ncq_11 ++ STOPS BOTH) 10 ncl_12_8.
Local Strategy expand [ncl_12_9].
Lemma ncw12_9 : AsanStartupCertNCm.NCM.warm_rcl ncl_12_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncl_12_10 := StartupHSRunCut.RCUT.rcut_steps SEGS ncbc_12 nckx_12 ITv 0 (AsanStartupCertNCm.NCM.pr_stops ncq_11 ++ STOPS BOTH) 10 ncl_12_9.
Local Strategy expand [ncl_12_10].
Lemma ncw12_10 : AsanStartupCertNCm.NCM.warm_rcl ncl_12_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncl_12_11 := StartupHSRunCut.RCUT.rcut_steps SEGS ncbc_12 nckx_12 ITv 0 (AsanStartupCertNCm.NCM.pr_stops ncq_11 ++ STOPS BOTH) 10 ncl_12_10.
Local Strategy expand [ncl_12_11].
Lemma ncw12_11 : AsanStartupCertNCm.NCM.warm_rcl ncl_12_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncl_12_12 := StartupHSRunCut.RCUT.rcut_steps SEGS ncbc_12 nckx_12 ITv 0 (AsanStartupCertNCm.NCM.pr_stops ncq_11 ++ STOPS BOTH) 10 ncl_12_11.
Local Strategy expand [ncl_12_12].
Lemma ncw12_12 : AsanStartupCertNCm.NCM.warm_rcl ncl_12_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncl_12_13 := StartupHSRunCut.RCUT.rcut_steps SEGS ncbc_12 nckx_12 ITv 0 (AsanStartupCertNCm.NCM.pr_stops ncq_11 ++ STOPS BOTH) 10 ncl_12_12.
Local Strategy expand [ncl_12_13].
Lemma ncw12_13 : AsanStartupCertNCm.NCM.warm_rcl ncl_12_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncl_12_14 := StartupHSRunCut.RCUT.rcut_steps SEGS ncbc_12 nckx_12 ITv 0 (AsanStartupCertNCm.NCM.pr_stops ncq_11 ++ STOPS BOTH) 10 ncl_12_13.
Local Strategy expand [ncl_12_14].
Lemma ncw12_14 : AsanStartupCertNCm.NCM.warm_rcl ncl_12_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncl_12_15 := StartupHSRunCut.RCUT.rcut_steps SEGS ncbc_12 nckx_12 ITv 0 (AsanStartupCertNCm.NCM.pr_stops ncq_11 ++ STOPS BOTH) 10 ncl_12_14.
Local Strategy expand [ncl_12_15].
Lemma ncw12_15 : AsanStartupCertNCm.NCM.warm_rcl ncl_12_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncl_12_16 := StartupHSRunCut.RCUT.rcut_steps SEGS ncbc_12 nckx_12 ITv 0 (AsanStartupCertNCm.NCM.pr_stops ncq_11 ++ STOPS BOTH) 10 ncl_12_15.
Local Strategy expand [ncl_12_16].
Lemma ncw12_16 : AsanStartupCertNCm.NCM.warm_rcl ncl_12_16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncl_12_17 := StartupHSRunCut.RCUT.rcut_steps SEGS ncbc_12 nckx_12 ITv 0 (AsanStartupCertNCm.NCM.pr_stops ncq_11 ++ STOPS BOTH) 10 ncl_12_16.
Local Strategy expand [ncl_12_17].
Lemma ncw12_17 : AsanStartupCertNCm.NCM.warm_rcl ncl_12_17 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncl_12_18 := StartupHSRunCut.RCUT.rcut_steps SEGS ncbc_12 nckx_12 ITv 0 (AsanStartupCertNCm.NCM.pr_stops ncq_11 ++ STOPS BOTH) 10 ncl_12_17.
Local Strategy expand [ncl_12_18].
Lemma ncw12_18 : AsanStartupCertNCm.NCM.warm_rcl ncl_12_18 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncl_12_19 := StartupHSRunCut.RCUT.rcut_steps SEGS ncbc_12 nckx_12 ITv 0 (AsanStartupCertNCm.NCM.pr_stops ncq_11 ++ STOPS BOTH) 10 ncl_12_18.
Local Strategy expand [ncl_12_19].
Lemma ncw12_19 : AsanStartupCertNCm.NCM.warm_rcl ncl_12_19 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncfs_12 : sym_state := StartupHSRunCut.RCUT.rcut_fin SEGS ncbc_12 nckx_12 ITv 0 (AsanStartupCertNCm.NCM.pr_stops ncq_11 ++ STOPS BOTH) (BF - (500 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10)))))))))))))))))))%nat) ncl_12_19.
Local Strategy expand [ncfs_12].
Lemma ncwf12 : StartupHSMach.HSM.warm_ss ncfs_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nclg_12 : list sentry := StartupHSMach.HSM.cl_log ncfs_12.
Local Strategy expand [nclg_12].
Lemma ncwg12 : StartupHSMach.HSM.warm_list nclg_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncxc_12_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [ncxc_12_8].
Definition ncxc_12_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs ncbc_12 (StartupHSMach.HSM.win nclg_12 7 8 (length nclg_12)) ncxc_12_8.
Local Strategy expand [ncxc_12_7].
Lemma ncwx12_7 : StartupHSMach.HSM.warm_pair ncxc_12_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncxc_12_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs ncbc_12 (StartupHSMach.HSM.win nclg_12 6 8 (length nclg_12)) ncxc_12_7.
Local Strategy expand [ncxc_12_6].
Lemma ncwx12_6 : StartupHSMach.HSM.warm_pair ncxc_12_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncxc_12_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs ncbc_12 (StartupHSMach.HSM.win nclg_12 5 8 (length nclg_12)) ncxc_12_6.
Local Strategy expand [ncxc_12_5].
Lemma ncwx12_5 : StartupHSMach.HSM.warm_pair ncxc_12_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncxc_12_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs ncbc_12 (StartupHSMach.HSM.win nclg_12 4 8 (length nclg_12)) ncxc_12_5.
Local Strategy expand [ncxc_12_4].
Lemma ncwx12_4 : StartupHSMach.HSM.warm_pair ncxc_12_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncxc_12_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs ncbc_12 (StartupHSMach.HSM.win nclg_12 3 8 (length nclg_12)) ncxc_12_4.
Local Strategy expand [ncxc_12_3].
Lemma ncwx12_3 : StartupHSMach.HSM.warm_pair ncxc_12_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncxc_12_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs ncbc_12 (StartupHSMach.HSM.win nclg_12 2 8 (length nclg_12)) ncxc_12_3.
Local Strategy expand [ncxc_12_2].
Lemma ncwx12_2 : StartupHSMach.HSM.warm_pair ncxc_12_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncxc_12_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs ncbc_12 (StartupHSMach.HSM.win nclg_12 1 8 (length nclg_12)) ncxc_12_2.
Local Strategy expand [ncxc_12_1].
Lemma ncwx12_1 : StartupHSMach.HSM.warm_pair ncxc_12_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncxc_12_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs ncbc_12 (StartupHSMach.HSM.win nclg_12 0 8 (length nclg_12)) ncxc_12_1.
Local Strategy expand [ncxc_12_0].
Lemma ncwx12_0 : StartupHSMach.HSM.warm_pair ncxc_12_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma ncxE12 : AxSymExec3B.AX2B.mk_stxs ncbc_12 nclg_12 AxSymExec3B.AX2B.nt_empty = ncxc_12_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win ncbc_12 nclg_12 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition ncsc_12 := StartupHSMach.HSM.cl_scan ncbc_12 ncfs_12 ncxc_12_0.
Local Strategy expand [ncsc_12].
Lemma ncws12 : StartupHSMach.HSM.warm_pair ncsc_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncgl_12 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd ncsc_12)) (fst ncxc_12_0).
Local Strategy expand [ncgl_12].
Lemma ncwl12 : AsanStartupCertN2k.N2K.warm_pt ncgl_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncen_12_0 : list kentry := AxSymExec3B.AX2B.entriesG ncbc_12 (fst ncxc_12_0) ncgl_12 (StartupHSMach.HSM.win (s_know ncfs_12) 0 16 (length (s_know ncfs_12))) (StartupHSMach.HSM.win (fst (fst ncsc_12)) 0 16 (length (s_know ncfs_12))).
Local Strategy expand [ncen_12_0].
Lemma ncwe12_0 : StartupHSMach.HSM.warm_list ncen_12_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncen_12_1 : list kentry := AxSymExec3B.AX2B.entriesG ncbc_12 (fst ncxc_12_0) ncgl_12 (StartupHSMach.HSM.win (s_know ncfs_12) 1 16 (length (s_know ncfs_12))) (StartupHSMach.HSM.win (fst (fst ncsc_12)) 1 16 (length (s_know ncfs_12))).
Local Strategy expand [ncen_12_1].
Lemma ncwe12_1 : StartupHSMach.HSM.warm_list ncen_12_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncen_12_2 : list kentry := AxSymExec3B.AX2B.entriesG ncbc_12 (fst ncxc_12_0) ncgl_12 (StartupHSMach.HSM.win (s_know ncfs_12) 2 16 (length (s_know ncfs_12))) (StartupHSMach.HSM.win (fst (fst ncsc_12)) 2 16 (length (s_know ncfs_12))).
Local Strategy expand [ncen_12_2].
Lemma ncwe12_2 : StartupHSMach.HSM.warm_list ncen_12_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncen_12_3 : list kentry := AxSymExec3B.AX2B.entriesG ncbc_12 (fst ncxc_12_0) ncgl_12 (StartupHSMach.HSM.win (s_know ncfs_12) 3 16 (length (s_know ncfs_12))) (StartupHSMach.HSM.win (fst (fst ncsc_12)) 3 16 (length (s_know ncfs_12))).
Local Strategy expand [ncen_12_3].
Lemma ncwe12_3 : StartupHSMach.HSM.warm_list ncen_12_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncen_12_4 : list kentry := AxSymExec3B.AX2B.entriesG ncbc_12 (fst ncxc_12_0) ncgl_12 (StartupHSMach.HSM.win (s_know ncfs_12) 4 16 (length (s_know ncfs_12))) (StartupHSMach.HSM.win (fst (fst ncsc_12)) 4 16 (length (s_know ncfs_12))).
Local Strategy expand [ncen_12_4].
Lemma ncwe12_4 : StartupHSMach.HSM.warm_list ncen_12_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncen_12_5 : list kentry := AxSymExec3B.AX2B.entriesG ncbc_12 (fst ncxc_12_0) ncgl_12 (StartupHSMach.HSM.win (s_know ncfs_12) 5 16 (length (s_know ncfs_12))) (StartupHSMach.HSM.win (fst (fst ncsc_12)) 5 16 (length (s_know ncfs_12))).
Local Strategy expand [ncen_12_5].
Lemma ncwe12_5 : StartupHSMach.HSM.warm_list ncen_12_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncen_12_6 : list kentry := AxSymExec3B.AX2B.entriesG ncbc_12 (fst ncxc_12_0) ncgl_12 (StartupHSMach.HSM.win (s_know ncfs_12) 6 16 (length (s_know ncfs_12))) (StartupHSMach.HSM.win (fst (fst ncsc_12)) 6 16 (length (s_know ncfs_12))).
Local Strategy expand [ncen_12_6].
Lemma ncwe12_6 : StartupHSMach.HSM.warm_list ncen_12_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncen_12_7 : list kentry := AxSymExec3B.AX2B.entriesG ncbc_12 (fst ncxc_12_0) ncgl_12 (StartupHSMach.HSM.win (s_know ncfs_12) 7 16 (length (s_know ncfs_12))) (StartupHSMach.HSM.win (fst (fst ncsc_12)) 7 16 (length (s_know ncfs_12))).
Local Strategy expand [ncen_12_7].
Lemma ncwe12_7 : StartupHSMach.HSM.warm_list ncen_12_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncen_12_8 : list kentry := AxSymExec3B.AX2B.entriesG ncbc_12 (fst ncxc_12_0) ncgl_12 (StartupHSMach.HSM.win (s_know ncfs_12) 8 16 (length (s_know ncfs_12))) (StartupHSMach.HSM.win (fst (fst ncsc_12)) 8 16 (length (s_know ncfs_12))).
Local Strategy expand [ncen_12_8].
Lemma ncwe12_8 : StartupHSMach.HSM.warm_list ncen_12_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncen_12_9 : list kentry := AxSymExec3B.AX2B.entriesG ncbc_12 (fst ncxc_12_0) ncgl_12 (StartupHSMach.HSM.win (s_know ncfs_12) 9 16 (length (s_know ncfs_12))) (StartupHSMach.HSM.win (fst (fst ncsc_12)) 9 16 (length (s_know ncfs_12))).
Local Strategy expand [ncen_12_9].
Lemma ncwe12_9 : StartupHSMach.HSM.warm_list ncen_12_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncen_12_10 : list kentry := AxSymExec3B.AX2B.entriesG ncbc_12 (fst ncxc_12_0) ncgl_12 (StartupHSMach.HSM.win (s_know ncfs_12) 10 16 (length (s_know ncfs_12))) (StartupHSMach.HSM.win (fst (fst ncsc_12)) 10 16 (length (s_know ncfs_12))).
Local Strategy expand [ncen_12_10].
Lemma ncwe12_10 : StartupHSMach.HSM.warm_list ncen_12_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncen_12_11 : list kentry := AxSymExec3B.AX2B.entriesG ncbc_12 (fst ncxc_12_0) ncgl_12 (StartupHSMach.HSM.win (s_know ncfs_12) 11 16 (length (s_know ncfs_12))) (StartupHSMach.HSM.win (fst (fst ncsc_12)) 11 16 (length (s_know ncfs_12))).
Local Strategy expand [ncen_12_11].
Lemma ncwe12_11 : StartupHSMach.HSM.warm_list ncen_12_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncen_12_12 : list kentry := AxSymExec3B.AX2B.entriesG ncbc_12 (fst ncxc_12_0) ncgl_12 (StartupHSMach.HSM.win (s_know ncfs_12) 12 16 (length (s_know ncfs_12))) (StartupHSMach.HSM.win (fst (fst ncsc_12)) 12 16 (length (s_know ncfs_12))).
Local Strategy expand [ncen_12_12].
Lemma ncwe12_12 : StartupHSMach.HSM.warm_list ncen_12_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncen_12_13 : list kentry := AxSymExec3B.AX2B.entriesG ncbc_12 (fst ncxc_12_0) ncgl_12 (StartupHSMach.HSM.win (s_know ncfs_12) 13 16 (length (s_know ncfs_12))) (StartupHSMach.HSM.win (fst (fst ncsc_12)) 13 16 (length (s_know ncfs_12))).
Local Strategy expand [ncen_12_13].
Lemma ncwe12_13 : StartupHSMach.HSM.warm_list ncen_12_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncen_12_14 : list kentry := AxSymExec3B.AX2B.entriesG ncbc_12 (fst ncxc_12_0) ncgl_12 (StartupHSMach.HSM.win (s_know ncfs_12) 14 16 (length (s_know ncfs_12))) (StartupHSMach.HSM.win (fst (fst ncsc_12)) 14 16 (length (s_know ncfs_12))).
Local Strategy expand [ncen_12_14].
Lemma ncwe12_14 : StartupHSMach.HSM.warm_list ncen_12_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncen_12_15 : list kentry := AxSymExec3B.AX2B.entriesG ncbc_12 (fst ncxc_12_0) ncgl_12 (StartupHSMach.HSM.win (s_know ncfs_12) 15 16 (length (s_know ncfs_12))) (StartupHSMach.HSM.win (fst (fst ncsc_12)) 15 16 (length (s_know ncfs_12))).
Local Strategy expand [ncen_12_15].
Lemma ncwe12_15 : StartupHSMach.HSM.warm_list ncen_12_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncen_12 : list kentry := concat [ncen_12_0; ncen_12_1; ncen_12_2; ncen_12_3; ncen_12_4; ncen_12_5; ncen_12_6; ncen_12_7; ncen_12_8; ncen_12_9; ncen_12_10; ncen_12_11; ncen_12_12; ncen_12_13; ncen_12_14; ncen_12_15].
Local Strategy expand [ncen_12].
Lemma nceE12 : AxSymExec3B.AX2B.entriesG ncbc_12 (fst ncxc_12_0) ncgl_12 (s_know ncfs_12) (fst (fst ncsc_12)) = ncen_12.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win ncbc_12 (fst ncxc_12_0) ncgl_12 (s_know ncfs_12) (fst (fst ncsc_12)) 16 eq_refl). reflexivity. Qed.
Definition ncst_12 : acs := StartupHSMach.HSM.cl_mk 344 ncst_11 ncfs_12 (StartupHSMach.HSM.cl_kn ncfs_12 nclg_12 (StartupHSMach.HSM.cl_sp ncbc_12 ncxc_12_0) ncen_12).
Local Strategy expand [ncst_12].
Lemma ncwt12 : StartupHSMach.HSM.warm_acs ncst_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncq_12 : plan := StartupHSMach.HSM.rest 1 ncq_11.
Local Strategy expand [ncq_12].
Lemma ncgE12 : StartupHSMach.HSM.cl_log ncfs_12 = nclg_12.
Proof. exact eq_refl. Qed.
Lemma ncxF12 : StartupHSMach.HSM.cl_stx ncbc_12 nclg_12 = ncxc_12_0.
Proof. exact ncxE12. Qed.
Lemma ncsE12 : StartupHSMach.HSM.cl_scan ncbc_12 ncfs_12 ncxc_12_0 = ncsc_12.
Proof. exact eq_refl. Qed.
Lemma nclE12 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd ncsc_12)) (fst ncxc_12_0) = ncgl_12.
Proof. exact eq_refl. Qed.
Lemma nceF12 : StartupHSMach.HSM.cl_en ncbc_12 ncfs_12 ncxc_12_0 (StartupHSMach.HSM.cl_scan ncbc_12 ncfs_12 ncxc_12_0) = ncen_12.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite ncsE12. rewrite nclE12. exact nceE12. Qed.
Lemma nccc12 : StartupHSRunCut.RCUT.rcut_close 344 ncbc_12 ncst_11 ncfs_12 = Some ncst_12.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts 344 ncbc_12 ncst_11 ncfs_12). rewrite ncgE12. rewrite ncxF12. rewrite nceF12. exact eq_refl. Qed.
Lemma ncra12 : StartupHSRunCut.RCUT.rcut_steps SEGS ncbc_12 nckx_12 ITv 0 (AsanStartupCertNCm.NCM.pr_stops ncq_11 ++ STOPS BOTH) (500 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10)))))))))))))))))))%nat (StartupHSRunCut.RCUT.rcut_start ncst_11) = ncl_12_19.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold ncl_12_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold ncl_12_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold ncl_12_3; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold ncl_12_4; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold ncl_12_5; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold ncl_12_6; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold ncl_12_7; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold ncl_12_8; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold ncl_12_9; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold ncl_12_10; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold ncl_12_11; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold ncl_12_12; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold ncl_12_13; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold ncl_12_14; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold ncl_12_15; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold ncl_12_16; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold ncl_12_17; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold ncl_12_18; reflexivity|]. unfold ncl_12_19; reflexivity. Qed.
Lemma ncbk12 : StartupHSRunCut.RCUT.rcut_bc ncst_11 = ncbc_12.
Proof. unfold ncbc_12. reflexivity. Qed.
Lemma nckk12 : StartupHSRunCut.RCUT.rcut_kx ncst_11 = nckx_12.
Proof. unfold nckx_12. reflexivity. Qed.
Lemma ncqr12 : ncq_11 = PRun (AsanStartupCertNCm.NCM.pr_stops ncq_11) (AsanStartupCertNCm.NCM.pr_k ncq_11).
Proof. vm_cast_no_check (@eq_refl plan ncq_11). Qed.
Lemma ncfk12 : fresh_ok 344 ncst_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nclq12 : Nat.leb (500 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10)))))))))))))))))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce12 : CK 2988 ncst_11 ncq_11 = CK 2987 ncst_12 ncq_12.
Proof. pose proof nccc12 as H0. unfold ncfs_12 in H0. refine (eq_trans (f_equal (fun p => CK 2988 ncst_11 p) ncqr12) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF 2987 ncst_11 (AsanStartupCertNCm.NCM.pr_stops ncq_11) (AsanStartupCertNCm.NCM.pr_k ncq_11) (500 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10)))))))))))))))))))%nat ncbc_12 nckx_12 ncl_12_19 ncst_12 ncbk12 nckk12 ncfk12 nclq12 ncra12 H0) as H. change (AsanStartupCertNCm.NCM.pr_k ncq_11) with ncq_12 in H. exact H. Qed.
Definition ncer_2 : option (Z * Z) := erange (kn ncst_12) (AsanStartupCertNCm.NCM.sp_e ncq_12).
Local Strategy expand [ncer_2].
Lemma ncsq2 : ncq_12 = PSplit (AsanStartupCertNCm.NCM.sp_e ncq_12) (AsanStartupCertNCm.NCM.sp_mid ncq_12) (AsanStartupCertNCm.NCM.sp_k1 ncq_12) (AsanStartupCertNCm.NCM.sp_k2 ncq_12).
Proof. vm_cast_no_check (@eq_refl plan ncq_12). Qed.
Lemma ncsv2 : expr_vars_lt 344 (AsanStartupCertNCm.NCM.sp_e ncq_12) = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma ncsr2 : erange (kn ncst_12) (AsanStartupCertNCm.NCM.sp_e ncq_12) = Some ((AsanStartupCertNCm.NCM.lo_of ncer_2), (AsanStartupCertNCm.NCM.hi_of ncer_2)).
Proof. vm_cast_no_check (@eq_refl (option (Z * Z)) ncer_2). Qed.
Definition ncsa_2 : acs := set_kn ncst_12 (KRange (AsanStartupCertNCm.NCM.sp_e ncq_12) (AsanStartupCertNCm.NCM.lo_of ncer_2) (AsanStartupCertNCm.NCM.sp_mid ncq_12) :: kn ncst_12).
Local Strategy expand [ncsa_2].
Definition ncsb_2 : acs := set_kn ncst_12 (KRange (AsanStartupCertNCm.NCM.sp_e ncq_12) ((AsanStartupCertNCm.NCM.sp_mid ncq_12) + 1) (AsanStartupCertNCm.NCM.hi_of ncer_2) :: kn ncst_12).
Local Strategy expand [ncsb_2].
Lemma ncsm2 : (Z.leb (AsanStartupCertNCm.NCM.lo_of ncer_2) (AsanStartupCertNCm.NCM.sp_mid ncq_12) && Z.ltb (AsanStartupCertNCm.NCM.sp_mid ncq_12) (AsanStartupCertNCm.NCM.hi_of ncer_2))%bool = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma ncsp2 : CK 2987 ncst_12 ncq_12 = AsanStartupCertNCm.NCM.comb (AsanStartupCertNCm.NCM.sp_e ncq_12) (AsanStartupCertNCm.NCM.sp_mid ncq_12) (CK 2986 ncsa_2 (AsanStartupCertNCm.NCM.sp_k1 ncq_12)) (CK 2986 ncsb_2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)).
Proof. refine (eq_trans (f_equal (fun p => CK 2987 ncst_12 p) ncsq2) _). refine (eq_trans (AsanStartupCertNCm.NCM.split_both_c SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF 2986 None ncst_12 (AsanStartupCertNCm.NCM.sp_e ncq_12) (AsanStartupCertNCm.NCM.sp_mid ncq_12) (AsanStartupCertNCm.NCM.sp_k1 ncq_12) (AsanStartupCertNCm.NCM.sp_k2 ncq_12) (AsanStartupCertNCm.NCM.lo_of ncer_2) (AsanStartupCertNCm.NCM.hi_of ncer_2) eq_refl ncsv2 ncsr2 ncsm2) _). unfold ncsa_2, ncsb_2. reflexivity. Qed.
Definition ncr_13 : cres := CK 2986 ncsa_2 (StartupHSMach.HSM.cutl HZ 1 (AsanStartupCertNCm.NCM.sp_k1 ncq_12)).
Local Strategy expand [ncr_13].
Definition ncst_13 : acs := StartupHSMach.HSM.hole_st ncr_13 ncsa_2.
Local Strategy expand [ncst_13].
Definition ncq_13 : plan := StartupHSMach.HSM.rest 1 (AsanStartupCertNCm.NCM.sp_k1 ncq_12).
Local Strategy expand [ncq_13].
Lemma ncpc13 : ncr_13 = CErr 4 (PHandoff HZ) ncst_13.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_13)). Qed.
Lemma ncln13 : StartupHSMach.HSM.lin 1 (AsanStartupCertNCm.NCM.sp_k1 ncq_12) = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce13 : CK 2986 ncsa_2 (AsanStartupCertNCm.NCM.sp_k1 ncq_12) = CK 2985 ncst_13 ncq_13.
Proof. pose proof ncpc13 as H0. unfold ncr_13 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2985 2986 None ncsa_2 (AsanStartupCertNCm.NCM.sp_k1 ncq_12) ncst_13 nchz ncln13 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 (AsanStartupCertNCm.NCM.sp_k1 ncq_12)) with ncq_13 in H. exact H. Qed.
Definition ncr_14 : cres := CK 2985 ncst_13 (StartupHSMach.HSM.cutl HZ 1 ncq_13).
Local Strategy expand [ncr_14].
Definition ncst_14 : acs := StartupHSMach.HSM.hole_st ncr_14 ncst_13.
Local Strategy expand [ncst_14].
Definition ncq_14 : plan := StartupHSMach.HSM.rest 1 ncq_13.
Local Strategy expand [ncq_14].
Lemma ncpc14 : ncr_14 = CErr 4 (PHandoff HZ) ncst_14.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_14)). Qed.
Lemma ncln14 : StartupHSMach.HSM.lin 1 ncq_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce14 : CK 2985 ncst_13 ncq_13 = CK 2984 ncst_14 ncq_14.
Proof. pose proof ncpc14 as H0. unfold ncr_14 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2984 2985 None ncst_13 ncq_13 ncst_14 nchz ncln14 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_13) with ncq_14 in H. exact H. Qed.
Definition ncr_15 : cres := CK 2984 ncst_14 (StartupHSMach.HSM.cutl HZ 1 ncq_14).
Local Strategy expand [ncr_15].
Definition ncst_15 : acs := StartupHSMach.HSM.hole_st ncr_15 ncst_14.
Local Strategy expand [ncst_15].
Definition ncq_15 : plan := StartupHSMach.HSM.rest 1 ncq_14.
Local Strategy expand [ncq_15].
Lemma ncpc15 : ncr_15 = CErr 4 (PHandoff HZ) ncst_15.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_15)). Qed.
Lemma ncln15 : StartupHSMach.HSM.lin 1 ncq_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce15 : CK 2984 ncst_14 ncq_14 = CK 2983 ncst_15 ncq_15.
Proof. pose proof ncpc15 as H0. unfold ncr_15 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2983 2984 None ncst_14 ncq_14 ncst_15 nchz ncln15 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_14) with ncq_15 in H. exact H. Qed.
Definition ncr_16 : cres := CK 2983 ncst_15 (StartupHSMach.HSM.cutl HZ 1 ncq_15).
Local Strategy expand [ncr_16].
Definition ncst_16 : acs := StartupHSMach.HSM.hole_st ncr_16 ncst_15.
Local Strategy expand [ncst_16].
Definition ncq_16 : plan := StartupHSMach.HSM.rest 1 ncq_15.
Local Strategy expand [ncq_16].
Lemma ncpc16 : ncr_16 = CErr 4 (PHandoff HZ) ncst_16.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_16)). Qed.
Lemma ncln16 : StartupHSMach.HSM.lin 1 ncq_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce16 : CK 2983 ncst_15 ncq_15 = CK 2982 ncst_16 ncq_16.
Proof. pose proof ncpc16 as H0. unfold ncr_16 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2982 2983 None ncst_15 ncq_15 ncst_16 nchz ncln16 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_15) with ncq_16 in H. exact H. Qed.
Lemma nclf1 : CK 2982 ncst_16 ncq_16 = COk (AsanStartupCertNCm.NCM.lf_sh ncq_16).
Proof. vm_cast_no_check (@eq_refl cres (COk (AsanStartupCertNCm.NCM.lf_sh ncq_16))). Qed.
Definition ncer_3 : option (Z * Z) := erange (kn ncsb_2) (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 ncq_12)).
Local Strategy expand [ncer_3].
Lemma ncsq3 : (AsanStartupCertNCm.NCM.sp_k2 ncq_12) = PSplit (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 ncq_12)) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 ncq_12)) (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)) (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)).
Proof. vm_cast_no_check (@eq_refl plan (AsanStartupCertNCm.NCM.sp_k2 ncq_12)). Qed.
Lemma ncsv3 : expr_vars_lt 344 (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 ncq_12)) = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma ncsr3 : erange (kn ncsb_2) (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 ncq_12)) = Some ((AsanStartupCertNCm.NCM.lo_of ncer_3), (AsanStartupCertNCm.NCM.hi_of ncer_3)).
Proof. vm_cast_no_check (@eq_refl (option (Z * Z)) ncer_3). Qed.
Definition ncsa_3 : acs := set_kn ncsb_2 (KRange (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 ncq_12)) (AsanStartupCertNCm.NCM.lo_of ncer_3) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 ncq_12)) :: kn ncsb_2).
Local Strategy expand [ncsa_3].
Definition ncsb_3 : acs := set_kn ncsb_2 (KRange (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 ncq_12)) ((AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 ncq_12)) + 1) (AsanStartupCertNCm.NCM.hi_of ncer_3) :: kn ncsb_2).
Local Strategy expand [ncsb_3].
Lemma ncsm3 : (Z.leb (AsanStartupCertNCm.NCM.lo_of ncer_3) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 ncq_12)) && Z.ltb (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 ncq_12)) (AsanStartupCertNCm.NCM.hi_of ncer_3))%bool = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma ncsp3 : CK 2986 ncsb_2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12) = AsanStartupCertNCm.NCM.comb (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 ncq_12)) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 ncq_12)) (CK 2985 ncsa_3 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))) (CK 2985 ncsb_3 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))).
Proof. refine (eq_trans (f_equal (fun p => CK 2986 ncsb_2 p) ncsq3) _). refine (eq_trans (AsanStartupCertNCm.NCM.split_both_c SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF 2985 None ncsb_2 (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 ncq_12)) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 ncq_12)) (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)) (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)) (AsanStartupCertNCm.NCM.lo_of ncer_3) (AsanStartupCertNCm.NCM.hi_of ncer_3) eq_refl ncsv3 ncsr3 ncsm3) _). unfold ncsa_3, ncsb_3. reflexivity. Qed.
Definition ncr_17 : cres := CK 2985 ncsa_3 (StartupHSMach.HSM.cutl HZ 1 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))).
Local Strategy expand [ncr_17].
Definition ncst_17 : acs := StartupHSMach.HSM.hole_st ncr_17 ncsa_3.
Local Strategy expand [ncst_17].
Definition ncq_17 : plan := StartupHSMach.HSM.rest 1 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)).
Local Strategy expand [ncq_17].
Lemma ncpc17 : ncr_17 = CErr 4 (PHandoff HZ) ncst_17.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_17)). Qed.
Lemma ncln17 : StartupHSMach.HSM.lin 1 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)) = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce17 : CK 2985 ncsa_3 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)) = CK 2984 ncst_17 ncq_17.
Proof. pose proof ncpc17 as H0. unfold ncr_17 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2984 2985 None ncsa_3 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)) ncst_17 nchz ncln17 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))) with ncq_17 in H. exact H. Qed.
Definition ncr_18 : cres := CK 2984 ncst_17 (StartupHSMach.HSM.cutl HZ 1 ncq_17).
Local Strategy expand [ncr_18].
Definition ncst_18 : acs := StartupHSMach.HSM.hole_st ncr_18 ncst_17.
Local Strategy expand [ncst_18].
Definition ncq_18 : plan := StartupHSMach.HSM.rest 1 ncq_17.
Local Strategy expand [ncq_18].
Lemma ncpc18 : ncr_18 = CErr 4 (PHandoff HZ) ncst_18.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_18)). Qed.
Lemma ncln18 : StartupHSMach.HSM.lin 1 ncq_17 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce18 : CK 2984 ncst_17 ncq_17 = CK 2983 ncst_18 ncq_18.
Proof. pose proof ncpc18 as H0. unfold ncr_18 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2983 2984 None ncst_17 ncq_17 ncst_18 nchz ncln18 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_17) with ncq_18 in H. exact H. Qed.
Definition ncr_19 : cres := CK 2983 ncst_18 (StartupHSMach.HSM.cutl HZ 1 ncq_18).
Local Strategy expand [ncr_19].
Definition ncst_19 : acs := StartupHSMach.HSM.hole_st ncr_19 ncst_18.
Local Strategy expand [ncst_19].
Definition ncq_19 : plan := StartupHSMach.HSM.rest 1 ncq_18.
Local Strategy expand [ncq_19].
Lemma ncpc19 : ncr_19 = CErr 4 (PHandoff HZ) ncst_19.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_19)). Qed.
Lemma ncln19 : StartupHSMach.HSM.lin 1 ncq_18 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce19 : CK 2983 ncst_18 ncq_18 = CK 2982 ncst_19 ncq_19.
Proof. pose proof ncpc19 as H0. unfold ncr_19 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2982 2983 None ncst_18 ncq_18 ncst_19 nchz ncln19 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_18) with ncq_19 in H. exact H. Qed.
Definition ncr_20 : cres := CK 2982 ncst_19 (StartupHSMach.HSM.cutl HZ 1 ncq_19).
Local Strategy expand [ncr_20].
Definition ncst_20 : acs := StartupHSMach.HSM.hole_st ncr_20 ncst_19.
Local Strategy expand [ncst_20].
Definition ncq_20 : plan := StartupHSMach.HSM.rest 1 ncq_19.
Local Strategy expand [ncq_20].
Lemma ncpc20 : ncr_20 = CErr 4 (PHandoff HZ) ncst_20.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_20)). Qed.
Lemma ncln20 : StartupHSMach.HSM.lin 1 ncq_19 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce20 : CK 2982 ncst_19 ncq_19 = CK 2981 ncst_20 ncq_20.
Proof. pose proof ncpc20 as H0. unfold ncr_20 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2981 2982 None ncst_19 ncq_19 ncst_20 nchz ncln20 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_19) with ncq_20 in H. exact H. Qed.
Definition ncr_21 : cres := CK 2981 ncst_20 (StartupHSMach.HSM.cutl HZ 1 ncq_20).
Local Strategy expand [ncr_21].
Definition ncst_21 : acs := StartupHSMach.HSM.hole_st ncr_21 ncst_20.
Local Strategy expand [ncst_21].
Definition ncq_21 : plan := StartupHSMach.HSM.rest 1 ncq_20.
Local Strategy expand [ncq_21].
Lemma ncpc21 : ncr_21 = CErr 4 (PHandoff HZ) ncst_21.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_21)). Qed.
Lemma ncln21 : StartupHSMach.HSM.lin 1 ncq_20 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce21 : CK 2981 ncst_20 ncq_20 = CK 2980 ncst_21 ncq_21.
Proof. pose proof ncpc21 as H0. unfold ncr_21 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2980 2981 None ncst_20 ncq_20 ncst_21 nchz ncln21 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_20) with ncq_21 in H. exact H. Qed.
Definition ncr_22 : cres := CK 2980 ncst_21 (StartupHSMach.HSM.cutl HZ 1 ncq_21).
Local Strategy expand [ncr_22].
Definition ncst_22 : acs := StartupHSMach.HSM.hole_st ncr_22 ncst_21.
Local Strategy expand [ncst_22].
Definition ncq_22 : plan := StartupHSMach.HSM.rest 1 ncq_21.
Local Strategy expand [ncq_22].
Lemma ncpc22 : ncr_22 = CErr 4 (PHandoff HZ) ncst_22.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_22)). Qed.
Lemma ncln22 : StartupHSMach.HSM.lin 1 ncq_21 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce22 : CK 2980 ncst_21 ncq_21 = CK 2979 ncst_22 ncq_22.
Proof. pose proof ncpc22 as H0. unfold ncr_22 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2979 2980 None ncst_21 ncq_21 ncst_22 nchz ncln22 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_21) with ncq_22 in H. exact H. Qed.
Lemma nclf2 : CK 2979 ncst_22 ncq_22 = COk (AsanStartupCertNCm.NCM.lf_sh ncq_22).
Proof. vm_cast_no_check (@eq_refl cres (COk (AsanStartupCertNCm.NCM.lf_sh ncq_22))). Qed.
Definition ncer_4 : option (Z * Z) := erange (kn ncsb_3) (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))).
Local Strategy expand [ncer_4].
Lemma ncsq4 : (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)) = PSplit (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))) (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))) (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))).
Proof. vm_cast_no_check (@eq_refl plan (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))). Qed.
Lemma ncsv4 : expr_vars_lt 344 (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))) = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma ncsr4 : erange (kn ncsb_3) (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))) = Some ((AsanStartupCertNCm.NCM.lo_of ncer_4), (AsanStartupCertNCm.NCM.hi_of ncer_4)).
Proof. vm_cast_no_check (@eq_refl (option (Z * Z)) ncer_4). Qed.
Definition ncsa_4 : acs := set_kn ncsb_3 (KRange (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))) (AsanStartupCertNCm.NCM.lo_of ncer_4) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))) :: kn ncsb_3).
Local Strategy expand [ncsa_4].
Definition ncsb_4 : acs := set_kn ncsb_3 (KRange (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))) ((AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))) + 1) (AsanStartupCertNCm.NCM.hi_of ncer_4) :: kn ncsb_3).
Local Strategy expand [ncsb_4].
Lemma ncsm4 : (Z.leb (AsanStartupCertNCm.NCM.lo_of ncer_4) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))) && Z.ltb (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))) (AsanStartupCertNCm.NCM.hi_of ncer_4))%bool = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma ncsp4 : CK 2985 ncsb_3 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)) = AsanStartupCertNCm.NCM.comb (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))) (CK 2984 ncsa_4 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))) (CK 2984 ncsb_4 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))).
Proof. refine (eq_trans (f_equal (fun p => CK 2985 ncsb_3 p) ncsq4) _). refine (eq_trans (AsanStartupCertNCm.NCM.split_both_c SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF 2984 None ncsb_3 (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))) (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))) (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))) (AsanStartupCertNCm.NCM.lo_of ncer_4) (AsanStartupCertNCm.NCM.hi_of ncer_4) eq_refl ncsv4 ncsr4 ncsm4) _). unfold ncsa_4, ncsb_4. reflexivity. Qed.
Definition ncr_23 : cres := CK 2984 ncsa_4 (StartupHSMach.HSM.cutl HZ 1 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))).
Local Strategy expand [ncr_23].
Definition ncst_23 : acs := StartupHSMach.HSM.hole_st ncr_23 ncsa_4.
Local Strategy expand [ncst_23].
Definition ncq_23 : plan := StartupHSMach.HSM.rest 1 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))).
Local Strategy expand [ncq_23].
Lemma ncpc23 : ncr_23 = CErr 4 (PHandoff HZ) ncst_23.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_23)). Qed.
Lemma ncln23 : StartupHSMach.HSM.lin 1 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))) = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce23 : CK 2984 ncsa_4 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))) = CK 2983 ncst_23 ncq_23.
Proof. pose proof ncpc23 as H0. unfold ncr_23 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2983 2984 None ncsa_4 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))) ncst_23 nchz ncln23 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))) with ncq_23 in H. exact H. Qed.
Definition ncr_24 : cres := CK 2983 ncst_23 (StartupHSMach.HSM.cutl HZ 1 ncq_23).
Local Strategy expand [ncr_24].
Definition ncst_24 : acs := StartupHSMach.HSM.hole_st ncr_24 ncst_23.
Local Strategy expand [ncst_24].
Definition ncq_24 : plan := StartupHSMach.HSM.rest 1 ncq_23.
Local Strategy expand [ncq_24].
Lemma ncpc24 : ncr_24 = CErr 4 (PHandoff HZ) ncst_24.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_24)). Qed.
Lemma ncln24 : StartupHSMach.HSM.lin 1 ncq_23 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce24 : CK 2983 ncst_23 ncq_23 = CK 2982 ncst_24 ncq_24.
Proof. pose proof ncpc24 as H0. unfold ncr_24 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2982 2983 None ncst_23 ncq_23 ncst_24 nchz ncln24 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_23) with ncq_24 in H. exact H. Qed.
Definition ncr_25 : cres := CK 2982 ncst_24 (StartupHSMach.HSM.cutl HZ 1 ncq_24).
Local Strategy expand [ncr_25].
Definition ncst_25 : acs := StartupHSMach.HSM.hole_st ncr_25 ncst_24.
Local Strategy expand [ncst_25].
Definition ncq_25 : plan := StartupHSMach.HSM.rest 1 ncq_24.
Local Strategy expand [ncq_25].
Lemma ncpc25 : ncr_25 = CErr 4 (PHandoff HZ) ncst_25.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_25)). Qed.
Lemma ncln25 : StartupHSMach.HSM.lin 1 ncq_24 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce25 : CK 2982 ncst_24 ncq_24 = CK 2981 ncst_25 ncq_25.
Proof. pose proof ncpc25 as H0. unfold ncr_25 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2981 2982 None ncst_24 ncq_24 ncst_25 nchz ncln25 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_24) with ncq_25 in H. exact H. Qed.
Definition ncr_26 : cres := CK 2981 ncst_25 (StartupHSMach.HSM.cutl HZ 1 ncq_25).
Local Strategy expand [ncr_26].
Definition ncst_26 : acs := StartupHSMach.HSM.hole_st ncr_26 ncst_25.
Local Strategy expand [ncst_26].
Definition ncq_26 : plan := StartupHSMach.HSM.rest 1 ncq_25.
Local Strategy expand [ncq_26].
Lemma ncpc26 : ncr_26 = CErr 4 (PHandoff HZ) ncst_26.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_26)). Qed.
Lemma ncln26 : StartupHSMach.HSM.lin 1 ncq_25 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce26 : CK 2981 ncst_25 ncq_25 = CK 2980 ncst_26 ncq_26.
Proof. pose proof ncpc26 as H0. unfold ncr_26 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2980 2981 None ncst_25 ncq_25 ncst_26 nchz ncln26 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_25) with ncq_26 in H. exact H. Qed.
Definition ncr_27 : cres := CK 2980 ncst_26 (StartupHSMach.HSM.cutl HZ 1 ncq_26).
Local Strategy expand [ncr_27].
Definition ncst_27 : acs := StartupHSMach.HSM.hole_st ncr_27 ncst_26.
Local Strategy expand [ncst_27].
Definition ncq_27 : plan := StartupHSMach.HSM.rest 1 ncq_26.
Local Strategy expand [ncq_27].
Lemma ncpc27 : ncr_27 = CErr 4 (PHandoff HZ) ncst_27.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_27)). Qed.
Lemma ncln27 : StartupHSMach.HSM.lin 1 ncq_26 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce27 : CK 2980 ncst_26 ncq_26 = CK 2979 ncst_27 ncq_27.
Proof. pose proof ncpc27 as H0. unfold ncr_27 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2979 2980 None ncst_26 ncq_26 ncst_27 nchz ncln27 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_26) with ncq_27 in H. exact H. Qed.
Definition ncr_28 : cres := CK 2979 ncst_27 (StartupHSMach.HSM.cutl HZ 1 ncq_27).
Local Strategy expand [ncr_28].
Definition ncst_28 : acs := StartupHSMach.HSM.hole_st ncr_28 ncst_27.
Local Strategy expand [ncst_28].
Definition ncq_28 : plan := StartupHSMach.HSM.rest 1 ncq_27.
Local Strategy expand [ncq_28].
Lemma ncpc28 : ncr_28 = CErr 4 (PHandoff HZ) ncst_28.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_28)). Qed.
Lemma ncln28 : StartupHSMach.HSM.lin 1 ncq_27 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce28 : CK 2979 ncst_27 ncq_27 = CK 2978 ncst_28 ncq_28.
Proof. pose proof ncpc28 as H0. unfold ncr_28 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2978 2979 None ncst_27 ncq_27 ncst_28 nchz ncln28 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_27) with ncq_28 in H. exact H. Qed.
Lemma nclf3 : CK 2978 ncst_28 ncq_28 = COk (AsanStartupCertNCm.NCM.lf_sh ncq_28).
Proof. vm_cast_no_check (@eq_refl cres (COk (AsanStartupCertNCm.NCM.lf_sh ncq_28))). Qed.
Definition ncer_5 : option (Z * Z) := erange (kn ncsb_4) (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))).
Local Strategy expand [ncer_5].
Lemma ncsq5 : (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))) = PSplit (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))) (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))) (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))).
Proof. vm_cast_no_check (@eq_refl plan (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))). Qed.
Lemma ncsv5 : expr_vars_lt 344 (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))) = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma ncsr5 : erange (kn ncsb_4) (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))) = Some ((AsanStartupCertNCm.NCM.lo_of ncer_5), (AsanStartupCertNCm.NCM.hi_of ncer_5)).
Proof. vm_cast_no_check (@eq_refl (option (Z * Z)) ncer_5). Qed.
Definition ncsa_5 : acs := set_kn ncsb_4 (KRange (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))) (AsanStartupCertNCm.NCM.lo_of ncer_5) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))) :: kn ncsb_4).
Local Strategy expand [ncsa_5].
Definition ncsb_5 : acs := set_kn ncsb_4 (KRange (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))) ((AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))) + 1) (AsanStartupCertNCm.NCM.hi_of ncer_5) :: kn ncsb_4).
Local Strategy expand [ncsb_5].
Lemma ncsm5 : (Z.leb (AsanStartupCertNCm.NCM.lo_of ncer_5) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))) && Z.ltb (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))) (AsanStartupCertNCm.NCM.hi_of ncer_5))%bool = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma ncsp5 : CK 2984 ncsb_4 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))) = AsanStartupCertNCm.NCM.comb (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))) (CK 2983 ncsa_5 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))))) (CK 2983 ncsb_5 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))))).
Proof. refine (eq_trans (f_equal (fun p => CK 2984 ncsb_4 p) ncsq5) _). refine (eq_trans (AsanStartupCertNCm.NCM.split_both_c SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF 2983 None ncsb_4 (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))) (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))) (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))) (AsanStartupCertNCm.NCM.lo_of ncer_5) (AsanStartupCertNCm.NCM.hi_of ncer_5) eq_refl ncsv5 ncsr5 ncsm5) _). unfold ncsa_5, ncsb_5. reflexivity. Qed.
Definition ncr_29 : cres := CK 2983 ncsa_5 (StartupHSMach.HSM.cutl HZ 1 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))))).
Local Strategy expand [ncr_29].
Definition ncst_29 : acs := StartupHSMach.HSM.hole_st ncr_29 ncsa_5.
Local Strategy expand [ncst_29].
Definition ncq_29 : plan := StartupHSMach.HSM.rest 1 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))).
Local Strategy expand [ncq_29].
Lemma ncpc29 : ncr_29 = CErr 4 (PHandoff HZ) ncst_29.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_29)). Qed.
Lemma ncln29 : StartupHSMach.HSM.lin 1 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))) = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce29 : CK 2983 ncsa_5 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))) = CK 2982 ncst_29 ncq_29.
Proof. pose proof ncpc29 as H0. unfold ncr_29 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2982 2983 None ncsa_5 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))) ncst_29 nchz ncln29 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))))) with ncq_29 in H. exact H. Qed.
Definition ncr_30 : cres := CK 2982 ncst_29 (StartupHSMach.HSM.cutl HZ 1 ncq_29).
Local Strategy expand [ncr_30].
Definition ncst_30 : acs := StartupHSMach.HSM.hole_st ncr_30 ncst_29.
Local Strategy expand [ncst_30].
Definition ncq_30 : plan := StartupHSMach.HSM.rest 1 ncq_29.
Local Strategy expand [ncq_30].
Lemma ncpc30 : ncr_30 = CErr 4 (PHandoff HZ) ncst_30.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_30)). Qed.
Lemma ncln30 : StartupHSMach.HSM.lin 1 ncq_29 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce30 : CK 2982 ncst_29 ncq_29 = CK 2981 ncst_30 ncq_30.
Proof. pose proof ncpc30 as H0. unfold ncr_30 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2981 2982 None ncst_29 ncq_29 ncst_30 nchz ncln30 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_29) with ncq_30 in H. exact H. Qed.
Definition ncr_31 : cres := CK 2981 ncst_30 (StartupHSMach.HSM.cutl HZ 1 ncq_30).
Local Strategy expand [ncr_31].
Definition ncst_31 : acs := StartupHSMach.HSM.hole_st ncr_31 ncst_30.
Local Strategy expand [ncst_31].
Definition ncq_31 : plan := StartupHSMach.HSM.rest 1 ncq_30.
Local Strategy expand [ncq_31].
Lemma ncpc31 : ncr_31 = CErr 4 (PHandoff HZ) ncst_31.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_31)). Qed.
Lemma ncln31 : StartupHSMach.HSM.lin 1 ncq_30 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce31 : CK 2981 ncst_30 ncq_30 = CK 2980 ncst_31 ncq_31.
Proof. pose proof ncpc31 as H0. unfold ncr_31 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2980 2981 None ncst_30 ncq_30 ncst_31 nchz ncln31 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_30) with ncq_31 in H. exact H. Qed.
Definition ncr_32 : cres := CK 2980 ncst_31 (StartupHSMach.HSM.cutl HZ 1 ncq_31).
Local Strategy expand [ncr_32].
Definition ncst_32 : acs := StartupHSMach.HSM.hole_st ncr_32 ncst_31.
Local Strategy expand [ncst_32].
Definition ncq_32 : plan := StartupHSMach.HSM.rest 1 ncq_31.
Local Strategy expand [ncq_32].
Lemma ncpc32 : ncr_32 = CErr 4 (PHandoff HZ) ncst_32.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_32)). Qed.
Lemma ncln32 : StartupHSMach.HSM.lin 1 ncq_31 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce32 : CK 2980 ncst_31 ncq_31 = CK 2979 ncst_32 ncq_32.
Proof. pose proof ncpc32 as H0. unfold ncr_32 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2979 2980 None ncst_31 ncq_31 ncst_32 nchz ncln32 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_31) with ncq_32 in H. exact H. Qed.
Definition ncr_33 : cres := CK 2979 ncst_32 (StartupHSMach.HSM.cutl HZ 1 ncq_32).
Local Strategy expand [ncr_33].
Definition ncst_33 : acs := StartupHSMach.HSM.hole_st ncr_33 ncst_32.
Local Strategy expand [ncst_33].
Definition ncq_33 : plan := StartupHSMach.HSM.rest 1 ncq_32.
Local Strategy expand [ncq_33].
Lemma ncpc33 : ncr_33 = CErr 4 (PHandoff HZ) ncst_33.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_33)). Qed.
Lemma ncln33 : StartupHSMach.HSM.lin 1 ncq_32 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce33 : CK 2979 ncst_32 ncq_32 = CK 2978 ncst_33 ncq_33.
Proof. pose proof ncpc33 as H0. unfold ncr_33 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2978 2979 None ncst_32 ncq_32 ncst_33 nchz ncln33 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_32) with ncq_33 in H. exact H. Qed.
Definition ncr_34 : cres := CK 2978 ncst_33 (StartupHSMach.HSM.cutl HZ 1 ncq_33).
Local Strategy expand [ncr_34].
Definition ncst_34 : acs := StartupHSMach.HSM.hole_st ncr_34 ncst_33.
Local Strategy expand [ncst_34].
Definition ncq_34 : plan := StartupHSMach.HSM.rest 1 ncq_33.
Local Strategy expand [ncq_34].
Lemma ncpc34 : ncr_34 = CErr 4 (PHandoff HZ) ncst_34.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_34)). Qed.
Lemma ncln34 : StartupHSMach.HSM.lin 1 ncq_33 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce34 : CK 2978 ncst_33 ncq_33 = CK 2977 ncst_34 ncq_34.
Proof. pose proof ncpc34 as H0. unfold ncr_34 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2977 2978 None ncst_33 ncq_33 ncst_34 nchz ncln34 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_33) with ncq_34 in H. exact H. Qed.
Lemma nclf4 : CK 2977 ncst_34 ncq_34 = COk (AsanStartupCertNCm.NCM.lf_sh ncq_34).
Proof. vm_cast_no_check (@eq_refl cres (COk (AsanStartupCertNCm.NCM.lf_sh ncq_34))). Qed.
Definition ncer_6 : option (Z * Z) := erange (kn ncsb_5) (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))))).
Local Strategy expand [ncer_6].
Lemma ncsq6 : (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))) = PSplit (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))))) (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))))) (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))))).
Proof. vm_cast_no_check (@eq_refl plan (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))))). Qed.
Lemma ncsv6 : expr_vars_lt 344 (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))))) = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma ncsr6 : erange (kn ncsb_5) (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))))) = Some ((AsanStartupCertNCm.NCM.lo_of ncer_6), (AsanStartupCertNCm.NCM.hi_of ncer_6)).
Proof. vm_cast_no_check (@eq_refl (option (Z * Z)) ncer_6). Qed.
Definition ncsa_6 : acs := set_kn ncsb_5 (KRange (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))))) (AsanStartupCertNCm.NCM.lo_of ncer_6) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))))) :: kn ncsb_5).
Local Strategy expand [ncsa_6].
Definition ncsb_6 : acs := set_kn ncsb_5 (KRange (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))))) ((AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))))) + 1) (AsanStartupCertNCm.NCM.hi_of ncer_6) :: kn ncsb_5).
Local Strategy expand [ncsb_6].
Lemma ncsm6 : (Z.leb (AsanStartupCertNCm.NCM.lo_of ncer_6) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))))) && Z.ltb (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))))) (AsanStartupCertNCm.NCM.hi_of ncer_6))%bool = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma ncsp6 : CK 2983 ncsb_5 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))) = AsanStartupCertNCm.NCM.comb (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))))) (CK 2982 ncsa_6 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))))) (CK 2982 ncsb_6 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))))).
Proof. refine (eq_trans (f_equal (fun p => CK 2983 ncsb_5 p) ncsq6) _). refine (eq_trans (AsanStartupCertNCm.NCM.split_both_c SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF 2982 None ncsb_5 (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))))) (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))))) (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))))) (AsanStartupCertNCm.NCM.lo_of ncer_6) (AsanStartupCertNCm.NCM.hi_of ncer_6) eq_refl ncsv6 ncsr6 ncsm6) _). unfold ncsa_6, ncsb_6. reflexivity. Qed.
Definition ncr_35 : cres := CK 2982 ncsa_6 (StartupHSMach.HSM.cutl HZ 1 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))))).
Local Strategy expand [ncr_35].
Definition ncst_35 : acs := StartupHSMach.HSM.hole_st ncr_35 ncsa_6.
Local Strategy expand [ncst_35].
Definition ncq_35 : plan := StartupHSMach.HSM.rest 1 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))))).
Local Strategy expand [ncq_35].
Lemma ncpc35 : ncr_35 = CErr 4 (PHandoff HZ) ncst_35.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_35)). Qed.
Lemma ncln35 : StartupHSMach.HSM.lin 1 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))))) = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce35 : CK 2982 ncsa_6 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))))) = CK 2981 ncst_35 ncq_35.
Proof. pose proof ncpc35 as H0. unfold ncr_35 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2981 2982 None ncsa_6 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))))) ncst_35 nchz ncln35 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))))) with ncq_35 in H. exact H. Qed.
Definition ncr_36 : cres := CK 2981 ncst_35 (StartupHSMach.HSM.cutl HZ 1 ncq_35).
Local Strategy expand [ncr_36].
Definition ncst_36 : acs := StartupHSMach.HSM.hole_st ncr_36 ncst_35.
Local Strategy expand [ncst_36].
Definition ncq_36 : plan := StartupHSMach.HSM.rest 1 ncq_35.
Local Strategy expand [ncq_36].
Lemma ncpc36 : ncr_36 = CErr 4 (PHandoff HZ) ncst_36.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_36)). Qed.
Lemma ncln36 : StartupHSMach.HSM.lin 1 ncq_35 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce36 : CK 2981 ncst_35 ncq_35 = CK 2980 ncst_36 ncq_36.
Proof. pose proof ncpc36 as H0. unfold ncr_36 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2980 2981 None ncst_35 ncq_35 ncst_36 nchz ncln36 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_35) with ncq_36 in H. exact H. Qed.
Definition ncr_37 : cres := CK 2980 ncst_36 (StartupHSMach.HSM.cutl HZ 1 ncq_36).
Local Strategy expand [ncr_37].
Definition ncst_37 : acs := StartupHSMach.HSM.hole_st ncr_37 ncst_36.
Local Strategy expand [ncst_37].
Definition ncq_37 : plan := StartupHSMach.HSM.rest 1 ncq_36.
Local Strategy expand [ncq_37].
Lemma ncpc37 : ncr_37 = CErr 4 (PHandoff HZ) ncst_37.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_37)). Qed.
Lemma ncln37 : StartupHSMach.HSM.lin 1 ncq_36 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce37 : CK 2980 ncst_36 ncq_36 = CK 2979 ncst_37 ncq_37.
Proof. pose proof ncpc37 as H0. unfold ncr_37 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2979 2980 None ncst_36 ncq_36 ncst_37 nchz ncln37 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_36) with ncq_37 in H. exact H. Qed.
Definition ncr_38 : cres := CK 2979 ncst_37 (StartupHSMach.HSM.cutl HZ 1 ncq_37).
Local Strategy expand [ncr_38].
Definition ncst_38 : acs := StartupHSMach.HSM.hole_st ncr_38 ncst_37.
Local Strategy expand [ncst_38].
Definition ncq_38 : plan := StartupHSMach.HSM.rest 1 ncq_37.
Local Strategy expand [ncq_38].
Lemma ncpc38 : ncr_38 = CErr 4 (PHandoff HZ) ncst_38.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_38)). Qed.
Lemma ncln38 : StartupHSMach.HSM.lin 1 ncq_37 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce38 : CK 2979 ncst_37 ncq_37 = CK 2978 ncst_38 ncq_38.
Proof. pose proof ncpc38 as H0. unfold ncr_38 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2978 2979 None ncst_37 ncq_37 ncst_38 nchz ncln38 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_37) with ncq_38 in H. exact H. Qed.
Definition ncr_39 : cres := CK 2978 ncst_38 (StartupHSMach.HSM.cutl HZ 1 ncq_38).
Local Strategy expand [ncr_39].
Definition ncst_39 : acs := StartupHSMach.HSM.hole_st ncr_39 ncst_38.
Local Strategy expand [ncst_39].
Definition ncq_39 : plan := StartupHSMach.HSM.rest 1 ncq_38.
Local Strategy expand [ncq_39].
Lemma ncpc39 : ncr_39 = CErr 4 (PHandoff HZ) ncst_39.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_39)). Qed.
Lemma ncln39 : StartupHSMach.HSM.lin 1 ncq_38 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce39 : CK 2978 ncst_38 ncq_38 = CK 2977 ncst_39 ncq_39.
Proof. pose proof ncpc39 as H0. unfold ncr_39 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2977 2978 None ncst_38 ncq_38 ncst_39 nchz ncln39 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_38) with ncq_39 in H. exact H. Qed.
Definition ncr_40 : cres := CK 2977 ncst_39 (StartupHSMach.HSM.cutl HZ 1 ncq_39).
Local Strategy expand [ncr_40].
Definition ncst_40 : acs := StartupHSMach.HSM.hole_st ncr_40 ncst_39.
Local Strategy expand [ncst_40].
Definition ncq_40 : plan := StartupHSMach.HSM.rest 1 ncq_39.
Local Strategy expand [ncq_40].
Lemma ncpc40 : ncr_40 = CErr 4 (PHandoff HZ) ncst_40.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_40)). Qed.
Lemma ncln40 : StartupHSMach.HSM.lin 1 ncq_39 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce40 : CK 2977 ncst_39 ncq_39 = CK 2976 ncst_40 ncq_40.
Proof. pose proof ncpc40 as H0. unfold ncr_40 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2976 2977 None ncst_39 ncq_39 ncst_40 nchz ncln40 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_39) with ncq_40 in H. exact H. Qed.
Lemma nclf5 : CK 2976 ncst_40 ncq_40 = COk (AsanStartupCertNCm.NCM.lf_sh ncq_40).
Proof. vm_cast_no_check (@eq_refl cres (COk (AsanStartupCertNCm.NCM.lf_sh ncq_40))). Qed.
Definition ncer_7 : option (Z * Z) := erange (kn ncsb_6) (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))))).
Local Strategy expand [ncer_7].
Lemma ncsq7 : (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))))) = PSplit (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))))) (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))))) (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))))).
Proof. vm_cast_no_check (@eq_refl plan (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))))). Qed.
Lemma ncsv7 : expr_vars_lt 344 (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))))) = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma ncsr7 : erange (kn ncsb_6) (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))))) = Some ((AsanStartupCertNCm.NCM.lo_of ncer_7), (AsanStartupCertNCm.NCM.hi_of ncer_7)).
Proof. vm_cast_no_check (@eq_refl (option (Z * Z)) ncer_7). Qed.
Lemma ncsm7 : (Z.leb (AsanStartupCertNCm.NCM.lo_of ncer_7) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))))) && Z.ltb (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))))) (AsanStartupCertNCm.NCM.hi_of ncer_7))%bool = false.
Proof. vm_cast_no_check (@eq_refl bool false). Qed.
Lemma ncsh7 : Z.leb (AsanStartupCertNCm.NCM.hi_of ncer_7) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))))) = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma ncsp7 : CK 2982 ncsb_6 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))))) = CK 2981 ncsb_6 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))))).
Proof. refine (eq_trans (f_equal (fun p => CK 2982 ncsb_6 p) ncsq7) _). exact (StartupHSMach.HSM.check_split_lo SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF 2981 None ncsb_6 (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))))) (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))))) (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))))) (AsanStartupCertNCm.NCM.lo_of ncer_7) (AsanStartupCertNCm.NCM.hi_of ncer_7) eq_refl ncsv7 ncsr7 ncsm7 ncsh7). Qed.
Definition ncr_41 : cres := CK 2981 ncsb_6 (StartupHSMach.HSM.cutl HZ 1 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))))))).
Local Strategy expand [ncr_41].
Definition ncst_41 : acs := StartupHSMach.HSM.hole_st ncr_41 ncsb_6.
Local Strategy expand [ncst_41].
Definition ncq_41 : plan := StartupHSMach.HSM.rest 1 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))))).
Local Strategy expand [ncq_41].
Lemma ncpc41 : ncr_41 = CErr 4 (PHandoff HZ) ncst_41.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_41)). Qed.
Lemma ncln41 : StartupHSMach.HSM.lin 1 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))))) = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce41 : CK 2981 ncsb_6 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))))) = CK 2980 ncst_41 ncq_41.
Proof. pose proof ncpc41 as H0. unfold ncr_41 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2980 2981 None ncsb_6 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))))) ncst_41 nchz ncln41 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))))))) with ncq_41 in H. exact H. Qed.
Definition ncr_42 : cres := CK 2980 ncst_41 (StartupHSMach.HSM.cutl HZ 1 ncq_41).
Local Strategy expand [ncr_42].
Definition ncst_42 : acs := StartupHSMach.HSM.hole_st ncr_42 ncst_41.
Local Strategy expand [ncst_42].
Definition ncq_42 : plan := StartupHSMach.HSM.rest 1 ncq_41.
Local Strategy expand [ncq_42].
Lemma ncpc42 : ncr_42 = CErr 4 (PHandoff HZ) ncst_42.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_42)). Qed.
Lemma ncln42 : StartupHSMach.HSM.lin 1 ncq_41 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce42 : CK 2980 ncst_41 ncq_41 = CK 2979 ncst_42 ncq_42.
Proof. pose proof ncpc42 as H0. unfold ncr_42 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2979 2980 None ncst_41 ncq_41 ncst_42 nchz ncln42 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_41) with ncq_42 in H. exact H. Qed.
Definition ncr_43 : cres := CK 2979 ncst_42 (StartupHSMach.HSM.cutl HZ 1 ncq_42).
Local Strategy expand [ncr_43].
Definition ncst_43 : acs := StartupHSMach.HSM.hole_st ncr_43 ncst_42.
Local Strategy expand [ncst_43].
Definition ncq_43 : plan := StartupHSMach.HSM.rest 1 ncq_42.
Local Strategy expand [ncq_43].
Lemma ncpc43 : ncr_43 = CErr 4 (PHandoff HZ) ncst_43.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_43)). Qed.
Lemma ncln43 : StartupHSMach.HSM.lin 1 ncq_42 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce43 : CK 2979 ncst_42 ncq_42 = CK 2978 ncst_43 ncq_43.
Proof. pose proof ncpc43 as H0. unfold ncr_43 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2978 2979 None ncst_42 ncq_42 ncst_43 nchz ncln43 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_42) with ncq_43 in H. exact H. Qed.
Definition ncr_44 : cres := CK 2978 ncst_43 (StartupHSMach.HSM.cutl HZ 1 ncq_43).
Local Strategy expand [ncr_44].
Definition ncst_44 : acs := StartupHSMach.HSM.hole_st ncr_44 ncst_43.
Local Strategy expand [ncst_44].
Definition ncq_44 : plan := StartupHSMach.HSM.rest 1 ncq_43.
Local Strategy expand [ncq_44].
Lemma ncpc44 : ncr_44 = CErr 4 (PHandoff HZ) ncst_44.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_44)). Qed.
Lemma ncln44 : StartupHSMach.HSM.lin 1 ncq_43 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce44 : CK 2978 ncst_43 ncq_43 = CK 2977 ncst_44 ncq_44.
Proof. pose proof ncpc44 as H0. unfold ncr_44 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2977 2978 None ncst_43 ncq_43 ncst_44 nchz ncln44 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_43) with ncq_44 in H. exact H. Qed.
Definition ncr_45 : cres := CK 2977 ncst_44 (StartupHSMach.HSM.cutl HZ 1 ncq_44).
Local Strategy expand [ncr_45].
Definition ncst_45 : acs := StartupHSMach.HSM.hole_st ncr_45 ncst_44.
Local Strategy expand [ncst_45].
Definition ncq_45 : plan := StartupHSMach.HSM.rest 1 ncq_44.
Local Strategy expand [ncq_45].
Lemma ncpc45 : ncr_45 = CErr 4 (PHandoff HZ) ncst_45.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_45)). Qed.
Lemma ncln45 : StartupHSMach.HSM.lin 1 ncq_44 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce45 : CK 2977 ncst_44 ncq_44 = CK 2976 ncst_45 ncq_45.
Proof. pose proof ncpc45 as H0. unfold ncr_45 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2976 2977 None ncst_44 ncq_44 ncst_45 nchz ncln45 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_44) with ncq_45 in H. exact H. Qed.
Definition ncr_46 : cres := CK 2976 ncst_45 (StartupHSMach.HSM.cutl HZ 1 ncq_45).
Local Strategy expand [ncr_46].
Definition ncst_46 : acs := StartupHSMach.HSM.hole_st ncr_46 ncst_45.
Local Strategy expand [ncst_46].
Definition ncq_46 : plan := StartupHSMach.HSM.rest 1 ncq_45.
Local Strategy expand [ncq_46].
Lemma ncpc46 : ncr_46 = CErr 4 (PHandoff HZ) ncst_46.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_46)). Qed.
Lemma ncln46 : StartupHSMach.HSM.lin 1 ncq_45 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce46 : CK 2976 ncst_45 ncq_45 = CK 2975 ncst_46 ncq_46.
Proof. pose proof ncpc46 as H0. unfold ncr_46 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2975 2976 None ncst_45 ncq_45 ncst_46 nchz ncln46 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_45) with ncq_46 in H. exact H. Qed.
Lemma nclf6 : CK 2975 ncst_46 ncq_46 = COk (AsanStartupCertNCm.NCM.lf_sh ncq_46).
Proof. vm_cast_no_check (@eq_refl cres (COk (AsanStartupCertNCm.NCM.lf_sh ncq_46))). Qed.
Definition ncr_47 : cres := CK 2999 ncsb_1 (StartupHSMach.HSM.cutl HZ 1 (AsanStartupCertNCm.NCM.sp_k2 ncq_0)).
Local Strategy expand [ncr_47].
Definition ncst_47 : acs := StartupHSMach.HSM.hole_st ncr_47 ncsb_1.
Local Strategy expand [ncst_47].
Definition ncq_47 : plan := StartupHSMach.HSM.rest 1 (AsanStartupCertNCm.NCM.sp_k2 ncq_0).
Local Strategy expand [ncq_47].
Lemma ncpc47 : ncr_47 = CErr 4 (PHandoff HZ) ncst_47.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_47)). Qed.
Lemma ncln47 : StartupHSMach.HSM.lin 1 (AsanStartupCertNCm.NCM.sp_k2 ncq_0) = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce47 : CK 2999 ncsb_1 (AsanStartupCertNCm.NCM.sp_k2 ncq_0) = CK 2998 ncst_47 ncq_47.
Proof. pose proof ncpc47 as H0. unfold ncr_47 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2998 2999 None ncsb_1 (AsanStartupCertNCm.NCM.sp_k2 ncq_0) ncst_47 nchz ncln47 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 (AsanStartupCertNCm.NCM.sp_k2 ncq_0)) with ncq_47 in H. exact H. Qed.
Definition ncr_48 : cres := CK 2998 ncst_47 (StartupHSMach.HSM.cutl HZ 1 ncq_47).
Local Strategy expand [ncr_48].
Definition ncst_48 : acs := StartupHSMach.HSM.hole_st ncr_48 ncst_47.
Local Strategy expand [ncst_48].
Definition ncq_48 : plan := StartupHSMach.HSM.rest 1 ncq_47.
Local Strategy expand [ncq_48].
Lemma ncpc48 : ncr_48 = CErr 4 (PHandoff HZ) ncst_48.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_48)). Qed.
Lemma ncln48 : StartupHSMach.HSM.lin 1 ncq_47 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce48 : CK 2998 ncst_47 ncq_47 = CK 2997 ncst_48 ncq_48.
Proof. pose proof ncpc48 as H0. unfold ncr_48 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2997 2998 None ncst_47 ncq_47 ncst_48 nchz ncln48 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_47) with ncq_48 in H. exact H. Qed.
Definition ncr_49 : cres := CK 2997 ncst_48 (StartupHSMach.HSM.cutl HZ 1 ncq_48).
Local Strategy expand [ncr_49].
Definition ncst_49 : acs := StartupHSMach.HSM.hole_st ncr_49 ncst_48.
Local Strategy expand [ncst_49].
Definition ncq_49 : plan := StartupHSMach.HSM.rest 1 ncq_48.
Local Strategy expand [ncq_49].
Lemma ncpc49 : ncr_49 = CErr 4 (PHandoff HZ) ncst_49.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_49)). Qed.
Lemma ncln49 : StartupHSMach.HSM.lin 1 ncq_48 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce49 : CK 2997 ncst_48 ncq_48 = CK 2996 ncst_49 ncq_49.
Proof. pose proof ncpc49 as H0. unfold ncr_49 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2996 2997 None ncst_48 ncq_48 ncst_49 nchz ncln49 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_48) with ncq_49 in H. exact H. Qed.
Definition ncr_50 : cres := CK 2996 ncst_49 (StartupHSMach.HSM.cutl HZ 1 ncq_49).
Local Strategy expand [ncr_50].
Definition ncst_50 : acs := StartupHSMach.HSM.hole_st ncr_50 ncst_49.
Local Strategy expand [ncst_50].
Definition ncq_50 : plan := StartupHSMach.HSM.rest 1 ncq_49.
Local Strategy expand [ncq_50].
Lemma ncpc50 : ncr_50 = CErr 4 (PHandoff HZ) ncst_50.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_50)). Qed.
Lemma ncln50 : StartupHSMach.HSM.lin 1 ncq_49 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce50 : CK 2996 ncst_49 ncq_49 = CK 2995 ncst_50 ncq_50.
Proof. pose proof ncpc50 as H0. unfold ncr_50 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2995 2996 None ncst_49 ncq_49 ncst_50 nchz ncln50 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_49) with ncq_50 in H. exact H. Qed.
Definition ncr_51 : cres := CK 2995 ncst_50 (StartupHSMach.HSM.cutl HZ 1 ncq_50).
Local Strategy expand [ncr_51].
Definition ncst_51 : acs := StartupHSMach.HSM.hole_st ncr_51 ncst_50.
Local Strategy expand [ncst_51].
Definition ncq_51 : plan := StartupHSMach.HSM.rest 1 ncq_50.
Local Strategy expand [ncq_51].
Lemma ncpc51 : ncr_51 = CErr 4 (PHandoff HZ) ncst_51.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_51)). Qed.
Lemma ncln51 : StartupHSMach.HSM.lin 1 ncq_50 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce51 : CK 2995 ncst_50 ncq_50 = CK 2994 ncst_51 ncq_51.
Proof. pose proof ncpc51 as H0. unfold ncr_51 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2994 2995 None ncst_50 ncq_50 ncst_51 nchz ncln51 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_50) with ncq_51 in H. exact H. Qed.
Definition ncr_52 : cres := CK 2994 ncst_51 (StartupHSMach.HSM.cutl HZ 1 ncq_51).
Local Strategy expand [ncr_52].
Definition ncst_52 : acs := StartupHSMach.HSM.hole_st ncr_52 ncst_51.
Local Strategy expand [ncst_52].
Definition ncq_52 : plan := StartupHSMach.HSM.rest 1 ncq_51.
Local Strategy expand [ncq_52].
Lemma ncpc52 : ncr_52 = CErr 4 (PHandoff HZ) ncst_52.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_52)). Qed.
Lemma ncln52 : StartupHSMach.HSM.lin 1 ncq_51 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce52 : CK 2994 ncst_51 ncq_51 = CK 2993 ncst_52 ncq_52.
Proof. pose proof ncpc52 as H0. unfold ncr_52 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2993 2994 None ncst_51 ncq_51 ncst_52 nchz ncln52 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_51) with ncq_52 in H. exact H. Qed.
Definition ncr_53 : cres := CK 2993 ncst_52 (StartupHSMach.HSM.cutl HZ 1 ncq_52).
Local Strategy expand [ncr_53].
Definition ncst_53 : acs := StartupHSMach.HSM.hole_st ncr_53 ncst_52.
Local Strategy expand [ncst_53].
Definition ncq_53 : plan := StartupHSMach.HSM.rest 1 ncq_52.
Local Strategy expand [ncq_53].
Lemma ncpc53 : ncr_53 = CErr 4 (PHandoff HZ) ncst_53.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_53)). Qed.
Lemma ncln53 : StartupHSMach.HSM.lin 1 ncq_52 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce53 : CK 2993 ncst_52 ncq_52 = CK 2992 ncst_53 ncq_53.
Proof. pose proof ncpc53 as H0. unfold ncr_53 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2992 2993 None ncst_52 ncq_52 ncst_53 nchz ncln53 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_52) with ncq_53 in H. exact H. Qed.
Definition ncr_54 : cres := CK 2992 ncst_53 (StartupHSMach.HSM.cutl HZ 1 ncq_53).
Local Strategy expand [ncr_54].
Definition ncst_54 : acs := StartupHSMach.HSM.hole_st ncr_54 ncst_53.
Local Strategy expand [ncst_54].
Definition ncq_54 : plan := StartupHSMach.HSM.rest 1 ncq_53.
Local Strategy expand [ncq_54].
Lemma ncpc54 : ncr_54 = CErr 4 (PHandoff HZ) ncst_54.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_54)). Qed.
Lemma ncln54 : StartupHSMach.HSM.lin 1 ncq_53 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce54 : CK 2992 ncst_53 ncq_53 = CK 2991 ncst_54 ncq_54.
Proof. pose proof ncpc54 as H0. unfold ncr_54 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2991 2992 None ncst_53 ncq_53 ncst_54 nchz ncln54 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_53) with ncq_54 in H. exact H. Qed.
Definition ncr_55 : cres := CK 2991 ncst_54 (StartupHSMach.HSM.cutl HZ 1 ncq_54).
Local Strategy expand [ncr_55].
Definition ncst_55 : acs := StartupHSMach.HSM.hole_st ncr_55 ncst_54.
Local Strategy expand [ncst_55].
Definition ncq_55 : plan := StartupHSMach.HSM.rest 1 ncq_54.
Local Strategy expand [ncq_55].
Lemma ncpc55 : ncr_55 = CErr 4 (PHandoff HZ) ncst_55.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_55)). Qed.
Lemma ncln55 : StartupHSMach.HSM.lin 1 ncq_54 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce55 : CK 2991 ncst_54 ncq_54 = CK 2990 ncst_55 ncq_55.
Proof. pose proof ncpc55 as H0. unfold ncr_55 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2990 2991 None ncst_54 ncq_54 ncst_55 nchz ncln55 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_54) with ncq_55 in H. exact H. Qed.
Definition ncr_56 : cres := CK 2990 ncst_55 (StartupHSMach.HSM.cutl HZ 1 ncq_55).
Local Strategy expand [ncr_56].
Definition ncst_56 : acs := StartupHSMach.HSM.hole_st ncr_56 ncst_55.
Local Strategy expand [ncst_56].
Definition ncq_56 : plan := StartupHSMach.HSM.rest 1 ncq_55.
Local Strategy expand [ncq_56].
Lemma ncpc56 : ncr_56 = CErr 4 (PHandoff HZ) ncst_56.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_56)). Qed.
Lemma ncln56 : StartupHSMach.HSM.lin 1 ncq_55 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce56 : CK 2990 ncst_55 ncq_55 = CK 2989 ncst_56 ncq_56.
Proof. pose proof ncpc56 as H0. unfold ncr_56 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2989 2990 None ncst_55 ncq_55 ncst_56 nchz ncln56 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_55) with ncq_56 in H. exact H. Qed.
Definition ncr_57 : cres := CK 2989 ncst_56 (StartupHSMach.HSM.cutl HZ 1 ncq_56).
Local Strategy expand [ncr_57].
Definition ncst_57 : acs := StartupHSMach.HSM.hole_st ncr_57 ncst_56.
Local Strategy expand [ncst_57].
Definition ncq_57 : plan := StartupHSMach.HSM.rest 1 ncq_56.
Local Strategy expand [ncq_57].
Lemma ncpc57 : ncr_57 = CErr 4 (PHandoff HZ) ncst_57.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_57)). Qed.
Lemma ncln57 : StartupHSMach.HSM.lin 1 ncq_56 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce57 : CK 2989 ncst_56 ncq_56 = CK 2988 ncst_57 ncq_57.
Proof. pose proof ncpc57 as H0. unfold ncr_57 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2988 2989 None ncst_56 ncq_56 ncst_57 nchz ncln57 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_56) with ncq_57 in H. exact H. Qed.
Definition ncbc_58 := StartupHSRunCut.RCUT.rcut_bc ncst_57.
Local Strategy expand [ncbc_58].
Definition nckx_58 := StartupHSRunCut.RCUT.rcut_kx ncst_57.
Local Strategy expand [nckx_58].
Definition ncl_58_1 := StartupHSRunCut.RCUT.rcut_steps SEGS ncbc_58 nckx_58 ITv 0 (AsanStartupCertNCm.NCM.pr_stops ncq_57 ++ STOPS BOTH) 500 (StartupHSRunCut.RCUT.rcut_start ncst_57).
Local Strategy expand [ncl_58_1].
Lemma ncw58_1 : AsanStartupCertNCm.NCM.warm_rcl ncl_58_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncl_58_2 := StartupHSRunCut.RCUT.rcut_steps SEGS ncbc_58 nckx_58 ITv 0 (AsanStartupCertNCm.NCM.pr_stops ncq_57 ++ STOPS BOTH) 10 ncl_58_1.
Local Strategy expand [ncl_58_2].
Lemma ncw58_2 : AsanStartupCertNCm.NCM.warm_rcl ncl_58_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncl_58_3 := StartupHSRunCut.RCUT.rcut_steps SEGS ncbc_58 nckx_58 ITv 0 (AsanStartupCertNCm.NCM.pr_stops ncq_57 ++ STOPS BOTH) 10 ncl_58_2.
Local Strategy expand [ncl_58_3].
Lemma ncw58_3 : AsanStartupCertNCm.NCM.warm_rcl ncl_58_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncl_58_4 := StartupHSRunCut.RCUT.rcut_steps SEGS ncbc_58 nckx_58 ITv 0 (AsanStartupCertNCm.NCM.pr_stops ncq_57 ++ STOPS BOTH) 10 ncl_58_3.
Local Strategy expand [ncl_58_4].
Lemma ncw58_4 : AsanStartupCertNCm.NCM.warm_rcl ncl_58_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncl_58_5 := StartupHSRunCut.RCUT.rcut_steps SEGS ncbc_58 nckx_58 ITv 0 (AsanStartupCertNCm.NCM.pr_stops ncq_57 ++ STOPS BOTH) 10 ncl_58_4.
Local Strategy expand [ncl_58_5].
Lemma ncw58_5 : AsanStartupCertNCm.NCM.warm_rcl ncl_58_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncl_58_6 := StartupHSRunCut.RCUT.rcut_steps SEGS ncbc_58 nckx_58 ITv 0 (AsanStartupCertNCm.NCM.pr_stops ncq_57 ++ STOPS BOTH) 10 ncl_58_5.
Local Strategy expand [ncl_58_6].
Lemma ncw58_6 : AsanStartupCertNCm.NCM.warm_rcl ncl_58_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncl_58_7 := StartupHSRunCut.RCUT.rcut_steps SEGS ncbc_58 nckx_58 ITv 0 (AsanStartupCertNCm.NCM.pr_stops ncq_57 ++ STOPS BOTH) 10 ncl_58_6.
Local Strategy expand [ncl_58_7].
Lemma ncw58_7 : AsanStartupCertNCm.NCM.warm_rcl ncl_58_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncl_58_8 := StartupHSRunCut.RCUT.rcut_steps SEGS ncbc_58 nckx_58 ITv 0 (AsanStartupCertNCm.NCM.pr_stops ncq_57 ++ STOPS BOTH) 10 ncl_58_7.
Local Strategy expand [ncl_58_8].
Lemma ncw58_8 : AsanStartupCertNCm.NCM.warm_rcl ncl_58_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncl_58_9 := StartupHSRunCut.RCUT.rcut_steps SEGS ncbc_58 nckx_58 ITv 0 (AsanStartupCertNCm.NCM.pr_stops ncq_57 ++ STOPS BOTH) 10 ncl_58_8.
Local Strategy expand [ncl_58_9].
Lemma ncw58_9 : AsanStartupCertNCm.NCM.warm_rcl ncl_58_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncl_58_10 := StartupHSRunCut.RCUT.rcut_steps SEGS ncbc_58 nckx_58 ITv 0 (AsanStartupCertNCm.NCM.pr_stops ncq_57 ++ STOPS BOTH) 10 ncl_58_9.
Local Strategy expand [ncl_58_10].
Lemma ncw58_10 : AsanStartupCertNCm.NCM.warm_rcl ncl_58_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncl_58_11 := StartupHSRunCut.RCUT.rcut_steps SEGS ncbc_58 nckx_58 ITv 0 (AsanStartupCertNCm.NCM.pr_stops ncq_57 ++ STOPS BOTH) 10 ncl_58_10.
Local Strategy expand [ncl_58_11].
Lemma ncw58_11 : AsanStartupCertNCm.NCM.warm_rcl ncl_58_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncl_58_12 := StartupHSRunCut.RCUT.rcut_steps SEGS ncbc_58 nckx_58 ITv 0 (AsanStartupCertNCm.NCM.pr_stops ncq_57 ++ STOPS BOTH) 10 ncl_58_11.
Local Strategy expand [ncl_58_12].
Lemma ncw58_12 : AsanStartupCertNCm.NCM.warm_rcl ncl_58_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncl_58_13 := StartupHSRunCut.RCUT.rcut_steps SEGS ncbc_58 nckx_58 ITv 0 (AsanStartupCertNCm.NCM.pr_stops ncq_57 ++ STOPS BOTH) 10 ncl_58_12.
Local Strategy expand [ncl_58_13].
Lemma ncw58_13 : AsanStartupCertNCm.NCM.warm_rcl ncl_58_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncl_58_14 := StartupHSRunCut.RCUT.rcut_steps SEGS ncbc_58 nckx_58 ITv 0 (AsanStartupCertNCm.NCM.pr_stops ncq_57 ++ STOPS BOTH) 10 ncl_58_13.
Local Strategy expand [ncl_58_14].
Lemma ncw58_14 : AsanStartupCertNCm.NCM.warm_rcl ncl_58_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncl_58_15 := StartupHSRunCut.RCUT.rcut_steps SEGS ncbc_58 nckx_58 ITv 0 (AsanStartupCertNCm.NCM.pr_stops ncq_57 ++ STOPS BOTH) 10 ncl_58_14.
Local Strategy expand [ncl_58_15].
Lemma ncw58_15 : AsanStartupCertNCm.NCM.warm_rcl ncl_58_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncl_58_16 := StartupHSRunCut.RCUT.rcut_steps SEGS ncbc_58 nckx_58 ITv 0 (AsanStartupCertNCm.NCM.pr_stops ncq_57 ++ STOPS BOTH) 10 ncl_58_15.
Local Strategy expand [ncl_58_16].
Lemma ncw58_16 : AsanStartupCertNCm.NCM.warm_rcl ncl_58_16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncl_58_17 := StartupHSRunCut.RCUT.rcut_steps SEGS ncbc_58 nckx_58 ITv 0 (AsanStartupCertNCm.NCM.pr_stops ncq_57 ++ STOPS BOTH) 10 ncl_58_16.
Local Strategy expand [ncl_58_17].
Lemma ncw58_17 : AsanStartupCertNCm.NCM.warm_rcl ncl_58_17 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncl_58_18 := StartupHSRunCut.RCUT.rcut_steps SEGS ncbc_58 nckx_58 ITv 0 (AsanStartupCertNCm.NCM.pr_stops ncq_57 ++ STOPS BOTH) 10 ncl_58_17.
Local Strategy expand [ncl_58_18].
Lemma ncw58_18 : AsanStartupCertNCm.NCM.warm_rcl ncl_58_18 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncl_58_19 := StartupHSRunCut.RCUT.rcut_steps SEGS ncbc_58 nckx_58 ITv 0 (AsanStartupCertNCm.NCM.pr_stops ncq_57 ++ STOPS BOTH) 10 ncl_58_18.
Local Strategy expand [ncl_58_19].
Lemma ncw58_19 : AsanStartupCertNCm.NCM.warm_rcl ncl_58_19 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncfs_58 : sym_state := StartupHSRunCut.RCUT.rcut_fin SEGS ncbc_58 nckx_58 ITv 0 (AsanStartupCertNCm.NCM.pr_stops ncq_57 ++ STOPS BOTH) (BF - (500 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10)))))))))))))))))))%nat) ncl_58_19.
Local Strategy expand [ncfs_58].
Lemma ncwf58 : StartupHSMach.HSM.warm_ss ncfs_58 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition nclg_58 : list sentry := StartupHSMach.HSM.cl_log ncfs_58.
Local Strategy expand [nclg_58].
Lemma ncwg58 : StartupHSMach.HSM.warm_list nclg_58 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncxc_58_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [ncxc_58_8].
Definition ncxc_58_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs ncbc_58 (StartupHSMach.HSM.win nclg_58 7 8 (length nclg_58)) ncxc_58_8.
Local Strategy expand [ncxc_58_7].
Lemma ncwx58_7 : StartupHSMach.HSM.warm_pair ncxc_58_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncxc_58_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs ncbc_58 (StartupHSMach.HSM.win nclg_58 6 8 (length nclg_58)) ncxc_58_7.
Local Strategy expand [ncxc_58_6].
Lemma ncwx58_6 : StartupHSMach.HSM.warm_pair ncxc_58_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncxc_58_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs ncbc_58 (StartupHSMach.HSM.win nclg_58 5 8 (length nclg_58)) ncxc_58_6.
Local Strategy expand [ncxc_58_5].
Lemma ncwx58_5 : StartupHSMach.HSM.warm_pair ncxc_58_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncxc_58_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs ncbc_58 (StartupHSMach.HSM.win nclg_58 4 8 (length nclg_58)) ncxc_58_5.
Local Strategy expand [ncxc_58_4].
Lemma ncwx58_4 : StartupHSMach.HSM.warm_pair ncxc_58_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncxc_58_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs ncbc_58 (StartupHSMach.HSM.win nclg_58 3 8 (length nclg_58)) ncxc_58_4.
Local Strategy expand [ncxc_58_3].
Lemma ncwx58_3 : StartupHSMach.HSM.warm_pair ncxc_58_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncxc_58_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs ncbc_58 (StartupHSMach.HSM.win nclg_58 2 8 (length nclg_58)) ncxc_58_3.
Local Strategy expand [ncxc_58_2].
Lemma ncwx58_2 : StartupHSMach.HSM.warm_pair ncxc_58_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncxc_58_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs ncbc_58 (StartupHSMach.HSM.win nclg_58 1 8 (length nclg_58)) ncxc_58_2.
Local Strategy expand [ncxc_58_1].
Lemma ncwx58_1 : StartupHSMach.HSM.warm_pair ncxc_58_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncxc_58_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs ncbc_58 (StartupHSMach.HSM.win nclg_58 0 8 (length nclg_58)) ncxc_58_1.
Local Strategy expand [ncxc_58_0].
Lemma ncwx58_0 : StartupHSMach.HSM.warm_pair ncxc_58_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma ncxE58 : AxSymExec3B.AX2B.mk_stxs ncbc_58 nclg_58 AxSymExec3B.AX2B.nt_empty = ncxc_58_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win ncbc_58 nclg_58 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition ncsc_58 := StartupHSMach.HSM.cl_scan ncbc_58 ncfs_58 ncxc_58_0.
Local Strategy expand [ncsc_58].
Lemma ncws58 : StartupHSMach.HSM.warm_pair ncsc_58 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncgl_58 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd ncsc_58)) (fst ncxc_58_0).
Local Strategy expand [ncgl_58].
Lemma ncwl58 : AsanStartupCertN2k.N2K.warm_pt ncgl_58 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncen_58_0 : list kentry := AxSymExec3B.AX2B.entriesG ncbc_58 (fst ncxc_58_0) ncgl_58 (StartupHSMach.HSM.win (s_know ncfs_58) 0 16 (length (s_know ncfs_58))) (StartupHSMach.HSM.win (fst (fst ncsc_58)) 0 16 (length (s_know ncfs_58))).
Local Strategy expand [ncen_58_0].
Lemma ncwe58_0 : StartupHSMach.HSM.warm_list ncen_58_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncen_58_1 : list kentry := AxSymExec3B.AX2B.entriesG ncbc_58 (fst ncxc_58_0) ncgl_58 (StartupHSMach.HSM.win (s_know ncfs_58) 1 16 (length (s_know ncfs_58))) (StartupHSMach.HSM.win (fst (fst ncsc_58)) 1 16 (length (s_know ncfs_58))).
Local Strategy expand [ncen_58_1].
Lemma ncwe58_1 : StartupHSMach.HSM.warm_list ncen_58_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncen_58_2 : list kentry := AxSymExec3B.AX2B.entriesG ncbc_58 (fst ncxc_58_0) ncgl_58 (StartupHSMach.HSM.win (s_know ncfs_58) 2 16 (length (s_know ncfs_58))) (StartupHSMach.HSM.win (fst (fst ncsc_58)) 2 16 (length (s_know ncfs_58))).
Local Strategy expand [ncen_58_2].
Lemma ncwe58_2 : StartupHSMach.HSM.warm_list ncen_58_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncen_58_3 : list kentry := AxSymExec3B.AX2B.entriesG ncbc_58 (fst ncxc_58_0) ncgl_58 (StartupHSMach.HSM.win (s_know ncfs_58) 3 16 (length (s_know ncfs_58))) (StartupHSMach.HSM.win (fst (fst ncsc_58)) 3 16 (length (s_know ncfs_58))).
Local Strategy expand [ncen_58_3].
Lemma ncwe58_3 : StartupHSMach.HSM.warm_list ncen_58_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncen_58_4 : list kentry := AxSymExec3B.AX2B.entriesG ncbc_58 (fst ncxc_58_0) ncgl_58 (StartupHSMach.HSM.win (s_know ncfs_58) 4 16 (length (s_know ncfs_58))) (StartupHSMach.HSM.win (fst (fst ncsc_58)) 4 16 (length (s_know ncfs_58))).
Local Strategy expand [ncen_58_4].
Lemma ncwe58_4 : StartupHSMach.HSM.warm_list ncen_58_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncen_58_5 : list kentry := AxSymExec3B.AX2B.entriesG ncbc_58 (fst ncxc_58_0) ncgl_58 (StartupHSMach.HSM.win (s_know ncfs_58) 5 16 (length (s_know ncfs_58))) (StartupHSMach.HSM.win (fst (fst ncsc_58)) 5 16 (length (s_know ncfs_58))).
Local Strategy expand [ncen_58_5].
Lemma ncwe58_5 : StartupHSMach.HSM.warm_list ncen_58_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncen_58_6 : list kentry := AxSymExec3B.AX2B.entriesG ncbc_58 (fst ncxc_58_0) ncgl_58 (StartupHSMach.HSM.win (s_know ncfs_58) 6 16 (length (s_know ncfs_58))) (StartupHSMach.HSM.win (fst (fst ncsc_58)) 6 16 (length (s_know ncfs_58))).
Local Strategy expand [ncen_58_6].
Lemma ncwe58_6 : StartupHSMach.HSM.warm_list ncen_58_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncen_58_7 : list kentry := AxSymExec3B.AX2B.entriesG ncbc_58 (fst ncxc_58_0) ncgl_58 (StartupHSMach.HSM.win (s_know ncfs_58) 7 16 (length (s_know ncfs_58))) (StartupHSMach.HSM.win (fst (fst ncsc_58)) 7 16 (length (s_know ncfs_58))).
Local Strategy expand [ncen_58_7].
Lemma ncwe58_7 : StartupHSMach.HSM.warm_list ncen_58_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncen_58_8 : list kentry := AxSymExec3B.AX2B.entriesG ncbc_58 (fst ncxc_58_0) ncgl_58 (StartupHSMach.HSM.win (s_know ncfs_58) 8 16 (length (s_know ncfs_58))) (StartupHSMach.HSM.win (fst (fst ncsc_58)) 8 16 (length (s_know ncfs_58))).
Local Strategy expand [ncen_58_8].
Lemma ncwe58_8 : StartupHSMach.HSM.warm_list ncen_58_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncen_58_9 : list kentry := AxSymExec3B.AX2B.entriesG ncbc_58 (fst ncxc_58_0) ncgl_58 (StartupHSMach.HSM.win (s_know ncfs_58) 9 16 (length (s_know ncfs_58))) (StartupHSMach.HSM.win (fst (fst ncsc_58)) 9 16 (length (s_know ncfs_58))).
Local Strategy expand [ncen_58_9].
Lemma ncwe58_9 : StartupHSMach.HSM.warm_list ncen_58_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncen_58_10 : list kentry := AxSymExec3B.AX2B.entriesG ncbc_58 (fst ncxc_58_0) ncgl_58 (StartupHSMach.HSM.win (s_know ncfs_58) 10 16 (length (s_know ncfs_58))) (StartupHSMach.HSM.win (fst (fst ncsc_58)) 10 16 (length (s_know ncfs_58))).
Local Strategy expand [ncen_58_10].
Lemma ncwe58_10 : StartupHSMach.HSM.warm_list ncen_58_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncen_58_11 : list kentry := AxSymExec3B.AX2B.entriesG ncbc_58 (fst ncxc_58_0) ncgl_58 (StartupHSMach.HSM.win (s_know ncfs_58) 11 16 (length (s_know ncfs_58))) (StartupHSMach.HSM.win (fst (fst ncsc_58)) 11 16 (length (s_know ncfs_58))).
Local Strategy expand [ncen_58_11].
Lemma ncwe58_11 : StartupHSMach.HSM.warm_list ncen_58_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncen_58_12 : list kentry := AxSymExec3B.AX2B.entriesG ncbc_58 (fst ncxc_58_0) ncgl_58 (StartupHSMach.HSM.win (s_know ncfs_58) 12 16 (length (s_know ncfs_58))) (StartupHSMach.HSM.win (fst (fst ncsc_58)) 12 16 (length (s_know ncfs_58))).
Local Strategy expand [ncen_58_12].
Lemma ncwe58_12 : StartupHSMach.HSM.warm_list ncen_58_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncen_58_13 : list kentry := AxSymExec3B.AX2B.entriesG ncbc_58 (fst ncxc_58_0) ncgl_58 (StartupHSMach.HSM.win (s_know ncfs_58) 13 16 (length (s_know ncfs_58))) (StartupHSMach.HSM.win (fst (fst ncsc_58)) 13 16 (length (s_know ncfs_58))).
Local Strategy expand [ncen_58_13].
Lemma ncwe58_13 : StartupHSMach.HSM.warm_list ncen_58_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncen_58_14 : list kentry := AxSymExec3B.AX2B.entriesG ncbc_58 (fst ncxc_58_0) ncgl_58 (StartupHSMach.HSM.win (s_know ncfs_58) 14 16 (length (s_know ncfs_58))) (StartupHSMach.HSM.win (fst (fst ncsc_58)) 14 16 (length (s_know ncfs_58))).
Local Strategy expand [ncen_58_14].
Lemma ncwe58_14 : StartupHSMach.HSM.warm_list ncen_58_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncen_58_15 : list kentry := AxSymExec3B.AX2B.entriesG ncbc_58 (fst ncxc_58_0) ncgl_58 (StartupHSMach.HSM.win (s_know ncfs_58) 15 16 (length (s_know ncfs_58))) (StartupHSMach.HSM.win (fst (fst ncsc_58)) 15 16 (length (s_know ncfs_58))).
Local Strategy expand [ncen_58_15].
Lemma ncwe58_15 : StartupHSMach.HSM.warm_list ncen_58_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncen_58 : list kentry := concat [ncen_58_0; ncen_58_1; ncen_58_2; ncen_58_3; ncen_58_4; ncen_58_5; ncen_58_6; ncen_58_7; ncen_58_8; ncen_58_9; ncen_58_10; ncen_58_11; ncen_58_12; ncen_58_13; ncen_58_14; ncen_58_15].
Local Strategy expand [ncen_58].
Lemma nceE58 : AxSymExec3B.AX2B.entriesG ncbc_58 (fst ncxc_58_0) ncgl_58 (s_know ncfs_58) (fst (fst ncsc_58)) = ncen_58.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win ncbc_58 (fst ncxc_58_0) ncgl_58 (s_know ncfs_58) (fst (fst ncsc_58)) 16 eq_refl). reflexivity. Qed.
Definition ncst_58 : acs := StartupHSMach.HSM.cl_mk 344 ncst_57 ncfs_58 (StartupHSMach.HSM.cl_kn ncfs_58 nclg_58 (StartupHSMach.HSM.cl_sp ncbc_58 ncxc_58_0) ncen_58).
Local Strategy expand [ncst_58].
Lemma ncwt58 : StartupHSMach.HSM.warm_acs ncst_58 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition ncq_58 : plan := StartupHSMach.HSM.rest 1 ncq_57.
Local Strategy expand [ncq_58].
Lemma ncgE58 : StartupHSMach.HSM.cl_log ncfs_58 = nclg_58.
Proof. exact eq_refl. Qed.
Lemma ncxF58 : StartupHSMach.HSM.cl_stx ncbc_58 nclg_58 = ncxc_58_0.
Proof. exact ncxE58. Qed.
Lemma ncsE58 : StartupHSMach.HSM.cl_scan ncbc_58 ncfs_58 ncxc_58_0 = ncsc_58.
Proof. exact eq_refl. Qed.
Lemma nclE58 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd ncsc_58)) (fst ncxc_58_0) = ncgl_58.
Proof. exact eq_refl. Qed.
Lemma nceF58 : StartupHSMach.HSM.cl_en ncbc_58 ncfs_58 ncxc_58_0 (StartupHSMach.HSM.cl_scan ncbc_58 ncfs_58 ncxc_58_0) = ncen_58.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite ncsE58. rewrite nclE58. exact nceE58. Qed.
Lemma nccc58 : StartupHSRunCut.RCUT.rcut_close 344 ncbc_58 ncst_57 ncfs_58 = Some ncst_58.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts 344 ncbc_58 ncst_57 ncfs_58). rewrite ncgE58. rewrite ncxF58. rewrite nceF58. exact eq_refl. Qed.
Lemma ncra58 : StartupHSRunCut.RCUT.rcut_steps SEGS ncbc_58 nckx_58 ITv 0 (AsanStartupCertNCm.NCM.pr_stops ncq_57 ++ STOPS BOTH) (500 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10)))))))))))))))))))%nat (StartupHSRunCut.RCUT.rcut_start ncst_57) = ncl_58_19.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold ncl_58_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold ncl_58_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold ncl_58_3; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold ncl_58_4; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold ncl_58_5; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold ncl_58_6; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold ncl_58_7; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold ncl_58_8; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold ncl_58_9; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold ncl_58_10; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold ncl_58_11; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold ncl_58_12; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold ncl_58_13; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold ncl_58_14; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold ncl_58_15; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold ncl_58_16; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold ncl_58_17; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold ncl_58_18; reflexivity|]. unfold ncl_58_19; reflexivity. Qed.
Lemma ncbk58 : StartupHSRunCut.RCUT.rcut_bc ncst_57 = ncbc_58.
Proof. unfold ncbc_58. reflexivity. Qed.
Lemma nckk58 : StartupHSRunCut.RCUT.rcut_kx ncst_57 = nckx_58.
Proof. unfold nckx_58. reflexivity. Qed.
Lemma ncqr58 : ncq_57 = PRun (AsanStartupCertNCm.NCM.pr_stops ncq_57) (AsanStartupCertNCm.NCM.pr_k ncq_57).
Proof. vm_cast_no_check (@eq_refl plan ncq_57). Qed.
Lemma ncfk58 : fresh_ok 344 ncst_57 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nclq58 : Nat.leb (500 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10)))))))))))))))))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce58 : CK 2988 ncst_57 ncq_57 = CK 2987 ncst_58 ncq_58.
Proof. pose proof nccc58 as H0. unfold ncfs_58 in H0. refine (eq_trans (f_equal (fun p => CK 2988 ncst_57 p) ncqr58) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF 2987 ncst_57 (AsanStartupCertNCm.NCM.pr_stops ncq_57) (AsanStartupCertNCm.NCM.pr_k ncq_57) (500 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10 + (10)))))))))))))))))))%nat ncbc_58 nckx_58 ncl_58_19 ncst_58 ncbk58 nckk58 ncfk58 nclq58 ncra58 H0) as H. change (AsanStartupCertNCm.NCM.pr_k ncq_57) with ncq_58 in H. exact H. Qed.
Definition ncer_8 : option (Z * Z) := erange (kn ncst_58) (AsanStartupCertNCm.NCM.sp_e ncq_58).
Local Strategy expand [ncer_8].
Lemma ncsq8 : ncq_58 = PSplit (AsanStartupCertNCm.NCM.sp_e ncq_58) (AsanStartupCertNCm.NCM.sp_mid ncq_58) (AsanStartupCertNCm.NCM.sp_k1 ncq_58) (AsanStartupCertNCm.NCM.sp_k2 ncq_58).
Proof. vm_cast_no_check (@eq_refl plan ncq_58). Qed.
Lemma ncsv8 : expr_vars_lt 344 (AsanStartupCertNCm.NCM.sp_e ncq_58) = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma ncsr8 : erange (kn ncst_58) (AsanStartupCertNCm.NCM.sp_e ncq_58) = Some ((AsanStartupCertNCm.NCM.lo_of ncer_8), (AsanStartupCertNCm.NCM.hi_of ncer_8)).
Proof. vm_cast_no_check (@eq_refl (option (Z * Z)) ncer_8). Qed.
Definition ncsa_8 : acs := set_kn ncst_58 (KRange (AsanStartupCertNCm.NCM.sp_e ncq_58) (AsanStartupCertNCm.NCM.lo_of ncer_8) (AsanStartupCertNCm.NCM.sp_mid ncq_58) :: kn ncst_58).
Local Strategy expand [ncsa_8].
Definition ncsb_8 : acs := set_kn ncst_58 (KRange (AsanStartupCertNCm.NCM.sp_e ncq_58) ((AsanStartupCertNCm.NCM.sp_mid ncq_58) + 1) (AsanStartupCertNCm.NCM.hi_of ncer_8) :: kn ncst_58).
Local Strategy expand [ncsb_8].
Lemma ncsm8 : (Z.leb (AsanStartupCertNCm.NCM.lo_of ncer_8) (AsanStartupCertNCm.NCM.sp_mid ncq_58) && Z.ltb (AsanStartupCertNCm.NCM.sp_mid ncq_58) (AsanStartupCertNCm.NCM.hi_of ncer_8))%bool = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma ncsp8 : CK 2987 ncst_58 ncq_58 = AsanStartupCertNCm.NCM.comb (AsanStartupCertNCm.NCM.sp_e ncq_58) (AsanStartupCertNCm.NCM.sp_mid ncq_58) (CK 2986 ncsa_8 (AsanStartupCertNCm.NCM.sp_k1 ncq_58)) (CK 2986 ncsb_8 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)).
Proof. refine (eq_trans (f_equal (fun p => CK 2987 ncst_58 p) ncsq8) _). refine (eq_trans (AsanStartupCertNCm.NCM.split_both_c SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF 2986 None ncst_58 (AsanStartupCertNCm.NCM.sp_e ncq_58) (AsanStartupCertNCm.NCM.sp_mid ncq_58) (AsanStartupCertNCm.NCM.sp_k1 ncq_58) (AsanStartupCertNCm.NCM.sp_k2 ncq_58) (AsanStartupCertNCm.NCM.lo_of ncer_8) (AsanStartupCertNCm.NCM.hi_of ncer_8) eq_refl ncsv8 ncsr8 ncsm8) _). unfold ncsa_8, ncsb_8. reflexivity. Qed.
Definition ncr_59 : cres := CK 2986 ncsa_8 (StartupHSMach.HSM.cutl HZ 1 (AsanStartupCertNCm.NCM.sp_k1 ncq_58)).
Local Strategy expand [ncr_59].
Definition ncst_59 : acs := StartupHSMach.HSM.hole_st ncr_59 ncsa_8.
Local Strategy expand [ncst_59].
Definition ncq_59 : plan := StartupHSMach.HSM.rest 1 (AsanStartupCertNCm.NCM.sp_k1 ncq_58).
Local Strategy expand [ncq_59].
Lemma ncpc59 : ncr_59 = CErr 4 (PHandoff HZ) ncst_59.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_59)). Qed.
Lemma ncln59 : StartupHSMach.HSM.lin 1 (AsanStartupCertNCm.NCM.sp_k1 ncq_58) = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce59 : CK 2986 ncsa_8 (AsanStartupCertNCm.NCM.sp_k1 ncq_58) = CK 2985 ncst_59 ncq_59.
Proof. pose proof ncpc59 as H0. unfold ncr_59 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2985 2986 None ncsa_8 (AsanStartupCertNCm.NCM.sp_k1 ncq_58) ncst_59 nchz ncln59 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 (AsanStartupCertNCm.NCM.sp_k1 ncq_58)) with ncq_59 in H. exact H. Qed.
Definition ncr_60 : cres := CK 2985 ncst_59 (StartupHSMach.HSM.cutl HZ 1 ncq_59).
Local Strategy expand [ncr_60].
Definition ncst_60 : acs := StartupHSMach.HSM.hole_st ncr_60 ncst_59.
Local Strategy expand [ncst_60].
Definition ncq_60 : plan := StartupHSMach.HSM.rest 1 ncq_59.
Local Strategy expand [ncq_60].
Lemma ncpc60 : ncr_60 = CErr 4 (PHandoff HZ) ncst_60.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_60)). Qed.
Lemma ncln60 : StartupHSMach.HSM.lin 1 ncq_59 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce60 : CK 2985 ncst_59 ncq_59 = CK 2984 ncst_60 ncq_60.
Proof. pose proof ncpc60 as H0. unfold ncr_60 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2984 2985 None ncst_59 ncq_59 ncst_60 nchz ncln60 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_59) with ncq_60 in H. exact H. Qed.
Definition ncr_61 : cres := CK 2984 ncst_60 (StartupHSMach.HSM.cutl HZ 1 ncq_60).
Local Strategy expand [ncr_61].
Definition ncst_61 : acs := StartupHSMach.HSM.hole_st ncr_61 ncst_60.
Local Strategy expand [ncst_61].
Definition ncq_61 : plan := StartupHSMach.HSM.rest 1 ncq_60.
Local Strategy expand [ncq_61].
Lemma ncpc61 : ncr_61 = CErr 4 (PHandoff HZ) ncst_61.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_61)). Qed.
Lemma ncln61 : StartupHSMach.HSM.lin 1 ncq_60 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce61 : CK 2984 ncst_60 ncq_60 = CK 2983 ncst_61 ncq_61.
Proof. pose proof ncpc61 as H0. unfold ncr_61 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2983 2984 None ncst_60 ncq_60 ncst_61 nchz ncln61 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_60) with ncq_61 in H. exact H. Qed.
Definition ncr_62 : cres := CK 2983 ncst_61 (StartupHSMach.HSM.cutl HZ 1 ncq_61).
Local Strategy expand [ncr_62].
Definition ncst_62 : acs := StartupHSMach.HSM.hole_st ncr_62 ncst_61.
Local Strategy expand [ncst_62].
Definition ncq_62 : plan := StartupHSMach.HSM.rest 1 ncq_61.
Local Strategy expand [ncq_62].
Lemma ncpc62 : ncr_62 = CErr 4 (PHandoff HZ) ncst_62.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_62)). Qed.
Lemma ncln62 : StartupHSMach.HSM.lin 1 ncq_61 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce62 : CK 2983 ncst_61 ncq_61 = CK 2982 ncst_62 ncq_62.
Proof. pose proof ncpc62 as H0. unfold ncr_62 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2982 2983 None ncst_61 ncq_61 ncst_62 nchz ncln62 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_61) with ncq_62 in H. exact H. Qed.
Lemma nclf7 : CK 2982 ncst_62 ncq_62 = COk (AsanStartupCertNCm.NCM.lf_sh ncq_62).
Proof. vm_cast_no_check (@eq_refl cres (COk (AsanStartupCertNCm.NCM.lf_sh ncq_62))). Qed.
Definition ncer_9 : option (Z * Z) := erange (kn ncsb_8) (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 ncq_58)).
Local Strategy expand [ncer_9].
Lemma ncsq9 : (AsanStartupCertNCm.NCM.sp_k2 ncq_58) = PSplit (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 ncq_58)) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 ncq_58)) (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)) (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)).
Proof. vm_cast_no_check (@eq_refl plan (AsanStartupCertNCm.NCM.sp_k2 ncq_58)). Qed.
Lemma ncsv9 : expr_vars_lt 344 (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 ncq_58)) = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma ncsr9 : erange (kn ncsb_8) (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 ncq_58)) = Some ((AsanStartupCertNCm.NCM.lo_of ncer_9), (AsanStartupCertNCm.NCM.hi_of ncer_9)).
Proof. vm_cast_no_check (@eq_refl (option (Z * Z)) ncer_9). Qed.
Definition ncsa_9 : acs := set_kn ncsb_8 (KRange (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 ncq_58)) (AsanStartupCertNCm.NCM.lo_of ncer_9) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 ncq_58)) :: kn ncsb_8).
Local Strategy expand [ncsa_9].
Definition ncsb_9 : acs := set_kn ncsb_8 (KRange (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 ncq_58)) ((AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 ncq_58)) + 1) (AsanStartupCertNCm.NCM.hi_of ncer_9) :: kn ncsb_8).
Local Strategy expand [ncsb_9].
Lemma ncsm9 : (Z.leb (AsanStartupCertNCm.NCM.lo_of ncer_9) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 ncq_58)) && Z.ltb (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 ncq_58)) (AsanStartupCertNCm.NCM.hi_of ncer_9))%bool = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma ncsp9 : CK 2986 ncsb_8 (AsanStartupCertNCm.NCM.sp_k2 ncq_58) = AsanStartupCertNCm.NCM.comb (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 ncq_58)) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 ncq_58)) (CK 2985 ncsa_9 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))) (CK 2985 ncsb_9 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))).
Proof. refine (eq_trans (f_equal (fun p => CK 2986 ncsb_8 p) ncsq9) _). refine (eq_trans (AsanStartupCertNCm.NCM.split_both_c SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF 2985 None ncsb_8 (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 ncq_58)) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 ncq_58)) (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)) (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)) (AsanStartupCertNCm.NCM.lo_of ncer_9) (AsanStartupCertNCm.NCM.hi_of ncer_9) eq_refl ncsv9 ncsr9 ncsm9) _). unfold ncsa_9, ncsb_9. reflexivity. Qed.
Definition ncr_63 : cres := CK 2985 ncsa_9 (StartupHSMach.HSM.cutl HZ 1 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))).
Local Strategy expand [ncr_63].
Definition ncst_63 : acs := StartupHSMach.HSM.hole_st ncr_63 ncsa_9.
Local Strategy expand [ncst_63].
Definition ncq_63 : plan := StartupHSMach.HSM.rest 1 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)).
Local Strategy expand [ncq_63].
Lemma ncpc63 : ncr_63 = CErr 4 (PHandoff HZ) ncst_63.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_63)). Qed.
Lemma ncln63 : StartupHSMach.HSM.lin 1 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)) = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce63 : CK 2985 ncsa_9 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)) = CK 2984 ncst_63 ncq_63.
Proof. pose proof ncpc63 as H0. unfold ncr_63 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2984 2985 None ncsa_9 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)) ncst_63 nchz ncln63 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))) with ncq_63 in H. exact H. Qed.
Definition ncr_64 : cres := CK 2984 ncst_63 (StartupHSMach.HSM.cutl HZ 1 ncq_63).
Local Strategy expand [ncr_64].
Definition ncst_64 : acs := StartupHSMach.HSM.hole_st ncr_64 ncst_63.
Local Strategy expand [ncst_64].
Definition ncq_64 : plan := StartupHSMach.HSM.rest 1 ncq_63.
Local Strategy expand [ncq_64].
Lemma ncpc64 : ncr_64 = CErr 4 (PHandoff HZ) ncst_64.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_64)). Qed.
Lemma ncln64 : StartupHSMach.HSM.lin 1 ncq_63 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce64 : CK 2984 ncst_63 ncq_63 = CK 2983 ncst_64 ncq_64.
Proof. pose proof ncpc64 as H0. unfold ncr_64 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2983 2984 None ncst_63 ncq_63 ncst_64 nchz ncln64 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_63) with ncq_64 in H. exact H. Qed.
Definition ncr_65 : cres := CK 2983 ncst_64 (StartupHSMach.HSM.cutl HZ 1 ncq_64).
Local Strategy expand [ncr_65].
Definition ncst_65 : acs := StartupHSMach.HSM.hole_st ncr_65 ncst_64.
Local Strategy expand [ncst_65].
Definition ncq_65 : plan := StartupHSMach.HSM.rest 1 ncq_64.
Local Strategy expand [ncq_65].
Lemma ncpc65 : ncr_65 = CErr 4 (PHandoff HZ) ncst_65.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_65)). Qed.
Lemma ncln65 : StartupHSMach.HSM.lin 1 ncq_64 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce65 : CK 2983 ncst_64 ncq_64 = CK 2982 ncst_65 ncq_65.
Proof. pose proof ncpc65 as H0. unfold ncr_65 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2982 2983 None ncst_64 ncq_64 ncst_65 nchz ncln65 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_64) with ncq_65 in H. exact H. Qed.
Definition ncr_66 : cres := CK 2982 ncst_65 (StartupHSMach.HSM.cutl HZ 1 ncq_65).
Local Strategy expand [ncr_66].
Definition ncst_66 : acs := StartupHSMach.HSM.hole_st ncr_66 ncst_65.
Local Strategy expand [ncst_66].
Definition ncq_66 : plan := StartupHSMach.HSM.rest 1 ncq_65.
Local Strategy expand [ncq_66].
Lemma ncpc66 : ncr_66 = CErr 4 (PHandoff HZ) ncst_66.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_66)). Qed.
Lemma ncln66 : StartupHSMach.HSM.lin 1 ncq_65 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce66 : CK 2982 ncst_65 ncq_65 = CK 2981 ncst_66 ncq_66.
Proof. pose proof ncpc66 as H0. unfold ncr_66 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2981 2982 None ncst_65 ncq_65 ncst_66 nchz ncln66 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_65) with ncq_66 in H. exact H. Qed.
Definition ncr_67 : cres := CK 2981 ncst_66 (StartupHSMach.HSM.cutl HZ 1 ncq_66).
Local Strategy expand [ncr_67].
Definition ncst_67 : acs := StartupHSMach.HSM.hole_st ncr_67 ncst_66.
Local Strategy expand [ncst_67].
Definition ncq_67 : plan := StartupHSMach.HSM.rest 1 ncq_66.
Local Strategy expand [ncq_67].
Lemma ncpc67 : ncr_67 = CErr 4 (PHandoff HZ) ncst_67.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_67)). Qed.
Lemma ncln67 : StartupHSMach.HSM.lin 1 ncq_66 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce67 : CK 2981 ncst_66 ncq_66 = CK 2980 ncst_67 ncq_67.
Proof. pose proof ncpc67 as H0. unfold ncr_67 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2980 2981 None ncst_66 ncq_66 ncst_67 nchz ncln67 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_66) with ncq_67 in H. exact H. Qed.
Definition ncr_68 : cres := CK 2980 ncst_67 (StartupHSMach.HSM.cutl HZ 1 ncq_67).
Local Strategy expand [ncr_68].
Definition ncst_68 : acs := StartupHSMach.HSM.hole_st ncr_68 ncst_67.
Local Strategy expand [ncst_68].
Definition ncq_68 : plan := StartupHSMach.HSM.rest 1 ncq_67.
Local Strategy expand [ncq_68].
Lemma ncpc68 : ncr_68 = CErr 4 (PHandoff HZ) ncst_68.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_68)). Qed.
Lemma ncln68 : StartupHSMach.HSM.lin 1 ncq_67 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce68 : CK 2980 ncst_67 ncq_67 = CK 2979 ncst_68 ncq_68.
Proof. pose proof ncpc68 as H0. unfold ncr_68 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2979 2980 None ncst_67 ncq_67 ncst_68 nchz ncln68 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_67) with ncq_68 in H. exact H. Qed.
Lemma nclf8 : CK 2979 ncst_68 ncq_68 = COk (AsanStartupCertNCm.NCM.lf_sh ncq_68).
Proof. vm_cast_no_check (@eq_refl cres (COk (AsanStartupCertNCm.NCM.lf_sh ncq_68))). Qed.
Definition ncer_10 : option (Z * Z) := erange (kn ncsb_9) (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))).
Local Strategy expand [ncer_10].
Lemma ncsq10 : (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)) = PSplit (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))) (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))) (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))).
Proof. vm_cast_no_check (@eq_refl plan (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))). Qed.
Lemma ncsv10 : expr_vars_lt 344 (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))) = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma ncsr10 : erange (kn ncsb_9) (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))) = Some ((AsanStartupCertNCm.NCM.lo_of ncer_10), (AsanStartupCertNCm.NCM.hi_of ncer_10)).
Proof. vm_cast_no_check (@eq_refl (option (Z * Z)) ncer_10). Qed.
Definition ncsa_10 : acs := set_kn ncsb_9 (KRange (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))) (AsanStartupCertNCm.NCM.lo_of ncer_10) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))) :: kn ncsb_9).
Local Strategy expand [ncsa_10].
Definition ncsb_10 : acs := set_kn ncsb_9 (KRange (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))) ((AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))) + 1) (AsanStartupCertNCm.NCM.hi_of ncer_10) :: kn ncsb_9).
Local Strategy expand [ncsb_10].
Lemma ncsm10 : (Z.leb (AsanStartupCertNCm.NCM.lo_of ncer_10) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))) && Z.ltb (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))) (AsanStartupCertNCm.NCM.hi_of ncer_10))%bool = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma ncsp10 : CK 2985 ncsb_9 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)) = AsanStartupCertNCm.NCM.comb (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))) (CK 2984 ncsa_10 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))) (CK 2984 ncsb_10 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))).
Proof. refine (eq_trans (f_equal (fun p => CK 2985 ncsb_9 p) ncsq10) _). refine (eq_trans (AsanStartupCertNCm.NCM.split_both_c SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF 2984 None ncsb_9 (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))) (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))) (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))) (AsanStartupCertNCm.NCM.lo_of ncer_10) (AsanStartupCertNCm.NCM.hi_of ncer_10) eq_refl ncsv10 ncsr10 ncsm10) _). unfold ncsa_10, ncsb_10. reflexivity. Qed.
Definition ncr_69 : cres := CK 2984 ncsa_10 (StartupHSMach.HSM.cutl HZ 1 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))).
Local Strategy expand [ncr_69].
Definition ncst_69 : acs := StartupHSMach.HSM.hole_st ncr_69 ncsa_10.
Local Strategy expand [ncst_69].
Definition ncq_69 : plan := StartupHSMach.HSM.rest 1 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))).
Local Strategy expand [ncq_69].
Lemma ncpc69 : ncr_69 = CErr 4 (PHandoff HZ) ncst_69.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_69)). Qed.
Lemma ncln69 : StartupHSMach.HSM.lin 1 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))) = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce69 : CK 2984 ncsa_10 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))) = CK 2983 ncst_69 ncq_69.
Proof. pose proof ncpc69 as H0. unfold ncr_69 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2983 2984 None ncsa_10 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))) ncst_69 nchz ncln69 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))) with ncq_69 in H. exact H. Qed.
Definition ncr_70 : cres := CK 2983 ncst_69 (StartupHSMach.HSM.cutl HZ 1 ncq_69).
Local Strategy expand [ncr_70].
Definition ncst_70 : acs := StartupHSMach.HSM.hole_st ncr_70 ncst_69.
Local Strategy expand [ncst_70].
Definition ncq_70 : plan := StartupHSMach.HSM.rest 1 ncq_69.
Local Strategy expand [ncq_70].
Lemma ncpc70 : ncr_70 = CErr 4 (PHandoff HZ) ncst_70.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_70)). Qed.
Lemma ncln70 : StartupHSMach.HSM.lin 1 ncq_69 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce70 : CK 2983 ncst_69 ncq_69 = CK 2982 ncst_70 ncq_70.
Proof. pose proof ncpc70 as H0. unfold ncr_70 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2982 2983 None ncst_69 ncq_69 ncst_70 nchz ncln70 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_69) with ncq_70 in H. exact H. Qed.
Definition ncr_71 : cres := CK 2982 ncst_70 (StartupHSMach.HSM.cutl HZ 1 ncq_70).
Local Strategy expand [ncr_71].
Definition ncst_71 : acs := StartupHSMach.HSM.hole_st ncr_71 ncst_70.
Local Strategy expand [ncst_71].
Definition ncq_71 : plan := StartupHSMach.HSM.rest 1 ncq_70.
Local Strategy expand [ncq_71].
Lemma ncpc71 : ncr_71 = CErr 4 (PHandoff HZ) ncst_71.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_71)). Qed.
Lemma ncln71 : StartupHSMach.HSM.lin 1 ncq_70 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce71 : CK 2982 ncst_70 ncq_70 = CK 2981 ncst_71 ncq_71.
Proof. pose proof ncpc71 as H0. unfold ncr_71 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2981 2982 None ncst_70 ncq_70 ncst_71 nchz ncln71 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_70) with ncq_71 in H. exact H. Qed.
Definition ncr_72 : cres := CK 2981 ncst_71 (StartupHSMach.HSM.cutl HZ 1 ncq_71).
Local Strategy expand [ncr_72].
Definition ncst_72 : acs := StartupHSMach.HSM.hole_st ncr_72 ncst_71.
Local Strategy expand [ncst_72].
Definition ncq_72 : plan := StartupHSMach.HSM.rest 1 ncq_71.
Local Strategy expand [ncq_72].
Lemma ncpc72 : ncr_72 = CErr 4 (PHandoff HZ) ncst_72.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_72)). Qed.
Lemma ncln72 : StartupHSMach.HSM.lin 1 ncq_71 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce72 : CK 2981 ncst_71 ncq_71 = CK 2980 ncst_72 ncq_72.
Proof. pose proof ncpc72 as H0. unfold ncr_72 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2980 2981 None ncst_71 ncq_71 ncst_72 nchz ncln72 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_71) with ncq_72 in H. exact H. Qed.
Definition ncr_73 : cres := CK 2980 ncst_72 (StartupHSMach.HSM.cutl HZ 1 ncq_72).
Local Strategy expand [ncr_73].
Definition ncst_73 : acs := StartupHSMach.HSM.hole_st ncr_73 ncst_72.
Local Strategy expand [ncst_73].
Definition ncq_73 : plan := StartupHSMach.HSM.rest 1 ncq_72.
Local Strategy expand [ncq_73].
Lemma ncpc73 : ncr_73 = CErr 4 (PHandoff HZ) ncst_73.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_73)). Qed.
Lemma ncln73 : StartupHSMach.HSM.lin 1 ncq_72 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce73 : CK 2980 ncst_72 ncq_72 = CK 2979 ncst_73 ncq_73.
Proof. pose proof ncpc73 as H0. unfold ncr_73 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2979 2980 None ncst_72 ncq_72 ncst_73 nchz ncln73 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_72) with ncq_73 in H. exact H. Qed.
Definition ncr_74 : cres := CK 2979 ncst_73 (StartupHSMach.HSM.cutl HZ 1 ncq_73).
Local Strategy expand [ncr_74].
Definition ncst_74 : acs := StartupHSMach.HSM.hole_st ncr_74 ncst_73.
Local Strategy expand [ncst_74].
Definition ncq_74 : plan := StartupHSMach.HSM.rest 1 ncq_73.
Local Strategy expand [ncq_74].
Lemma ncpc74 : ncr_74 = CErr 4 (PHandoff HZ) ncst_74.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_74)). Qed.
Lemma ncln74 : StartupHSMach.HSM.lin 1 ncq_73 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce74 : CK 2979 ncst_73 ncq_73 = CK 2978 ncst_74 ncq_74.
Proof. pose proof ncpc74 as H0. unfold ncr_74 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2978 2979 None ncst_73 ncq_73 ncst_74 nchz ncln74 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_73) with ncq_74 in H. exact H. Qed.
Lemma nclf9 : CK 2978 ncst_74 ncq_74 = COk (AsanStartupCertNCm.NCM.lf_sh ncq_74).
Proof. vm_cast_no_check (@eq_refl cres (COk (AsanStartupCertNCm.NCM.lf_sh ncq_74))). Qed.
Definition ncer_11 : option (Z * Z) := erange (kn ncsb_10) (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))).
Local Strategy expand [ncer_11].
Lemma ncsq11 : (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))) = PSplit (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))) (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))) (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))).
Proof. vm_cast_no_check (@eq_refl plan (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))). Qed.
Lemma ncsv11 : expr_vars_lt 344 (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))) = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma ncsr11 : erange (kn ncsb_10) (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))) = Some ((AsanStartupCertNCm.NCM.lo_of ncer_11), (AsanStartupCertNCm.NCM.hi_of ncer_11)).
Proof. vm_cast_no_check (@eq_refl (option (Z * Z)) ncer_11). Qed.
Definition ncsa_11 : acs := set_kn ncsb_10 (KRange (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))) (AsanStartupCertNCm.NCM.lo_of ncer_11) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))) :: kn ncsb_10).
Local Strategy expand [ncsa_11].
Definition ncsb_11 : acs := set_kn ncsb_10 (KRange (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))) ((AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))) + 1) (AsanStartupCertNCm.NCM.hi_of ncer_11) :: kn ncsb_10).
Local Strategy expand [ncsb_11].
Lemma ncsm11 : (Z.leb (AsanStartupCertNCm.NCM.lo_of ncer_11) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))) && Z.ltb (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))) (AsanStartupCertNCm.NCM.hi_of ncer_11))%bool = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma ncsp11 : CK 2984 ncsb_10 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))) = AsanStartupCertNCm.NCM.comb (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))) (CK 2983 ncsa_11 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))))) (CK 2983 ncsb_11 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))))).
Proof. refine (eq_trans (f_equal (fun p => CK 2984 ncsb_10 p) ncsq11) _). refine (eq_trans (AsanStartupCertNCm.NCM.split_both_c SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF 2983 None ncsb_10 (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))) (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))) (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))) (AsanStartupCertNCm.NCM.lo_of ncer_11) (AsanStartupCertNCm.NCM.hi_of ncer_11) eq_refl ncsv11 ncsr11 ncsm11) _). unfold ncsa_11, ncsb_11. reflexivity. Qed.
Definition ncr_75 : cres := CK 2983 ncsa_11 (StartupHSMach.HSM.cutl HZ 1 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))))).
Local Strategy expand [ncr_75].
Definition ncst_75 : acs := StartupHSMach.HSM.hole_st ncr_75 ncsa_11.
Local Strategy expand [ncst_75].
Definition ncq_75 : plan := StartupHSMach.HSM.rest 1 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))).
Local Strategy expand [ncq_75].
Lemma ncpc75 : ncr_75 = CErr 4 (PHandoff HZ) ncst_75.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_75)). Qed.
Lemma ncln75 : StartupHSMach.HSM.lin 1 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))) = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce75 : CK 2983 ncsa_11 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))) = CK 2982 ncst_75 ncq_75.
Proof. pose proof ncpc75 as H0. unfold ncr_75 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2982 2983 None ncsa_11 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))) ncst_75 nchz ncln75 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))))) with ncq_75 in H. exact H. Qed.
Definition ncr_76 : cres := CK 2982 ncst_75 (StartupHSMach.HSM.cutl HZ 1 ncq_75).
Local Strategy expand [ncr_76].
Definition ncst_76 : acs := StartupHSMach.HSM.hole_st ncr_76 ncst_75.
Local Strategy expand [ncst_76].
Definition ncq_76 : plan := StartupHSMach.HSM.rest 1 ncq_75.
Local Strategy expand [ncq_76].
Lemma ncpc76 : ncr_76 = CErr 4 (PHandoff HZ) ncst_76.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_76)). Qed.
Lemma ncln76 : StartupHSMach.HSM.lin 1 ncq_75 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce76 : CK 2982 ncst_75 ncq_75 = CK 2981 ncst_76 ncq_76.
Proof. pose proof ncpc76 as H0. unfold ncr_76 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2981 2982 None ncst_75 ncq_75 ncst_76 nchz ncln76 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_75) with ncq_76 in H. exact H. Qed.
Definition ncr_77 : cres := CK 2981 ncst_76 (StartupHSMach.HSM.cutl HZ 1 ncq_76).
Local Strategy expand [ncr_77].
Definition ncst_77 : acs := StartupHSMach.HSM.hole_st ncr_77 ncst_76.
Local Strategy expand [ncst_77].
Definition ncq_77 : plan := StartupHSMach.HSM.rest 1 ncq_76.
Local Strategy expand [ncq_77].
Lemma ncpc77 : ncr_77 = CErr 4 (PHandoff HZ) ncst_77.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_77)). Qed.
Lemma ncln77 : StartupHSMach.HSM.lin 1 ncq_76 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce77 : CK 2981 ncst_76 ncq_76 = CK 2980 ncst_77 ncq_77.
Proof. pose proof ncpc77 as H0. unfold ncr_77 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2980 2981 None ncst_76 ncq_76 ncst_77 nchz ncln77 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_76) with ncq_77 in H. exact H. Qed.
Definition ncr_78 : cres := CK 2980 ncst_77 (StartupHSMach.HSM.cutl HZ 1 ncq_77).
Local Strategy expand [ncr_78].
Definition ncst_78 : acs := StartupHSMach.HSM.hole_st ncr_78 ncst_77.
Local Strategy expand [ncst_78].
Definition ncq_78 : plan := StartupHSMach.HSM.rest 1 ncq_77.
Local Strategy expand [ncq_78].
Lemma ncpc78 : ncr_78 = CErr 4 (PHandoff HZ) ncst_78.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_78)). Qed.
Lemma ncln78 : StartupHSMach.HSM.lin 1 ncq_77 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce78 : CK 2980 ncst_77 ncq_77 = CK 2979 ncst_78 ncq_78.
Proof. pose proof ncpc78 as H0. unfold ncr_78 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2979 2980 None ncst_77 ncq_77 ncst_78 nchz ncln78 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_77) with ncq_78 in H. exact H. Qed.
Definition ncr_79 : cres := CK 2979 ncst_78 (StartupHSMach.HSM.cutl HZ 1 ncq_78).
Local Strategy expand [ncr_79].
Definition ncst_79 : acs := StartupHSMach.HSM.hole_st ncr_79 ncst_78.
Local Strategy expand [ncst_79].
Definition ncq_79 : plan := StartupHSMach.HSM.rest 1 ncq_78.
Local Strategy expand [ncq_79].
Lemma ncpc79 : ncr_79 = CErr 4 (PHandoff HZ) ncst_79.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_79)). Qed.
Lemma ncln79 : StartupHSMach.HSM.lin 1 ncq_78 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce79 : CK 2979 ncst_78 ncq_78 = CK 2978 ncst_79 ncq_79.
Proof. pose proof ncpc79 as H0. unfold ncr_79 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2978 2979 None ncst_78 ncq_78 ncst_79 nchz ncln79 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_78) with ncq_79 in H. exact H. Qed.
Definition ncr_80 : cres := CK 2978 ncst_79 (StartupHSMach.HSM.cutl HZ 1 ncq_79).
Local Strategy expand [ncr_80].
Definition ncst_80 : acs := StartupHSMach.HSM.hole_st ncr_80 ncst_79.
Local Strategy expand [ncst_80].
Definition ncq_80 : plan := StartupHSMach.HSM.rest 1 ncq_79.
Local Strategy expand [ncq_80].
Lemma ncpc80 : ncr_80 = CErr 4 (PHandoff HZ) ncst_80.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_80)). Qed.
Lemma ncln80 : StartupHSMach.HSM.lin 1 ncq_79 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce80 : CK 2978 ncst_79 ncq_79 = CK 2977 ncst_80 ncq_80.
Proof. pose proof ncpc80 as H0. unfold ncr_80 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2977 2978 None ncst_79 ncq_79 ncst_80 nchz ncln80 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_79) with ncq_80 in H. exact H. Qed.
Lemma nclf10 : CK 2977 ncst_80 ncq_80 = COk (AsanStartupCertNCm.NCM.lf_sh ncq_80).
Proof. vm_cast_no_check (@eq_refl cres (COk (AsanStartupCertNCm.NCM.lf_sh ncq_80))). Qed.
Definition ncer_12 : option (Z * Z) := erange (kn ncsb_11) (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))))).
Local Strategy expand [ncer_12].
Lemma ncsq12 : (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))) = PSplit (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))))) (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))))) (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))))).
Proof. vm_cast_no_check (@eq_refl plan (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))))). Qed.
Lemma ncsv12 : expr_vars_lt 344 (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))))) = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma ncsr12 : erange (kn ncsb_11) (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))))) = Some ((AsanStartupCertNCm.NCM.lo_of ncer_12), (AsanStartupCertNCm.NCM.hi_of ncer_12)).
Proof. vm_cast_no_check (@eq_refl (option (Z * Z)) ncer_12). Qed.
Definition ncsa_12 : acs := set_kn ncsb_11 (KRange (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))))) (AsanStartupCertNCm.NCM.lo_of ncer_12) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))))) :: kn ncsb_11).
Local Strategy expand [ncsa_12].
Definition ncsb_12 : acs := set_kn ncsb_11 (KRange (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))))) ((AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))))) + 1) (AsanStartupCertNCm.NCM.hi_of ncer_12) :: kn ncsb_11).
Local Strategy expand [ncsb_12].
Lemma ncsm12 : (Z.leb (AsanStartupCertNCm.NCM.lo_of ncer_12) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))))) && Z.ltb (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))))) (AsanStartupCertNCm.NCM.hi_of ncer_12))%bool = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma ncsp12 : CK 2983 ncsb_11 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))) = AsanStartupCertNCm.NCM.comb (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))))) (CK 2982 ncsa_12 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))))) (CK 2982 ncsb_12 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))))).
Proof. refine (eq_trans (f_equal (fun p => CK 2983 ncsb_11 p) ncsq12) _). refine (eq_trans (AsanStartupCertNCm.NCM.split_both_c SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF 2982 None ncsb_11 (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))))) (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))))) (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))))) (AsanStartupCertNCm.NCM.lo_of ncer_12) (AsanStartupCertNCm.NCM.hi_of ncer_12) eq_refl ncsv12 ncsr12 ncsm12) _). unfold ncsa_12, ncsb_12. reflexivity. Qed.
Definition ncr_81 : cres := CK 2982 ncsa_12 (StartupHSMach.HSM.cutl HZ 1 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))))).
Local Strategy expand [ncr_81].
Definition ncst_81 : acs := StartupHSMach.HSM.hole_st ncr_81 ncsa_12.
Local Strategy expand [ncst_81].
Definition ncq_81 : plan := StartupHSMach.HSM.rest 1 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))))).
Local Strategy expand [ncq_81].
Lemma ncpc81 : ncr_81 = CErr 4 (PHandoff HZ) ncst_81.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_81)). Qed.
Lemma ncln81 : StartupHSMach.HSM.lin 1 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))))) = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce81 : CK 2982 ncsa_12 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))))) = CK 2981 ncst_81 ncq_81.
Proof. pose proof ncpc81 as H0. unfold ncr_81 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2981 2982 None ncsa_12 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))))) ncst_81 nchz ncln81 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))))) with ncq_81 in H. exact H. Qed.
Definition ncr_82 : cres := CK 2981 ncst_81 (StartupHSMach.HSM.cutl HZ 1 ncq_81).
Local Strategy expand [ncr_82].
Definition ncst_82 : acs := StartupHSMach.HSM.hole_st ncr_82 ncst_81.
Local Strategy expand [ncst_82].
Definition ncq_82 : plan := StartupHSMach.HSM.rest 1 ncq_81.
Local Strategy expand [ncq_82].
Lemma ncpc82 : ncr_82 = CErr 4 (PHandoff HZ) ncst_82.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_82)). Qed.
Lemma ncln82 : StartupHSMach.HSM.lin 1 ncq_81 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce82 : CK 2981 ncst_81 ncq_81 = CK 2980 ncst_82 ncq_82.
Proof. pose proof ncpc82 as H0. unfold ncr_82 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2980 2981 None ncst_81 ncq_81 ncst_82 nchz ncln82 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_81) with ncq_82 in H. exact H. Qed.
Definition ncr_83 : cres := CK 2980 ncst_82 (StartupHSMach.HSM.cutl HZ 1 ncq_82).
Local Strategy expand [ncr_83].
Definition ncst_83 : acs := StartupHSMach.HSM.hole_st ncr_83 ncst_82.
Local Strategy expand [ncst_83].
Definition ncq_83 : plan := StartupHSMach.HSM.rest 1 ncq_82.
Local Strategy expand [ncq_83].
Lemma ncpc83 : ncr_83 = CErr 4 (PHandoff HZ) ncst_83.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_83)). Qed.
Lemma ncln83 : StartupHSMach.HSM.lin 1 ncq_82 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce83 : CK 2980 ncst_82 ncq_82 = CK 2979 ncst_83 ncq_83.
Proof. pose proof ncpc83 as H0. unfold ncr_83 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2979 2980 None ncst_82 ncq_82 ncst_83 nchz ncln83 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_82) with ncq_83 in H. exact H. Qed.
Definition ncr_84 : cres := CK 2979 ncst_83 (StartupHSMach.HSM.cutl HZ 1 ncq_83).
Local Strategy expand [ncr_84].
Definition ncst_84 : acs := StartupHSMach.HSM.hole_st ncr_84 ncst_83.
Local Strategy expand [ncst_84].
Definition ncq_84 : plan := StartupHSMach.HSM.rest 1 ncq_83.
Local Strategy expand [ncq_84].
Lemma ncpc84 : ncr_84 = CErr 4 (PHandoff HZ) ncst_84.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_84)). Qed.
Lemma ncln84 : StartupHSMach.HSM.lin 1 ncq_83 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce84 : CK 2979 ncst_83 ncq_83 = CK 2978 ncst_84 ncq_84.
Proof. pose proof ncpc84 as H0. unfold ncr_84 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2978 2979 None ncst_83 ncq_83 ncst_84 nchz ncln84 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_83) with ncq_84 in H. exact H. Qed.
Definition ncr_85 : cres := CK 2978 ncst_84 (StartupHSMach.HSM.cutl HZ 1 ncq_84).
Local Strategy expand [ncr_85].
Definition ncst_85 : acs := StartupHSMach.HSM.hole_st ncr_85 ncst_84.
Local Strategy expand [ncst_85].
Definition ncq_85 : plan := StartupHSMach.HSM.rest 1 ncq_84.
Local Strategy expand [ncq_85].
Lemma ncpc85 : ncr_85 = CErr 4 (PHandoff HZ) ncst_85.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_85)). Qed.
Lemma ncln85 : StartupHSMach.HSM.lin 1 ncq_84 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce85 : CK 2978 ncst_84 ncq_84 = CK 2977 ncst_85 ncq_85.
Proof. pose proof ncpc85 as H0. unfold ncr_85 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2977 2978 None ncst_84 ncq_84 ncst_85 nchz ncln85 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_84) with ncq_85 in H. exact H. Qed.
Definition ncr_86 : cres := CK 2977 ncst_85 (StartupHSMach.HSM.cutl HZ 1 ncq_85).
Local Strategy expand [ncr_86].
Definition ncst_86 : acs := StartupHSMach.HSM.hole_st ncr_86 ncst_85.
Local Strategy expand [ncst_86].
Definition ncq_86 : plan := StartupHSMach.HSM.rest 1 ncq_85.
Local Strategy expand [ncq_86].
Lemma ncpc86 : ncr_86 = CErr 4 (PHandoff HZ) ncst_86.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_86)). Qed.
Lemma ncln86 : StartupHSMach.HSM.lin 1 ncq_85 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce86 : CK 2977 ncst_85 ncq_85 = CK 2976 ncst_86 ncq_86.
Proof. pose proof ncpc86 as H0. unfold ncr_86 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2976 2977 None ncst_85 ncq_85 ncst_86 nchz ncln86 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_85) with ncq_86 in H. exact H. Qed.
Lemma nclf11 : CK 2976 ncst_86 ncq_86 = COk (AsanStartupCertNCm.NCM.lf_sh ncq_86).
Proof. vm_cast_no_check (@eq_refl cres (COk (AsanStartupCertNCm.NCM.lf_sh ncq_86))). Qed.
Definition ncer_13 : option (Z * Z) := erange (kn ncsb_12) (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))))).
Local Strategy expand [ncer_13].
Lemma ncsq13 : (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))))) = PSplit (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))))) (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))))) (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))))).
Proof. vm_cast_no_check (@eq_refl plan (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))))). Qed.
Lemma ncsv13 : expr_vars_lt 344 (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))))) = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma ncsr13 : erange (kn ncsb_12) (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))))) = Some ((AsanStartupCertNCm.NCM.lo_of ncer_13), (AsanStartupCertNCm.NCM.hi_of ncer_13)).
Proof. vm_cast_no_check (@eq_refl (option (Z * Z)) ncer_13). Qed.
Lemma ncsm13 : (Z.leb (AsanStartupCertNCm.NCM.lo_of ncer_13) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))))) && Z.ltb (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))))) (AsanStartupCertNCm.NCM.hi_of ncer_13))%bool = false.
Proof. vm_cast_no_check (@eq_refl bool false). Qed.
Lemma ncsh13 : Z.leb (AsanStartupCertNCm.NCM.hi_of ncer_13) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))))) = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma ncsp13 : CK 2982 ncsb_12 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))))) = CK 2981 ncsb_12 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))))).
Proof. refine (eq_trans (f_equal (fun p => CK 2982 ncsb_12 p) ncsq13) _). exact (StartupHSMach.HSM.check_split_lo SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF 2981 None ncsb_12 (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))))) (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))))) (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))))) (AsanStartupCertNCm.NCM.lo_of ncer_13) (AsanStartupCertNCm.NCM.hi_of ncer_13) eq_refl ncsv13 ncsr13 ncsm13 ncsh13). Qed.
Definition ncr_87 : cres := CK 2981 ncsb_12 (StartupHSMach.HSM.cutl HZ 1 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))))))).
Local Strategy expand [ncr_87].
Definition ncst_87 : acs := StartupHSMach.HSM.hole_st ncr_87 ncsb_12.
Local Strategy expand [ncst_87].
Definition ncq_87 : plan := StartupHSMach.HSM.rest 1 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))))).
Local Strategy expand [ncq_87].
Lemma ncpc87 : ncr_87 = CErr 4 (PHandoff HZ) ncst_87.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_87)). Qed.
Lemma ncln87 : StartupHSMach.HSM.lin 1 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))))) = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce87 : CK 2981 ncsb_12 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))))) = CK 2980 ncst_87 ncq_87.
Proof. pose proof ncpc87 as H0. unfold ncr_87 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2980 2981 None ncsb_12 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))))) ncst_87 nchz ncln87 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))))))) with ncq_87 in H. exact H. Qed.
Definition ncr_88 : cres := CK 2980 ncst_87 (StartupHSMach.HSM.cutl HZ 1 ncq_87).
Local Strategy expand [ncr_88].
Definition ncst_88 : acs := StartupHSMach.HSM.hole_st ncr_88 ncst_87.
Local Strategy expand [ncst_88].
Definition ncq_88 : plan := StartupHSMach.HSM.rest 1 ncq_87.
Local Strategy expand [ncq_88].
Lemma ncpc88 : ncr_88 = CErr 4 (PHandoff HZ) ncst_88.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_88)). Qed.
Lemma ncln88 : StartupHSMach.HSM.lin 1 ncq_87 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce88 : CK 2980 ncst_87 ncq_87 = CK 2979 ncst_88 ncq_88.
Proof. pose proof ncpc88 as H0. unfold ncr_88 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2979 2980 None ncst_87 ncq_87 ncst_88 nchz ncln88 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_87) with ncq_88 in H. exact H. Qed.
Definition ncr_89 : cres := CK 2979 ncst_88 (StartupHSMach.HSM.cutl HZ 1 ncq_88).
Local Strategy expand [ncr_89].
Definition ncst_89 : acs := StartupHSMach.HSM.hole_st ncr_89 ncst_88.
Local Strategy expand [ncst_89].
Definition ncq_89 : plan := StartupHSMach.HSM.rest 1 ncq_88.
Local Strategy expand [ncq_89].
Lemma ncpc89 : ncr_89 = CErr 4 (PHandoff HZ) ncst_89.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_89)). Qed.
Lemma ncln89 : StartupHSMach.HSM.lin 1 ncq_88 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce89 : CK 2979 ncst_88 ncq_88 = CK 2978 ncst_89 ncq_89.
Proof. pose proof ncpc89 as H0. unfold ncr_89 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2978 2979 None ncst_88 ncq_88 ncst_89 nchz ncln89 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_88) with ncq_89 in H. exact H. Qed.
Definition ncr_90 : cres := CK 2978 ncst_89 (StartupHSMach.HSM.cutl HZ 1 ncq_89).
Local Strategy expand [ncr_90].
Definition ncst_90 : acs := StartupHSMach.HSM.hole_st ncr_90 ncst_89.
Local Strategy expand [ncst_90].
Definition ncq_90 : plan := StartupHSMach.HSM.rest 1 ncq_89.
Local Strategy expand [ncq_90].
Lemma ncpc90 : ncr_90 = CErr 4 (PHandoff HZ) ncst_90.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_90)). Qed.
Lemma ncln90 : StartupHSMach.HSM.lin 1 ncq_89 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce90 : CK 2978 ncst_89 ncq_89 = CK 2977 ncst_90 ncq_90.
Proof. pose proof ncpc90 as H0. unfold ncr_90 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2977 2978 None ncst_89 ncq_89 ncst_90 nchz ncln90 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_89) with ncq_90 in H. exact H. Qed.
Definition ncr_91 : cres := CK 2977 ncst_90 (StartupHSMach.HSM.cutl HZ 1 ncq_90).
Local Strategy expand [ncr_91].
Definition ncst_91 : acs := StartupHSMach.HSM.hole_st ncr_91 ncst_90.
Local Strategy expand [ncst_91].
Definition ncq_91 : plan := StartupHSMach.HSM.rest 1 ncq_90.
Local Strategy expand [ncq_91].
Lemma ncpc91 : ncr_91 = CErr 4 (PHandoff HZ) ncst_91.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_91)). Qed.
Lemma ncln91 : StartupHSMach.HSM.lin 1 ncq_90 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce91 : CK 2977 ncst_90 ncq_90 = CK 2976 ncst_91 ncq_91.
Proof. pose proof ncpc91 as H0. unfold ncr_91 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2976 2977 None ncst_90 ncq_90 ncst_91 nchz ncln91 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_90) with ncq_91 in H. exact H. Qed.
Definition ncr_92 : cres := CK 2976 ncst_91 (StartupHSMach.HSM.cutl HZ 1 ncq_91).
Local Strategy expand [ncr_92].
Definition ncst_92 : acs := StartupHSMach.HSM.hole_st ncr_92 ncst_91.
Local Strategy expand [ncst_92].
Definition ncq_92 : plan := StartupHSMach.HSM.rest 1 ncq_91.
Local Strategy expand [ncq_92].
Lemma ncpc92 : ncr_92 = CErr 4 (PHandoff HZ) ncst_92.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) ncst_92)). Qed.
Lemma ncln92 : StartupHSMach.HSM.lin 1 ncq_91 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma nce92 : CK 2976 ncst_91 ncq_91 = CK 2975 ncst_92 ncq_92.
Proof. pose proof ncpc92 as H0. unfold ncr_92 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 344 LIMIT_T ncxnsT XE XB HSr 0 BF HZ 1 2975 2976 None ncst_91 ncq_91 ncst_92 nchz ncln92 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 ncq_91) with ncq_92 in H. exact H. Qed.
Lemma nclf12 : CK 2975 ncst_92 ncq_92 = COk (AsanStartupCertNCm.NCM.lf_sh ncq_92).
Proof. vm_cast_no_check (@eq_refl cres (COk (AsanStartupCertNCm.NCM.lf_sh ncq_92))). Qed.
Lemma ncpt_T_1_1 : CK 2986 ncsa_2 (AsanStartupCertNCm.NCM.sp_k1 ncq_12) = COk (AsanStartupCertNCm.NCM.lf_sh ncq_16).
Proof. exact (eq_trans nce13 (eq_trans nce14 (eq_trans nce15 (eq_trans nce16 nclf1)))). Qed.
Lemma ncpt_T_1_2_1 : CK 2985 ncsa_3 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)) = COk (AsanStartupCertNCm.NCM.lf_sh ncq_22).
Proof. exact (eq_trans nce17 (eq_trans nce18 (eq_trans nce19 (eq_trans nce20 (eq_trans nce21 (eq_trans nce22 nclf2)))))). Qed.
Lemma ncpt_T_1_2_2_1 : CK 2984 ncsa_4 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))) = COk (AsanStartupCertNCm.NCM.lf_sh ncq_28).
Proof. exact (eq_trans nce23 (eq_trans nce24 (eq_trans nce25 (eq_trans nce26 (eq_trans nce27 (eq_trans nce28 nclf3)))))). Qed.
Lemma ncpt_T_1_2_2_2_1 : CK 2983 ncsa_5 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))) = COk (AsanStartupCertNCm.NCM.lf_sh ncq_34).
Proof. exact (eq_trans nce29 (eq_trans nce30 (eq_trans nce31 (eq_trans nce32 (eq_trans nce33 (eq_trans nce34 nclf4)))))). Qed.
Lemma ncpt_T_1_2_2_2_2_1 : CK 2982 ncsa_6 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))))) = COk (AsanStartupCertNCm.NCM.lf_sh ncq_40).
Proof. exact (eq_trans nce35 (eq_trans nce36 (eq_trans nce37 (eq_trans nce38 (eq_trans nce39 (eq_trans nce40 nclf5)))))). Qed.
Lemma ncpt_T_1_2_2_2_2_2_1 : CK 2981 ncsb_6 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))))) = COk (AsanStartupCertNCm.NCM.lf_sh ncq_46).
Proof. exact (eq_trans nce41 (eq_trans nce42 (eq_trans nce43 (eq_trans nce44 (eq_trans nce45 (eq_trans nce46 nclf6)))))). Qed.
Lemma ncpt_T_1_2_2_2_2_2 : CK 2982 ncsb_6 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))))) = COk (AsanStartupCertNCm.NCM.lf_sh ncq_46).
Proof. exact (eq_trans ncsp7 ncpt_T_1_2_2_2_2_2_1). Qed.
Lemma ncpt_T_1_2_2_2_2 : CK 2983 ncsb_5 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))) = COk (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))))) (AsanStartupCertNCm.NCM.lf_sh ncq_40) (AsanStartupCertNCm.NCM.lf_sh ncq_46)).
Proof. exact (eq_trans ncsp6 (eq_trans (f_equal2 (AsanStartupCertNCm.NCM.comb (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))))) ncpt_T_1_2_2_2_2_1 ncpt_T_1_2_2_2_2_2) (AsanStartupCertNCm.NCM.comb_ok (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))))) (AsanStartupCertNCm.NCM.lf_sh ncq_40) (AsanStartupCertNCm.NCM.lf_sh ncq_46)))). Qed.
Lemma ncpt_T_1_2_2_2 : CK 2984 ncsb_4 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))) = COk (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))) (AsanStartupCertNCm.NCM.lf_sh ncq_34) (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))))) (AsanStartupCertNCm.NCM.lf_sh ncq_40) (AsanStartupCertNCm.NCM.lf_sh ncq_46))).
Proof. exact (eq_trans ncsp5 (eq_trans (f_equal2 (AsanStartupCertNCm.NCM.comb (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))))) ncpt_T_1_2_2_2_1 ncpt_T_1_2_2_2_2) (AsanStartupCertNCm.NCM.comb_ok (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))) (AsanStartupCertNCm.NCM.lf_sh ncq_34) (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))))) (AsanStartupCertNCm.NCM.lf_sh ncq_40) (AsanStartupCertNCm.NCM.lf_sh ncq_46))))). Qed.
Lemma ncpt_T_1_2_2 : CK 2985 ncsb_3 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)) = COk (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))) (AsanStartupCertNCm.NCM.lf_sh ncq_28) (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))) (AsanStartupCertNCm.NCM.lf_sh ncq_34) (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))))) (AsanStartupCertNCm.NCM.lf_sh ncq_40) (AsanStartupCertNCm.NCM.lf_sh ncq_46)))).
Proof. exact (eq_trans ncsp4 (eq_trans (f_equal2 (AsanStartupCertNCm.NCM.comb (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))) ncpt_T_1_2_2_1 ncpt_T_1_2_2_2) (AsanStartupCertNCm.NCM.comb_ok (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))) (AsanStartupCertNCm.NCM.lf_sh ncq_28) (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))) (AsanStartupCertNCm.NCM.lf_sh ncq_34) (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))))) (AsanStartupCertNCm.NCM.lf_sh ncq_40) (AsanStartupCertNCm.NCM.lf_sh ncq_46)))))). Qed.
Lemma ncpt_T_1_2 : CK 2986 ncsb_2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12) = COk (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 ncq_12)) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 ncq_12)) (AsanStartupCertNCm.NCM.lf_sh ncq_22) (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))) (AsanStartupCertNCm.NCM.lf_sh ncq_28) (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))) (AsanStartupCertNCm.NCM.lf_sh ncq_34) (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))))) (AsanStartupCertNCm.NCM.lf_sh ncq_40) (AsanStartupCertNCm.NCM.lf_sh ncq_46))))).
Proof. exact (eq_trans ncsp3 (eq_trans (f_equal2 (AsanStartupCertNCm.NCM.comb (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 ncq_12)) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 ncq_12))) ncpt_T_1_2_1 ncpt_T_1_2_2) (AsanStartupCertNCm.NCM.comb_ok (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 ncq_12)) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 ncq_12)) (AsanStartupCertNCm.NCM.lf_sh ncq_22) (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))) (AsanStartupCertNCm.NCM.lf_sh ncq_28) (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))) (AsanStartupCertNCm.NCM.lf_sh ncq_34) (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))))) (AsanStartupCertNCm.NCM.lf_sh ncq_40) (AsanStartupCertNCm.NCM.lf_sh ncq_46))))))). Qed.
Lemma ncpt_T_1 : CK 2999 ncsa_1 (AsanStartupCertNCm.NCM.sp_k1 ncq_0) = COk (SCase (AsanStartupCertNCm.NCM.sp_e ncq_12) (AsanStartupCertNCm.NCM.sp_mid ncq_12) (AsanStartupCertNCm.NCM.lf_sh ncq_16) (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 ncq_12)) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 ncq_12)) (AsanStartupCertNCm.NCM.lf_sh ncq_22) (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))) (AsanStartupCertNCm.NCM.lf_sh ncq_28) (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))) (AsanStartupCertNCm.NCM.lf_sh ncq_34) (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))))) (AsanStartupCertNCm.NCM.lf_sh ncq_40) (AsanStartupCertNCm.NCM.lf_sh ncq_46)))))).
Proof. exact (eq_trans nce1 (eq_trans nce2 (eq_trans nce3 (eq_trans nce4 (eq_trans nce5 (eq_trans nce6 (eq_trans nce7 (eq_trans nce8 (eq_trans nce9 (eq_trans nce10 (eq_trans nce11 (eq_trans nce12 (eq_trans ncsp2 (eq_trans (f_equal2 (AsanStartupCertNCm.NCM.comb (AsanStartupCertNCm.NCM.sp_e ncq_12) (AsanStartupCertNCm.NCM.sp_mid ncq_12)) ncpt_T_1_1 ncpt_T_1_2) (AsanStartupCertNCm.NCM.comb_ok (AsanStartupCertNCm.NCM.sp_e ncq_12) (AsanStartupCertNCm.NCM.sp_mid ncq_12) (AsanStartupCertNCm.NCM.lf_sh ncq_16) (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 ncq_12)) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 ncq_12)) (AsanStartupCertNCm.NCM.lf_sh ncq_22) (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))) (AsanStartupCertNCm.NCM.lf_sh ncq_28) (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))) (AsanStartupCertNCm.NCM.lf_sh ncq_34) (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))))) (AsanStartupCertNCm.NCM.lf_sh ncq_40) (AsanStartupCertNCm.NCM.lf_sh ncq_46)))))))))))))))))))). Qed.
Lemma ncpt_T_2_1 : CK 2986 ncsa_8 (AsanStartupCertNCm.NCM.sp_k1 ncq_58) = COk (AsanStartupCertNCm.NCM.lf_sh ncq_62).
Proof. exact (eq_trans nce59 (eq_trans nce60 (eq_trans nce61 (eq_trans nce62 nclf7)))). Qed.
Lemma ncpt_T_2_2_1 : CK 2985 ncsa_9 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)) = COk (AsanStartupCertNCm.NCM.lf_sh ncq_68).
Proof. exact (eq_trans nce63 (eq_trans nce64 (eq_trans nce65 (eq_trans nce66 (eq_trans nce67 (eq_trans nce68 nclf8)))))). Qed.
Lemma ncpt_T_2_2_2_1 : CK 2984 ncsa_10 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))) = COk (AsanStartupCertNCm.NCM.lf_sh ncq_74).
Proof. exact (eq_trans nce69 (eq_trans nce70 (eq_trans nce71 (eq_trans nce72 (eq_trans nce73 (eq_trans nce74 nclf9)))))). Qed.
Lemma ncpt_T_2_2_2_2_1 : CK 2983 ncsa_11 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))) = COk (AsanStartupCertNCm.NCM.lf_sh ncq_80).
Proof. exact (eq_trans nce75 (eq_trans nce76 (eq_trans nce77 (eq_trans nce78 (eq_trans nce79 (eq_trans nce80 nclf10)))))). Qed.
Lemma ncpt_T_2_2_2_2_2_1 : CK 2982 ncsa_12 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))))) = COk (AsanStartupCertNCm.NCM.lf_sh ncq_86).
Proof. exact (eq_trans nce81 (eq_trans nce82 (eq_trans nce83 (eq_trans nce84 (eq_trans nce85 (eq_trans nce86 nclf11)))))). Qed.
Lemma ncpt_T_2_2_2_2_2_2_1 : CK 2981 ncsb_12 (AsanStartupCertNCm.NCM.sp_k1 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))))) = COk (AsanStartupCertNCm.NCM.lf_sh ncq_92).
Proof. exact (eq_trans nce87 (eq_trans nce88 (eq_trans nce89 (eq_trans nce90 (eq_trans nce91 (eq_trans nce92 nclf12)))))). Qed.
Lemma ncpt_T_2_2_2_2_2_2 : CK 2982 ncsb_12 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))))) = COk (AsanStartupCertNCm.NCM.lf_sh ncq_92).
Proof. exact (eq_trans ncsp13 ncpt_T_2_2_2_2_2_2_1). Qed.
Lemma ncpt_T_2_2_2_2_2 : CK 2983 ncsb_11 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))) = COk (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))))) (AsanStartupCertNCm.NCM.lf_sh ncq_86) (AsanStartupCertNCm.NCM.lf_sh ncq_92)).
Proof. exact (eq_trans ncsp12 (eq_trans (f_equal2 (AsanStartupCertNCm.NCM.comb (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))))) ncpt_T_2_2_2_2_2_1 ncpt_T_2_2_2_2_2_2) (AsanStartupCertNCm.NCM.comb_ok (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))))) (AsanStartupCertNCm.NCM.lf_sh ncq_86) (AsanStartupCertNCm.NCM.lf_sh ncq_92)))). Qed.
Lemma ncpt_T_2_2_2_2 : CK 2984 ncsb_10 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))) = COk (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))) (AsanStartupCertNCm.NCM.lf_sh ncq_80) (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))))) (AsanStartupCertNCm.NCM.lf_sh ncq_86) (AsanStartupCertNCm.NCM.lf_sh ncq_92))).
Proof. exact (eq_trans ncsp11 (eq_trans (f_equal2 (AsanStartupCertNCm.NCM.comb (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))))) ncpt_T_2_2_2_2_1 ncpt_T_2_2_2_2_2) (AsanStartupCertNCm.NCM.comb_ok (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))) (AsanStartupCertNCm.NCM.lf_sh ncq_80) (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))))) (AsanStartupCertNCm.NCM.lf_sh ncq_86) (AsanStartupCertNCm.NCM.lf_sh ncq_92))))). Qed.
Lemma ncpt_T_2_2_2 : CK 2985 ncsb_9 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)) = COk (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))) (AsanStartupCertNCm.NCM.lf_sh ncq_74) (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))) (AsanStartupCertNCm.NCM.lf_sh ncq_80) (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))))) (AsanStartupCertNCm.NCM.lf_sh ncq_86) (AsanStartupCertNCm.NCM.lf_sh ncq_92)))).
Proof. exact (eq_trans ncsp10 (eq_trans (f_equal2 (AsanStartupCertNCm.NCM.comb (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))) ncpt_T_2_2_2_1 ncpt_T_2_2_2_2) (AsanStartupCertNCm.NCM.comb_ok (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))) (AsanStartupCertNCm.NCM.lf_sh ncq_74) (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))) (AsanStartupCertNCm.NCM.lf_sh ncq_80) (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))))) (AsanStartupCertNCm.NCM.lf_sh ncq_86) (AsanStartupCertNCm.NCM.lf_sh ncq_92)))))). Qed.
Lemma ncpt_T_2_2 : CK 2986 ncsb_8 (AsanStartupCertNCm.NCM.sp_k2 ncq_58) = COk (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 ncq_58)) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 ncq_58)) (AsanStartupCertNCm.NCM.lf_sh ncq_68) (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))) (AsanStartupCertNCm.NCM.lf_sh ncq_74) (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))) (AsanStartupCertNCm.NCM.lf_sh ncq_80) (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))))) (AsanStartupCertNCm.NCM.lf_sh ncq_86) (AsanStartupCertNCm.NCM.lf_sh ncq_92))))).
Proof. exact (eq_trans ncsp9 (eq_trans (f_equal2 (AsanStartupCertNCm.NCM.comb (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 ncq_58)) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 ncq_58))) ncpt_T_2_2_1 ncpt_T_2_2_2) (AsanStartupCertNCm.NCM.comb_ok (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 ncq_58)) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 ncq_58)) (AsanStartupCertNCm.NCM.lf_sh ncq_68) (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))) (AsanStartupCertNCm.NCM.lf_sh ncq_74) (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))) (AsanStartupCertNCm.NCM.lf_sh ncq_80) (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))))) (AsanStartupCertNCm.NCM.lf_sh ncq_86) (AsanStartupCertNCm.NCM.lf_sh ncq_92))))))). Qed.
Lemma ncpt_T_2 : CK 2999 ncsb_1 (AsanStartupCertNCm.NCM.sp_k2 ncq_0) = COk (SCase (AsanStartupCertNCm.NCM.sp_e ncq_58) (AsanStartupCertNCm.NCM.sp_mid ncq_58) (AsanStartupCertNCm.NCM.lf_sh ncq_62) (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 ncq_58)) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 ncq_58)) (AsanStartupCertNCm.NCM.lf_sh ncq_68) (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))) (AsanStartupCertNCm.NCM.lf_sh ncq_74) (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))) (AsanStartupCertNCm.NCM.lf_sh ncq_80) (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))))) (AsanStartupCertNCm.NCM.lf_sh ncq_86) (AsanStartupCertNCm.NCM.lf_sh ncq_92)))))).
Proof. exact (eq_trans nce47 (eq_trans nce48 (eq_trans nce49 (eq_trans nce50 (eq_trans nce51 (eq_trans nce52 (eq_trans nce53 (eq_trans nce54 (eq_trans nce55 (eq_trans nce56 (eq_trans nce57 (eq_trans nce58 (eq_trans ncsp8 (eq_trans (f_equal2 (AsanStartupCertNCm.NCM.comb (AsanStartupCertNCm.NCM.sp_e ncq_58) (AsanStartupCertNCm.NCM.sp_mid ncq_58)) ncpt_T_2_1 ncpt_T_2_2) (AsanStartupCertNCm.NCM.comb_ok (AsanStartupCertNCm.NCM.sp_e ncq_58) (AsanStartupCertNCm.NCM.sp_mid ncq_58) (AsanStartupCertNCm.NCM.lf_sh ncq_62) (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 ncq_58)) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 ncq_58)) (AsanStartupCertNCm.NCM.lf_sh ncq_68) (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))) (AsanStartupCertNCm.NCM.lf_sh ncq_74) (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))) (AsanStartupCertNCm.NCM.lf_sh ncq_80) (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))))) (AsanStartupCertNCm.NCM.lf_sh ncq_86) (AsanStartupCertNCm.NCM.lf_sh ncq_92)))))))))))))))))))). Qed.
Lemma ncpt_T : CK 3000 ncst_0 ncq_0 = COk (SCase (AsanStartupCertNCm.NCM.sp_e ncq_0) (AsanStartupCertNCm.NCM.sp_mid ncq_0) (SCase (AsanStartupCertNCm.NCM.sp_e ncq_12) (AsanStartupCertNCm.NCM.sp_mid ncq_12) (AsanStartupCertNCm.NCM.lf_sh ncq_16) (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 ncq_12)) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 ncq_12)) (AsanStartupCertNCm.NCM.lf_sh ncq_22) (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))) (AsanStartupCertNCm.NCM.lf_sh ncq_28) (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))) (AsanStartupCertNCm.NCM.lf_sh ncq_34) (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))))) (AsanStartupCertNCm.NCM.lf_sh ncq_40) (AsanStartupCertNCm.NCM.lf_sh ncq_46)))))) (SCase (AsanStartupCertNCm.NCM.sp_e ncq_58) (AsanStartupCertNCm.NCM.sp_mid ncq_58) (AsanStartupCertNCm.NCM.lf_sh ncq_62) (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 ncq_58)) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 ncq_58)) (AsanStartupCertNCm.NCM.lf_sh ncq_68) (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))) (AsanStartupCertNCm.NCM.lf_sh ncq_74) (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))) (AsanStartupCertNCm.NCM.lf_sh ncq_80) (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))))) (AsanStartupCertNCm.NCM.lf_sh ncq_86) (AsanStartupCertNCm.NCM.lf_sh ncq_92))))))).
Proof. exact (eq_trans ncsp1 (eq_trans (f_equal2 (AsanStartupCertNCm.NCM.comb (AsanStartupCertNCm.NCM.sp_e ncq_0) (AsanStartupCertNCm.NCM.sp_mid ncq_0)) ncpt_T_1 ncpt_T_2) (AsanStartupCertNCm.NCM.comb_ok (AsanStartupCertNCm.NCM.sp_e ncq_0) (AsanStartupCertNCm.NCM.sp_mid ncq_0) (SCase (AsanStartupCertNCm.NCM.sp_e ncq_12) (AsanStartupCertNCm.NCM.sp_mid ncq_12) (AsanStartupCertNCm.NCM.lf_sh ncq_16) (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 ncq_12)) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 ncq_12)) (AsanStartupCertNCm.NCM.lf_sh ncq_22) (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))) (AsanStartupCertNCm.NCM.lf_sh ncq_28) (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))) (AsanStartupCertNCm.NCM.lf_sh ncq_34) (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))))) (AsanStartupCertNCm.NCM.lf_sh ncq_40) (AsanStartupCertNCm.NCM.lf_sh ncq_46)))))) (SCase (AsanStartupCertNCm.NCM.sp_e ncq_58) (AsanStartupCertNCm.NCM.sp_mid ncq_58) (AsanStartupCertNCm.NCM.lf_sh ncq_62) (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 ncq_58)) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 ncq_58)) (AsanStartupCertNCm.NCM.lf_sh ncq_68) (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))) (AsanStartupCertNCm.NCM.lf_sh ncq_74) (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))) (AsanStartupCertNCm.NCM.lf_sh ncq_80) (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))))) (AsanStartupCertNCm.NCM.lf_sh ncq_86) (AsanStartupCertNCm.NCM.lf_sh ncq_92))))))))). Qed.

Definition sh_f : shape := (SCase (AsanStartupCertNCm.NCM.sp_e ncq_0) (AsanStartupCertNCm.NCM.sp_mid ncq_0) (SCase (AsanStartupCertNCm.NCM.sp_e ncq_12) (AsanStartupCertNCm.NCM.sp_mid ncq_12) (AsanStartupCertNCm.NCM.lf_sh ncq_16) (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 ncq_12)) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 ncq_12)) (AsanStartupCertNCm.NCM.lf_sh ncq_22) (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))) (AsanStartupCertNCm.NCM.lf_sh ncq_28) (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12)))) (AsanStartupCertNCm.NCM.lf_sh ncq_34) (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_12))))) (AsanStartupCertNCm.NCM.lf_sh ncq_40) (AsanStartupCertNCm.NCM.lf_sh ncq_46)))))) (SCase (AsanStartupCertNCm.NCM.sp_e ncq_58) (AsanStartupCertNCm.NCM.sp_mid ncq_58) (AsanStartupCertNCm.NCM.lf_sh ncq_62) (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 ncq_58)) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 ncq_58)) (AsanStartupCertNCm.NCM.lf_sh ncq_68) (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))) (AsanStartupCertNCm.NCM.lf_sh ncq_74) (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58)))) (AsanStartupCertNCm.NCM.lf_sh ncq_80) (SCase (AsanStartupCertNCm.NCM.sp_e (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))))) (AsanStartupCertNCm.NCM.sp_mid (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 (AsanStartupCertNCm.NCM.sp_k2 ncq_58))))) (AsanStartupCertNCm.NCM.lf_sh ncq_86) (AsanStartupCertNCm.NCM.lf_sh ncq_92))))))).
Lemma cert_f : check SEGS ITCn BOTH 344 LIMIT_T ncxnsT XE XB
  (AHC.HSC false) 0 BF 3000 None (AHC.stC false) startup_plan_segB = COk sh_f.
Proof.
  change (AHC.stC false) with ncst_0. change startup_plan_segB with ncq_0.
  fold StartupHSMach.HSM.BFUEL. exact ncpt_T.
Qed.
