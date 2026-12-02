(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require AxSymExec3B.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import AsanPlanCore AsanPlan StartupPlan2Asan AsanHoleStates AsanHSChains.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require StartupHSMach StartupHSTab2_4 StartupHSRunCut AsanStartupCertNCm AsanStartupCertN2k.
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

Definition n2st_0 : acs := AHC.st2 false.
Local Strategy expand [n2st_0].
Definition n2q_0 : plan := startup2_plan.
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
Proof. pose proof n2pc1 as H0. unfold n2r_1 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2999 3000 None n2st_0 n2q_0 n2st_1 hz2 n2ln1 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_0) with n2q_1 in H. exact H. Qed.
Definition n2E_1 : expr := AsanStartupCertNCm.NCM.sp_e n2q_1.
Local Strategy expand [n2E_1].
Definition n2M_1 : Z := AsanStartupCertNCm.NCM.sp_mid n2q_1.
Local Strategy expand [n2M_1].
Definition n2er_1 : option (Z * Z) := erange (kn n2st_1) n2E_1.
Local Strategy expand [n2er_1].
Definition n2qa_1 : plan := AsanStartupCertNCm.NCM.sp_k1 n2q_1.
Local Strategy expand [n2qa_1].
Definition n2qb_1 : plan := AsanStartupCertNCm.NCM.sp_k2 n2q_1.
Local Strategy expand [n2qb_1].
Lemma n2sq1 : n2q_1 = PSplit n2E_1 n2M_1 n2qa_1 n2qb_1.
Proof. vm_cast_no_check (@eq_refl plan n2q_1). Qed.
Lemma n2sv1 : expr_vars_lt 453 n2E_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2sr1 : erange (kn n2st_1) n2E_1 = Some ((AsanStartupCertNCm.NCM.lo_of n2er_1), (AsanStartupCertNCm.NCM.hi_of n2er_1)).
Proof. vm_cast_no_check (@eq_refl (option (Z * Z)) n2er_1). Qed.
Definition n2sa_1 : acs := set_kn n2st_1 (KRange n2E_1 (AsanStartupCertNCm.NCM.lo_of n2er_1) n2M_1 :: kn n2st_1).
Local Strategy expand [n2sa_1].
Definition n2sb_1 : acs := set_kn n2st_1 (KRange n2E_1 (n2M_1 + 1) (AsanStartupCertNCm.NCM.hi_of n2er_1) :: kn n2st_1).
Local Strategy expand [n2sb_1].
Lemma n2sm1 : (Z.leb (AsanStartupCertNCm.NCM.lo_of n2er_1) n2M_1 && Z.ltb n2M_1 (AsanStartupCertNCm.NCM.hi_of n2er_1))%bool = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2sp1 : CK 2999 n2st_1 n2q_1 = AsanStartupCertNCm.NCM.comb n2E_1 n2M_1 (CK 2998 n2sa_1 n2qa_1) (CK 2998 n2sb_1 n2qb_1).
Proof. refine (eq_trans (f_equal (fun p => CK 2999 n2st_1 p) n2sq1) _). refine (eq_trans (AsanStartupCertNCm.NCM.split_both_c SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF 2998 None n2st_1 n2E_1 n2M_1 n2qa_1 n2qb_1 (AsanStartupCertNCm.NCM.lo_of n2er_1) (AsanStartupCertNCm.NCM.hi_of n2er_1) eq_refl n2sv1 n2sr1 n2sm1) _). unfold n2sa_1, n2sb_1. reflexivity. Qed.
Definition n2bc_2 := StartupHSRunCut.RCUT.rcut_bc n2sa_1.
Local Strategy expand [n2bc_2].
Definition n2kx_2 := StartupHSRunCut.RCUT.rcut_kx n2sa_1.
Local Strategy expand [n2kx_2].
Definition n2l_2_1 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_2 n2kx_2 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2qa_1 ++ STOPS ASAN) 100 (StartupHSRunCut.RCUT.rcut_start n2sa_1).
Local Strategy expand [n2l_2_1].
Lemma n2w2_1 : AsanStartupCertNCm.NCM.warm_rcl n2l_2_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_2_2 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_2 n2kx_2 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2qa_1 ++ STOPS ASAN) 100 n2l_2_1.
Local Strategy expand [n2l_2_2].
Lemma n2w2_2 : AsanStartupCertNCm.NCM.warm_rcl n2l_2_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_2_3 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_2 n2kx_2 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2qa_1 ++ STOPS ASAN) 100 n2l_2_2.
Local Strategy expand [n2l_2_3].
Lemma n2w2_3 : AsanStartupCertNCm.NCM.warm_rcl n2l_2_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2fs_2 : sym_state := StartupHSRunCut.RCUT.rcut_fin SEGS n2bc_2 n2kx_2 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2qa_1 ++ STOPS ASAN) (BF - (100 + (100 + (100)))%nat) n2l_2_3.
Local Strategy expand [n2fs_2].
Lemma n2wf2 : StartupHSMach.HSM.warm_ss n2fs_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2lg_2 : list sentry := StartupHSMach.HSM.cl_log n2fs_2.
Local Strategy expand [n2lg_2].
Lemma n2wg2 : StartupHSMach.HSM.warm_list n2lg_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_2_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [n2xc_2_8].
Definition n2xc_2_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_2 (StartupHSMach.HSM.win n2lg_2 7 8 (length n2lg_2)) n2xc_2_8.
Local Strategy expand [n2xc_2_7].
Lemma n2wx2_7 : StartupHSMach.HSM.warm_pair n2xc_2_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_2_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_2 (StartupHSMach.HSM.win n2lg_2 6 8 (length n2lg_2)) n2xc_2_7.
Local Strategy expand [n2xc_2_6].
Lemma n2wx2_6 : StartupHSMach.HSM.warm_pair n2xc_2_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_2_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_2 (StartupHSMach.HSM.win n2lg_2 5 8 (length n2lg_2)) n2xc_2_6.
Local Strategy expand [n2xc_2_5].
Lemma n2wx2_5 : StartupHSMach.HSM.warm_pair n2xc_2_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_2_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_2 (StartupHSMach.HSM.win n2lg_2 4 8 (length n2lg_2)) n2xc_2_5.
Local Strategy expand [n2xc_2_4].
Lemma n2wx2_4 : StartupHSMach.HSM.warm_pair n2xc_2_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_2_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_2 (StartupHSMach.HSM.win n2lg_2 3 8 (length n2lg_2)) n2xc_2_4.
Local Strategy expand [n2xc_2_3].
Lemma n2wx2_3 : StartupHSMach.HSM.warm_pair n2xc_2_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_2_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_2 (StartupHSMach.HSM.win n2lg_2 2 8 (length n2lg_2)) n2xc_2_3.
Local Strategy expand [n2xc_2_2].
Lemma n2wx2_2 : StartupHSMach.HSM.warm_pair n2xc_2_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_2_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_2 (StartupHSMach.HSM.win n2lg_2 1 8 (length n2lg_2)) n2xc_2_2.
Local Strategy expand [n2xc_2_1].
Lemma n2wx2_1 : StartupHSMach.HSM.warm_pair n2xc_2_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_2_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_2 (StartupHSMach.HSM.win n2lg_2 0 8 (length n2lg_2)) n2xc_2_1.
Local Strategy expand [n2xc_2_0].
Lemma n2wx2_0 : StartupHSMach.HSM.warm_pair n2xc_2_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2xE2 : AxSymExec3B.AX2B.mk_stxs n2bc_2 n2lg_2 AxSymExec3B.AX2B.nt_empty = n2xc_2_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win n2bc_2 n2lg_2 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition n2sc_2 := StartupHSMach.HSM.cl_scan n2bc_2 n2fs_2 n2xc_2_0.
Local Strategy expand [n2sc_2].
Lemma n2ws2 : StartupHSMach.HSM.warm_pair n2sc_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2gl_2 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_2)) (fst n2xc_2_0).
Local Strategy expand [n2gl_2].
Lemma n2wl2 : AsanStartupCertN2k.N2K.warm_pt n2gl_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_2_0 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_2 (fst n2xc_2_0) n2gl_2 (StartupHSMach.HSM.win (s_know n2fs_2) 0 16 (length (s_know n2fs_2))) (StartupHSMach.HSM.win (fst (fst n2sc_2)) 0 16 (length (s_know n2fs_2))).
Local Strategy expand [n2en_2_0].
Lemma n2we2_0 : StartupHSMach.HSM.warm_list n2en_2_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_2_1 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_2 (fst n2xc_2_0) n2gl_2 (StartupHSMach.HSM.win (s_know n2fs_2) 1 16 (length (s_know n2fs_2))) (StartupHSMach.HSM.win (fst (fst n2sc_2)) 1 16 (length (s_know n2fs_2))).
Local Strategy expand [n2en_2_1].
Lemma n2we2_1 : StartupHSMach.HSM.warm_list n2en_2_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_2_2 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_2 (fst n2xc_2_0) n2gl_2 (StartupHSMach.HSM.win (s_know n2fs_2) 2 16 (length (s_know n2fs_2))) (StartupHSMach.HSM.win (fst (fst n2sc_2)) 2 16 (length (s_know n2fs_2))).
Local Strategy expand [n2en_2_2].
Lemma n2we2_2 : StartupHSMach.HSM.warm_list n2en_2_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_2_3 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_2 (fst n2xc_2_0) n2gl_2 (StartupHSMach.HSM.win (s_know n2fs_2) 3 16 (length (s_know n2fs_2))) (StartupHSMach.HSM.win (fst (fst n2sc_2)) 3 16 (length (s_know n2fs_2))).
Local Strategy expand [n2en_2_3].
Lemma n2we2_3 : StartupHSMach.HSM.warm_list n2en_2_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_2_4 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_2 (fst n2xc_2_0) n2gl_2 (StartupHSMach.HSM.win (s_know n2fs_2) 4 16 (length (s_know n2fs_2))) (StartupHSMach.HSM.win (fst (fst n2sc_2)) 4 16 (length (s_know n2fs_2))).
Local Strategy expand [n2en_2_4].
Lemma n2we2_4 : StartupHSMach.HSM.warm_list n2en_2_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_2_5 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_2 (fst n2xc_2_0) n2gl_2 (StartupHSMach.HSM.win (s_know n2fs_2) 5 16 (length (s_know n2fs_2))) (StartupHSMach.HSM.win (fst (fst n2sc_2)) 5 16 (length (s_know n2fs_2))).
Local Strategy expand [n2en_2_5].
Lemma n2we2_5 : StartupHSMach.HSM.warm_list n2en_2_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_2_6 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_2 (fst n2xc_2_0) n2gl_2 (StartupHSMach.HSM.win (s_know n2fs_2) 6 16 (length (s_know n2fs_2))) (StartupHSMach.HSM.win (fst (fst n2sc_2)) 6 16 (length (s_know n2fs_2))).
Local Strategy expand [n2en_2_6].
Lemma n2we2_6 : StartupHSMach.HSM.warm_list n2en_2_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_2_7 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_2 (fst n2xc_2_0) n2gl_2 (StartupHSMach.HSM.win (s_know n2fs_2) 7 16 (length (s_know n2fs_2))) (StartupHSMach.HSM.win (fst (fst n2sc_2)) 7 16 (length (s_know n2fs_2))).
Local Strategy expand [n2en_2_7].
Lemma n2we2_7 : StartupHSMach.HSM.warm_list n2en_2_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_2_8 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_2 (fst n2xc_2_0) n2gl_2 (StartupHSMach.HSM.win (s_know n2fs_2) 8 16 (length (s_know n2fs_2))) (StartupHSMach.HSM.win (fst (fst n2sc_2)) 8 16 (length (s_know n2fs_2))).
Local Strategy expand [n2en_2_8].
Lemma n2we2_8 : StartupHSMach.HSM.warm_list n2en_2_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_2_9 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_2 (fst n2xc_2_0) n2gl_2 (StartupHSMach.HSM.win (s_know n2fs_2) 9 16 (length (s_know n2fs_2))) (StartupHSMach.HSM.win (fst (fst n2sc_2)) 9 16 (length (s_know n2fs_2))).
Local Strategy expand [n2en_2_9].
Lemma n2we2_9 : StartupHSMach.HSM.warm_list n2en_2_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_2_10 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_2 (fst n2xc_2_0) n2gl_2 (StartupHSMach.HSM.win (s_know n2fs_2) 10 16 (length (s_know n2fs_2))) (StartupHSMach.HSM.win (fst (fst n2sc_2)) 10 16 (length (s_know n2fs_2))).
Local Strategy expand [n2en_2_10].
Lemma n2we2_10 : StartupHSMach.HSM.warm_list n2en_2_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_2_11 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_2 (fst n2xc_2_0) n2gl_2 (StartupHSMach.HSM.win (s_know n2fs_2) 11 16 (length (s_know n2fs_2))) (StartupHSMach.HSM.win (fst (fst n2sc_2)) 11 16 (length (s_know n2fs_2))).
Local Strategy expand [n2en_2_11].
Lemma n2we2_11 : StartupHSMach.HSM.warm_list n2en_2_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_2_12 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_2 (fst n2xc_2_0) n2gl_2 (StartupHSMach.HSM.win (s_know n2fs_2) 12 16 (length (s_know n2fs_2))) (StartupHSMach.HSM.win (fst (fst n2sc_2)) 12 16 (length (s_know n2fs_2))).
Local Strategy expand [n2en_2_12].
Lemma n2we2_12 : StartupHSMach.HSM.warm_list n2en_2_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_2_13 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_2 (fst n2xc_2_0) n2gl_2 (StartupHSMach.HSM.win (s_know n2fs_2) 13 16 (length (s_know n2fs_2))) (StartupHSMach.HSM.win (fst (fst n2sc_2)) 13 16 (length (s_know n2fs_2))).
Local Strategy expand [n2en_2_13].
Lemma n2we2_13 : StartupHSMach.HSM.warm_list n2en_2_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_2_14 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_2 (fst n2xc_2_0) n2gl_2 (StartupHSMach.HSM.win (s_know n2fs_2) 14 16 (length (s_know n2fs_2))) (StartupHSMach.HSM.win (fst (fst n2sc_2)) 14 16 (length (s_know n2fs_2))).
Local Strategy expand [n2en_2_14].
Lemma n2we2_14 : StartupHSMach.HSM.warm_list n2en_2_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_2_15 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_2 (fst n2xc_2_0) n2gl_2 (StartupHSMach.HSM.win (s_know n2fs_2) 15 16 (length (s_know n2fs_2))) (StartupHSMach.HSM.win (fst (fst n2sc_2)) 15 16 (length (s_know n2fs_2))).
Local Strategy expand [n2en_2_15].
Lemma n2we2_15 : StartupHSMach.HSM.warm_list n2en_2_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_2 : list kentry := concat [n2en_2_0; n2en_2_1; n2en_2_2; n2en_2_3; n2en_2_4; n2en_2_5; n2en_2_6; n2en_2_7; n2en_2_8; n2en_2_9; n2en_2_10; n2en_2_11; n2en_2_12; n2en_2_13; n2en_2_14; n2en_2_15].
Local Strategy expand [n2en_2].
Lemma n2eE2 : AxSymExec3B.AX2B.entriesG n2bc_2 (fst n2xc_2_0) n2gl_2 (s_know n2fs_2) (fst (fst n2sc_2)) = n2en_2.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win n2bc_2 (fst n2xc_2_0) n2gl_2 (s_know n2fs_2) (fst (fst n2sc_2)) 16 eq_refl). reflexivity. Qed.
Definition n2st_2 : acs := StartupHSMach.HSM.cl_mk 453 n2sa_1 n2fs_2 (StartupHSMach.HSM.cl_kn n2fs_2 n2lg_2 (StartupHSMach.HSM.cl_sp n2bc_2 n2xc_2_0) n2en_2).
Local Strategy expand [n2st_2].
Lemma n2wt2 : StartupHSMach.HSM.warm_acs n2st_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2q_2 : plan := StartupHSMach.HSM.rest 1 n2qa_1.
Local Strategy expand [n2q_2].
Lemma n2gE2 : StartupHSMach.HSM.cl_log n2fs_2 = n2lg_2.
Proof. exact eq_refl. Qed.
Lemma n2xF2 : StartupHSMach.HSM.cl_stx n2bc_2 n2lg_2 = n2xc_2_0.
Proof. exact n2xE2. Qed.
Lemma n2sE2 : StartupHSMach.HSM.cl_scan n2bc_2 n2fs_2 n2xc_2_0 = n2sc_2.
Proof. exact eq_refl. Qed.
Lemma n2lE2 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_2)) (fst n2xc_2_0) = n2gl_2.
Proof. exact eq_refl. Qed.
Lemma n2eF2 : StartupHSMach.HSM.cl_en n2bc_2 n2fs_2 n2xc_2_0 (StartupHSMach.HSM.cl_scan n2bc_2 n2fs_2 n2xc_2_0) = n2en_2.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite n2sE2. rewrite n2lE2. exact n2eE2. Qed.
Lemma n2cc2 : StartupHSRunCut.RCUT.rcut_close 453 n2bc_2 n2sa_1 n2fs_2 = Some n2st_2.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts 453 n2bc_2 n2sa_1 n2fs_2). rewrite n2gE2. rewrite n2xF2. rewrite n2eF2. exact eq_refl. Qed.
Lemma n2ra2 : StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_2 n2kx_2 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2qa_1 ++ STOPS ASAN) (100 + (100 + (100)))%nat (StartupHSRunCut.RCUT.rcut_start n2sa_1) = n2l_2_3.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_2_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_2_2; reflexivity|]. unfold n2l_2_3; reflexivity. Qed.
Lemma n2bk2 : StartupHSRunCut.RCUT.rcut_bc n2sa_1 = n2bc_2.
Proof. unfold n2bc_2. reflexivity. Qed.
Lemma n2kk2 : StartupHSRunCut.RCUT.rcut_kx n2sa_1 = n2kx_2.
Proof. unfold n2kx_2. reflexivity. Qed.
Lemma n2qr2 : n2qa_1 = PRun (AsanStartupCertNCm.NCM.pr_stops n2qa_1) (AsanStartupCertNCm.NCM.pr_k n2qa_1).
Proof. vm_cast_no_check (@eq_refl plan n2qa_1). Qed.
Lemma n2fk2 : fresh_ok 453 n2sa_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2lq2 : Nat.leb (100 + (100 + (100)))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e2 : CK 2998 n2sa_1 n2qa_1 = CK 2997 n2st_2 n2q_2.
Proof. pose proof n2cc2 as H0. unfold n2fs_2 in H0. refine (eq_trans (f_equal (fun p => CK 2998 n2sa_1 p) n2qr2) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF 2997 n2sa_1 (AsanStartupCertNCm.NCM.pr_stops n2qa_1) (AsanStartupCertNCm.NCM.pr_k n2qa_1) (100 + (100 + (100)))%nat n2bc_2 n2kx_2 n2l_2_3 n2st_2 n2bk2 n2kk2 n2fk2 n2lq2 n2ra2 H0) as H. change (AsanStartupCertNCm.NCM.pr_k n2qa_1) with n2q_2 in H. exact H. Qed.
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
Proof. pose proof n2pc3 as H0. unfold n2r_3 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2996 2997 None n2st_2 n2q_2 n2st_3 hz2 n2ln3 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_2) with n2q_3 in H. exact H. Qed.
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
Proof. pose proof n2pc4 as H0. unfold n2r_4 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2995 2996 None n2st_3 n2q_3 n2st_4 hz2 n2ln4 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_3) with n2q_4 in H. exact H. Qed.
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
Proof. pose proof n2pc5 as H0. unfold n2r_5 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2994 2995 None n2st_4 n2q_4 n2st_5 hz2 n2ln5 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_4) with n2q_5 in H. exact H. Qed.
Definition n2r_6 : cres := CK 2994 n2st_5 (StartupHSMach.HSM.cutl HZ 1 n2q_5).
Local Strategy expand [n2r_6].
Definition n2st_6 : acs := StartupHSMach.HSM.hole_st n2r_6 n2st_5.
Local Strategy expand [n2st_6].
Definition n2q_6 : plan := StartupHSMach.HSM.rest 1 n2q_5.
Local Strategy expand [n2q_6].
Lemma n2pc6 : n2r_6 = CErr 4 (PHandoff HZ) n2st_6.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_6)). Qed.
Lemma n2ln6 : StartupHSMach.HSM.lin 1 n2q_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e6 : CK 2994 n2st_5 n2q_5 = CK 2993 n2st_6 n2q_6.
Proof. pose proof n2pc6 as H0. unfold n2r_6 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2993 2994 None n2st_5 n2q_5 n2st_6 hz2 n2ln6 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_5) with n2q_6 in H. exact H. Qed.
Definition n2r_7 : cres := CK 2993 n2st_6 (StartupHSMach.HSM.cutl HZ 1 n2q_6).
Local Strategy expand [n2r_7].
Definition n2st_7 : acs := StartupHSMach.HSM.hole_st n2r_7 n2st_6.
Local Strategy expand [n2st_7].
Definition n2q_7 : plan := StartupHSMach.HSM.rest 1 n2q_6.
Local Strategy expand [n2q_7].
Lemma n2pc7 : n2r_7 = CErr 4 (PHandoff HZ) n2st_7.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_7)). Qed.
Lemma n2ln7 : StartupHSMach.HSM.lin 1 n2q_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e7 : CK 2993 n2st_6 n2q_6 = CK 2992 n2st_7 n2q_7.
Proof. pose proof n2pc7 as H0. unfold n2r_7 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2992 2993 None n2st_6 n2q_6 n2st_7 hz2 n2ln7 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_6) with n2q_7 in H. exact H. Qed.
Definition n2r_9 : cres := CK 2992 n2st_7 (StartupHSMach.HSM.cutl HZ 2 n2q_7).
Local Strategy expand [n2r_9].
Definition n2st_9 : acs := StartupHSMach.HSM.hole_st n2r_9 n2st_7.
Local Strategy expand [n2st_9].
Definition n2q_9 : plan := StartupHSMach.HSM.rest 2 n2q_7.
Local Strategy expand [n2q_9].
Lemma n2pc9 : n2r_9 = CErr 4 (PHandoff HZ) n2st_9.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_9)). Qed.
Lemma n2ln9 : StartupHSMach.HSM.lin 2 n2q_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e9 : CK 2992 n2st_7 n2q_7 = CK 2990 n2st_9 n2q_9.
Proof. pose proof n2pc9 as H0. unfold n2r_9 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2990 2992 None n2st_7 n2q_7 n2st_9 hz2 n2ln9 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_7) with n2q_9 in H. exact H. Qed.
Definition n2r_10 : cres := CK 2990 n2st_9 (StartupHSMach.HSM.cutl HZ 1 n2q_9).
Local Strategy expand [n2r_10].
Definition n2st_10 : acs := StartupHSMach.HSM.hole_st n2r_10 n2st_9.
Local Strategy expand [n2st_10].
Definition n2q_10 : plan := StartupHSMach.HSM.rest 1 n2q_9.
Local Strategy expand [n2q_10].
Lemma n2pc10 : n2r_10 = CErr 4 (PHandoff HZ) n2st_10.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_10)). Qed.
Lemma n2ln10 : StartupHSMach.HSM.lin 1 n2q_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e10 : CK 2990 n2st_9 n2q_9 = CK 2989 n2st_10 n2q_10.
Proof. pose proof n2pc10 as H0. unfold n2r_10 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2989 2990 None n2st_9 n2q_9 n2st_10 hz2 n2ln10 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_9) with n2q_10 in H. exact H. Qed.
Definition n2r_11 : cres := CK 2989 n2st_10 (StartupHSMach.HSM.cutl HZ 1 n2q_10).
Local Strategy expand [n2r_11].
Definition n2st_11 : acs := StartupHSMach.HSM.hole_st n2r_11 n2st_10.
Local Strategy expand [n2st_11].
Definition n2q_11 : plan := StartupHSMach.HSM.rest 1 n2q_10.
Local Strategy expand [n2q_11].
Lemma n2pc11 : n2r_11 = CErr 4 (PHandoff HZ) n2st_11.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_11)). Qed.
Lemma n2ln11 : StartupHSMach.HSM.lin 1 n2q_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e11 : CK 2989 n2st_10 n2q_10 = CK 2988 n2st_11 n2q_11.
Proof. pose proof n2pc11 as H0. unfold n2r_11 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2988 2989 None n2st_10 n2q_10 n2st_11 hz2 n2ln11 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_10) with n2q_11 in H. exact H. Qed.
Definition n2r_13 : cres := CK 2988 n2st_11 (StartupHSMach.HSM.cutl HZ 2 n2q_11).
Local Strategy expand [n2r_13].
Definition n2st_13 : acs := StartupHSMach.HSM.hole_st n2r_13 n2st_11.
Local Strategy expand [n2st_13].
Definition n2q_13 : plan := StartupHSMach.HSM.rest 2 n2q_11.
Local Strategy expand [n2q_13].
Lemma n2pc13 : n2r_13 = CErr 4 (PHandoff HZ) n2st_13.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_13)). Qed.
Lemma n2ln13 : StartupHSMach.HSM.lin 2 n2q_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e13 : CK 2988 n2st_11 n2q_11 = CK 2986 n2st_13 n2q_13.
Proof. pose proof n2pc13 as H0. unfold n2r_13 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2986 2988 None n2st_11 n2q_11 n2st_13 hz2 n2ln13 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_11) with n2q_13 in H. exact H. Qed.
Definition n2r_14 : cres := CK 2986 n2st_13 (StartupHSMach.HSM.cutl HZ 1 n2q_13).
Local Strategy expand [n2r_14].
Definition n2st_14 : acs := StartupHSMach.HSM.hole_st n2r_14 n2st_13.
Local Strategy expand [n2st_14].
Definition n2q_14 : plan := StartupHSMach.HSM.rest 1 n2q_13.
Local Strategy expand [n2q_14].
Lemma n2pc14 : n2r_14 = CErr 4 (PHandoff HZ) n2st_14.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_14)). Qed.
Lemma n2ln14 : StartupHSMach.HSM.lin 1 n2q_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e14 : CK 2986 n2st_13 n2q_13 = CK 2985 n2st_14 n2q_14.
Proof. pose proof n2pc14 as H0. unfold n2r_14 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2985 2986 None n2st_13 n2q_13 n2st_14 hz2 n2ln14 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_13) with n2q_14 in H. exact H. Qed.
Definition n2r_17 : cres := CK 2985 n2st_14 (StartupHSMach.HSM.cutl HZ 3 n2q_14).
Local Strategy expand [n2r_17].
Definition n2st_17 : acs := StartupHSMach.HSM.hole_st n2r_17 n2st_14.
Local Strategy expand [n2st_17].
Definition n2q_17 : plan := StartupHSMach.HSM.rest 3 n2q_14.
Local Strategy expand [n2q_17].
Lemma n2pc17 : n2r_17 = CErr 4 (PHandoff HZ) n2st_17.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_17)). Qed.
Lemma n2ln17 : StartupHSMach.HSM.lin 3 n2q_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e17 : CK 2985 n2st_14 n2q_14 = CK 2982 n2st_17 n2q_17.
Proof. pose proof n2pc17 as H0. unfold n2r_17 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 3 2982 2985 None n2st_14 n2q_14 n2st_17 hz2 n2ln17 eq_refl H0) as H. change (StartupHSMach.HSM.rest 3 n2q_14) with n2q_17 in H. exact H. Qed.
Definition n2r_19 : cres := CK 2982 n2st_17 (StartupHSMach.HSM.cutl HZ 2 n2q_17).
Local Strategy expand [n2r_19].
Definition n2st_19 : acs := StartupHSMach.HSM.hole_st n2r_19 n2st_17.
Local Strategy expand [n2st_19].
Definition n2q_19 : plan := StartupHSMach.HSM.rest 2 n2q_17.
Local Strategy expand [n2q_19].
Lemma n2pc19 : n2r_19 = CErr 4 (PHandoff HZ) n2st_19.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_19)). Qed.
Lemma n2ln19 : StartupHSMach.HSM.lin 2 n2q_17 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e19 : CK 2982 n2st_17 n2q_17 = CK 2980 n2st_19 n2q_19.
Proof. pose proof n2pc19 as H0. unfold n2r_19 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2980 2982 None n2st_17 n2q_17 n2st_19 hz2 n2ln19 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_17) with n2q_19 in H. exact H. Qed.
Definition n2r_21 : cres := CK 2980 n2st_19 (StartupHSMach.HSM.cutl HZ 2 n2q_19).
Local Strategy expand [n2r_21].
Definition n2st_21 : acs := StartupHSMach.HSM.hole_st n2r_21 n2st_19.
Local Strategy expand [n2st_21].
Definition n2q_21 : plan := StartupHSMach.HSM.rest 2 n2q_19.
Local Strategy expand [n2q_21].
Lemma n2pc21 : n2r_21 = CErr 4 (PHandoff HZ) n2st_21.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_21)). Qed.
Lemma n2ln21 : StartupHSMach.HSM.lin 2 n2q_19 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e21 : CK 2980 n2st_19 n2q_19 = CK 2978 n2st_21 n2q_21.
Proof. pose proof n2pc21 as H0. unfold n2r_21 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2978 2980 None n2st_19 n2q_19 n2st_21 hz2 n2ln21 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_19) with n2q_21 in H. exact H. Qed.
Definition n2r_23 : cres := CK 2978 n2st_21 (StartupHSMach.HSM.cutl HZ 2 n2q_21).
Local Strategy expand [n2r_23].
Definition n2st_23 : acs := StartupHSMach.HSM.hole_st n2r_23 n2st_21.
Local Strategy expand [n2st_23].
Definition n2q_23 : plan := StartupHSMach.HSM.rest 2 n2q_21.
Local Strategy expand [n2q_23].
Lemma n2pc23 : n2r_23 = CErr 4 (PHandoff HZ) n2st_23.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_23)). Qed.
Lemma n2ln23 : StartupHSMach.HSM.lin 2 n2q_21 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e23 : CK 2978 n2st_21 n2q_21 = CK 2976 n2st_23 n2q_23.
Proof. pose proof n2pc23 as H0. unfold n2r_23 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2976 2978 None n2st_21 n2q_21 n2st_23 hz2 n2ln23 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_21) with n2q_23 in H. exact H. Qed.
Definition n2r_25 : cres := CK 2976 n2st_23 (StartupHSMach.HSM.cutl HZ 2 n2q_23).
Local Strategy expand [n2r_25].
Definition n2st_25 : acs := StartupHSMach.HSM.hole_st n2r_25 n2st_23.
Local Strategy expand [n2st_25].
Definition n2q_25 : plan := StartupHSMach.HSM.rest 2 n2q_23.
Local Strategy expand [n2q_25].
Lemma n2pc25 : n2r_25 = CErr 4 (PHandoff HZ) n2st_25.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_25)). Qed.
Lemma n2ln25 : StartupHSMach.HSM.lin 2 n2q_23 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e25 : CK 2976 n2st_23 n2q_23 = CK 2974 n2st_25 n2q_25.
Proof. pose proof n2pc25 as H0. unfold n2r_25 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2974 2976 None n2st_23 n2q_23 n2st_25 hz2 n2ln25 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_23) with n2q_25 in H. exact H. Qed.
Definition n2r_27 : cres := CK 2974 n2st_25 (StartupHSMach.HSM.cutl HZ 2 n2q_25).
Local Strategy expand [n2r_27].
Definition n2st_27 : acs := StartupHSMach.HSM.hole_st n2r_27 n2st_25.
Local Strategy expand [n2st_27].
Definition n2q_27 : plan := StartupHSMach.HSM.rest 2 n2q_25.
Local Strategy expand [n2q_27].
Lemma n2pc27 : n2r_27 = CErr 4 (PHandoff HZ) n2st_27.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_27)). Qed.
Lemma n2ln27 : StartupHSMach.HSM.lin 2 n2q_25 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e27 : CK 2974 n2st_25 n2q_25 = CK 2972 n2st_27 n2q_27.
Proof. pose proof n2pc27 as H0. unfold n2r_27 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2972 2974 None n2st_25 n2q_25 n2st_27 hz2 n2ln27 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_25) with n2q_27 in H. exact H. Qed.
Definition n2r_29 : cres := CK 2972 n2st_27 (StartupHSMach.HSM.cutl HZ 2 n2q_27).
Local Strategy expand [n2r_29].
Definition n2st_29 : acs := StartupHSMach.HSM.hole_st n2r_29 n2st_27.
Local Strategy expand [n2st_29].
Definition n2q_29 : plan := StartupHSMach.HSM.rest 2 n2q_27.
Local Strategy expand [n2q_29].
Lemma n2pc29 : n2r_29 = CErr 4 (PHandoff HZ) n2st_29.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_29)). Qed.
Lemma n2ln29 : StartupHSMach.HSM.lin 2 n2q_27 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e29 : CK 2972 n2st_27 n2q_27 = CK 2970 n2st_29 n2q_29.
Proof. pose proof n2pc29 as H0. unfold n2r_29 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2970 2972 None n2st_27 n2q_27 n2st_29 hz2 n2ln29 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_27) with n2q_29 in H. exact H. Qed.
Definition n2r_31 : cres := CK 2970 n2st_29 (StartupHSMach.HSM.cutl HZ 2 n2q_29).
Local Strategy expand [n2r_31].
Definition n2st_31 : acs := StartupHSMach.HSM.hole_st n2r_31 n2st_29.
Local Strategy expand [n2st_31].
Definition n2q_31 : plan := StartupHSMach.HSM.rest 2 n2q_29.
Local Strategy expand [n2q_31].
Lemma n2pc31 : n2r_31 = CErr 4 (PHandoff HZ) n2st_31.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_31)). Qed.
Lemma n2ln31 : StartupHSMach.HSM.lin 2 n2q_29 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e31 : CK 2970 n2st_29 n2q_29 = CK 2968 n2st_31 n2q_31.
Proof. pose proof n2pc31 as H0. unfold n2r_31 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2968 2970 None n2st_29 n2q_29 n2st_31 hz2 n2ln31 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_29) with n2q_31 in H. exact H. Qed.
Definition n2r_33 : cres := CK 2968 n2st_31 (StartupHSMach.HSM.cutl HZ 2 n2q_31).
Local Strategy expand [n2r_33].
Definition n2st_33 : acs := StartupHSMach.HSM.hole_st n2r_33 n2st_31.
Local Strategy expand [n2st_33].
Definition n2q_33 : plan := StartupHSMach.HSM.rest 2 n2q_31.
Local Strategy expand [n2q_33].
Lemma n2pc33 : n2r_33 = CErr 4 (PHandoff HZ) n2st_33.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_33)). Qed.
Lemma n2ln33 : StartupHSMach.HSM.lin 2 n2q_31 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e33 : CK 2968 n2st_31 n2q_31 = CK 2966 n2st_33 n2q_33.
Proof. pose proof n2pc33 as H0. unfold n2r_33 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2966 2968 None n2st_31 n2q_31 n2st_33 hz2 n2ln33 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_31) with n2q_33 in H. exact H. Qed.
Definition n2r_35 : cres := CK 2966 n2st_33 (StartupHSMach.HSM.cutl HZ 2 n2q_33).
Local Strategy expand [n2r_35].
Definition n2st_35 : acs := StartupHSMach.HSM.hole_st n2r_35 n2st_33.
Local Strategy expand [n2st_35].
Definition n2q_35 : plan := StartupHSMach.HSM.rest 2 n2q_33.
Local Strategy expand [n2q_35].
Lemma n2pc35 : n2r_35 = CErr 4 (PHandoff HZ) n2st_35.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_35)). Qed.
Lemma n2ln35 : StartupHSMach.HSM.lin 2 n2q_33 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e35 : CK 2966 n2st_33 n2q_33 = CK 2964 n2st_35 n2q_35.
Proof. pose proof n2pc35 as H0. unfold n2r_35 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2964 2966 None n2st_33 n2q_33 n2st_35 hz2 n2ln35 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_33) with n2q_35 in H. exact H. Qed.
Definition n2r_37 : cres := CK 2964 n2st_35 (StartupHSMach.HSM.cutl HZ 2 n2q_35).
Local Strategy expand [n2r_37].
Definition n2st_37 : acs := StartupHSMach.HSM.hole_st n2r_37 n2st_35.
Local Strategy expand [n2st_37].
Definition n2q_37 : plan := StartupHSMach.HSM.rest 2 n2q_35.
Local Strategy expand [n2q_37].
Lemma n2pc37 : n2r_37 = CErr 4 (PHandoff HZ) n2st_37.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_37)). Qed.
Lemma n2ln37 : StartupHSMach.HSM.lin 2 n2q_35 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e37 : CK 2964 n2st_35 n2q_35 = CK 2962 n2st_37 n2q_37.
Proof. pose proof n2pc37 as H0. unfold n2r_37 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2962 2964 None n2st_35 n2q_35 n2st_37 hz2 n2ln37 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_35) with n2q_37 in H. exact H. Qed.
Definition n2r_39 : cres := CK 2962 n2st_37 (StartupHSMach.HSM.cutl HZ 2 n2q_37).
Local Strategy expand [n2r_39].
Definition n2st_39 : acs := StartupHSMach.HSM.hole_st n2r_39 n2st_37.
Local Strategy expand [n2st_39].
Definition n2q_39 : plan := StartupHSMach.HSM.rest 2 n2q_37.
Local Strategy expand [n2q_39].
Lemma n2pc39 : n2r_39 = CErr 4 (PHandoff HZ) n2st_39.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_39)). Qed.
Lemma n2ln39 : StartupHSMach.HSM.lin 2 n2q_37 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e39 : CK 2962 n2st_37 n2q_37 = CK 2960 n2st_39 n2q_39.
Proof. pose proof n2pc39 as H0. unfold n2r_39 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2960 2962 None n2st_37 n2q_37 n2st_39 hz2 n2ln39 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_37) with n2q_39 in H. exact H. Qed.
Definition n2r_41 : cres := CK 2960 n2st_39 (StartupHSMach.HSM.cutl HZ 2 n2q_39).
Local Strategy expand [n2r_41].
Definition n2st_41 : acs := StartupHSMach.HSM.hole_st n2r_41 n2st_39.
Local Strategy expand [n2st_41].
Definition n2q_41 : plan := StartupHSMach.HSM.rest 2 n2q_39.
Local Strategy expand [n2q_41].
Lemma n2pc41 : n2r_41 = CErr 4 (PHandoff HZ) n2st_41.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_41)). Qed.
Lemma n2ln41 : StartupHSMach.HSM.lin 2 n2q_39 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e41 : CK 2960 n2st_39 n2q_39 = CK 2958 n2st_41 n2q_41.
Proof. pose proof n2pc41 as H0. unfold n2r_41 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2958 2960 None n2st_39 n2q_39 n2st_41 hz2 n2ln41 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_39) with n2q_41 in H. exact H. Qed.
Definition n2r_43 : cres := CK 2958 n2st_41 (StartupHSMach.HSM.cutl HZ 2 n2q_41).
Local Strategy expand [n2r_43].
Definition n2st_43 : acs := StartupHSMach.HSM.hole_st n2r_43 n2st_41.
Local Strategy expand [n2st_43].
Definition n2q_43 : plan := StartupHSMach.HSM.rest 2 n2q_41.
Local Strategy expand [n2q_43].
Lemma n2pc43 : n2r_43 = CErr 4 (PHandoff HZ) n2st_43.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_43)). Qed.
Lemma n2ln43 : StartupHSMach.HSM.lin 2 n2q_41 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e43 : CK 2958 n2st_41 n2q_41 = CK 2956 n2st_43 n2q_43.
Proof. pose proof n2pc43 as H0. unfold n2r_43 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2956 2958 None n2st_41 n2q_41 n2st_43 hz2 n2ln43 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_41) with n2q_43 in H. exact H. Qed.
Definition n2r_45 : cres := CK 2956 n2st_43 (StartupHSMach.HSM.cutl HZ 2 n2q_43).
Local Strategy expand [n2r_45].
Definition n2st_45 : acs := StartupHSMach.HSM.hole_st n2r_45 n2st_43.
Local Strategy expand [n2st_45].
Definition n2q_45 : plan := StartupHSMach.HSM.rest 2 n2q_43.
Local Strategy expand [n2q_45].
Lemma n2pc45 : n2r_45 = CErr 4 (PHandoff HZ) n2st_45.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_45)). Qed.
Lemma n2ln45 : StartupHSMach.HSM.lin 2 n2q_43 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e45 : CK 2956 n2st_43 n2q_43 = CK 2954 n2st_45 n2q_45.
Proof. pose proof n2pc45 as H0. unfold n2r_45 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2954 2956 None n2st_43 n2q_43 n2st_45 hz2 n2ln45 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_43) with n2q_45 in H. exact H. Qed.
Definition n2r_47 : cres := CK 2954 n2st_45 (StartupHSMach.HSM.cutl HZ 2 n2q_45).
Local Strategy expand [n2r_47].
Definition n2st_47 : acs := StartupHSMach.HSM.hole_st n2r_47 n2st_45.
Local Strategy expand [n2st_47].
Definition n2q_47 : plan := StartupHSMach.HSM.rest 2 n2q_45.
Local Strategy expand [n2q_47].
Lemma n2pc47 : n2r_47 = CErr 4 (PHandoff HZ) n2st_47.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_47)). Qed.
Lemma n2ln47 : StartupHSMach.HSM.lin 2 n2q_45 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e47 : CK 2954 n2st_45 n2q_45 = CK 2952 n2st_47 n2q_47.
Proof. pose proof n2pc47 as H0. unfold n2r_47 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2952 2954 None n2st_45 n2q_45 n2st_47 hz2 n2ln47 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_45) with n2q_47 in H. exact H. Qed.
Definition n2r_49 : cres := CK 2952 n2st_47 (StartupHSMach.HSM.cutl HZ 2 n2q_47).
Local Strategy expand [n2r_49].
Definition n2st_49 : acs := StartupHSMach.HSM.hole_st n2r_49 n2st_47.
Local Strategy expand [n2st_49].
Definition n2q_49 : plan := StartupHSMach.HSM.rest 2 n2q_47.
Local Strategy expand [n2q_49].
Lemma n2pc49 : n2r_49 = CErr 4 (PHandoff HZ) n2st_49.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_49)). Qed.
Lemma n2ln49 : StartupHSMach.HSM.lin 2 n2q_47 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e49 : CK 2952 n2st_47 n2q_47 = CK 2950 n2st_49 n2q_49.
Proof. pose proof n2pc49 as H0. unfold n2r_49 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2950 2952 None n2st_47 n2q_47 n2st_49 hz2 n2ln49 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_47) with n2q_49 in H. exact H. Qed.
Definition n2r_51 : cres := CK 2950 n2st_49 (StartupHSMach.HSM.cutl HZ 2 n2q_49).
Local Strategy expand [n2r_51].
Definition n2st_51 : acs := StartupHSMach.HSM.hole_st n2r_51 n2st_49.
Local Strategy expand [n2st_51].
Definition n2q_51 : plan := StartupHSMach.HSM.rest 2 n2q_49.
Local Strategy expand [n2q_51].
Lemma n2pc51 : n2r_51 = CErr 4 (PHandoff HZ) n2st_51.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_51)). Qed.
Lemma n2ln51 : StartupHSMach.HSM.lin 2 n2q_49 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e51 : CK 2950 n2st_49 n2q_49 = CK 2948 n2st_51 n2q_51.
Proof. pose proof n2pc51 as H0. unfold n2r_51 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2948 2950 None n2st_49 n2q_49 n2st_51 hz2 n2ln51 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_49) with n2q_51 in H. exact H. Qed.
Definition n2r_53 : cres := CK 2948 n2st_51 (StartupHSMach.HSM.cutl HZ 2 n2q_51).
Local Strategy expand [n2r_53].
Definition n2st_53 : acs := StartupHSMach.HSM.hole_st n2r_53 n2st_51.
Local Strategy expand [n2st_53].
Definition n2q_53 : plan := StartupHSMach.HSM.rest 2 n2q_51.
Local Strategy expand [n2q_53].
Lemma n2pc53 : n2r_53 = CErr 4 (PHandoff HZ) n2st_53.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_53)). Qed.
Lemma n2ln53 : StartupHSMach.HSM.lin 2 n2q_51 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e53 : CK 2948 n2st_51 n2q_51 = CK 2946 n2st_53 n2q_53.
Proof. pose proof n2pc53 as H0. unfold n2r_53 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2946 2948 None n2st_51 n2q_51 n2st_53 hz2 n2ln53 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_51) with n2q_53 in H. exact H. Qed.
Definition n2r_55 : cres := CK 2946 n2st_53 (StartupHSMach.HSM.cutl HZ 2 n2q_53).
Local Strategy expand [n2r_55].
Definition n2st_55 : acs := StartupHSMach.HSM.hole_st n2r_55 n2st_53.
Local Strategy expand [n2st_55].
Definition n2q_55 : plan := StartupHSMach.HSM.rest 2 n2q_53.
Local Strategy expand [n2q_55].
Lemma n2pc55 : n2r_55 = CErr 4 (PHandoff HZ) n2st_55.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_55)). Qed.
Lemma n2ln55 : StartupHSMach.HSM.lin 2 n2q_53 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e55 : CK 2946 n2st_53 n2q_53 = CK 2944 n2st_55 n2q_55.
Proof. pose proof n2pc55 as H0. unfold n2r_55 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2944 2946 None n2st_53 n2q_53 n2st_55 hz2 n2ln55 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_53) with n2q_55 in H. exact H. Qed.
Definition n2r_57 : cres := CK 2944 n2st_55 (StartupHSMach.HSM.cutl HZ 2 n2q_55).
Local Strategy expand [n2r_57].
Definition n2st_57 : acs := StartupHSMach.HSM.hole_st n2r_57 n2st_55.
Local Strategy expand [n2st_57].
Definition n2q_57 : plan := StartupHSMach.HSM.rest 2 n2q_55.
Local Strategy expand [n2q_57].
Lemma n2pc57 : n2r_57 = CErr 4 (PHandoff HZ) n2st_57.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_57)). Qed.
Lemma n2ln57 : StartupHSMach.HSM.lin 2 n2q_55 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e57 : CK 2944 n2st_55 n2q_55 = CK 2942 n2st_57 n2q_57.
Proof. pose proof n2pc57 as H0. unfold n2r_57 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2942 2944 None n2st_55 n2q_55 n2st_57 hz2 n2ln57 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_55) with n2q_57 in H. exact H. Qed.
Definition n2r_59 : cres := CK 2942 n2st_57 (StartupHSMach.HSM.cutl HZ 2 n2q_57).
Local Strategy expand [n2r_59].
Definition n2st_59 : acs := StartupHSMach.HSM.hole_st n2r_59 n2st_57.
Local Strategy expand [n2st_59].
Definition n2q_59 : plan := StartupHSMach.HSM.rest 2 n2q_57.
Local Strategy expand [n2q_59].
Lemma n2pc59 : n2r_59 = CErr 4 (PHandoff HZ) n2st_59.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_59)). Qed.
Lemma n2ln59 : StartupHSMach.HSM.lin 2 n2q_57 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e59 : CK 2942 n2st_57 n2q_57 = CK 2940 n2st_59 n2q_59.
Proof. pose proof n2pc59 as H0. unfold n2r_59 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2940 2942 None n2st_57 n2q_57 n2st_59 hz2 n2ln59 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_57) with n2q_59 in H. exact H. Qed.
Definition n2r_61 : cres := CK 2940 n2st_59 (StartupHSMach.HSM.cutl HZ 2 n2q_59).
Local Strategy expand [n2r_61].
Definition n2st_61 : acs := StartupHSMach.HSM.hole_st n2r_61 n2st_59.
Local Strategy expand [n2st_61].
Definition n2q_61 : plan := StartupHSMach.HSM.rest 2 n2q_59.
Local Strategy expand [n2q_61].
Lemma n2pc61 : n2r_61 = CErr 4 (PHandoff HZ) n2st_61.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_61)). Qed.
Lemma n2ln61 : StartupHSMach.HSM.lin 2 n2q_59 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e61 : CK 2940 n2st_59 n2q_59 = CK 2938 n2st_61 n2q_61.
Proof. pose proof n2pc61 as H0. unfold n2r_61 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2938 2940 None n2st_59 n2q_59 n2st_61 hz2 n2ln61 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_59) with n2q_61 in H. exact H. Qed.
Definition n2r_63 : cres := CK 2938 n2st_61 (StartupHSMach.HSM.cutl HZ 2 n2q_61).
Local Strategy expand [n2r_63].
Definition n2st_63 : acs := StartupHSMach.HSM.hole_st n2r_63 n2st_61.
Local Strategy expand [n2st_63].
Definition n2q_63 : plan := StartupHSMach.HSM.rest 2 n2q_61.
Local Strategy expand [n2q_63].
Lemma n2pc63 : n2r_63 = CErr 4 (PHandoff HZ) n2st_63.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_63)). Qed.
Lemma n2ln63 : StartupHSMach.HSM.lin 2 n2q_61 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e63 : CK 2938 n2st_61 n2q_61 = CK 2936 n2st_63 n2q_63.
Proof. pose proof n2pc63 as H0. unfold n2r_63 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2936 2938 None n2st_61 n2q_61 n2st_63 hz2 n2ln63 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_61) with n2q_63 in H. exact H. Qed.
Definition n2r_65 : cres := CK 2936 n2st_63 (StartupHSMach.HSM.cutl HZ 2 n2q_63).
Local Strategy expand [n2r_65].
Definition n2st_65 : acs := StartupHSMach.HSM.hole_st n2r_65 n2st_63.
Local Strategy expand [n2st_65].
Definition n2q_65 : plan := StartupHSMach.HSM.rest 2 n2q_63.
Local Strategy expand [n2q_65].
Lemma n2pc65 : n2r_65 = CErr 4 (PHandoff HZ) n2st_65.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_65)). Qed.
Lemma n2ln65 : StartupHSMach.HSM.lin 2 n2q_63 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e65 : CK 2936 n2st_63 n2q_63 = CK 2934 n2st_65 n2q_65.
Proof. pose proof n2pc65 as H0. unfold n2r_65 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2934 2936 None n2st_63 n2q_63 n2st_65 hz2 n2ln65 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_63) with n2q_65 in H. exact H. Qed.
Definition n2r_67 : cres := CK 2934 n2st_65 (StartupHSMach.HSM.cutl HZ 2 n2q_65).
Local Strategy expand [n2r_67].
Definition n2st_67 : acs := StartupHSMach.HSM.hole_st n2r_67 n2st_65.
Local Strategy expand [n2st_67].
Definition n2q_67 : plan := StartupHSMach.HSM.rest 2 n2q_65.
Local Strategy expand [n2q_67].
Lemma n2pc67 : n2r_67 = CErr 4 (PHandoff HZ) n2st_67.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_67)). Qed.
Lemma n2ln67 : StartupHSMach.HSM.lin 2 n2q_65 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e67 : CK 2934 n2st_65 n2q_65 = CK 2932 n2st_67 n2q_67.
Proof. pose proof n2pc67 as H0. unfold n2r_67 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2932 2934 None n2st_65 n2q_65 n2st_67 hz2 n2ln67 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_65) with n2q_67 in H. exact H. Qed.
Definition n2r_69 : cres := CK 2932 n2st_67 (StartupHSMach.HSM.cutl HZ 2 n2q_67).
Local Strategy expand [n2r_69].
Definition n2st_69 : acs := StartupHSMach.HSM.hole_st n2r_69 n2st_67.
Local Strategy expand [n2st_69].
Definition n2q_69 : plan := StartupHSMach.HSM.rest 2 n2q_67.
Local Strategy expand [n2q_69].
Lemma n2pc69 : n2r_69 = CErr 4 (PHandoff HZ) n2st_69.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_69)). Qed.
Lemma n2ln69 : StartupHSMach.HSM.lin 2 n2q_67 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e69 : CK 2932 n2st_67 n2q_67 = CK 2930 n2st_69 n2q_69.
Proof. pose proof n2pc69 as H0. unfold n2r_69 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2930 2932 None n2st_67 n2q_67 n2st_69 hz2 n2ln69 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_67) with n2q_69 in H. exact H. Qed.
Definition n2r_71 : cres := CK 2930 n2st_69 (StartupHSMach.HSM.cutl HZ 2 n2q_69).
Local Strategy expand [n2r_71].
Definition n2st_71 : acs := StartupHSMach.HSM.hole_st n2r_71 n2st_69.
Local Strategy expand [n2st_71].
Definition n2q_71 : plan := StartupHSMach.HSM.rest 2 n2q_69.
Local Strategy expand [n2q_71].
Lemma n2pc71 : n2r_71 = CErr 4 (PHandoff HZ) n2st_71.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_71)). Qed.
Lemma n2ln71 : StartupHSMach.HSM.lin 2 n2q_69 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e71 : CK 2930 n2st_69 n2q_69 = CK 2928 n2st_71 n2q_71.
Proof. pose proof n2pc71 as H0. unfold n2r_71 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2928 2930 None n2st_69 n2q_69 n2st_71 hz2 n2ln71 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_69) with n2q_71 in H. exact H. Qed.
Definition n2r_73 : cres := CK 2928 n2st_71 (StartupHSMach.HSM.cutl HZ 2 n2q_71).
Local Strategy expand [n2r_73].
Definition n2st_73 : acs := StartupHSMach.HSM.hole_st n2r_73 n2st_71.
Local Strategy expand [n2st_73].
Definition n2q_73 : plan := StartupHSMach.HSM.rest 2 n2q_71.
Local Strategy expand [n2q_73].
Lemma n2pc73 : n2r_73 = CErr 4 (PHandoff HZ) n2st_73.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_73)). Qed.
Lemma n2ln73 : StartupHSMach.HSM.lin 2 n2q_71 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e73 : CK 2928 n2st_71 n2q_71 = CK 2926 n2st_73 n2q_73.
Proof. pose proof n2pc73 as H0. unfold n2r_73 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2926 2928 None n2st_71 n2q_71 n2st_73 hz2 n2ln73 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_71) with n2q_73 in H. exact H. Qed.
Definition n2r_75 : cres := CK 2926 n2st_73 (StartupHSMach.HSM.cutl HZ 2 n2q_73).
Local Strategy expand [n2r_75].
Definition n2st_75 : acs := StartupHSMach.HSM.hole_st n2r_75 n2st_73.
Local Strategy expand [n2st_75].
Definition n2q_75 : plan := StartupHSMach.HSM.rest 2 n2q_73.
Local Strategy expand [n2q_75].
Lemma n2pc75 : n2r_75 = CErr 4 (PHandoff HZ) n2st_75.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_75)). Qed.
Lemma n2ln75 : StartupHSMach.HSM.lin 2 n2q_73 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e75 : CK 2926 n2st_73 n2q_73 = CK 2924 n2st_75 n2q_75.
Proof. pose proof n2pc75 as H0. unfold n2r_75 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2924 2926 None n2st_73 n2q_73 n2st_75 hz2 n2ln75 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_73) with n2q_75 in H. exact H. Qed.
Definition n2r_77 : cres := CK 2924 n2st_75 (StartupHSMach.HSM.cutl HZ 2 n2q_75).
Local Strategy expand [n2r_77].
Definition n2st_77 : acs := StartupHSMach.HSM.hole_st n2r_77 n2st_75.
Local Strategy expand [n2st_77].
Definition n2q_77 : plan := StartupHSMach.HSM.rest 2 n2q_75.
Local Strategy expand [n2q_77].
Lemma n2pc77 : n2r_77 = CErr 4 (PHandoff HZ) n2st_77.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_77)). Qed.
Lemma n2ln77 : StartupHSMach.HSM.lin 2 n2q_75 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e77 : CK 2924 n2st_75 n2q_75 = CK 2922 n2st_77 n2q_77.
Proof. pose proof n2pc77 as H0. unfold n2r_77 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2922 2924 None n2st_75 n2q_75 n2st_77 hz2 n2ln77 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_75) with n2q_77 in H. exact H. Qed.
Definition n2r_79 : cres := CK 2922 n2st_77 (StartupHSMach.HSM.cutl HZ 2 n2q_77).
Local Strategy expand [n2r_79].
Definition n2st_79 : acs := StartupHSMach.HSM.hole_st n2r_79 n2st_77.
Local Strategy expand [n2st_79].
Definition n2q_79 : plan := StartupHSMach.HSM.rest 2 n2q_77.
Local Strategy expand [n2q_79].
Lemma n2pc79 : n2r_79 = CErr 4 (PHandoff HZ) n2st_79.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_79)). Qed.
Lemma n2ln79 : StartupHSMach.HSM.lin 2 n2q_77 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e79 : CK 2922 n2st_77 n2q_77 = CK 2920 n2st_79 n2q_79.
Proof. pose proof n2pc79 as H0. unfold n2r_79 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2920 2922 None n2st_77 n2q_77 n2st_79 hz2 n2ln79 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_77) with n2q_79 in H. exact H. Qed.
Definition n2r_81 : cres := CK 2920 n2st_79 (StartupHSMach.HSM.cutl HZ 2 n2q_79).
Local Strategy expand [n2r_81].
Definition n2st_81 : acs := StartupHSMach.HSM.hole_st n2r_81 n2st_79.
Local Strategy expand [n2st_81].
Definition n2q_81 : plan := StartupHSMach.HSM.rest 2 n2q_79.
Local Strategy expand [n2q_81].
Lemma n2pc81 : n2r_81 = CErr 4 (PHandoff HZ) n2st_81.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_81)). Qed.
Lemma n2ln81 : StartupHSMach.HSM.lin 2 n2q_79 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e81 : CK 2920 n2st_79 n2q_79 = CK 2918 n2st_81 n2q_81.
Proof. pose proof n2pc81 as H0. unfold n2r_81 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2918 2920 None n2st_79 n2q_79 n2st_81 hz2 n2ln81 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_79) with n2q_81 in H. exact H. Qed.
Definition n2r_83 : cres := CK 2918 n2st_81 (StartupHSMach.HSM.cutl HZ 2 n2q_81).
Local Strategy expand [n2r_83].
Definition n2st_83 : acs := StartupHSMach.HSM.hole_st n2r_83 n2st_81.
Local Strategy expand [n2st_83].
Definition n2q_83 : plan := StartupHSMach.HSM.rest 2 n2q_81.
Local Strategy expand [n2q_83].
Lemma n2pc83 : n2r_83 = CErr 4 (PHandoff HZ) n2st_83.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_83)). Qed.
Lemma n2ln83 : StartupHSMach.HSM.lin 2 n2q_81 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e83 : CK 2918 n2st_81 n2q_81 = CK 2916 n2st_83 n2q_83.
Proof. pose proof n2pc83 as H0. unfold n2r_83 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2916 2918 None n2st_81 n2q_81 n2st_83 hz2 n2ln83 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_81) with n2q_83 in H. exact H. Qed.
Definition n2r_85 : cres := CK 2916 n2st_83 (StartupHSMach.HSM.cutl HZ 2 n2q_83).
Local Strategy expand [n2r_85].
Definition n2st_85 : acs := StartupHSMach.HSM.hole_st n2r_85 n2st_83.
Local Strategy expand [n2st_85].
Definition n2q_85 : plan := StartupHSMach.HSM.rest 2 n2q_83.
Local Strategy expand [n2q_85].
Lemma n2pc85 : n2r_85 = CErr 4 (PHandoff HZ) n2st_85.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_85)). Qed.
Lemma n2ln85 : StartupHSMach.HSM.lin 2 n2q_83 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e85 : CK 2916 n2st_83 n2q_83 = CK 2914 n2st_85 n2q_85.
Proof. pose proof n2pc85 as H0. unfold n2r_85 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2914 2916 None n2st_83 n2q_83 n2st_85 hz2 n2ln85 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_83) with n2q_85 in H. exact H. Qed.
Definition n2r_87 : cres := CK 2914 n2st_85 (StartupHSMach.HSM.cutl HZ 2 n2q_85).
Local Strategy expand [n2r_87].
Definition n2st_87 : acs := StartupHSMach.HSM.hole_st n2r_87 n2st_85.
Local Strategy expand [n2st_87].
Definition n2q_87 : plan := StartupHSMach.HSM.rest 2 n2q_85.
Local Strategy expand [n2q_87].
Lemma n2pc87 : n2r_87 = CErr 4 (PHandoff HZ) n2st_87.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_87)). Qed.
Lemma n2ln87 : StartupHSMach.HSM.lin 2 n2q_85 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e87 : CK 2914 n2st_85 n2q_85 = CK 2912 n2st_87 n2q_87.
Proof. pose proof n2pc87 as H0. unfold n2r_87 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2912 2914 None n2st_85 n2q_85 n2st_87 hz2 n2ln87 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_85) with n2q_87 in H. exact H. Qed.
Definition n2r_89 : cres := CK 2912 n2st_87 (StartupHSMach.HSM.cutl HZ 2 n2q_87).
Local Strategy expand [n2r_89].
Definition n2st_89 : acs := StartupHSMach.HSM.hole_st n2r_89 n2st_87.
Local Strategy expand [n2st_89].
Definition n2q_89 : plan := StartupHSMach.HSM.rest 2 n2q_87.
Local Strategy expand [n2q_89].
Lemma n2pc89 : n2r_89 = CErr 4 (PHandoff HZ) n2st_89.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_89)). Qed.
Lemma n2ln89 : StartupHSMach.HSM.lin 2 n2q_87 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e89 : CK 2912 n2st_87 n2q_87 = CK 2910 n2st_89 n2q_89.
Proof. pose proof n2pc89 as H0. unfold n2r_89 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2910 2912 None n2st_87 n2q_87 n2st_89 hz2 n2ln89 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_87) with n2q_89 in H. exact H. Qed.
Definition n2r_91 : cres := CK 2910 n2st_89 (StartupHSMach.HSM.cutl HZ 2 n2q_89).
Local Strategy expand [n2r_91].
Definition n2st_91 : acs := StartupHSMach.HSM.hole_st n2r_91 n2st_89.
Local Strategy expand [n2st_91].
Definition n2q_91 : plan := StartupHSMach.HSM.rest 2 n2q_89.
Local Strategy expand [n2q_91].
Lemma n2pc91 : n2r_91 = CErr 4 (PHandoff HZ) n2st_91.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_91)). Qed.
Lemma n2ln91 : StartupHSMach.HSM.lin 2 n2q_89 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e91 : CK 2910 n2st_89 n2q_89 = CK 2908 n2st_91 n2q_91.
Proof. pose proof n2pc91 as H0. unfold n2r_91 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2908 2910 None n2st_89 n2q_89 n2st_91 hz2 n2ln91 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_89) with n2q_91 in H. exact H. Qed.
Definition n2r_93 : cres := CK 2908 n2st_91 (StartupHSMach.HSM.cutl HZ 2 n2q_91).
Local Strategy expand [n2r_93].
Definition n2st_93 : acs := StartupHSMach.HSM.hole_st n2r_93 n2st_91.
Local Strategy expand [n2st_93].
Definition n2q_93 : plan := StartupHSMach.HSM.rest 2 n2q_91.
Local Strategy expand [n2q_93].
Lemma n2pc93 : n2r_93 = CErr 4 (PHandoff HZ) n2st_93.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_93)). Qed.
Lemma n2ln93 : StartupHSMach.HSM.lin 2 n2q_91 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e93 : CK 2908 n2st_91 n2q_91 = CK 2906 n2st_93 n2q_93.
Proof. pose proof n2pc93 as H0. unfold n2r_93 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2906 2908 None n2st_91 n2q_91 n2st_93 hz2 n2ln93 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_91) with n2q_93 in H. exact H. Qed.
Definition n2r_95 : cres := CK 2906 n2st_93 (StartupHSMach.HSM.cutl HZ 2 n2q_93).
Local Strategy expand [n2r_95].
Definition n2st_95 : acs := StartupHSMach.HSM.hole_st n2r_95 n2st_93.
Local Strategy expand [n2st_95].
Definition n2q_95 : plan := StartupHSMach.HSM.rest 2 n2q_93.
Local Strategy expand [n2q_95].
Lemma n2pc95 : n2r_95 = CErr 4 (PHandoff HZ) n2st_95.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_95)). Qed.
Lemma n2ln95 : StartupHSMach.HSM.lin 2 n2q_93 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e95 : CK 2906 n2st_93 n2q_93 = CK 2904 n2st_95 n2q_95.
Proof. pose proof n2pc95 as H0. unfold n2r_95 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2904 2906 None n2st_93 n2q_93 n2st_95 hz2 n2ln95 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_93) with n2q_95 in H. exact H. Qed.
Definition n2r_97 : cres := CK 2904 n2st_95 (StartupHSMach.HSM.cutl HZ 2 n2q_95).
Local Strategy expand [n2r_97].
Definition n2st_97 : acs := StartupHSMach.HSM.hole_st n2r_97 n2st_95.
Local Strategy expand [n2st_97].
Definition n2q_97 : plan := StartupHSMach.HSM.rest 2 n2q_95.
Local Strategy expand [n2q_97].
Lemma n2pc97 : n2r_97 = CErr 4 (PHandoff HZ) n2st_97.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_97)). Qed.
Lemma n2ln97 : StartupHSMach.HSM.lin 2 n2q_95 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e97 : CK 2904 n2st_95 n2q_95 = CK 2902 n2st_97 n2q_97.
Proof. pose proof n2pc97 as H0. unfold n2r_97 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2902 2904 None n2st_95 n2q_95 n2st_97 hz2 n2ln97 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_95) with n2q_97 in H. exact H. Qed.
Definition n2r_99 : cres := CK 2902 n2st_97 (StartupHSMach.HSM.cutl HZ 2 n2q_97).
Local Strategy expand [n2r_99].
Definition n2st_99 : acs := StartupHSMach.HSM.hole_st n2r_99 n2st_97.
Local Strategy expand [n2st_99].
Definition n2q_99 : plan := StartupHSMach.HSM.rest 2 n2q_97.
Local Strategy expand [n2q_99].
Lemma n2pc99 : n2r_99 = CErr 4 (PHandoff HZ) n2st_99.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_99)). Qed.
Lemma n2ln99 : StartupHSMach.HSM.lin 2 n2q_97 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e99 : CK 2902 n2st_97 n2q_97 = CK 2900 n2st_99 n2q_99.
Proof. pose proof n2pc99 as H0. unfold n2r_99 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2900 2902 None n2st_97 n2q_97 n2st_99 hz2 n2ln99 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_97) with n2q_99 in H. exact H. Qed.
Definition n2r_101 : cres := CK 2900 n2st_99 (StartupHSMach.HSM.cutl HZ 2 n2q_99).
Local Strategy expand [n2r_101].
Definition n2st_101 : acs := StartupHSMach.HSM.hole_st n2r_101 n2st_99.
Local Strategy expand [n2st_101].
Definition n2q_101 : plan := StartupHSMach.HSM.rest 2 n2q_99.
Local Strategy expand [n2q_101].
Lemma n2pc101 : n2r_101 = CErr 4 (PHandoff HZ) n2st_101.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_101)). Qed.
Lemma n2ln101 : StartupHSMach.HSM.lin 2 n2q_99 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e101 : CK 2900 n2st_99 n2q_99 = CK 2898 n2st_101 n2q_101.
Proof. pose proof n2pc101 as H0. unfold n2r_101 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2898 2900 None n2st_99 n2q_99 n2st_101 hz2 n2ln101 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_99) with n2q_101 in H. exact H. Qed.
Definition n2r_103 : cres := CK 2898 n2st_101 (StartupHSMach.HSM.cutl HZ 2 n2q_101).
Local Strategy expand [n2r_103].
Definition n2st_103 : acs := StartupHSMach.HSM.hole_st n2r_103 n2st_101.
Local Strategy expand [n2st_103].
Definition n2q_103 : plan := StartupHSMach.HSM.rest 2 n2q_101.
Local Strategy expand [n2q_103].
Lemma n2pc103 : n2r_103 = CErr 4 (PHandoff HZ) n2st_103.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_103)). Qed.
Lemma n2ln103 : StartupHSMach.HSM.lin 2 n2q_101 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e103 : CK 2898 n2st_101 n2q_101 = CK 2896 n2st_103 n2q_103.
Proof. pose proof n2pc103 as H0. unfold n2r_103 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2896 2898 None n2st_101 n2q_101 n2st_103 hz2 n2ln103 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_101) with n2q_103 in H. exact H. Qed.
Definition n2r_105 : cres := CK 2896 n2st_103 (StartupHSMach.HSM.cutl HZ 2 n2q_103).
Local Strategy expand [n2r_105].
Definition n2st_105 : acs := StartupHSMach.HSM.hole_st n2r_105 n2st_103.
Local Strategy expand [n2st_105].
Definition n2q_105 : plan := StartupHSMach.HSM.rest 2 n2q_103.
Local Strategy expand [n2q_105].
Lemma n2pc105 : n2r_105 = CErr 4 (PHandoff HZ) n2st_105.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_105)). Qed.
Lemma n2ln105 : StartupHSMach.HSM.lin 2 n2q_103 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e105 : CK 2896 n2st_103 n2q_103 = CK 2894 n2st_105 n2q_105.
Proof. pose proof n2pc105 as H0. unfold n2r_105 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2894 2896 None n2st_103 n2q_103 n2st_105 hz2 n2ln105 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_103) with n2q_105 in H. exact H. Qed.
Definition n2r_107 : cres := CK 2894 n2st_105 (StartupHSMach.HSM.cutl HZ 2 n2q_105).
Local Strategy expand [n2r_107].
Definition n2st_107 : acs := StartupHSMach.HSM.hole_st n2r_107 n2st_105.
Local Strategy expand [n2st_107].
Definition n2q_107 : plan := StartupHSMach.HSM.rest 2 n2q_105.
Local Strategy expand [n2q_107].
Lemma n2pc107 : n2r_107 = CErr 4 (PHandoff HZ) n2st_107.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_107)). Qed.
Lemma n2ln107 : StartupHSMach.HSM.lin 2 n2q_105 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e107 : CK 2894 n2st_105 n2q_105 = CK 2892 n2st_107 n2q_107.
Proof. pose proof n2pc107 as H0. unfold n2r_107 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2892 2894 None n2st_105 n2q_105 n2st_107 hz2 n2ln107 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_105) with n2q_107 in H. exact H. Qed.
Definition n2r_109 : cres := CK 2892 n2st_107 (StartupHSMach.HSM.cutl HZ 2 n2q_107).
Local Strategy expand [n2r_109].
Definition n2st_109 : acs := StartupHSMach.HSM.hole_st n2r_109 n2st_107.
Local Strategy expand [n2st_109].
Definition n2q_109 : plan := StartupHSMach.HSM.rest 2 n2q_107.
Local Strategy expand [n2q_109].
Lemma n2pc109 : n2r_109 = CErr 4 (PHandoff HZ) n2st_109.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_109)). Qed.
Lemma n2ln109 : StartupHSMach.HSM.lin 2 n2q_107 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e109 : CK 2892 n2st_107 n2q_107 = CK 2890 n2st_109 n2q_109.
Proof. pose proof n2pc109 as H0. unfold n2r_109 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2890 2892 None n2st_107 n2q_107 n2st_109 hz2 n2ln109 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_107) with n2q_109 in H. exact H. Qed.
Definition n2r_111 : cres := CK 2890 n2st_109 (StartupHSMach.HSM.cutl HZ 2 n2q_109).
Local Strategy expand [n2r_111].
Definition n2st_111 : acs := StartupHSMach.HSM.hole_st n2r_111 n2st_109.
Local Strategy expand [n2st_111].
Definition n2q_111 : plan := StartupHSMach.HSM.rest 2 n2q_109.
Local Strategy expand [n2q_111].
Lemma n2pc111 : n2r_111 = CErr 4 (PHandoff HZ) n2st_111.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_111)). Qed.
Lemma n2ln111 : StartupHSMach.HSM.lin 2 n2q_109 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e111 : CK 2890 n2st_109 n2q_109 = CK 2888 n2st_111 n2q_111.
Proof. pose proof n2pc111 as H0. unfold n2r_111 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2888 2890 None n2st_109 n2q_109 n2st_111 hz2 n2ln111 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_109) with n2q_111 in H. exact H. Qed.
Definition n2r_113 : cres := CK 2888 n2st_111 (StartupHSMach.HSM.cutl HZ 2 n2q_111).
Local Strategy expand [n2r_113].
Definition n2st_113 : acs := StartupHSMach.HSM.hole_st n2r_113 n2st_111.
Local Strategy expand [n2st_113].
Definition n2q_113 : plan := StartupHSMach.HSM.rest 2 n2q_111.
Local Strategy expand [n2q_113].
Lemma n2pc113 : n2r_113 = CErr 4 (PHandoff HZ) n2st_113.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_113)). Qed.
Lemma n2ln113 : StartupHSMach.HSM.lin 2 n2q_111 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e113 : CK 2888 n2st_111 n2q_111 = CK 2886 n2st_113 n2q_113.
Proof. pose proof n2pc113 as H0. unfold n2r_113 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2886 2888 None n2st_111 n2q_111 n2st_113 hz2 n2ln113 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_111) with n2q_113 in H. exact H. Qed.
Definition n2r_115 : cres := CK 2886 n2st_113 (StartupHSMach.HSM.cutl HZ 2 n2q_113).
Local Strategy expand [n2r_115].
Definition n2st_115 : acs := StartupHSMach.HSM.hole_st n2r_115 n2st_113.
Local Strategy expand [n2st_115].
Definition n2q_115 : plan := StartupHSMach.HSM.rest 2 n2q_113.
Local Strategy expand [n2q_115].
Lemma n2pc115 : n2r_115 = CErr 4 (PHandoff HZ) n2st_115.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_115)). Qed.
Lemma n2ln115 : StartupHSMach.HSM.lin 2 n2q_113 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e115 : CK 2886 n2st_113 n2q_113 = CK 2884 n2st_115 n2q_115.
Proof. pose proof n2pc115 as H0. unfold n2r_115 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2884 2886 None n2st_113 n2q_113 n2st_115 hz2 n2ln115 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_113) with n2q_115 in H. exact H. Qed.
Definition n2r_117 : cres := CK 2884 n2st_115 (StartupHSMach.HSM.cutl HZ 2 n2q_115).
Local Strategy expand [n2r_117].
Definition n2st_117 : acs := StartupHSMach.HSM.hole_st n2r_117 n2st_115.
Local Strategy expand [n2st_117].
Definition n2q_117 : plan := StartupHSMach.HSM.rest 2 n2q_115.
Local Strategy expand [n2q_117].
Lemma n2pc117 : n2r_117 = CErr 4 (PHandoff HZ) n2st_117.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_117)). Qed.
Lemma n2ln117 : StartupHSMach.HSM.lin 2 n2q_115 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e117 : CK 2884 n2st_115 n2q_115 = CK 2882 n2st_117 n2q_117.
Proof. pose proof n2pc117 as H0. unfold n2r_117 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2882 2884 None n2st_115 n2q_115 n2st_117 hz2 n2ln117 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_115) with n2q_117 in H. exact H. Qed.
Definition n2r_119 : cres := CK 2882 n2st_117 (StartupHSMach.HSM.cutl HZ 2 n2q_117).
Local Strategy expand [n2r_119].
Definition n2st_119 : acs := StartupHSMach.HSM.hole_st n2r_119 n2st_117.
Local Strategy expand [n2st_119].
Definition n2q_119 : plan := StartupHSMach.HSM.rest 2 n2q_117.
Local Strategy expand [n2q_119].
Lemma n2pc119 : n2r_119 = CErr 4 (PHandoff HZ) n2st_119.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_119)). Qed.
Lemma n2ln119 : StartupHSMach.HSM.lin 2 n2q_117 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e119 : CK 2882 n2st_117 n2q_117 = CK 2880 n2st_119 n2q_119.
Proof. pose proof n2pc119 as H0. unfold n2r_119 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2880 2882 None n2st_117 n2q_117 n2st_119 hz2 n2ln119 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_117) with n2q_119 in H. exact H. Qed.
Definition n2r_121 : cres := CK 2880 n2st_119 (StartupHSMach.HSM.cutl HZ 2 n2q_119).
Local Strategy expand [n2r_121].
Definition n2st_121 : acs := StartupHSMach.HSM.hole_st n2r_121 n2st_119.
Local Strategy expand [n2st_121].
Definition n2q_121 : plan := StartupHSMach.HSM.rest 2 n2q_119.
Local Strategy expand [n2q_121].
Lemma n2pc121 : n2r_121 = CErr 4 (PHandoff HZ) n2st_121.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_121)). Qed.
Lemma n2ln121 : StartupHSMach.HSM.lin 2 n2q_119 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e121 : CK 2880 n2st_119 n2q_119 = CK 2878 n2st_121 n2q_121.
Proof. pose proof n2pc121 as H0. unfold n2r_121 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2878 2880 None n2st_119 n2q_119 n2st_121 hz2 n2ln121 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_119) with n2q_121 in H. exact H. Qed.
Definition n2r_123 : cres := CK 2878 n2st_121 (StartupHSMach.HSM.cutl HZ 2 n2q_121).
Local Strategy expand [n2r_123].
Definition n2st_123 : acs := StartupHSMach.HSM.hole_st n2r_123 n2st_121.
Local Strategy expand [n2st_123].
Definition n2q_123 : plan := StartupHSMach.HSM.rest 2 n2q_121.
Local Strategy expand [n2q_123].
Lemma n2pc123 : n2r_123 = CErr 4 (PHandoff HZ) n2st_123.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_123)). Qed.
Lemma n2ln123 : StartupHSMach.HSM.lin 2 n2q_121 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e123 : CK 2878 n2st_121 n2q_121 = CK 2876 n2st_123 n2q_123.
Proof. pose proof n2pc123 as H0. unfold n2r_123 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2876 2878 None n2st_121 n2q_121 n2st_123 hz2 n2ln123 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_121) with n2q_123 in H. exact H. Qed.
Definition n2r_125 : cres := CK 2876 n2st_123 (StartupHSMach.HSM.cutl HZ 2 n2q_123).
Local Strategy expand [n2r_125].
Definition n2st_125 : acs := StartupHSMach.HSM.hole_st n2r_125 n2st_123.
Local Strategy expand [n2st_125].
Definition n2q_125 : plan := StartupHSMach.HSM.rest 2 n2q_123.
Local Strategy expand [n2q_125].
Lemma n2pc125 : n2r_125 = CErr 4 (PHandoff HZ) n2st_125.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_125)). Qed.
Lemma n2ln125 : StartupHSMach.HSM.lin 2 n2q_123 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e125 : CK 2876 n2st_123 n2q_123 = CK 2874 n2st_125 n2q_125.
Proof. pose proof n2pc125 as H0. unfold n2r_125 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2874 2876 None n2st_123 n2q_123 n2st_125 hz2 n2ln125 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_123) with n2q_125 in H. exact H. Qed.
Definition n2r_127 : cres := CK 2874 n2st_125 (StartupHSMach.HSM.cutl HZ 2 n2q_125).
Local Strategy expand [n2r_127].
Definition n2st_127 : acs := StartupHSMach.HSM.hole_st n2r_127 n2st_125.
Local Strategy expand [n2st_127].
Definition n2q_127 : plan := StartupHSMach.HSM.rest 2 n2q_125.
Local Strategy expand [n2q_127].
Lemma n2pc127 : n2r_127 = CErr 4 (PHandoff HZ) n2st_127.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_127)). Qed.
Lemma n2ln127 : StartupHSMach.HSM.lin 2 n2q_125 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e127 : CK 2874 n2st_125 n2q_125 = CK 2872 n2st_127 n2q_127.
Proof. pose proof n2pc127 as H0. unfold n2r_127 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2872 2874 None n2st_125 n2q_125 n2st_127 hz2 n2ln127 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_125) with n2q_127 in H. exact H. Qed.
Definition n2r_129 : cres := CK 2872 n2st_127 (StartupHSMach.HSM.cutl HZ 2 n2q_127).
Local Strategy expand [n2r_129].
Definition n2st_129 : acs := StartupHSMach.HSM.hole_st n2r_129 n2st_127.
Local Strategy expand [n2st_129].
Definition n2q_129 : plan := StartupHSMach.HSM.rest 2 n2q_127.
Local Strategy expand [n2q_129].
Lemma n2pc129 : n2r_129 = CErr 4 (PHandoff HZ) n2st_129.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_129)). Qed.
Lemma n2ln129 : StartupHSMach.HSM.lin 2 n2q_127 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e129 : CK 2872 n2st_127 n2q_127 = CK 2870 n2st_129 n2q_129.
Proof. pose proof n2pc129 as H0. unfold n2r_129 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2870 2872 None n2st_127 n2q_127 n2st_129 hz2 n2ln129 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_127) with n2q_129 in H. exact H. Qed.
Definition n2r_131 : cres := CK 2870 n2st_129 (StartupHSMach.HSM.cutl HZ 2 n2q_129).
Local Strategy expand [n2r_131].
Definition n2st_131 : acs := StartupHSMach.HSM.hole_st n2r_131 n2st_129.
Local Strategy expand [n2st_131].
Definition n2q_131 : plan := StartupHSMach.HSM.rest 2 n2q_129.
Local Strategy expand [n2q_131].
Lemma n2pc131 : n2r_131 = CErr 4 (PHandoff HZ) n2st_131.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_131)). Qed.
Lemma n2ln131 : StartupHSMach.HSM.lin 2 n2q_129 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e131 : CK 2870 n2st_129 n2q_129 = CK 2868 n2st_131 n2q_131.
Proof. pose proof n2pc131 as H0. unfold n2r_131 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2868 2870 None n2st_129 n2q_129 n2st_131 hz2 n2ln131 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_129) with n2q_131 in H. exact H. Qed.
Definition n2r_133 : cres := CK 2868 n2st_131 (StartupHSMach.HSM.cutl HZ 2 n2q_131).
Local Strategy expand [n2r_133].
Definition n2st_133 : acs := StartupHSMach.HSM.hole_st n2r_133 n2st_131.
Local Strategy expand [n2st_133].
Definition n2q_133 : plan := StartupHSMach.HSM.rest 2 n2q_131.
Local Strategy expand [n2q_133].
Lemma n2pc133 : n2r_133 = CErr 4 (PHandoff HZ) n2st_133.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_133)). Qed.
Lemma n2ln133 : StartupHSMach.HSM.lin 2 n2q_131 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e133 : CK 2868 n2st_131 n2q_131 = CK 2866 n2st_133 n2q_133.
Proof. pose proof n2pc133 as H0. unfold n2r_133 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2866 2868 None n2st_131 n2q_131 n2st_133 hz2 n2ln133 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_131) with n2q_133 in H. exact H. Qed.
Definition n2r_135 : cres := CK 2866 n2st_133 (StartupHSMach.HSM.cutl HZ 2 n2q_133).
Local Strategy expand [n2r_135].
Definition n2st_135 : acs := StartupHSMach.HSM.hole_st n2r_135 n2st_133.
Local Strategy expand [n2st_135].
Definition n2q_135 : plan := StartupHSMach.HSM.rest 2 n2q_133.
Local Strategy expand [n2q_135].
Lemma n2pc135 : n2r_135 = CErr 4 (PHandoff HZ) n2st_135.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_135)). Qed.
Lemma n2ln135 : StartupHSMach.HSM.lin 2 n2q_133 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e135 : CK 2866 n2st_133 n2q_133 = CK 2864 n2st_135 n2q_135.
Proof. pose proof n2pc135 as H0. unfold n2r_135 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2864 2866 None n2st_133 n2q_133 n2st_135 hz2 n2ln135 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_133) with n2q_135 in H. exact H. Qed.
Definition n2r_137 : cres := CK 2864 n2st_135 (StartupHSMach.HSM.cutl HZ 2 n2q_135).
Local Strategy expand [n2r_137].
Definition n2st_137 : acs := StartupHSMach.HSM.hole_st n2r_137 n2st_135.
Local Strategy expand [n2st_137].
Definition n2q_137 : plan := StartupHSMach.HSM.rest 2 n2q_135.
Local Strategy expand [n2q_137].
Lemma n2pc137 : n2r_137 = CErr 4 (PHandoff HZ) n2st_137.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_137)). Qed.
Lemma n2ln137 : StartupHSMach.HSM.lin 2 n2q_135 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e137 : CK 2864 n2st_135 n2q_135 = CK 2862 n2st_137 n2q_137.
Proof. pose proof n2pc137 as H0. unfold n2r_137 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2862 2864 None n2st_135 n2q_135 n2st_137 hz2 n2ln137 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_135) with n2q_137 in H. exact H. Qed.
Definition n2r_139 : cres := CK 2862 n2st_137 (StartupHSMach.HSM.cutl HZ 2 n2q_137).
Local Strategy expand [n2r_139].
Definition n2st_139 : acs := StartupHSMach.HSM.hole_st n2r_139 n2st_137.
Local Strategy expand [n2st_139].
Definition n2q_139 : plan := StartupHSMach.HSM.rest 2 n2q_137.
Local Strategy expand [n2q_139].
Lemma n2pc139 : n2r_139 = CErr 4 (PHandoff HZ) n2st_139.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_139)). Qed.
Lemma n2ln139 : StartupHSMach.HSM.lin 2 n2q_137 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e139 : CK 2862 n2st_137 n2q_137 = CK 2860 n2st_139 n2q_139.
Proof. pose proof n2pc139 as H0. unfold n2r_139 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 2 2860 2862 None n2st_137 n2q_137 n2st_139 hz2 n2ln139 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_137) with n2q_139 in H. exact H. Qed.
Definition n2r_140 : cres := CK 2860 n2st_139 (StartupHSMach.HSM.cutl HZ 1 n2q_139).
Local Strategy expand [n2r_140].
Definition n2st_140 : acs := StartupHSMach.HSM.hole_st n2r_140 n2st_139.
Local Strategy expand [n2st_140].
Definition n2q_140 : plan := StartupHSMach.HSM.rest 1 n2q_139.
Local Strategy expand [n2q_140].
Lemma n2pc140 : n2r_140 = CErr 4 (PHandoff HZ) n2st_140.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_140)). Qed.
Lemma n2ln140 : StartupHSMach.HSM.lin 1 n2q_139 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e140 : CK 2860 n2st_139 n2q_139 = CK 2859 n2st_140 n2q_140.
Proof. pose proof n2pc140 as H0. unfold n2r_140 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv ASAN 453 LIM (XNSc 453) XE XB HSr 0 BF HZ 1 2859 2860 None n2st_139 n2q_139 n2st_140 hz2 n2ln140 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_139) with n2q_140 in H. exact H. Qed.
Definition n2xz_1 : acs := Eval vm_compute in StartupHSMach.HSM.kn_set_exact n2st_140 [].
Definition n2xk_1_0 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_140) 0 8 (length (kn n2st_140)).
Definition n2xk_1_1 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_140) 1 8 (length (kn n2st_140)).
Definition n2xk_1_2 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_140) 2 8 (length (kn n2st_140)).
Definition n2xk_1_3 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_140) 3 8 (length (kn n2st_140)).
Definition n2xk_1_4 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_140) 4 8 (length (kn n2st_140)).
Definition n2xk_1_5 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_140) 5 8 (length (kn n2st_140)).
Definition n2xk_1_6 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_140) 6 8 (length (kn n2st_140)).
Definition n2xk_1_7 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_140) 7 8 (length (kn n2st_140)).
Definition n2xs_1 : acs := StartupHSMach.HSM.kn_set_exact n2xz_1 (concat [n2xk_1_0; n2xk_1_1; n2xk_1_2; n2xk_1_3; n2xk_1_4; n2xk_1_5; n2xk_1_6; n2xk_1_7]).
Definition n2xq_1 : plan := Eval vm_compute in n2q_140.
Lemma n2xsE_1 : n2st_140 = n2xs_1.
Proof. vm_cast_no_check (@eq_refl acs n2xs_1). Qed.
Lemma n2xqE_1 : n2q_140 = n2xq_1.
Proof. vm_cast_no_check (@eq_refl plan n2xq_1). Qed.
Lemma n2xe_1 : CK 2859 n2st_140 n2q_140 = CK 2859 n2xs_1 n2xq_1.
Proof. exact (f_equal2 (fun s q => CK 2859 s q) n2xsE_1 n2xqE_1). Qed.
Definition n2xz_5 : acs := Eval vm_compute in StartupHSMach.HSM.kn_set_exact n2sb_1 [].
Definition n2xk_5_0 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2sb_1) 0 8 (length (kn n2sb_1)).
Definition n2xk_5_1 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2sb_1) 1 8 (length (kn n2sb_1)).
Definition n2xk_5_2 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2sb_1) 2 8 (length (kn n2sb_1)).
Definition n2xk_5_3 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2sb_1) 3 8 (length (kn n2sb_1)).
Definition n2xk_5_4 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2sb_1) 4 8 (length (kn n2sb_1)).
Definition n2xk_5_5 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2sb_1) 5 8 (length (kn n2sb_1)).
Definition n2xk_5_6 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2sb_1) 6 8 (length (kn n2sb_1)).
Definition n2xk_5_7 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2sb_1) 7 8 (length (kn n2sb_1)).
Definition n2xs_5 : acs := StartupHSMach.HSM.kn_set_exact n2xz_5 (concat [n2xk_5_0; n2xk_5_1; n2xk_5_2; n2xk_5_3; n2xk_5_4; n2xk_5_5; n2xk_5_6; n2xk_5_7]).
Definition n2xq_5 : plan := Eval vm_compute in n2qb_1.
Lemma n2xsE_5 : n2sb_1 = n2xs_5.
Proof. vm_cast_no_check (@eq_refl acs n2xs_5). Qed.
Lemma n2xqE_5 : n2qb_1 = n2xq_5.
Proof. vm_cast_no_check (@eq_refl plan n2xq_5). Qed.
Lemma n2xe_5 : CK 2998 n2sb_1 n2qb_1 = CK 2998 n2xs_5 n2xq_5.
Proof. exact (f_equal2 (fun s q => CK 2998 s q) n2xsE_5 n2xqE_5). Qed.
