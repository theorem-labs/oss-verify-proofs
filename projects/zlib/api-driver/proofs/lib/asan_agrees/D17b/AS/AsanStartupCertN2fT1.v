(* SPDX-License-Identifier: MIT *)
(* Part 1 of 5 of the target-limit twin (LIMIT_T, XNS, the empty extra / block tables) of AsanStartupCertN2f's run on the ASan image for CONFIG_RSEQ = false (stage 2, startup2_plan),
   checked in the kernel piece by piece: every piece state is a plain Definition and every piece lemma is about the
   piece's own constant, so each piece is computed once; the pieces are joined by StartupHSMach.cut_step /
   check_split_*, AsanStartupCertNCm.split_both_c and StartupHSRunCut.rcut_prun_step. A state that the next part
   needs is read back once into a literal, with its equation. The literal table of StartupHSTab2_4.HST2L is forced once. *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AS Require AxSymExec3B.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require Import AsanPlanCore AsanPlan AsanPlanImages AsanNodesWJoin StartupPlan2Asan AsanHoleStates AsanHSChains AsanLimitT.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require AsanStartup StartupHSMach StartupHSTab2_4 StartupHSRunCut AsanStartupCertNCm AsanStartupCertN2k.
Import ListNotations. Import AX2. Import AP. Import AHS.
Open Scope Z_scope.

Local Notation HZ := StartupHSMach.HSM.HZ.
Local Notation ITv := StartupHSTab2_4.HST2L.IT2L.
Local Notation HSr := (AHC.HS2 false).
(* chk's step budget (AsanHoleStates.chk's bfuel, a nat count, not an address), StartupHSMach's named constant *)
Local Notation BF := StartupHSMach.HSM.BFUEL.
Local Notation CK F cs p := (check ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF F None cs p).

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
Proof. pose proof n2pc1 as H0. unfold n2r_1 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2999 3000 None n2st_0 n2q_0 n2st_1 hz2 n2ln1 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_0) with n2q_1 in H. exact H. Qed.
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
Proof. refine (eq_trans (f_equal (fun p => CK 2999 n2st_1 p) n2sq1) _). refine (eq_trans (AsanStartupCertNCm.NCM.split_both_c ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2998 None n2st_1 n2E_1 n2M_1 n2qa_1 n2qb_1 (AsanStartupCertNCm.NCM.lo_of n2er_1) (AsanStartupCertNCm.NCM.hi_of n2er_1) eq_refl n2sv1 n2sr1 n2sm1) _). unfold n2sa_1, n2sb_1. reflexivity. Qed.
Definition n2bc_2 := StartupHSRunCut.RCUT.rcut_bc n2sa_1.
Local Strategy expand [n2bc_2].
Definition n2kx_2 := StartupHSRunCut.RCUT.rcut_kx n2sa_1.
Local Strategy expand [n2kx_2].
Definition n2l_2_1 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_2 n2kx_2 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2qa_1 ++ STOPS ASAN) 40 (StartupHSRunCut.RCUT.rcut_start n2sa_1).
Local Strategy expand [n2l_2_1].
Lemma n2w2_1 : AsanStartupCertNCm.NCM.warm_rcl n2l_2_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_2_2 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_2 n2kx_2 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2qa_1 ++ STOPS ASAN) 40 n2l_2_1.
Local Strategy expand [n2l_2_2].
Lemma n2w2_2 : AsanStartupCertNCm.NCM.warm_rcl n2l_2_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_2_3 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_2 n2kx_2 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2qa_1 ++ STOPS ASAN) 40 n2l_2_2.
Local Strategy expand [n2l_2_3].
Lemma n2w2_3 : AsanStartupCertNCm.NCM.warm_rcl n2l_2_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_2_4 := StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_2 n2kx_2 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2qa_1 ++ STOPS ASAN) 40 n2l_2_3.
Local Strategy expand [n2l_2_4].
Lemma n2w2_4 : AsanStartupCertNCm.NCM.warm_rcl n2l_2_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2fs_2 : sym_state := StartupHSRunCut.RCUT.rcut_fin ASEGS n2bc_2 n2kx_2 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2qa_1 ++ STOPS ASAN) (BF - (40 + (40 + (40 + (40))))%nat) n2l_2_4.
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
Lemma n2ra2 : StartupHSRunCut.RCUT.rcut_steps ASEGS n2bc_2 n2kx_2 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2qa_1 ++ STOPS ASAN) (40 + (40 + (40 + (40))))%nat (StartupHSRunCut.RCUT.rcut_start n2sa_1) = n2l_2_4.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_2_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_2_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_2_3; reflexivity|]. unfold n2l_2_4; reflexivity. Qed.
Lemma n2bk2 : StartupHSRunCut.RCUT.rcut_bc n2sa_1 = n2bc_2.
Proof. unfold n2bc_2. reflexivity. Qed.
Lemma n2kk2 : StartupHSRunCut.RCUT.rcut_kx n2sa_1 = n2kx_2.
Proof. unfold n2kx_2. reflexivity. Qed.
Lemma n2qr2 : n2qa_1 = PRun (AsanStartupCertNCm.NCM.pr_stops n2qa_1) (AsanStartupCertNCm.NCM.pr_k n2qa_1).
Proof. vm_cast_no_check (@eq_refl plan n2qa_1). Qed.
Lemma n2fk2 : fresh_ok 453 n2sa_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2lq2 : Nat.leb (40 + (40 + (40 + (40))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e2 : CK 2998 n2sa_1 n2qa_1 = CK 2997 n2st_2 n2q_2.
Proof. pose proof n2cc2 as H0. unfold n2fs_2 in H0. refine (eq_trans (f_equal (fun p => CK 2998 n2sa_1 p) n2qr2) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF 2997 n2sa_1 (AsanStartupCertNCm.NCM.pr_stops n2qa_1) (AsanStartupCertNCm.NCM.pr_k n2qa_1) (40 + (40 + (40 + (40))))%nat n2bc_2 n2kx_2 n2l_2_4 n2st_2 n2bk2 n2kk2 n2fk2 n2lq2 n2ra2 H0) as H. change (AsanStartupCertNCm.NCM.pr_k n2qa_1) with n2q_2 in H. exact H. Qed.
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
Proof. pose proof n2pc3 as H0. unfold n2r_3 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2996 2997 None n2st_2 n2q_2 n2st_3 hz2 n2ln3 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_2) with n2q_3 in H. exact H. Qed.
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
Proof. pose proof n2pc4 as H0. unfold n2r_4 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2995 2996 None n2st_3 n2q_3 n2st_4 hz2 n2ln4 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_3) with n2q_4 in H. exact H. Qed.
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
Proof. pose proof n2pc5 as H0. unfold n2r_5 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2994 2995 None n2st_4 n2q_4 n2st_5 hz2 n2ln5 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_4) with n2q_5 in H. exact H. Qed.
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
Proof. pose proof n2pc6 as H0. unfold n2r_6 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2993 2994 None n2st_5 n2q_5 n2st_6 hz2 n2ln6 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_5) with n2q_6 in H. exact H. Qed.
Definition n2r_8 : cres := CK 2993 n2st_6 (StartupHSMach.HSM.cutl HZ 2 n2q_6).
Local Strategy expand [n2r_8].
Definition n2st_8 : acs := StartupHSMach.HSM.hole_st n2r_8 n2st_6.
Local Strategy expand [n2st_8].
Definition n2q_8 : plan := StartupHSMach.HSM.rest 2 n2q_6.
Local Strategy expand [n2q_8].
Lemma n2pc8 : n2r_8 = CErr 4 (PHandoff HZ) n2st_8.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_8)). Qed.
Lemma n2ln8 : StartupHSMach.HSM.lin 2 n2q_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e8 : CK 2993 n2st_6 n2q_6 = CK 2991 n2st_8 n2q_8.
Proof. pose proof n2pc8 as H0. unfold n2r_8 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2991 2993 None n2st_6 n2q_6 n2st_8 hz2 n2ln8 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_6) with n2q_8 in H. exact H. Qed.
Definition n2r_9 : cres := CK 2991 n2st_8 (StartupHSMach.HSM.cutl HZ 1 n2q_8).
Local Strategy expand [n2r_9].
Definition n2st_9 : acs := StartupHSMach.HSM.hole_st n2r_9 n2st_8.
Local Strategy expand [n2st_9].
Definition n2q_9 : plan := StartupHSMach.HSM.rest 1 n2q_8.
Local Strategy expand [n2q_9].
Lemma n2pc9 : n2r_9 = CErr 4 (PHandoff HZ) n2st_9.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_9)). Qed.
Lemma n2ln9 : StartupHSMach.HSM.lin 1 n2q_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e9 : CK 2991 n2st_8 n2q_8 = CK 2990 n2st_9 n2q_9.
Proof. pose proof n2pc9 as H0. unfold n2r_9 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2990 2991 None n2st_8 n2q_8 n2st_9 hz2 n2ln9 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_8) with n2q_9 in H. exact H. Qed.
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
Proof. pose proof n2pc10 as H0. unfold n2r_10 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2989 2990 None n2st_9 n2q_9 n2st_10 hz2 n2ln10 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_9) with n2q_10 in H. exact H. Qed.
Definition n2r_13 : cres := CK 2989 n2st_10 (StartupHSMach.HSM.cutl HZ 3 n2q_10).
Local Strategy expand [n2r_13].
Definition n2st_13 : acs := StartupHSMach.HSM.hole_st n2r_13 n2st_10.
Local Strategy expand [n2st_13].
Definition n2q_13 : plan := StartupHSMach.HSM.rest 3 n2q_10.
Local Strategy expand [n2q_13].
Lemma n2pc13 : n2r_13 = CErr 4 (PHandoff HZ) n2st_13.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_13)). Qed.
Lemma n2ln13 : StartupHSMach.HSM.lin 3 n2q_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e13 : CK 2989 n2st_10 n2q_10 = CK 2986 n2st_13 n2q_13.
Proof. pose proof n2pc13 as H0. unfold n2r_13 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 3 2986 2989 None n2st_10 n2q_10 n2st_13 hz2 n2ln13 eq_refl H0) as H. change (StartupHSMach.HSM.rest 3 n2q_10) with n2q_13 in H. exact H. Qed.
Definition n2r_15 : cres := CK 2986 n2st_13 (StartupHSMach.HSM.cutl HZ 2 n2q_13).
Local Strategy expand [n2r_15].
Definition n2st_15 : acs := StartupHSMach.HSM.hole_st n2r_15 n2st_13.
Local Strategy expand [n2st_15].
Definition n2q_15 : plan := StartupHSMach.HSM.rest 2 n2q_13.
Local Strategy expand [n2q_15].
Lemma n2pc15 : n2r_15 = CErr 4 (PHandoff HZ) n2st_15.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_15)). Qed.
Lemma n2ln15 : StartupHSMach.HSM.lin 2 n2q_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e15 : CK 2986 n2st_13 n2q_13 = CK 2984 n2st_15 n2q_15.
Proof. pose proof n2pc15 as H0. unfold n2r_15 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2984 2986 None n2st_13 n2q_13 n2st_15 hz2 n2ln15 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_13) with n2q_15 in H. exact H. Qed.
Definition n2r_19 : cres := CK 2984 n2st_15 (StartupHSMach.HSM.cutl HZ 4 n2q_15).
Local Strategy expand [n2r_19].
Definition n2st_19 : acs := StartupHSMach.HSM.hole_st n2r_19 n2st_15.
Local Strategy expand [n2st_19].
Definition n2q_19 : plan := StartupHSMach.HSM.rest 4 n2q_15.
Local Strategy expand [n2q_19].
Lemma n2pc19 : n2r_19 = CErr 4 (PHandoff HZ) n2st_19.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_19)). Qed.
Lemma n2ln19 : StartupHSMach.HSM.lin 4 n2q_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e19 : CK 2984 n2st_15 n2q_15 = CK 2980 n2st_19 n2q_19.
Proof. pose proof n2pc19 as H0. unfold n2r_19 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 4 2980 2984 None n2st_15 n2q_15 n2st_19 hz2 n2ln19 eq_refl H0) as H. change (StartupHSMach.HSM.rest 4 n2q_15) with n2q_19 in H. exact H. Qed.
Definition n2r_22 : cres := CK 2980 n2st_19 (StartupHSMach.HSM.cutl HZ 3 n2q_19).
Local Strategy expand [n2r_22].
Definition n2st_22 : acs := StartupHSMach.HSM.hole_st n2r_22 n2st_19.
Local Strategy expand [n2st_22].
Definition n2q_22 : plan := StartupHSMach.HSM.rest 3 n2q_19.
Local Strategy expand [n2q_22].
Lemma n2pc22 : n2r_22 = CErr 4 (PHandoff HZ) n2st_22.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_22)). Qed.
Lemma n2ln22 : StartupHSMach.HSM.lin 3 n2q_19 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e22 : CK 2980 n2st_19 n2q_19 = CK 2977 n2st_22 n2q_22.
Proof. pose proof n2pc22 as H0. unfold n2r_22 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 3 2977 2980 None n2st_19 n2q_19 n2st_22 hz2 n2ln22 eq_refl H0) as H. change (StartupHSMach.HSM.rest 3 n2q_19) with n2q_22 in H. exact H. Qed.
Definition n2r_25 : cres := CK 2977 n2st_22 (StartupHSMach.HSM.cutl HZ 3 n2q_22).
Local Strategy expand [n2r_25].
Definition n2st_25 : acs := StartupHSMach.HSM.hole_st n2r_25 n2st_22.
Local Strategy expand [n2st_25].
Definition n2q_25 : plan := StartupHSMach.HSM.rest 3 n2q_22.
Local Strategy expand [n2q_25].
Lemma n2pc25 : n2r_25 = CErr 4 (PHandoff HZ) n2st_25.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_25)). Qed.
Lemma n2ln25 : StartupHSMach.HSM.lin 3 n2q_22 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e25 : CK 2977 n2st_22 n2q_22 = CK 2974 n2st_25 n2q_25.
Proof. pose proof n2pc25 as H0. unfold n2r_25 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 3 2974 2977 None n2st_22 n2q_22 n2st_25 hz2 n2ln25 eq_refl H0) as H. change (StartupHSMach.HSM.rest 3 n2q_22) with n2q_25 in H. exact H. Qed.
Definition n2r_28 : cres := CK 2974 n2st_25 (StartupHSMach.HSM.cutl HZ 3 n2q_25).
Local Strategy expand [n2r_28].
Definition n2st_28 : acs := StartupHSMach.HSM.hole_st n2r_28 n2st_25.
Local Strategy expand [n2st_28].
Definition n2q_28 : plan := StartupHSMach.HSM.rest 3 n2q_25.
Local Strategy expand [n2q_28].
Lemma n2pc28 : n2r_28 = CErr 4 (PHandoff HZ) n2st_28.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_28)). Qed.
Lemma n2ln28 : StartupHSMach.HSM.lin 3 n2q_25 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e28 : CK 2974 n2st_25 n2q_25 = CK 2971 n2st_28 n2q_28.
Proof. pose proof n2pc28 as H0. unfold n2r_28 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 3 2971 2974 None n2st_25 n2q_25 n2st_28 hz2 n2ln28 eq_refl H0) as H. change (StartupHSMach.HSM.rest 3 n2q_25) with n2q_28 in H. exact H. Qed.
Definition n2r_31 : cres := CK 2971 n2st_28 (StartupHSMach.HSM.cutl HZ 3 n2q_28).
Local Strategy expand [n2r_31].
Definition n2st_31 : acs := StartupHSMach.HSM.hole_st n2r_31 n2st_28.
Local Strategy expand [n2st_31].
Definition n2q_31 : plan := StartupHSMach.HSM.rest 3 n2q_28.
Local Strategy expand [n2q_31].
Lemma n2pc31 : n2r_31 = CErr 4 (PHandoff HZ) n2st_31.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_31)). Qed.
Lemma n2ln31 : StartupHSMach.HSM.lin 3 n2q_28 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e31 : CK 2971 n2st_28 n2q_28 = CK 2968 n2st_31 n2q_31.
Proof. pose proof n2pc31 as H0. unfold n2r_31 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 3 2968 2971 None n2st_28 n2q_28 n2st_31 hz2 n2ln31 eq_refl H0) as H. change (StartupHSMach.HSM.rest 3 n2q_28) with n2q_31 in H. exact H. Qed.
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
Proof. pose proof n2pc33 as H0. unfold n2r_33 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2966 2968 None n2st_31 n2q_31 n2st_33 hz2 n2ln33 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_31) with n2q_33 in H. exact H. Qed.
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
Proof. pose proof n2pc35 as H0. unfold n2r_35 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2964 2966 None n2st_33 n2q_33 n2st_35 hz2 n2ln35 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_33) with n2q_35 in H. exact H. Qed.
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
Proof. pose proof n2pc37 as H0. unfold n2r_37 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2962 2964 None n2st_35 n2q_35 n2st_37 hz2 n2ln37 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_35) with n2q_37 in H. exact H. Qed.
Definition n2r_40 : cres := CK 2962 n2st_37 (StartupHSMach.HSM.cutl HZ 3 n2q_37).
Local Strategy expand [n2r_40].
Definition n2st_40 : acs := StartupHSMach.HSM.hole_st n2r_40 n2st_37.
Local Strategy expand [n2st_40].
Definition n2q_40 : plan := StartupHSMach.HSM.rest 3 n2q_37.
Local Strategy expand [n2q_40].
Lemma n2pc40 : n2r_40 = CErr 4 (PHandoff HZ) n2st_40.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_40)). Qed.
Lemma n2ln40 : StartupHSMach.HSM.lin 3 n2q_37 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e40 : CK 2962 n2st_37 n2q_37 = CK 2959 n2st_40 n2q_40.
Proof. pose proof n2pc40 as H0. unfold n2r_40 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 3 2959 2962 None n2st_37 n2q_37 n2st_40 hz2 n2ln40 eq_refl H0) as H. change (StartupHSMach.HSM.rest 3 n2q_37) with n2q_40 in H. exact H. Qed.
Definition n2r_43 : cres := CK 2959 n2st_40 (StartupHSMach.HSM.cutl HZ 3 n2q_40).
Local Strategy expand [n2r_43].
Definition n2st_43 : acs := StartupHSMach.HSM.hole_st n2r_43 n2st_40.
Local Strategy expand [n2st_43].
Definition n2q_43 : plan := StartupHSMach.HSM.rest 3 n2q_40.
Local Strategy expand [n2q_43].
Lemma n2pc43 : n2r_43 = CErr 4 (PHandoff HZ) n2st_43.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_43)). Qed.
Lemma n2ln43 : StartupHSMach.HSM.lin 3 n2q_40 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e43 : CK 2959 n2st_40 n2q_40 = CK 2956 n2st_43 n2q_43.
Proof. pose proof n2pc43 as H0. unfold n2r_43 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 3 2956 2959 None n2st_40 n2q_40 n2st_43 hz2 n2ln43 eq_refl H0) as H. change (StartupHSMach.HSM.rest 3 n2q_40) with n2q_43 in H. exact H. Qed.
Definition n2r_46 : cres := CK 2956 n2st_43 (StartupHSMach.HSM.cutl HZ 3 n2q_43).
Local Strategy expand [n2r_46].
Definition n2st_46 : acs := StartupHSMach.HSM.hole_st n2r_46 n2st_43.
Local Strategy expand [n2st_46].
Definition n2q_46 : plan := StartupHSMach.HSM.rest 3 n2q_43.
Local Strategy expand [n2q_46].
Lemma n2pc46 : n2r_46 = CErr 4 (PHandoff HZ) n2st_46.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_46)). Qed.
Lemma n2ln46 : StartupHSMach.HSM.lin 3 n2q_43 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e46 : CK 2956 n2st_43 n2q_43 = CK 2953 n2st_46 n2q_46.
Proof. pose proof n2pc46 as H0. unfold n2r_46 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 3 2953 2956 None n2st_43 n2q_43 n2st_46 hz2 n2ln46 eq_refl H0) as H. change (StartupHSMach.HSM.rest 3 n2q_43) with n2q_46 in H. exact H. Qed.
Definition n2r_49 : cres := CK 2953 n2st_46 (StartupHSMach.HSM.cutl HZ 3 n2q_46).
Local Strategy expand [n2r_49].
Definition n2st_49 : acs := StartupHSMach.HSM.hole_st n2r_49 n2st_46.
Local Strategy expand [n2st_49].
Definition n2q_49 : plan := StartupHSMach.HSM.rest 3 n2q_46.
Local Strategy expand [n2q_49].
Lemma n2pc49 : n2r_49 = CErr 4 (PHandoff HZ) n2st_49.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_49)). Qed.
Lemma n2ln49 : StartupHSMach.HSM.lin 3 n2q_46 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e49 : CK 2953 n2st_46 n2q_46 = CK 2950 n2st_49 n2q_49.
Proof. pose proof n2pc49 as H0. unfold n2r_49 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 3 2950 2953 None n2st_46 n2q_46 n2st_49 hz2 n2ln49 eq_refl H0) as H. change (StartupHSMach.HSM.rest 3 n2q_46) with n2q_49 in H. exact H. Qed.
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
Proof. pose proof n2pc51 as H0. unfold n2r_51 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2948 2950 None n2st_49 n2q_49 n2st_51 hz2 n2ln51 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_49) with n2q_51 in H. exact H. Qed.
Definition n2r_54 : cres := CK 2948 n2st_51 (StartupHSMach.HSM.cutl HZ 3 n2q_51).
Local Strategy expand [n2r_54].
Definition n2st_54 : acs := StartupHSMach.HSM.hole_st n2r_54 n2st_51.
Local Strategy expand [n2st_54].
Definition n2q_54 : plan := StartupHSMach.HSM.rest 3 n2q_51.
Local Strategy expand [n2q_54].
Lemma n2pc54 : n2r_54 = CErr 4 (PHandoff HZ) n2st_54.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_54)). Qed.
Lemma n2ln54 : StartupHSMach.HSM.lin 3 n2q_51 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e54 : CK 2948 n2st_51 n2q_51 = CK 2945 n2st_54 n2q_54.
Proof. pose proof n2pc54 as H0. unfold n2r_54 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 3 2945 2948 None n2st_51 n2q_51 n2st_54 hz2 n2ln54 eq_refl H0) as H. change (StartupHSMach.HSM.rest 3 n2q_51) with n2q_54 in H. exact H. Qed.
Definition n2r_57 : cres := CK 2945 n2st_54 (StartupHSMach.HSM.cutl HZ 3 n2q_54).
Local Strategy expand [n2r_57].
Definition n2st_57 : acs := StartupHSMach.HSM.hole_st n2r_57 n2st_54.
Local Strategy expand [n2st_57].
Definition n2q_57 : plan := StartupHSMach.HSM.rest 3 n2q_54.
Local Strategy expand [n2q_57].
Lemma n2pc57 : n2r_57 = CErr 4 (PHandoff HZ) n2st_57.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_57)). Qed.
Lemma n2ln57 : StartupHSMach.HSM.lin 3 n2q_54 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e57 : CK 2945 n2st_54 n2q_54 = CK 2942 n2st_57 n2q_57.
Proof. pose proof n2pc57 as H0. unfold n2r_57 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 3 2942 2945 None n2st_54 n2q_54 n2st_57 hz2 n2ln57 eq_refl H0) as H. change (StartupHSMach.HSM.rest 3 n2q_54) with n2q_57 in H. exact H. Qed.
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
Proof. pose proof n2pc59 as H0. unfold n2r_59 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2940 2942 None n2st_57 n2q_57 n2st_59 hz2 n2ln59 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_57) with n2q_59 in H. exact H. Qed.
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
Proof. pose proof n2pc61 as H0. unfold n2r_61 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2938 2940 None n2st_59 n2q_59 n2st_61 hz2 n2ln61 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_59) with n2q_61 in H. exact H. Qed.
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
Proof. pose proof n2pc63 as H0. unfold n2r_63 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2936 2938 None n2st_61 n2q_61 n2st_63 hz2 n2ln63 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_61) with n2q_63 in H. exact H. Qed.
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
Proof. pose proof n2pc65 as H0. unfold n2r_65 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2934 2936 None n2st_63 n2q_63 n2st_65 hz2 n2ln65 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_63) with n2q_65 in H. exact H. Qed.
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
Proof. pose proof n2pc67 as H0. unfold n2r_67 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2932 2934 None n2st_65 n2q_65 n2st_67 hz2 n2ln67 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_65) with n2q_67 in H. exact H. Qed.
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
Proof. pose proof n2pc69 as H0. unfold n2r_69 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2930 2932 None n2st_67 n2q_67 n2st_69 hz2 n2ln69 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_67) with n2q_69 in H. exact H. Qed.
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
Proof. pose proof n2pc71 as H0. unfold n2r_71 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2928 2930 None n2st_69 n2q_69 n2st_71 hz2 n2ln71 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_69) with n2q_71 in H. exact H. Qed.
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
Proof. pose proof n2pc73 as H0. unfold n2r_73 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2926 2928 None n2st_71 n2q_71 n2st_73 hz2 n2ln73 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_71) with n2q_73 in H. exact H. Qed.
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
Proof. pose proof n2pc75 as H0. unfold n2r_75 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2924 2926 None n2st_73 n2q_73 n2st_75 hz2 n2ln75 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_73) with n2q_75 in H. exact H. Qed.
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
Proof. pose proof n2pc77 as H0. unfold n2r_77 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2922 2924 None n2st_75 n2q_75 n2st_77 hz2 n2ln77 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_75) with n2q_77 in H. exact H. Qed.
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
Proof. pose proof n2pc79 as H0. unfold n2r_79 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2920 2922 None n2st_77 n2q_77 n2st_79 hz2 n2ln79 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_77) with n2q_79 in H. exact H. Qed.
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
Proof. pose proof n2pc81 as H0. unfold n2r_81 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2918 2920 None n2st_79 n2q_79 n2st_81 hz2 n2ln81 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_79) with n2q_81 in H. exact H. Qed.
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
Proof. pose proof n2pc83 as H0. unfold n2r_83 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2916 2918 None n2st_81 n2q_81 n2st_83 hz2 n2ln83 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_81) with n2q_83 in H. exact H. Qed.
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
Proof. pose proof n2pc85 as H0. unfold n2r_85 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2914 2916 None n2st_83 n2q_83 n2st_85 hz2 n2ln85 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_83) with n2q_85 in H. exact H. Qed.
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
Proof. pose proof n2pc87 as H0. unfold n2r_87 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2912 2914 None n2st_85 n2q_85 n2st_87 hz2 n2ln87 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_85) with n2q_87 in H. exact H. Qed.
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
Proof. pose proof n2pc89 as H0. unfold n2r_89 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2910 2912 None n2st_87 n2q_87 n2st_89 hz2 n2ln89 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_87) with n2q_89 in H. exact H. Qed.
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
Proof. pose proof n2pc91 as H0. unfold n2r_91 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2908 2910 None n2st_89 n2q_89 n2st_91 hz2 n2ln91 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_89) with n2q_91 in H. exact H. Qed.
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
Proof. pose proof n2pc93 as H0. unfold n2r_93 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2906 2908 None n2st_91 n2q_91 n2st_93 hz2 n2ln93 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_91) with n2q_93 in H. exact H. Qed.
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
Proof. pose proof n2pc95 as H0. unfold n2r_95 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2904 2906 None n2st_93 n2q_93 n2st_95 hz2 n2ln95 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_93) with n2q_95 in H. exact H. Qed.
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
Proof. pose proof n2pc97 as H0. unfold n2r_97 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2902 2904 None n2st_95 n2q_95 n2st_97 hz2 n2ln97 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_95) with n2q_97 in H. exact H. Qed.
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
Proof. pose proof n2pc99 as H0. unfold n2r_99 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2900 2902 None n2st_97 n2q_97 n2st_99 hz2 n2ln99 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_97) with n2q_99 in H. exact H. Qed.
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
Proof. pose proof n2pc101 as H0. unfold n2r_101 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2898 2900 None n2st_99 n2q_99 n2st_101 hz2 n2ln101 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_99) with n2q_101 in H. exact H. Qed.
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
Proof. pose proof n2pc103 as H0. unfold n2r_103 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2896 2898 None n2st_101 n2q_101 n2st_103 hz2 n2ln103 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_101) with n2q_103 in H. exact H. Qed.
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
Proof. pose proof n2pc105 as H0. unfold n2r_105 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2894 2896 None n2st_103 n2q_103 n2st_105 hz2 n2ln105 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_103) with n2q_105 in H. exact H. Qed.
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
Proof. pose proof n2pc107 as H0. unfold n2r_107 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2892 2894 None n2st_105 n2q_105 n2st_107 hz2 n2ln107 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_105) with n2q_107 in H. exact H. Qed.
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
Proof. pose proof n2pc109 as H0. unfold n2r_109 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2890 2892 None n2st_107 n2q_107 n2st_109 hz2 n2ln109 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_107) with n2q_109 in H. exact H. Qed.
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
Proof. pose proof n2pc111 as H0. unfold n2r_111 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2888 2890 None n2st_109 n2q_109 n2st_111 hz2 n2ln111 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_109) with n2q_111 in H. exact H. Qed.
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
Proof. pose proof n2pc113 as H0. unfold n2r_113 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2886 2888 None n2st_111 n2q_111 n2st_113 hz2 n2ln113 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_111) with n2q_113 in H. exact H. Qed.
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
Proof. pose proof n2pc115 as H0. unfold n2r_115 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2884 2886 None n2st_113 n2q_113 n2st_115 hz2 n2ln115 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_113) with n2q_115 in H. exact H. Qed.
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
Proof. pose proof n2pc117 as H0. unfold n2r_117 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2882 2884 None n2st_115 n2q_115 n2st_117 hz2 n2ln117 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_115) with n2q_117 in H. exact H. Qed.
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
Proof. pose proof n2pc119 as H0. unfold n2r_119 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2880 2882 None n2st_117 n2q_117 n2st_119 hz2 n2ln119 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_117) with n2q_119 in H. exact H. Qed.
Definition n2r_120 : cres := CK 2880 n2st_119 (StartupHSMach.HSM.cutl HZ 1 n2q_119).
Local Strategy expand [n2r_120].
Definition n2st_120 : acs := StartupHSMach.HSM.hole_st n2r_120 n2st_119.
Local Strategy expand [n2st_120].
Definition n2q_120 : plan := StartupHSMach.HSM.rest 1 n2q_119.
Local Strategy expand [n2q_120].
Lemma n2pc120 : n2r_120 = CErr 4 (PHandoff HZ) n2st_120.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_120)). Qed.
Lemma n2ln120 : StartupHSMach.HSM.lin 1 n2q_119 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e120 : CK 2880 n2st_119 n2q_119 = CK 2879 n2st_120 n2q_120.
Proof. pose proof n2pc120 as H0. unfold n2r_120 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2879 2880 None n2st_119 n2q_119 n2st_120 hz2 n2ln120 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_119) with n2q_120 in H. exact H. Qed.
Definition n2r_121 : cres := CK 2879 n2st_120 (StartupHSMach.HSM.cutl HZ 1 n2q_120).
Local Strategy expand [n2r_121].
Definition n2st_121 : acs := StartupHSMach.HSM.hole_st n2r_121 n2st_120.
Local Strategy expand [n2st_121].
Definition n2q_121 : plan := StartupHSMach.HSM.rest 1 n2q_120.
Local Strategy expand [n2q_121].
Lemma n2pc121 : n2r_121 = CErr 4 (PHandoff HZ) n2st_121.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_121)). Qed.
Lemma n2ln121 : StartupHSMach.HSM.lin 1 n2q_120 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e121 : CK 2879 n2st_120 n2q_120 = CK 2878 n2st_121 n2q_121.
Proof. pose proof n2pc121 as H0. unfold n2r_121 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 1 2878 2879 None n2st_120 n2q_120 n2st_121 hz2 n2ln121 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_120) with n2q_121 in H. exact H. Qed.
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
Proof. pose proof n2pc123 as H0. unfold n2r_123 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2876 2878 None n2st_121 n2q_121 n2st_123 hz2 n2ln123 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_121) with n2q_123 in H. exact H. Qed.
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
Proof. pose proof n2pc125 as H0. unfold n2r_125 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2874 2876 None n2st_123 n2q_123 n2st_125 hz2 n2ln125 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_123) with n2q_125 in H. exact H. Qed.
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
Proof. pose proof n2pc127 as H0. unfold n2r_127 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2872 2874 None n2st_125 n2q_125 n2st_127 hz2 n2ln127 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_125) with n2q_127 in H. exact H. Qed.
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
Proof. pose proof n2pc129 as H0. unfold n2r_129 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2870 2872 None n2st_127 n2q_127 n2st_129 hz2 n2ln129 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_127) with n2q_129 in H. exact H. Qed.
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
Proof. pose proof n2pc131 as H0. unfold n2r_131 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2868 2870 None n2st_129 n2q_129 n2st_131 hz2 n2ln131 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_129) with n2q_131 in H. exact H. Qed.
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
Proof. pose proof n2pc133 as H0. unfold n2r_133 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2866 2868 None n2st_131 n2q_131 n2st_133 hz2 n2ln133 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_131) with n2q_133 in H. exact H. Qed.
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
Proof. pose proof n2pc135 as H0. unfold n2r_135 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2864 2866 None n2st_133 n2q_133 n2st_135 hz2 n2ln135 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_133) with n2q_135 in H. exact H. Qed.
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
Proof. pose proof n2pc137 as H0. unfold n2r_137 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2862 2864 None n2st_135 n2q_135 n2st_137 hz2 n2ln137 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_135) with n2q_137 in H. exact H. Qed.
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
Proof. pose proof n2pc139 as H0. unfold n2r_139 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2860 2862 None n2st_137 n2q_137 n2st_139 hz2 n2ln139 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_137) with n2q_139 in H. exact H. Qed.
Definition n2r_141 : cres := CK 2860 n2st_139 (StartupHSMach.HSM.cutl HZ 2 n2q_139).
Local Strategy expand [n2r_141].
Definition n2st_141 : acs := StartupHSMach.HSM.hole_st n2r_141 n2st_139.
Local Strategy expand [n2st_141].
Definition n2q_141 : plan := StartupHSMach.HSM.rest 2 n2q_139.
Local Strategy expand [n2q_141].
Lemma n2pc141 : n2r_141 = CErr 4 (PHandoff HZ) n2st_141.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_141)). Qed.
Lemma n2ln141 : StartupHSMach.HSM.lin 2 n2q_139 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e141 : CK 2860 n2st_139 n2q_139 = CK 2858 n2st_141 n2q_141.
Proof. pose proof n2pc141 as H0. unfold n2r_141 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2858 2860 None n2st_139 n2q_139 n2st_141 hz2 n2ln141 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_139) with n2q_141 in H. exact H. Qed.
Definition n2r_143 : cres := CK 2858 n2st_141 (StartupHSMach.HSM.cutl HZ 2 n2q_141).
Local Strategy expand [n2r_143].
Definition n2st_143 : acs := StartupHSMach.HSM.hole_st n2r_143 n2st_141.
Local Strategy expand [n2st_143].
Definition n2q_143 : plan := StartupHSMach.HSM.rest 2 n2q_141.
Local Strategy expand [n2q_143].
Lemma n2pc143 : n2r_143 = CErr 4 (PHandoff HZ) n2st_143.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_143)). Qed.
Lemma n2ln143 : StartupHSMach.HSM.lin 2 n2q_141 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e143 : CK 2858 n2st_141 n2q_141 = CK 2856 n2st_143 n2q_143.
Proof. pose proof n2pc143 as H0. unfold n2r_143 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2856 2858 None n2st_141 n2q_141 n2st_143 hz2 n2ln143 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_141) with n2q_143 in H. exact H. Qed.
Definition n2r_145 : cres := CK 2856 n2st_143 (StartupHSMach.HSM.cutl HZ 2 n2q_143).
Local Strategy expand [n2r_145].
Definition n2st_145 : acs := StartupHSMach.HSM.hole_st n2r_145 n2st_143.
Local Strategy expand [n2st_145].
Definition n2q_145 : plan := StartupHSMach.HSM.rest 2 n2q_143.
Local Strategy expand [n2q_145].
Lemma n2pc145 : n2r_145 = CErr 4 (PHandoff HZ) n2st_145.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_145)). Qed.
Lemma n2ln145 : StartupHSMach.HSM.lin 2 n2q_143 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e145 : CK 2856 n2st_143 n2q_143 = CK 2854 n2st_145 n2q_145.
Proof. pose proof n2pc145 as H0. unfold n2r_145 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2854 2856 None n2st_143 n2q_143 n2st_145 hz2 n2ln145 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_143) with n2q_145 in H. exact H. Qed.
Definition n2r_147 : cres := CK 2854 n2st_145 (StartupHSMach.HSM.cutl HZ 2 n2q_145).
Local Strategy expand [n2r_147].
Definition n2st_147 : acs := StartupHSMach.HSM.hole_st n2r_147 n2st_145.
Local Strategy expand [n2st_147].
Definition n2q_147 : plan := StartupHSMach.HSM.rest 2 n2q_145.
Local Strategy expand [n2q_147].
Lemma n2pc147 : n2r_147 = CErr 4 (PHandoff HZ) n2st_147.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_147)). Qed.
Lemma n2ln147 : StartupHSMach.HSM.lin 2 n2q_145 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e147 : CK 2854 n2st_145 n2q_145 = CK 2852 n2st_147 n2q_147.
Proof. pose proof n2pc147 as H0. unfold n2r_147 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2852 2854 None n2st_145 n2q_145 n2st_147 hz2 n2ln147 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_145) with n2q_147 in H. exact H. Qed.
Definition n2r_149 : cres := CK 2852 n2st_147 (StartupHSMach.HSM.cutl HZ 2 n2q_147).
Local Strategy expand [n2r_149].
Definition n2st_149 : acs := StartupHSMach.HSM.hole_st n2r_149 n2st_147.
Local Strategy expand [n2st_149].
Definition n2q_149 : plan := StartupHSMach.HSM.rest 2 n2q_147.
Local Strategy expand [n2q_149].
Lemma n2pc149 : n2r_149 = CErr 4 (PHandoff HZ) n2st_149.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_149)). Qed.
Lemma n2ln149 : StartupHSMach.HSM.lin 2 n2q_147 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e149 : CK 2852 n2st_147 n2q_147 = CK 2850 n2st_149 n2q_149.
Proof. pose proof n2pc149 as H0. unfold n2r_149 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2850 2852 None n2st_147 n2q_147 n2st_149 hz2 n2ln149 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_147) with n2q_149 in H. exact H. Qed.
Definition n2r_151 : cres := CK 2850 n2st_149 (StartupHSMach.HSM.cutl HZ 2 n2q_149).
Local Strategy expand [n2r_151].
Definition n2st_151 : acs := StartupHSMach.HSM.hole_st n2r_151 n2st_149.
Local Strategy expand [n2st_151].
Definition n2q_151 : plan := StartupHSMach.HSM.rest 2 n2q_149.
Local Strategy expand [n2q_151].
Lemma n2pc151 : n2r_151 = CErr 4 (PHandoff HZ) n2st_151.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_151)). Qed.
Lemma n2ln151 : StartupHSMach.HSM.lin 2 n2q_149 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e151 : CK 2850 n2st_149 n2q_149 = CK 2848 n2st_151 n2q_151.
Proof. pose proof n2pc151 as H0. unfold n2r_151 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2848 2850 None n2st_149 n2q_149 n2st_151 hz2 n2ln151 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_149) with n2q_151 in H. exact H. Qed.
Definition n2r_153 : cres := CK 2848 n2st_151 (StartupHSMach.HSM.cutl HZ 2 n2q_151).
Local Strategy expand [n2r_153].
Definition n2st_153 : acs := StartupHSMach.HSM.hole_st n2r_153 n2st_151.
Local Strategy expand [n2st_153].
Definition n2q_153 : plan := StartupHSMach.HSM.rest 2 n2q_151.
Local Strategy expand [n2q_153].
Lemma n2pc153 : n2r_153 = CErr 4 (PHandoff HZ) n2st_153.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_153)). Qed.
Lemma n2ln153 : StartupHSMach.HSM.lin 2 n2q_151 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e153 : CK 2848 n2st_151 n2q_151 = CK 2846 n2st_153 n2q_153.
Proof. pose proof n2pc153 as H0. unfold n2r_153 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2846 2848 None n2st_151 n2q_151 n2st_153 hz2 n2ln153 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_151) with n2q_153 in H. exact H. Qed.
Definition n2r_155 : cres := CK 2846 n2st_153 (StartupHSMach.HSM.cutl HZ 2 n2q_153).
Local Strategy expand [n2r_155].
Definition n2st_155 : acs := StartupHSMach.HSM.hole_st n2r_155 n2st_153.
Local Strategy expand [n2st_155].
Definition n2q_155 : plan := StartupHSMach.HSM.rest 2 n2q_153.
Local Strategy expand [n2q_155].
Lemma n2pc155 : n2r_155 = CErr 4 (PHandoff HZ) n2st_155.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_155)). Qed.
Lemma n2ln155 : StartupHSMach.HSM.lin 2 n2q_153 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e155 : CK 2846 n2st_153 n2q_153 = CK 2844 n2st_155 n2q_155.
Proof. pose proof n2pc155 as H0. unfold n2r_155 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2844 2846 None n2st_153 n2q_153 n2st_155 hz2 n2ln155 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_153) with n2q_155 in H. exact H. Qed.
Definition n2r_157 : cres := CK 2844 n2st_155 (StartupHSMach.HSM.cutl HZ 2 n2q_155).
Local Strategy expand [n2r_157].
Definition n2st_157 : acs := StartupHSMach.HSM.hole_st n2r_157 n2st_155.
Local Strategy expand [n2st_157].
Definition n2q_157 : plan := StartupHSMach.HSM.rest 2 n2q_155.
Local Strategy expand [n2q_157].
Lemma n2pc157 : n2r_157 = CErr 4 (PHandoff HZ) n2st_157.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_157)). Qed.
Lemma n2ln157 : StartupHSMach.HSM.lin 2 n2q_155 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e157 : CK 2844 n2st_155 n2q_155 = CK 2842 n2st_157 n2q_157.
Proof. pose proof n2pc157 as H0. unfold n2r_157 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2842 2844 None n2st_155 n2q_155 n2st_157 hz2 n2ln157 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_155) with n2q_157 in H. exact H. Qed.
Definition n2r_159 : cres := CK 2842 n2st_157 (StartupHSMach.HSM.cutl HZ 2 n2q_157).
Local Strategy expand [n2r_159].
Definition n2st_159 : acs := StartupHSMach.HSM.hole_st n2r_159 n2st_157.
Local Strategy expand [n2st_159].
Definition n2q_159 : plan := StartupHSMach.HSM.rest 2 n2q_157.
Local Strategy expand [n2q_159].
Lemma n2pc159 : n2r_159 = CErr 4 (PHandoff HZ) n2st_159.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_159)). Qed.
Lemma n2ln159 : StartupHSMach.HSM.lin 2 n2q_157 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e159 : CK 2842 n2st_157 n2q_157 = CK 2840 n2st_159 n2q_159.
Proof. pose proof n2pc159 as H0. unfold n2r_159 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2840 2842 None n2st_157 n2q_157 n2st_159 hz2 n2ln159 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_157) with n2q_159 in H. exact H. Qed.
Definition n2r_161 : cres := CK 2840 n2st_159 (StartupHSMach.HSM.cutl HZ 2 n2q_159).
Local Strategy expand [n2r_161].
Definition n2st_161 : acs := StartupHSMach.HSM.hole_st n2r_161 n2st_159.
Local Strategy expand [n2st_161].
Definition n2q_161 : plan := StartupHSMach.HSM.rest 2 n2q_159.
Local Strategy expand [n2q_161].
Lemma n2pc161 : n2r_161 = CErr 4 (PHandoff HZ) n2st_161.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_161)). Qed.
Lemma n2ln161 : StartupHSMach.HSM.lin 2 n2q_159 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e161 : CK 2840 n2st_159 n2q_159 = CK 2838 n2st_161 n2q_161.
Proof. pose proof n2pc161 as H0. unfold n2r_161 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2838 2840 None n2st_159 n2q_159 n2st_161 hz2 n2ln161 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_159) with n2q_161 in H. exact H. Qed.
Definition n2r_163 : cres := CK 2838 n2st_161 (StartupHSMach.HSM.cutl HZ 2 n2q_161).
Local Strategy expand [n2r_163].
Definition n2st_163 : acs := StartupHSMach.HSM.hole_st n2r_163 n2st_161.
Local Strategy expand [n2st_163].
Definition n2q_163 : plan := StartupHSMach.HSM.rest 2 n2q_161.
Local Strategy expand [n2q_163].
Lemma n2pc163 : n2r_163 = CErr 4 (PHandoff HZ) n2st_163.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_163)). Qed.
Lemma n2ln163 : StartupHSMach.HSM.lin 2 n2q_161 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e163 : CK 2838 n2st_161 n2q_161 = CK 2836 n2st_163 n2q_163.
Proof. pose proof n2pc163 as H0. unfold n2r_163 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2836 2838 None n2st_161 n2q_161 n2st_163 hz2 n2ln163 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_161) with n2q_163 in H. exact H. Qed.
Definition n2r_165 : cres := CK 2836 n2st_163 (StartupHSMach.HSM.cutl HZ 2 n2q_163).
Local Strategy expand [n2r_165].
Definition n2st_165 : acs := StartupHSMach.HSM.hole_st n2r_165 n2st_163.
Local Strategy expand [n2st_165].
Definition n2q_165 : plan := StartupHSMach.HSM.rest 2 n2q_163.
Local Strategy expand [n2q_165].
Lemma n2pc165 : n2r_165 = CErr 4 (PHandoff HZ) n2st_165.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_165)). Qed.
Lemma n2ln165 : StartupHSMach.HSM.lin 2 n2q_163 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e165 : CK 2836 n2st_163 n2q_163 = CK 2834 n2st_165 n2q_165.
Proof. pose proof n2pc165 as H0. unfold n2r_165 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2834 2836 None n2st_163 n2q_163 n2st_165 hz2 n2ln165 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_163) with n2q_165 in H. exact H. Qed.
Definition n2r_167 : cres := CK 2834 n2st_165 (StartupHSMach.HSM.cutl HZ 2 n2q_165).
Local Strategy expand [n2r_167].
Definition n2st_167 : acs := StartupHSMach.HSM.hole_st n2r_167 n2st_165.
Local Strategy expand [n2st_167].
Definition n2q_167 : plan := StartupHSMach.HSM.rest 2 n2q_165.
Local Strategy expand [n2q_167].
Lemma n2pc167 : n2r_167 = CErr 4 (PHandoff HZ) n2st_167.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_167)). Qed.
Lemma n2ln167 : StartupHSMach.HSM.lin 2 n2q_165 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e167 : CK 2834 n2st_165 n2q_165 = CK 2832 n2st_167 n2q_167.
Proof. pose proof n2pc167 as H0. unfold n2r_167 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2832 2834 None n2st_165 n2q_165 n2st_167 hz2 n2ln167 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_165) with n2q_167 in H. exact H. Qed.
Definition n2r_169 : cres := CK 2832 n2st_167 (StartupHSMach.HSM.cutl HZ 2 n2q_167).
Local Strategy expand [n2r_169].
Definition n2st_169 : acs := StartupHSMach.HSM.hole_st n2r_169 n2st_167.
Local Strategy expand [n2st_169].
Definition n2q_169 : plan := StartupHSMach.HSM.rest 2 n2q_167.
Local Strategy expand [n2q_169].
Lemma n2pc169 : n2r_169 = CErr 4 (PHandoff HZ) n2st_169.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_169)). Qed.
Lemma n2ln169 : StartupHSMach.HSM.lin 2 n2q_167 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e169 : CK 2832 n2st_167 n2q_167 = CK 2830 n2st_169 n2q_169.
Proof. pose proof n2pc169 as H0. unfold n2r_169 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2830 2832 None n2st_167 n2q_167 n2st_169 hz2 n2ln169 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_167) with n2q_169 in H. exact H. Qed.
Definition n2r_171 : cres := CK 2830 n2st_169 (StartupHSMach.HSM.cutl HZ 2 n2q_169).
Local Strategy expand [n2r_171].
Definition n2st_171 : acs := StartupHSMach.HSM.hole_st n2r_171 n2st_169.
Local Strategy expand [n2st_171].
Definition n2q_171 : plan := StartupHSMach.HSM.rest 2 n2q_169.
Local Strategy expand [n2q_171].
Lemma n2pc171 : n2r_171 = CErr 4 (PHandoff HZ) n2st_171.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_171)). Qed.
Lemma n2ln171 : StartupHSMach.HSM.lin 2 n2q_169 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e171 : CK 2830 n2st_169 n2q_169 = CK 2828 n2st_171 n2q_171.
Proof. pose proof n2pc171 as H0. unfold n2r_171 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2828 2830 None n2st_169 n2q_169 n2st_171 hz2 n2ln171 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_169) with n2q_171 in H. exact H. Qed.
Definition n2r_173 : cres := CK 2828 n2st_171 (StartupHSMach.HSM.cutl HZ 2 n2q_171).
Local Strategy expand [n2r_173].
Definition n2st_173 : acs := StartupHSMach.HSM.hole_st n2r_173 n2st_171.
Local Strategy expand [n2st_173].
Definition n2q_173 : plan := StartupHSMach.HSM.rest 2 n2q_171.
Local Strategy expand [n2q_173].
Lemma n2pc173 : n2r_173 = CErr 4 (PHandoff HZ) n2st_173.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_173)). Qed.
Lemma n2ln173 : StartupHSMach.HSM.lin 2 n2q_171 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e173 : CK 2828 n2st_171 n2q_171 = CK 2826 n2st_173 n2q_173.
Proof. pose proof n2pc173 as H0. unfold n2r_173 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2826 2828 None n2st_171 n2q_171 n2st_173 hz2 n2ln173 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_171) with n2q_173 in H. exact H. Qed.
Definition n2r_175 : cres := CK 2826 n2st_173 (StartupHSMach.HSM.cutl HZ 2 n2q_173).
Local Strategy expand [n2r_175].
Definition n2st_175 : acs := StartupHSMach.HSM.hole_st n2r_175 n2st_173.
Local Strategy expand [n2st_175].
Definition n2q_175 : plan := StartupHSMach.HSM.rest 2 n2q_173.
Local Strategy expand [n2q_175].
Lemma n2pc175 : n2r_175 = CErr 4 (PHandoff HZ) n2st_175.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_175)). Qed.
Lemma n2ln175 : StartupHSMach.HSM.lin 2 n2q_173 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e175 : CK 2826 n2st_173 n2q_173 = CK 2824 n2st_175 n2q_175.
Proof. pose proof n2pc175 as H0. unfold n2r_175 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2824 2826 None n2st_173 n2q_173 n2st_175 hz2 n2ln175 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_173) with n2q_175 in H. exact H. Qed.
Definition n2r_177 : cres := CK 2824 n2st_175 (StartupHSMach.HSM.cutl HZ 2 n2q_175).
Local Strategy expand [n2r_177].
Definition n2st_177 : acs := StartupHSMach.HSM.hole_st n2r_177 n2st_175.
Local Strategy expand [n2st_177].
Definition n2q_177 : plan := StartupHSMach.HSM.rest 2 n2q_175.
Local Strategy expand [n2q_177].
Lemma n2pc177 : n2r_177 = CErr 4 (PHandoff HZ) n2st_177.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_177)). Qed.
Lemma n2ln177 : StartupHSMach.HSM.lin 2 n2q_175 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e177 : CK 2824 n2st_175 n2q_175 = CK 2822 n2st_177 n2q_177.
Proof. pose proof n2pc177 as H0. unfold n2r_177 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2822 2824 None n2st_175 n2q_175 n2st_177 hz2 n2ln177 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_175) with n2q_177 in H. exact H. Qed.
Definition n2r_179 : cres := CK 2822 n2st_177 (StartupHSMach.HSM.cutl HZ 2 n2q_177).
Local Strategy expand [n2r_179].
Definition n2st_179 : acs := StartupHSMach.HSM.hole_st n2r_179 n2st_177.
Local Strategy expand [n2st_179].
Definition n2q_179 : plan := StartupHSMach.HSM.rest 2 n2q_177.
Local Strategy expand [n2q_179].
Lemma n2pc179 : n2r_179 = CErr 4 (PHandoff HZ) n2st_179.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_179)). Qed.
Lemma n2ln179 : StartupHSMach.HSM.lin 2 n2q_177 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e179 : CK 2822 n2st_177 n2q_177 = CK 2820 n2st_179 n2q_179.
Proof. pose proof n2pc179 as H0. unfold n2r_179 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2820 2822 None n2st_177 n2q_177 n2st_179 hz2 n2ln179 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_177) with n2q_179 in H. exact H. Qed.
Definition n2r_181 : cres := CK 2820 n2st_179 (StartupHSMach.HSM.cutl HZ 2 n2q_179).
Local Strategy expand [n2r_181].
Definition n2st_181 : acs := StartupHSMach.HSM.hole_st n2r_181 n2st_179.
Local Strategy expand [n2st_181].
Definition n2q_181 : plan := StartupHSMach.HSM.rest 2 n2q_179.
Local Strategy expand [n2q_181].
Lemma n2pc181 : n2r_181 = CErr 4 (PHandoff HZ) n2st_181.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_181)). Qed.
Lemma n2ln181 : StartupHSMach.HSM.lin 2 n2q_179 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e181 : CK 2820 n2st_179 n2q_179 = CK 2818 n2st_181 n2q_181.
Proof. pose proof n2pc181 as H0. unfold n2r_181 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2818 2820 None n2st_179 n2q_179 n2st_181 hz2 n2ln181 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_179) with n2q_181 in H. exact H. Qed.
Definition n2r_183 : cres := CK 2818 n2st_181 (StartupHSMach.HSM.cutl HZ 2 n2q_181).
Local Strategy expand [n2r_183].
Definition n2st_183 : acs := StartupHSMach.HSM.hole_st n2r_183 n2st_181.
Local Strategy expand [n2st_183].
Definition n2q_183 : plan := StartupHSMach.HSM.rest 2 n2q_181.
Local Strategy expand [n2q_183].
Lemma n2pc183 : n2r_183 = CErr 4 (PHandoff HZ) n2st_183.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_183)). Qed.
Lemma n2ln183 : StartupHSMach.HSM.lin 2 n2q_181 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e183 : CK 2818 n2st_181 n2q_181 = CK 2816 n2st_183 n2q_183.
Proof. pose proof n2pc183 as H0. unfold n2r_183 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2816 2818 None n2st_181 n2q_181 n2st_183 hz2 n2ln183 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_181) with n2q_183 in H. exact H. Qed.
Definition n2r_185 : cres := CK 2816 n2st_183 (StartupHSMach.HSM.cutl HZ 2 n2q_183).
Local Strategy expand [n2r_185].
Definition n2st_185 : acs := StartupHSMach.HSM.hole_st n2r_185 n2st_183.
Local Strategy expand [n2st_185].
Definition n2q_185 : plan := StartupHSMach.HSM.rest 2 n2q_183.
Local Strategy expand [n2q_185].
Lemma n2pc185 : n2r_185 = CErr 4 (PHandoff HZ) n2st_185.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_185)). Qed.
Lemma n2ln185 : StartupHSMach.HSM.lin 2 n2q_183 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e185 : CK 2816 n2st_183 n2q_183 = CK 2814 n2st_185 n2q_185.
Proof. pose proof n2pc185 as H0. unfold n2r_185 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2814 2816 None n2st_183 n2q_183 n2st_185 hz2 n2ln185 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_183) with n2q_185 in H. exact H. Qed.
Definition n2r_187 : cres := CK 2814 n2st_185 (StartupHSMach.HSM.cutl HZ 2 n2q_185).
Local Strategy expand [n2r_187].
Definition n2st_187 : acs := StartupHSMach.HSM.hole_st n2r_187 n2st_185.
Local Strategy expand [n2st_187].
Definition n2q_187 : plan := StartupHSMach.HSM.rest 2 n2q_185.
Local Strategy expand [n2q_187].
Lemma n2pc187 : n2r_187 = CErr 4 (PHandoff HZ) n2st_187.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_187)). Qed.
Lemma n2ln187 : StartupHSMach.HSM.lin 2 n2q_185 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e187 : CK 2814 n2st_185 n2q_185 = CK 2812 n2st_187 n2q_187.
Proof. pose proof n2pc187 as H0. unfold n2r_187 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2812 2814 None n2st_185 n2q_185 n2st_187 hz2 n2ln187 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_185) with n2q_187 in H. exact H. Qed.
Definition n2r_189 : cres := CK 2812 n2st_187 (StartupHSMach.HSM.cutl HZ 2 n2q_187).
Local Strategy expand [n2r_189].
Definition n2st_189 : acs := StartupHSMach.HSM.hole_st n2r_189 n2st_187.
Local Strategy expand [n2st_189].
Definition n2q_189 : plan := StartupHSMach.HSM.rest 2 n2q_187.
Local Strategy expand [n2q_189].
Lemma n2pc189 : n2r_189 = CErr 4 (PHandoff HZ) n2st_189.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_189)). Qed.
Lemma n2ln189 : StartupHSMach.HSM.lin 2 n2q_187 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e189 : CK 2812 n2st_187 n2q_187 = CK 2810 n2st_189 n2q_189.
Proof. pose proof n2pc189 as H0. unfold n2r_189 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2810 2812 None n2st_187 n2q_187 n2st_189 hz2 n2ln189 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_187) with n2q_189 in H. exact H. Qed.
Definition n2r_191 : cres := CK 2810 n2st_189 (StartupHSMach.HSM.cutl HZ 2 n2q_189).
Local Strategy expand [n2r_191].
Definition n2st_191 : acs := StartupHSMach.HSM.hole_st n2r_191 n2st_189.
Local Strategy expand [n2st_191].
Definition n2q_191 : plan := StartupHSMach.HSM.rest 2 n2q_189.
Local Strategy expand [n2q_191].
Lemma n2pc191 : n2r_191 = CErr 4 (PHandoff HZ) n2st_191.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_191)). Qed.
Lemma n2ln191 : StartupHSMach.HSM.lin 2 n2q_189 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e191 : CK 2810 n2st_189 n2q_189 = CK 2808 n2st_191 n2q_191.
Proof. pose proof n2pc191 as H0. unfold n2r_191 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2808 2810 None n2st_189 n2q_189 n2st_191 hz2 n2ln191 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_189) with n2q_191 in H. exact H. Qed.
Definition n2r_193 : cres := CK 2808 n2st_191 (StartupHSMach.HSM.cutl HZ 2 n2q_191).
Local Strategy expand [n2r_193].
Definition n2st_193 : acs := StartupHSMach.HSM.hole_st n2r_193 n2st_191.
Local Strategy expand [n2st_193].
Definition n2q_193 : plan := StartupHSMach.HSM.rest 2 n2q_191.
Local Strategy expand [n2q_193].
Lemma n2pc193 : n2r_193 = CErr 4 (PHandoff HZ) n2st_193.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_193)). Qed.
Lemma n2ln193 : StartupHSMach.HSM.lin 2 n2q_191 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e193 : CK 2808 n2st_191 n2q_191 = CK 2806 n2st_193 n2q_193.
Proof. pose proof n2pc193 as H0. unfold n2r_193 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2806 2808 None n2st_191 n2q_191 n2st_193 hz2 n2ln193 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_191) with n2q_193 in H. exact H. Qed.
Definition n2r_195 : cres := CK 2806 n2st_193 (StartupHSMach.HSM.cutl HZ 2 n2q_193).
Local Strategy expand [n2r_195].
Definition n2st_195 : acs := StartupHSMach.HSM.hole_st n2r_195 n2st_193.
Local Strategy expand [n2st_195].
Definition n2q_195 : plan := StartupHSMach.HSM.rest 2 n2q_193.
Local Strategy expand [n2q_195].
Lemma n2pc195 : n2r_195 = CErr 4 (PHandoff HZ) n2st_195.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_195)). Qed.
Lemma n2ln195 : StartupHSMach.HSM.lin 2 n2q_193 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e195 : CK 2806 n2st_193 n2q_193 = CK 2804 n2st_195 n2q_195.
Proof. pose proof n2pc195 as H0. unfold n2r_195 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2804 2806 None n2st_193 n2q_193 n2st_195 hz2 n2ln195 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_193) with n2q_195 in H. exact H. Qed.
Definition n2r_197 : cres := CK 2804 n2st_195 (StartupHSMach.HSM.cutl HZ 2 n2q_195).
Local Strategy expand [n2r_197].
Definition n2st_197 : acs := StartupHSMach.HSM.hole_st n2r_197 n2st_195.
Local Strategy expand [n2st_197].
Definition n2q_197 : plan := StartupHSMach.HSM.rest 2 n2q_195.
Local Strategy expand [n2q_197].
Lemma n2pc197 : n2r_197 = CErr 4 (PHandoff HZ) n2st_197.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_197)). Qed.
Lemma n2ln197 : StartupHSMach.HSM.lin 2 n2q_195 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e197 : CK 2804 n2st_195 n2q_195 = CK 2802 n2st_197 n2q_197.
Proof. pose proof n2pc197 as H0. unfold n2r_197 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2802 2804 None n2st_195 n2q_195 n2st_197 hz2 n2ln197 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_195) with n2q_197 in H. exact H. Qed.
Definition n2r_199 : cres := CK 2802 n2st_197 (StartupHSMach.HSM.cutl HZ 2 n2q_197).
Local Strategy expand [n2r_199].
Definition n2st_199 : acs := StartupHSMach.HSM.hole_st n2r_199 n2st_197.
Local Strategy expand [n2st_199].
Definition n2q_199 : plan := StartupHSMach.HSM.rest 2 n2q_197.
Local Strategy expand [n2q_199].
Lemma n2pc199 : n2r_199 = CErr 4 (PHandoff HZ) n2st_199.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_199)). Qed.
Lemma n2ln199 : StartupHSMach.HSM.lin 2 n2q_197 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e199 : CK 2802 n2st_197 n2q_197 = CK 2800 n2st_199 n2q_199.
Proof. pose proof n2pc199 as H0. unfold n2r_199 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2800 2802 None n2st_197 n2q_197 n2st_199 hz2 n2ln199 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_197) with n2q_199 in H. exact H. Qed.
Definition n2r_201 : cres := CK 2800 n2st_199 (StartupHSMach.HSM.cutl HZ 2 n2q_199).
Local Strategy expand [n2r_201].
Definition n2st_201 : acs := StartupHSMach.HSM.hole_st n2r_201 n2st_199.
Local Strategy expand [n2st_201].
Definition n2q_201 : plan := StartupHSMach.HSM.rest 2 n2q_199.
Local Strategy expand [n2q_201].
Lemma n2pc201 : n2r_201 = CErr 4 (PHandoff HZ) n2st_201.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_201)). Qed.
Lemma n2ln201 : StartupHSMach.HSM.lin 2 n2q_199 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e201 : CK 2800 n2st_199 n2q_199 = CK 2798 n2st_201 n2q_201.
Proof. pose proof n2pc201 as H0. unfold n2r_201 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2798 2800 None n2st_199 n2q_199 n2st_201 hz2 n2ln201 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_199) with n2q_201 in H. exact H. Qed.
Definition n2r_203 : cres := CK 2798 n2st_201 (StartupHSMach.HSM.cutl HZ 2 n2q_201).
Local Strategy expand [n2r_203].
Definition n2st_203 : acs := StartupHSMach.HSM.hole_st n2r_203 n2st_201.
Local Strategy expand [n2st_203].
Definition n2q_203 : plan := StartupHSMach.HSM.rest 2 n2q_201.
Local Strategy expand [n2q_203].
Lemma n2pc203 : n2r_203 = CErr 4 (PHandoff HZ) n2st_203.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_203)). Qed.
Lemma n2ln203 : StartupHSMach.HSM.lin 2 n2q_201 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e203 : CK 2798 n2st_201 n2q_201 = CK 2796 n2st_203 n2q_203.
Proof. pose proof n2pc203 as H0. unfold n2r_203 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2796 2798 None n2st_201 n2q_201 n2st_203 hz2 n2ln203 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_201) with n2q_203 in H. exact H. Qed.
Definition n2r_205 : cres := CK 2796 n2st_203 (StartupHSMach.HSM.cutl HZ 2 n2q_203).
Local Strategy expand [n2r_205].
Definition n2st_205 : acs := StartupHSMach.HSM.hole_st n2r_205 n2st_203.
Local Strategy expand [n2st_205].
Definition n2q_205 : plan := StartupHSMach.HSM.rest 2 n2q_203.
Local Strategy expand [n2q_205].
Lemma n2pc205 : n2r_205 = CErr 4 (PHandoff HZ) n2st_205.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_205)). Qed.
Lemma n2ln205 : StartupHSMach.HSM.lin 2 n2q_203 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e205 : CK 2796 n2st_203 n2q_203 = CK 2794 n2st_205 n2q_205.
Proof. pose proof n2pc205 as H0. unfold n2r_205 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2794 2796 None n2st_203 n2q_203 n2st_205 hz2 n2ln205 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_203) with n2q_205 in H. exact H. Qed.
Definition n2r_207 : cres := CK 2794 n2st_205 (StartupHSMach.HSM.cutl HZ 2 n2q_205).
Local Strategy expand [n2r_207].
Definition n2st_207 : acs := StartupHSMach.HSM.hole_st n2r_207 n2st_205.
Local Strategy expand [n2st_207].
Definition n2q_207 : plan := StartupHSMach.HSM.rest 2 n2q_205.
Local Strategy expand [n2q_207].
Lemma n2pc207 : n2r_207 = CErr 4 (PHandoff HZ) n2st_207.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_207)). Qed.
Lemma n2ln207 : StartupHSMach.HSM.lin 2 n2q_205 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e207 : CK 2794 n2st_205 n2q_205 = CK 2792 n2st_207 n2q_207.
Proof. pose proof n2pc207 as H0. unfold n2r_207 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2792 2794 None n2st_205 n2q_205 n2st_207 hz2 n2ln207 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_205) with n2q_207 in H. exact H. Qed.
Definition n2r_209 : cres := CK 2792 n2st_207 (StartupHSMach.HSM.cutl HZ 2 n2q_207).
Local Strategy expand [n2r_209].
Definition n2st_209 : acs := StartupHSMach.HSM.hole_st n2r_209 n2st_207.
Local Strategy expand [n2st_209].
Definition n2q_209 : plan := StartupHSMach.HSM.rest 2 n2q_207.
Local Strategy expand [n2q_209].
Lemma n2pc209 : n2r_209 = CErr 4 (PHandoff HZ) n2st_209.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_209)). Qed.
Lemma n2ln209 : StartupHSMach.HSM.lin 2 n2q_207 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e209 : CK 2792 n2st_207 n2q_207 = CK 2790 n2st_209 n2q_209.
Proof. pose proof n2pc209 as H0. unfold n2r_209 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2790 2792 None n2st_207 n2q_207 n2st_209 hz2 n2ln209 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_207) with n2q_209 in H. exact H. Qed.
Definition n2r_211 : cres := CK 2790 n2st_209 (StartupHSMach.HSM.cutl HZ 2 n2q_209).
Local Strategy expand [n2r_211].
Definition n2st_211 : acs := StartupHSMach.HSM.hole_st n2r_211 n2st_209.
Local Strategy expand [n2st_211].
Definition n2q_211 : plan := StartupHSMach.HSM.rest 2 n2q_209.
Local Strategy expand [n2q_211].
Lemma n2pc211 : n2r_211 = CErr 4 (PHandoff HZ) n2st_211.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_211)). Qed.
Lemma n2ln211 : StartupHSMach.HSM.lin 2 n2q_209 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e211 : CK 2790 n2st_209 n2q_209 = CK 2788 n2st_211 n2q_211.
Proof. pose proof n2pc211 as H0. unfold n2r_211 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2788 2790 None n2st_209 n2q_209 n2st_211 hz2 n2ln211 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_209) with n2q_211 in H. exact H. Qed.
Definition n2r_213 : cres := CK 2788 n2st_211 (StartupHSMach.HSM.cutl HZ 2 n2q_211).
Local Strategy expand [n2r_213].
Definition n2st_213 : acs := StartupHSMach.HSM.hole_st n2r_213 n2st_211.
Local Strategy expand [n2st_213].
Definition n2q_213 : plan := StartupHSMach.HSM.rest 2 n2q_211.
Local Strategy expand [n2q_213].
Lemma n2pc213 : n2r_213 = CErr 4 (PHandoff HZ) n2st_213.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_213)). Qed.
Lemma n2ln213 : StartupHSMach.HSM.lin 2 n2q_211 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e213 : CK 2788 n2st_211 n2q_211 = CK 2786 n2st_213 n2q_213.
Proof. pose proof n2pc213 as H0. unfold n2r_213 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2786 2788 None n2st_211 n2q_211 n2st_213 hz2 n2ln213 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_211) with n2q_213 in H. exact H. Qed.
Definition n2r_215 : cres := CK 2786 n2st_213 (StartupHSMach.HSM.cutl HZ 2 n2q_213).
Local Strategy expand [n2r_215].
Definition n2st_215 : acs := StartupHSMach.HSM.hole_st n2r_215 n2st_213.
Local Strategy expand [n2st_215].
Definition n2q_215 : plan := StartupHSMach.HSM.rest 2 n2q_213.
Local Strategy expand [n2q_215].
Lemma n2pc215 : n2r_215 = CErr 4 (PHandoff HZ) n2st_215.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_215)). Qed.
Lemma n2ln215 : StartupHSMach.HSM.lin 2 n2q_213 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e215 : CK 2786 n2st_213 n2q_213 = CK 2784 n2st_215 n2q_215.
Proof. pose proof n2pc215 as H0. unfold n2r_215 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2784 2786 None n2st_213 n2q_213 n2st_215 hz2 n2ln215 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_213) with n2q_215 in H. exact H. Qed.
Definition n2r_217 : cres := CK 2784 n2st_215 (StartupHSMach.HSM.cutl HZ 2 n2q_215).
Local Strategy expand [n2r_217].
Definition n2st_217 : acs := StartupHSMach.HSM.hole_st n2r_217 n2st_215.
Local Strategy expand [n2st_217].
Definition n2q_217 : plan := StartupHSMach.HSM.rest 2 n2q_215.
Local Strategy expand [n2q_217].
Lemma n2pc217 : n2r_217 = CErr 4 (PHandoff HZ) n2st_217.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_217)). Qed.
Lemma n2ln217 : StartupHSMach.HSM.lin 2 n2q_215 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e217 : CK 2784 n2st_215 n2q_215 = CK 2782 n2st_217 n2q_217.
Proof. pose proof n2pc217 as H0. unfold n2r_217 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2782 2784 None n2st_215 n2q_215 n2st_217 hz2 n2ln217 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_215) with n2q_217 in H. exact H. Qed.
Definition n2r_219 : cres := CK 2782 n2st_217 (StartupHSMach.HSM.cutl HZ 2 n2q_217).
Local Strategy expand [n2r_219].
Definition n2st_219 : acs := StartupHSMach.HSM.hole_st n2r_219 n2st_217.
Local Strategy expand [n2st_219].
Definition n2q_219 : plan := StartupHSMach.HSM.rest 2 n2q_217.
Local Strategy expand [n2q_219].
Lemma n2pc219 : n2r_219 = CErr 4 (PHandoff HZ) n2st_219.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_219)). Qed.
Lemma n2ln219 : StartupHSMach.HSM.lin 2 n2q_217 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e219 : CK 2782 n2st_217 n2q_217 = CK 2780 n2st_219 n2q_219.
Proof. pose proof n2pc219 as H0. unfold n2r_219 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2780 2782 None n2st_217 n2q_217 n2st_219 hz2 n2ln219 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_217) with n2q_219 in H. exact H. Qed.
Definition n2r_221 : cres := CK 2780 n2st_219 (StartupHSMach.HSM.cutl HZ 2 n2q_219).
Local Strategy expand [n2r_221].
Definition n2st_221 : acs := StartupHSMach.HSM.hole_st n2r_221 n2st_219.
Local Strategy expand [n2st_221].
Definition n2q_221 : plan := StartupHSMach.HSM.rest 2 n2q_219.
Local Strategy expand [n2q_221].
Lemma n2pc221 : n2r_221 = CErr 4 (PHandoff HZ) n2st_221.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_221)). Qed.
Lemma n2ln221 : StartupHSMach.HSM.lin 2 n2q_219 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e221 : CK 2780 n2st_219 n2q_219 = CK 2778 n2st_221 n2q_221.
Proof. pose proof n2pc221 as H0. unfold n2r_221 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2778 2780 None n2st_219 n2q_219 n2st_221 hz2 n2ln221 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_219) with n2q_221 in H. exact H. Qed.
Definition n2r_223 : cres := CK 2778 n2st_221 (StartupHSMach.HSM.cutl HZ 2 n2q_221).
Local Strategy expand [n2r_223].
Definition n2st_223 : acs := StartupHSMach.HSM.hole_st n2r_223 n2st_221.
Local Strategy expand [n2st_223].
Definition n2q_223 : plan := StartupHSMach.HSM.rest 2 n2q_221.
Local Strategy expand [n2q_223].
Lemma n2pc223 : n2r_223 = CErr 4 (PHandoff HZ) n2st_223.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_223)). Qed.
Lemma n2ln223 : StartupHSMach.HSM.lin 2 n2q_221 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e223 : CK 2778 n2st_221 n2q_221 = CK 2776 n2st_223 n2q_223.
Proof. pose proof n2pc223 as H0. unfold n2r_223 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2776 2778 None n2st_221 n2q_221 n2st_223 hz2 n2ln223 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_221) with n2q_223 in H. exact H. Qed.
Definition n2r_225 : cres := CK 2776 n2st_223 (StartupHSMach.HSM.cutl HZ 2 n2q_223).
Local Strategy expand [n2r_225].
Definition n2st_225 : acs := StartupHSMach.HSM.hole_st n2r_225 n2st_223.
Local Strategy expand [n2st_225].
Definition n2q_225 : plan := StartupHSMach.HSM.rest 2 n2q_223.
Local Strategy expand [n2q_225].
Lemma n2pc225 : n2r_225 = CErr 4 (PHandoff HZ) n2st_225.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_225)). Qed.
Lemma n2ln225 : StartupHSMach.HSM.lin 2 n2q_223 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e225 : CK 2776 n2st_223 n2q_223 = CK 2774 n2st_225 n2q_225.
Proof. pose proof n2pc225 as H0. unfold n2r_225 in H0. pose proof (StartupHSMach.HSM.cut_step ASEGS ITv ASAN 453 LIMIT_T (XNS ASEGS ASAN 453 LIMIT_T) AsanStartup.XE0 AsanStartup.XB0 HSr 0 BF HZ 2 2774 2776 None n2st_223 n2q_223 n2st_225 hz2 n2ln225 eq_refl H0) as H. change (StartupHSMach.HSM.rest 2 n2q_223) with n2q_225 in H. exact H. Qed.
Definition n2xz_1 : acs := Eval vm_compute in StartupHSMach.HSM.kn_set_exact n2st_225 [].
Definition n2xk_1_0 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_225) 0 8 (length (kn n2st_225)).
Definition n2xk_1_1 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_225) 1 8 (length (kn n2st_225)).
Definition n2xk_1_2 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_225) 2 8 (length (kn n2st_225)).
Definition n2xk_1_3 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_225) 3 8 (length (kn n2st_225)).
Definition n2xk_1_4 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_225) 4 8 (length (kn n2st_225)).
Definition n2xk_1_5 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_225) 5 8 (length (kn n2st_225)).
Definition n2xk_1_6 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_225) 6 8 (length (kn n2st_225)).
Definition n2xk_1_7 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2st_225) 7 8 (length (kn n2st_225)).
Definition n2xs_1 : acs := StartupHSMach.HSM.kn_set_exact n2xz_1 (concat [n2xk_1_0; n2xk_1_1; n2xk_1_2; n2xk_1_3; n2xk_1_4; n2xk_1_5; n2xk_1_6; n2xk_1_7]).
Definition n2xq_1 : plan := Eval vm_compute in n2q_225.
Lemma n2xsE_1 : n2st_225 = n2xs_1.
Proof. vm_cast_no_check (@eq_refl acs n2xs_1). Qed.
Lemma n2xqE_1 : n2q_225 = n2xq_1.
Proof. vm_cast_no_check (@eq_refl plan n2xq_1). Qed.
Lemma n2xe_1 : CK 2774 n2st_225 n2q_225 = CK 2774 n2xs_1 n2xq_1.
Proof. exact (f_equal2 (fun s q => CK 2774 s q) n2xsE_1 n2xqE_1). Qed.
Definition n2xz_3 : acs := Eval vm_compute in StartupHSMach.HSM.kn_set_exact n2sb_1 [].
Definition n2xk_3_0 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2sb_1) 0 8 (length (kn n2sb_1)).
Definition n2xk_3_1 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2sb_1) 1 8 (length (kn n2sb_1)).
Definition n2xk_3_2 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2sb_1) 2 8 (length (kn n2sb_1)).
Definition n2xk_3_3 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2sb_1) 3 8 (length (kn n2sb_1)).
Definition n2xk_3_4 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2sb_1) 4 8 (length (kn n2sb_1)).
Definition n2xk_3_5 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2sb_1) 5 8 (length (kn n2sb_1)).
Definition n2xk_3_6 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2sb_1) 6 8 (length (kn n2sb_1)).
Definition n2xk_3_7 : list kentry := Eval vm_compute in StartupHSMach.HSM.win (kn n2sb_1) 7 8 (length (kn n2sb_1)).
Definition n2xs_3 : acs := StartupHSMach.HSM.kn_set_exact n2xz_3 (concat [n2xk_3_0; n2xk_3_1; n2xk_3_2; n2xk_3_3; n2xk_3_4; n2xk_3_5; n2xk_3_6; n2xk_3_7]).
Definition n2xq_3 : plan := Eval vm_compute in n2qb_1.
Lemma n2xsE_3 : n2sb_1 = n2xs_3.
Proof. vm_cast_no_check (@eq_refl acs n2xs_3). Qed.
Lemma n2xqE_3 : n2qb_1 = n2xq_3.
Proof. vm_cast_no_check (@eq_refl plan n2xq_3). Qed.
Lemma n2xe_3 : CK 2998 n2sb_1 n2qb_1 = CK 2998 n2xs_3 n2xq_3.
Proof. exact (f_equal2 (fun s q => CK 2998 s q) n2xsE_3 n2xqE_3). Qed.
