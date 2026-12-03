(* SPDX-License-Identifier: MIT *)
(* Part 5 of 5 of AsanStartupCertN2fT's run (the target-limit twin: the same check at LIMIT_T) on the ASan+UBSan image for CONFIG_RSEQ = false (stage 2, startup2_plan),
   checked in the kernel piece by piece: every piece state is a plain Definition and every piece lemma is about the
   piece's own constant, so each piece is computed once; the pieces are joined by StartupHSMach.cut_step /
   check_split_*, AsanStartupCertNCm.split_both_c and StartupHSRunCut.rcut_prun_step. A state that the next part
   needs is read back once into a literal, with its equation. The literal table of StartupHSTab2_4.HST2L is forced once. The last part joins the paths: n2cert_f is the stage-2 statement with the computed shape n2sh_f. *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require AxSymExec3B.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlanCore. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import StartupPlan2Asan. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanHoleStates. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanHSChains.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require StartupHSMach StartupHSRunCut AsanStartupCertNCm AsanStartupCertN2k.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require StartupHSTab2_4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require AsanStartupCertN2fT1 AsanStartupCertN2fT2 AsanStartupCertN2fT3 AsanStartupCertN2fT4.
Import ListNotations. Import AX2. Import AP. Import AHS.
Open Scope Z_scope.

Local Notation HZ := StartupHSMach.HSM.HZ.
Local Notation ITv := StartupHSTab2_4.HST2L.IT2L.
Local Notation HSr := (AHC.HS2 false).
(* chk's step budget (AsanHoleStates.chk's bfuel, a nat count, not an address), StartupHSMach's named constant *)
Local Notation BF := StartupHSMach.HSM.BFUEL.
Local Notation LIMIT_T := LinuxProcessSemantics.LinuxProcessSem.State.target_alloc_limit.
Local Notation CK F cs p := (check SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF F None cs p).

Definition n2wt : bool := Eval vm_compute in StartupHSMach.HSM.warm StartupHSTab2_4.HST2L.IT2L.
Lemma hz2 : HSr HZ = None.
Proof. vm_cast_no_check (@eq_refl (option acs) None). Qed.

Definition n2bc_652 := StartupHSRunCut.RCUT.rcut_bc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2xs_5.
Local Strategy expand [n2bc_652].
Definition n2kx_652 := StartupHSRunCut.RCUT.rcut_kx OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2xs_5.
Local Strategy expand [n2kx_652].
Definition n2l_652_1 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_652 n2kx_652 ITv 0 (AsanStartupCertNCm.NCM.pr_stops OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2xq_5 ++ STOPS BOTH) 40 (StartupHSRunCut.RCUT.rcut_start OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2xs_5).
Local Strategy expand [n2l_652_1].
Lemma n2w652_1 : AsanStartupCertNCm.NCM.warm_rcl n2l_652_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_652_2 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_652 n2kx_652 ITv 0 (AsanStartupCertNCm.NCM.pr_stops OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2xq_5 ++ STOPS BOTH) 40 n2l_652_1.
Local Strategy expand [n2l_652_2].
Lemma n2w652_2 : AsanStartupCertNCm.NCM.warm_rcl n2l_652_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_652_3 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_652 n2kx_652 ITv 0 (AsanStartupCertNCm.NCM.pr_stops OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2xq_5 ++ STOPS BOTH) 40 n2l_652_2.
Local Strategy expand [n2l_652_3].
Lemma n2w652_3 : AsanStartupCertNCm.NCM.warm_rcl n2l_652_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_652_4 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_652 n2kx_652 ITv 0 (AsanStartupCertNCm.NCM.pr_stops OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2xq_5 ++ STOPS BOTH) 40 n2l_652_3.
Local Strategy expand [n2l_652_4].
Lemma n2w652_4 : AsanStartupCertNCm.NCM.warm_rcl n2l_652_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_652_5 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_652 n2kx_652 ITv 0 (AsanStartupCertNCm.NCM.pr_stops OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2xq_5 ++ STOPS BOTH) 40 n2l_652_4.
Local Strategy expand [n2l_652_5].
Lemma n2w652_5 : AsanStartupCertNCm.NCM.warm_rcl n2l_652_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_652_6 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_652 n2kx_652 ITv 0 (AsanStartupCertNCm.NCM.pr_stops OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2xq_5 ++ STOPS BOTH) 40 n2l_652_5.
Local Strategy expand [n2l_652_6].
Lemma n2w652_6 : AsanStartupCertNCm.NCM.warm_rcl n2l_652_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_652_7 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_652 n2kx_652 ITv 0 (AsanStartupCertNCm.NCM.pr_stops OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2xq_5 ++ STOPS BOTH) 40 n2l_652_6.
Local Strategy expand [n2l_652_7].
Lemma n2w652_7 : AsanStartupCertNCm.NCM.warm_rcl n2l_652_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_652_8 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_652 n2kx_652 ITv 0 (AsanStartupCertNCm.NCM.pr_stops OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2xq_5 ++ STOPS BOTH) 40 n2l_652_7.
Local Strategy expand [n2l_652_8].
Lemma n2w652_8 : AsanStartupCertNCm.NCM.warm_rcl n2l_652_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_652_9 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_652 n2kx_652 ITv 0 (AsanStartupCertNCm.NCM.pr_stops OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2xq_5 ++ STOPS BOTH) 40 n2l_652_8.
Local Strategy expand [n2l_652_9].
Lemma n2w652_9 : AsanStartupCertNCm.NCM.warm_rcl n2l_652_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_652_10 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_652 n2kx_652 ITv 0 (AsanStartupCertNCm.NCM.pr_stops OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2xq_5 ++ STOPS BOTH) 40 n2l_652_9.
Local Strategy expand [n2l_652_10].
Lemma n2w652_10 : AsanStartupCertNCm.NCM.warm_rcl n2l_652_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_652_11 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_652 n2kx_652 ITv 0 (AsanStartupCertNCm.NCM.pr_stops OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2xq_5 ++ STOPS BOTH) 40 n2l_652_10.
Local Strategy expand [n2l_652_11].
Lemma n2w652_11 : AsanStartupCertNCm.NCM.warm_rcl n2l_652_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_652_12 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_652 n2kx_652 ITv 0 (AsanStartupCertNCm.NCM.pr_stops OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2xq_5 ++ STOPS BOTH) 40 n2l_652_11.
Local Strategy expand [n2l_652_12].
Lemma n2w652_12 : AsanStartupCertNCm.NCM.warm_rcl n2l_652_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_652_13 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_652 n2kx_652 ITv 0 (AsanStartupCertNCm.NCM.pr_stops OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2xq_5 ++ STOPS BOTH) 40 n2l_652_12.
Local Strategy expand [n2l_652_13].
Lemma n2w652_13 : AsanStartupCertNCm.NCM.warm_rcl n2l_652_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_652_14 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_652 n2kx_652 ITv 0 (AsanStartupCertNCm.NCM.pr_stops OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2xq_5 ++ STOPS BOTH) 40 n2l_652_13.
Local Strategy expand [n2l_652_14].
Lemma n2w652_14 : AsanStartupCertNCm.NCM.warm_rcl n2l_652_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_652_15 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_652 n2kx_652 ITv 0 (AsanStartupCertNCm.NCM.pr_stops OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2xq_5 ++ STOPS BOTH) 40 n2l_652_14.
Local Strategy expand [n2l_652_15].
Lemma n2w652_15 : AsanStartupCertNCm.NCM.warm_rcl n2l_652_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_652_16 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_652 n2kx_652 ITv 0 (AsanStartupCertNCm.NCM.pr_stops OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2xq_5 ++ STOPS BOTH) 40 n2l_652_15.
Local Strategy expand [n2l_652_16].
Lemma n2w652_16 : AsanStartupCertNCm.NCM.warm_rcl n2l_652_16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_652_17 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_652 n2kx_652 ITv 0 (AsanStartupCertNCm.NCM.pr_stops OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2xq_5 ++ STOPS BOTH) 40 n2l_652_16.
Local Strategy expand [n2l_652_17].
Lemma n2w652_17 : AsanStartupCertNCm.NCM.warm_rcl n2l_652_17 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_652_18 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_652 n2kx_652 ITv 0 (AsanStartupCertNCm.NCM.pr_stops OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2xq_5 ++ STOPS BOTH) 40 n2l_652_17.
Local Strategy expand [n2l_652_18].
Lemma n2w652_18 : AsanStartupCertNCm.NCM.warm_rcl n2l_652_18 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_652_19 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_652 n2kx_652 ITv 0 (AsanStartupCertNCm.NCM.pr_stops OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2xq_5 ++ STOPS BOTH) 40 n2l_652_18.
Local Strategy expand [n2l_652_19].
Lemma n2w652_19 : AsanStartupCertNCm.NCM.warm_rcl n2l_652_19 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_652_20 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_652 n2kx_652 ITv 0 (AsanStartupCertNCm.NCM.pr_stops OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2xq_5 ++ STOPS BOTH) 40 n2l_652_19.
Local Strategy expand [n2l_652_20].
Lemma n2w652_20 : AsanStartupCertNCm.NCM.warm_rcl n2l_652_20 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2fs_652 : sym_state := StartupHSRunCut.RCUT.rcut_fin SEGS n2bc_652 n2kx_652 ITv 0 (AsanStartupCertNCm.NCM.pr_stops OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2xq_5 ++ STOPS BOTH) (BF - (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40))))))))))))))))))))%nat) n2l_652_20.
Local Strategy expand [n2fs_652].
Lemma n2wf652 : StartupHSMach.HSM.warm_ss n2fs_652 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2lg_652 : list sentry := StartupHSMach.HSM.cl_log n2fs_652.
Local Strategy expand [n2lg_652].
Lemma n2wg652 : StartupHSMach.HSM.warm_list n2lg_652 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_652_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [n2xc_652_8].
Definition n2xc_652_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_652 (StartupHSMach.HSM.win n2lg_652 7 8 (length n2lg_652)) n2xc_652_8.
Local Strategy expand [n2xc_652_7].
Lemma n2wx652_7 : StartupHSMach.HSM.warm_pair n2xc_652_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_652_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_652 (StartupHSMach.HSM.win n2lg_652 6 8 (length n2lg_652)) n2xc_652_7.
Local Strategy expand [n2xc_652_6].
Lemma n2wx652_6 : StartupHSMach.HSM.warm_pair n2xc_652_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_652_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_652 (StartupHSMach.HSM.win n2lg_652 5 8 (length n2lg_652)) n2xc_652_6.
Local Strategy expand [n2xc_652_5].
Lemma n2wx652_5 : StartupHSMach.HSM.warm_pair n2xc_652_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_652_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_652 (StartupHSMach.HSM.win n2lg_652 4 8 (length n2lg_652)) n2xc_652_5.
Local Strategy expand [n2xc_652_4].
Lemma n2wx652_4 : StartupHSMach.HSM.warm_pair n2xc_652_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_652_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_652 (StartupHSMach.HSM.win n2lg_652 3 8 (length n2lg_652)) n2xc_652_4.
Local Strategy expand [n2xc_652_3].
Lemma n2wx652_3 : StartupHSMach.HSM.warm_pair n2xc_652_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_652_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_652 (StartupHSMach.HSM.win n2lg_652 2 8 (length n2lg_652)) n2xc_652_3.
Local Strategy expand [n2xc_652_2].
Lemma n2wx652_2 : StartupHSMach.HSM.warm_pair n2xc_652_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_652_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_652 (StartupHSMach.HSM.win n2lg_652 1 8 (length n2lg_652)) n2xc_652_2.
Local Strategy expand [n2xc_652_1].
Lemma n2wx652_1 : StartupHSMach.HSM.warm_pair n2xc_652_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_652_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_652 (StartupHSMach.HSM.win n2lg_652 0 8 (length n2lg_652)) n2xc_652_1.
Local Strategy expand [n2xc_652_0].
Lemma n2wx652_0 : StartupHSMach.HSM.warm_pair n2xc_652_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2xE652 : AxSymExec3B.AX2B.mk_stxs n2bc_652 n2lg_652 AxSymExec3B.AX2B.nt_empty = n2xc_652_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win n2bc_652 n2lg_652 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition n2sc_652 := StartupHSMach.HSM.cl_scan n2bc_652 n2fs_652 n2xc_652_0.
Local Strategy expand [n2sc_652].
Lemma n2ws652 : StartupHSMach.HSM.warm_pair n2sc_652 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2gl_652 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_652)) (fst n2xc_652_0).
Local Strategy expand [n2gl_652].
Lemma n2wl652 : AsanStartupCertN2k.N2K.warm_pt n2gl_652 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_652_0 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_652 (fst n2xc_652_0) n2gl_652 (StartupHSMach.HSM.win (s_know n2fs_652) 0 16 (length (s_know n2fs_652))) (StartupHSMach.HSM.win (fst (fst n2sc_652)) 0 16 (length (s_know n2fs_652))).
Local Strategy expand [n2en_652_0].
Lemma n2we652_0 : StartupHSMach.HSM.warm_list n2en_652_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_652_1 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_652 (fst n2xc_652_0) n2gl_652 (StartupHSMach.HSM.win (s_know n2fs_652) 1 16 (length (s_know n2fs_652))) (StartupHSMach.HSM.win (fst (fst n2sc_652)) 1 16 (length (s_know n2fs_652))).
Local Strategy expand [n2en_652_1].
Lemma n2we652_1 : StartupHSMach.HSM.warm_list n2en_652_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_652_2 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_652 (fst n2xc_652_0) n2gl_652 (StartupHSMach.HSM.win (s_know n2fs_652) 2 16 (length (s_know n2fs_652))) (StartupHSMach.HSM.win (fst (fst n2sc_652)) 2 16 (length (s_know n2fs_652))).
Local Strategy expand [n2en_652_2].
Lemma n2we652_2 : StartupHSMach.HSM.warm_list n2en_652_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_652_3 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_652 (fst n2xc_652_0) n2gl_652 (StartupHSMach.HSM.win (s_know n2fs_652) 3 16 (length (s_know n2fs_652))) (StartupHSMach.HSM.win (fst (fst n2sc_652)) 3 16 (length (s_know n2fs_652))).
Local Strategy expand [n2en_652_3].
Lemma n2we652_3 : StartupHSMach.HSM.warm_list n2en_652_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_652_4 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_652 (fst n2xc_652_0) n2gl_652 (StartupHSMach.HSM.win (s_know n2fs_652) 4 16 (length (s_know n2fs_652))) (StartupHSMach.HSM.win (fst (fst n2sc_652)) 4 16 (length (s_know n2fs_652))).
Local Strategy expand [n2en_652_4].
Lemma n2we652_4 : StartupHSMach.HSM.warm_list n2en_652_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_652_5 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_652 (fst n2xc_652_0) n2gl_652 (StartupHSMach.HSM.win (s_know n2fs_652) 5 16 (length (s_know n2fs_652))) (StartupHSMach.HSM.win (fst (fst n2sc_652)) 5 16 (length (s_know n2fs_652))).
Local Strategy expand [n2en_652_5].
Lemma n2we652_5 : StartupHSMach.HSM.warm_list n2en_652_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_652_6 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_652 (fst n2xc_652_0) n2gl_652 (StartupHSMach.HSM.win (s_know n2fs_652) 6 16 (length (s_know n2fs_652))) (StartupHSMach.HSM.win (fst (fst n2sc_652)) 6 16 (length (s_know n2fs_652))).
Local Strategy expand [n2en_652_6].
Lemma n2we652_6 : StartupHSMach.HSM.warm_list n2en_652_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_652_7 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_652 (fst n2xc_652_0) n2gl_652 (StartupHSMach.HSM.win (s_know n2fs_652) 7 16 (length (s_know n2fs_652))) (StartupHSMach.HSM.win (fst (fst n2sc_652)) 7 16 (length (s_know n2fs_652))).
Local Strategy expand [n2en_652_7].
Lemma n2we652_7 : StartupHSMach.HSM.warm_list n2en_652_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_652_8 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_652 (fst n2xc_652_0) n2gl_652 (StartupHSMach.HSM.win (s_know n2fs_652) 8 16 (length (s_know n2fs_652))) (StartupHSMach.HSM.win (fst (fst n2sc_652)) 8 16 (length (s_know n2fs_652))).
Local Strategy expand [n2en_652_8].
Lemma n2we652_8 : StartupHSMach.HSM.warm_list n2en_652_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_652_9 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_652 (fst n2xc_652_0) n2gl_652 (StartupHSMach.HSM.win (s_know n2fs_652) 9 16 (length (s_know n2fs_652))) (StartupHSMach.HSM.win (fst (fst n2sc_652)) 9 16 (length (s_know n2fs_652))).
Local Strategy expand [n2en_652_9].
Lemma n2we652_9 : StartupHSMach.HSM.warm_list n2en_652_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_652_10 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_652 (fst n2xc_652_0) n2gl_652 (StartupHSMach.HSM.win (s_know n2fs_652) 10 16 (length (s_know n2fs_652))) (StartupHSMach.HSM.win (fst (fst n2sc_652)) 10 16 (length (s_know n2fs_652))).
Local Strategy expand [n2en_652_10].
Lemma n2we652_10 : StartupHSMach.HSM.warm_list n2en_652_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_652_11 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_652 (fst n2xc_652_0) n2gl_652 (StartupHSMach.HSM.win (s_know n2fs_652) 11 16 (length (s_know n2fs_652))) (StartupHSMach.HSM.win (fst (fst n2sc_652)) 11 16 (length (s_know n2fs_652))).
Local Strategy expand [n2en_652_11].
Lemma n2we652_11 : StartupHSMach.HSM.warm_list n2en_652_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_652_12 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_652 (fst n2xc_652_0) n2gl_652 (StartupHSMach.HSM.win (s_know n2fs_652) 12 16 (length (s_know n2fs_652))) (StartupHSMach.HSM.win (fst (fst n2sc_652)) 12 16 (length (s_know n2fs_652))).
Local Strategy expand [n2en_652_12].
Lemma n2we652_12 : StartupHSMach.HSM.warm_list n2en_652_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_652_13 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_652 (fst n2xc_652_0) n2gl_652 (StartupHSMach.HSM.win (s_know n2fs_652) 13 16 (length (s_know n2fs_652))) (StartupHSMach.HSM.win (fst (fst n2sc_652)) 13 16 (length (s_know n2fs_652))).
Local Strategy expand [n2en_652_13].
Lemma n2we652_13 : StartupHSMach.HSM.warm_list n2en_652_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_652_14 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_652 (fst n2xc_652_0) n2gl_652 (StartupHSMach.HSM.win (s_know n2fs_652) 14 16 (length (s_know n2fs_652))) (StartupHSMach.HSM.win (fst (fst n2sc_652)) 14 16 (length (s_know n2fs_652))).
Local Strategy expand [n2en_652_14].
Lemma n2we652_14 : StartupHSMach.HSM.warm_list n2en_652_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_652_15 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_652 (fst n2xc_652_0) n2gl_652 (StartupHSMach.HSM.win (s_know n2fs_652) 15 16 (length (s_know n2fs_652))) (StartupHSMach.HSM.win (fst (fst n2sc_652)) 15 16 (length (s_know n2fs_652))).
Local Strategy expand [n2en_652_15].
Lemma n2we652_15 : StartupHSMach.HSM.warm_list n2en_652_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_652 : list kentry := concat [n2en_652_0; n2en_652_1; n2en_652_2; n2en_652_3; n2en_652_4; n2en_652_5; n2en_652_6; n2en_652_7; n2en_652_8; n2en_652_9; n2en_652_10; n2en_652_11; n2en_652_12; n2en_652_13; n2en_652_14; n2en_652_15].
Local Strategy expand [n2en_652].
Lemma n2eE652 : AxSymExec3B.AX2B.entriesG n2bc_652 (fst n2xc_652_0) n2gl_652 (s_know n2fs_652) (fst (fst n2sc_652)) = n2en_652.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win n2bc_652 (fst n2xc_652_0) n2gl_652 (s_know n2fs_652) (fst (fst n2sc_652)) 16 eq_refl). reflexivity. Qed.
Definition n2st_652 : acs := StartupHSMach.HSM.cl_mk 453 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2xs_5 n2fs_652 (StartupHSMach.HSM.cl_kn n2fs_652 n2lg_652 (StartupHSMach.HSM.cl_sp n2bc_652 n2xc_652_0) n2en_652).
Local Strategy expand [n2st_652].
Lemma n2wt652 : StartupHSMach.HSM.warm_acs n2st_652 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2q_652 : plan := StartupHSMach.HSM.rest 1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2xq_5.
Local Strategy expand [n2q_652].
Lemma n2gE652 : StartupHSMach.HSM.cl_log n2fs_652 = n2lg_652.
Proof. exact eq_refl. Qed.
Lemma n2xF652 : StartupHSMach.HSM.cl_stx n2bc_652 n2lg_652 = n2xc_652_0.
Proof. exact n2xE652. Qed.
Lemma n2sE652 : StartupHSMach.HSM.cl_scan n2bc_652 n2fs_652 n2xc_652_0 = n2sc_652.
Proof. exact eq_refl. Qed.
Lemma n2lE652 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_652)) (fst n2xc_652_0) = n2gl_652.
Proof. exact eq_refl. Qed.
Lemma n2eF652 : StartupHSMach.HSM.cl_en n2bc_652 n2fs_652 n2xc_652_0 (StartupHSMach.HSM.cl_scan n2bc_652 n2fs_652 n2xc_652_0) = n2en_652.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite n2sE652. rewrite n2lE652. exact n2eE652. Qed.
Lemma n2cc652 : StartupHSRunCut.RCUT.rcut_close 453 n2bc_652 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2xs_5 n2fs_652 = Some n2st_652.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts 453 n2bc_652 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2xs_5 n2fs_652). rewrite n2gE652. rewrite n2xF652. rewrite n2eF652. exact eq_refl. Qed.
Lemma n2ra652 : StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_652 n2kx_652 ITv 0 (AsanStartupCertNCm.NCM.pr_stops OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2xq_5 ++ STOPS BOTH) (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40))))))))))))))))))))%nat (StartupHSRunCut.RCUT.rcut_start OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2xs_5) = n2l_652_20.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_652_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_652_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_652_3; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_652_4; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_652_5; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_652_6; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_652_7; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_652_8; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_652_9; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_652_10; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_652_11; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_652_12; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_652_13; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_652_14; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_652_15; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_652_16; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_652_17; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_652_18; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_652_19; reflexivity|]. unfold n2l_652_20; reflexivity. Qed.
Lemma n2bk652 : StartupHSRunCut.RCUT.rcut_bc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2xs_5 = n2bc_652.
Proof. unfold n2bc_652. reflexivity. Qed.
Lemma n2kk652 : StartupHSRunCut.RCUT.rcut_kx OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2xs_5 = n2kx_652.
Proof. unfold n2kx_652. reflexivity. Qed.
Lemma n2qr652 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2xq_5 = PRun (AsanStartupCertNCm.NCM.pr_stops OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2xq_5) (AsanStartupCertNCm.NCM.pr_k OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2xq_5).
Proof. vm_cast_no_check (@eq_refl plan OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2xq_5). Qed.
Lemma n2fk652 : fresh_ok 453 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2xs_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2lq652 : Nat.leb (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40))))))))))))))))))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e652 : CK 2710 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2xs_5 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2xq_5 = CK 2709 n2st_652 n2q_652.
Proof. pose proof n2cc652 as H0. unfold n2fs_652 in H0. refine (eq_trans (f_equal (fun p => CK 2710 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2xs_5 p) n2qr652) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF 2709 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2xs_5 (AsanStartupCertNCm.NCM.pr_stops OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2xq_5) (AsanStartupCertNCm.NCM.pr_k OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2xq_5) (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40))))))))))))))))))))%nat n2bc_652 n2kx_652 n2l_652_20 n2st_652 n2bk652 n2kk652 n2fk652 n2lq652 n2ra652 H0) as H. change (AsanStartupCertNCm.NCM.pr_k OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2xq_5) with n2q_652 in H. exact H. Qed.
Definition n2r_653 : cres := CK 2709 n2st_652 (StartupHSMach.HSM.cutl HZ 1 n2q_652).
Local Strategy expand [n2r_653].
Definition n2st_653 : acs := StartupHSMach.HSM.hole_st n2r_653 n2st_652.
Local Strategy expand [n2st_653].
Definition n2q_653 : plan := StartupHSMach.HSM.rest 1 n2q_652.
Local Strategy expand [n2q_653].
Lemma n2pc653 : n2r_653 = CErr 4 (PHandoff HZ) n2st_653.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_653)). Qed.
Lemma n2ln653 : StartupHSMach.HSM.lin 1 n2q_652 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e653 : CK 2709 n2st_652 n2q_652 = CK 2708 n2st_653 n2q_653.
Proof. pose proof n2pc653 as H0. unfold n2r_653 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2708 2709 None n2st_652 n2q_652 n2st_653 hz2 n2ln653 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_652) with n2q_653 in H. exact H. Qed.
Definition n2bc_654 := StartupHSRunCut.RCUT.rcut_bc n2st_653.
Local Strategy expand [n2bc_654].
Definition n2kx_654 := StartupHSRunCut.RCUT.rcut_kx n2st_653.
Local Strategy expand [n2kx_654].
Definition n2l_654_1 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_654 n2kx_654 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_653 ++ STOPS BOTH) 120 (StartupHSRunCut.RCUT.rcut_start n2st_653).
Local Strategy expand [n2l_654_1].
Lemma n2w654_1 : AsanStartupCertNCm.NCM.warm_rcl n2l_654_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_654_2 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_654 n2kx_654 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_653 ++ STOPS BOTH) 120 n2l_654_1.
Local Strategy expand [n2l_654_2].
Lemma n2w654_2 : AsanStartupCertNCm.NCM.warm_rcl n2l_654_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_654_3 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_654 n2kx_654 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_653 ++ STOPS BOTH) 120 n2l_654_2.
Local Strategy expand [n2l_654_3].
Lemma n2w654_3 : AsanStartupCertNCm.NCM.warm_rcl n2l_654_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2fs_654 : sym_state := StartupHSRunCut.RCUT.rcut_fin SEGS n2bc_654 n2kx_654 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_653 ++ STOPS BOTH) (BF - (120 + (120 + (120)))%nat) n2l_654_3.
Local Strategy expand [n2fs_654].
Lemma n2wf654 : StartupHSMach.HSM.warm_ss n2fs_654 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2lg_654 : list sentry := StartupHSMach.HSM.cl_log n2fs_654.
Local Strategy expand [n2lg_654].
Lemma n2wg654 : StartupHSMach.HSM.warm_list n2lg_654 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_654_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [n2xc_654_8].
Definition n2xc_654_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_654 (StartupHSMach.HSM.win n2lg_654 7 8 (length n2lg_654)) n2xc_654_8.
Local Strategy expand [n2xc_654_7].
Lemma n2wx654_7 : StartupHSMach.HSM.warm_pair n2xc_654_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_654_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_654 (StartupHSMach.HSM.win n2lg_654 6 8 (length n2lg_654)) n2xc_654_7.
Local Strategy expand [n2xc_654_6].
Lemma n2wx654_6 : StartupHSMach.HSM.warm_pair n2xc_654_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_654_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_654 (StartupHSMach.HSM.win n2lg_654 5 8 (length n2lg_654)) n2xc_654_6.
Local Strategy expand [n2xc_654_5].
Lemma n2wx654_5 : StartupHSMach.HSM.warm_pair n2xc_654_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_654_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_654 (StartupHSMach.HSM.win n2lg_654 4 8 (length n2lg_654)) n2xc_654_5.
Local Strategy expand [n2xc_654_4].
Lemma n2wx654_4 : StartupHSMach.HSM.warm_pair n2xc_654_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_654_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_654 (StartupHSMach.HSM.win n2lg_654 3 8 (length n2lg_654)) n2xc_654_4.
Local Strategy expand [n2xc_654_3].
Lemma n2wx654_3 : StartupHSMach.HSM.warm_pair n2xc_654_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_654_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_654 (StartupHSMach.HSM.win n2lg_654 2 8 (length n2lg_654)) n2xc_654_3.
Local Strategy expand [n2xc_654_2].
Lemma n2wx654_2 : StartupHSMach.HSM.warm_pair n2xc_654_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_654_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_654 (StartupHSMach.HSM.win n2lg_654 1 8 (length n2lg_654)) n2xc_654_2.
Local Strategy expand [n2xc_654_1].
Lemma n2wx654_1 : StartupHSMach.HSM.warm_pair n2xc_654_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_654_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_654 (StartupHSMach.HSM.win n2lg_654 0 8 (length n2lg_654)) n2xc_654_1.
Local Strategy expand [n2xc_654_0].
Lemma n2wx654_0 : StartupHSMach.HSM.warm_pair n2xc_654_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2xE654 : AxSymExec3B.AX2B.mk_stxs n2bc_654 n2lg_654 AxSymExec3B.AX2B.nt_empty = n2xc_654_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win n2bc_654 n2lg_654 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition n2sc_654 := StartupHSMach.HSM.cl_scan n2bc_654 n2fs_654 n2xc_654_0.
Local Strategy expand [n2sc_654].
Lemma n2ws654 : StartupHSMach.HSM.warm_pair n2sc_654 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2gl_654 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_654)) (fst n2xc_654_0).
Local Strategy expand [n2gl_654].
Lemma n2wl654 : AsanStartupCertN2k.N2K.warm_pt n2gl_654 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_654_0 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_654 (fst n2xc_654_0) n2gl_654 (StartupHSMach.HSM.win (s_know n2fs_654) 0 16 (length (s_know n2fs_654))) (StartupHSMach.HSM.win (fst (fst n2sc_654)) 0 16 (length (s_know n2fs_654))).
Local Strategy expand [n2en_654_0].
Lemma n2we654_0 : StartupHSMach.HSM.warm_list n2en_654_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_654_1 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_654 (fst n2xc_654_0) n2gl_654 (StartupHSMach.HSM.win (s_know n2fs_654) 1 16 (length (s_know n2fs_654))) (StartupHSMach.HSM.win (fst (fst n2sc_654)) 1 16 (length (s_know n2fs_654))).
Local Strategy expand [n2en_654_1].
Lemma n2we654_1 : StartupHSMach.HSM.warm_list n2en_654_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_654_2 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_654 (fst n2xc_654_0) n2gl_654 (StartupHSMach.HSM.win (s_know n2fs_654) 2 16 (length (s_know n2fs_654))) (StartupHSMach.HSM.win (fst (fst n2sc_654)) 2 16 (length (s_know n2fs_654))).
Local Strategy expand [n2en_654_2].
Lemma n2we654_2 : StartupHSMach.HSM.warm_list n2en_654_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_654_3 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_654 (fst n2xc_654_0) n2gl_654 (StartupHSMach.HSM.win (s_know n2fs_654) 3 16 (length (s_know n2fs_654))) (StartupHSMach.HSM.win (fst (fst n2sc_654)) 3 16 (length (s_know n2fs_654))).
Local Strategy expand [n2en_654_3].
Lemma n2we654_3 : StartupHSMach.HSM.warm_list n2en_654_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_654_4 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_654 (fst n2xc_654_0) n2gl_654 (StartupHSMach.HSM.win (s_know n2fs_654) 4 16 (length (s_know n2fs_654))) (StartupHSMach.HSM.win (fst (fst n2sc_654)) 4 16 (length (s_know n2fs_654))).
Local Strategy expand [n2en_654_4].
Lemma n2we654_4 : StartupHSMach.HSM.warm_list n2en_654_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_654_5 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_654 (fst n2xc_654_0) n2gl_654 (StartupHSMach.HSM.win (s_know n2fs_654) 5 16 (length (s_know n2fs_654))) (StartupHSMach.HSM.win (fst (fst n2sc_654)) 5 16 (length (s_know n2fs_654))).
Local Strategy expand [n2en_654_5].
Lemma n2we654_5 : StartupHSMach.HSM.warm_list n2en_654_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_654_6 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_654 (fst n2xc_654_0) n2gl_654 (StartupHSMach.HSM.win (s_know n2fs_654) 6 16 (length (s_know n2fs_654))) (StartupHSMach.HSM.win (fst (fst n2sc_654)) 6 16 (length (s_know n2fs_654))).
Local Strategy expand [n2en_654_6].
Lemma n2we654_6 : StartupHSMach.HSM.warm_list n2en_654_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_654_7 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_654 (fst n2xc_654_0) n2gl_654 (StartupHSMach.HSM.win (s_know n2fs_654) 7 16 (length (s_know n2fs_654))) (StartupHSMach.HSM.win (fst (fst n2sc_654)) 7 16 (length (s_know n2fs_654))).
Local Strategy expand [n2en_654_7].
Lemma n2we654_7 : StartupHSMach.HSM.warm_list n2en_654_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_654_8 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_654 (fst n2xc_654_0) n2gl_654 (StartupHSMach.HSM.win (s_know n2fs_654) 8 16 (length (s_know n2fs_654))) (StartupHSMach.HSM.win (fst (fst n2sc_654)) 8 16 (length (s_know n2fs_654))).
Local Strategy expand [n2en_654_8].
Lemma n2we654_8 : StartupHSMach.HSM.warm_list n2en_654_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_654_9 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_654 (fst n2xc_654_0) n2gl_654 (StartupHSMach.HSM.win (s_know n2fs_654) 9 16 (length (s_know n2fs_654))) (StartupHSMach.HSM.win (fst (fst n2sc_654)) 9 16 (length (s_know n2fs_654))).
Local Strategy expand [n2en_654_9].
Lemma n2we654_9 : StartupHSMach.HSM.warm_list n2en_654_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_654_10 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_654 (fst n2xc_654_0) n2gl_654 (StartupHSMach.HSM.win (s_know n2fs_654) 10 16 (length (s_know n2fs_654))) (StartupHSMach.HSM.win (fst (fst n2sc_654)) 10 16 (length (s_know n2fs_654))).
Local Strategy expand [n2en_654_10].
Lemma n2we654_10 : StartupHSMach.HSM.warm_list n2en_654_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_654_11 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_654 (fst n2xc_654_0) n2gl_654 (StartupHSMach.HSM.win (s_know n2fs_654) 11 16 (length (s_know n2fs_654))) (StartupHSMach.HSM.win (fst (fst n2sc_654)) 11 16 (length (s_know n2fs_654))).
Local Strategy expand [n2en_654_11].
Lemma n2we654_11 : StartupHSMach.HSM.warm_list n2en_654_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_654_12 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_654 (fst n2xc_654_0) n2gl_654 (StartupHSMach.HSM.win (s_know n2fs_654) 12 16 (length (s_know n2fs_654))) (StartupHSMach.HSM.win (fst (fst n2sc_654)) 12 16 (length (s_know n2fs_654))).
Local Strategy expand [n2en_654_12].
Lemma n2we654_12 : StartupHSMach.HSM.warm_list n2en_654_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_654_13 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_654 (fst n2xc_654_0) n2gl_654 (StartupHSMach.HSM.win (s_know n2fs_654) 13 16 (length (s_know n2fs_654))) (StartupHSMach.HSM.win (fst (fst n2sc_654)) 13 16 (length (s_know n2fs_654))).
Local Strategy expand [n2en_654_13].
Lemma n2we654_13 : StartupHSMach.HSM.warm_list n2en_654_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_654_14 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_654 (fst n2xc_654_0) n2gl_654 (StartupHSMach.HSM.win (s_know n2fs_654) 14 16 (length (s_know n2fs_654))) (StartupHSMach.HSM.win (fst (fst n2sc_654)) 14 16 (length (s_know n2fs_654))).
Local Strategy expand [n2en_654_14].
Lemma n2we654_14 : StartupHSMach.HSM.warm_list n2en_654_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_654_15 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_654 (fst n2xc_654_0) n2gl_654 (StartupHSMach.HSM.win (s_know n2fs_654) 15 16 (length (s_know n2fs_654))) (StartupHSMach.HSM.win (fst (fst n2sc_654)) 15 16 (length (s_know n2fs_654))).
Local Strategy expand [n2en_654_15].
Lemma n2we654_15 : StartupHSMach.HSM.warm_list n2en_654_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_654 : list kentry := concat [n2en_654_0; n2en_654_1; n2en_654_2; n2en_654_3; n2en_654_4; n2en_654_5; n2en_654_6; n2en_654_7; n2en_654_8; n2en_654_9; n2en_654_10; n2en_654_11; n2en_654_12; n2en_654_13; n2en_654_14; n2en_654_15].
Local Strategy expand [n2en_654].
Lemma n2eE654 : AxSymExec3B.AX2B.entriesG n2bc_654 (fst n2xc_654_0) n2gl_654 (s_know n2fs_654) (fst (fst n2sc_654)) = n2en_654.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win n2bc_654 (fst n2xc_654_0) n2gl_654 (s_know n2fs_654) (fst (fst n2sc_654)) 16 eq_refl). reflexivity. Qed.
Definition n2st_654 : acs := StartupHSMach.HSM.cl_mk 453 n2st_653 n2fs_654 (StartupHSMach.HSM.cl_kn n2fs_654 n2lg_654 (StartupHSMach.HSM.cl_sp n2bc_654 n2xc_654_0) n2en_654).
Local Strategy expand [n2st_654].
Lemma n2wt654 : StartupHSMach.HSM.warm_acs n2st_654 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2q_654 : plan := StartupHSMach.HSM.rest 1 n2q_653.
Local Strategy expand [n2q_654].
Lemma n2gE654 : StartupHSMach.HSM.cl_log n2fs_654 = n2lg_654.
Proof. exact eq_refl. Qed.
Lemma n2xF654 : StartupHSMach.HSM.cl_stx n2bc_654 n2lg_654 = n2xc_654_0.
Proof. exact n2xE654. Qed.
Lemma n2sE654 : StartupHSMach.HSM.cl_scan n2bc_654 n2fs_654 n2xc_654_0 = n2sc_654.
Proof. exact eq_refl. Qed.
Lemma n2lE654 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_654)) (fst n2xc_654_0) = n2gl_654.
Proof. exact eq_refl. Qed.
Lemma n2eF654 : StartupHSMach.HSM.cl_en n2bc_654 n2fs_654 n2xc_654_0 (StartupHSMach.HSM.cl_scan n2bc_654 n2fs_654 n2xc_654_0) = n2en_654.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite n2sE654. rewrite n2lE654. exact n2eE654. Qed.
Lemma n2cc654 : StartupHSRunCut.RCUT.rcut_close 453 n2bc_654 n2st_653 n2fs_654 = Some n2st_654.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts 453 n2bc_654 n2st_653 n2fs_654). rewrite n2gE654. rewrite n2xF654. rewrite n2eF654. exact eq_refl. Qed.
Lemma n2ra654 : StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_654 n2kx_654 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_653 ++ STOPS BOTH) (120 + (120 + (120)))%nat (StartupHSRunCut.RCUT.rcut_start n2st_653) = n2l_654_3.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_654_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_654_2; reflexivity|]. unfold n2l_654_3; reflexivity. Qed.
Lemma n2bk654 : StartupHSRunCut.RCUT.rcut_bc n2st_653 = n2bc_654.
Proof. unfold n2bc_654. reflexivity. Qed.
Lemma n2kk654 : StartupHSRunCut.RCUT.rcut_kx n2st_653 = n2kx_654.
Proof. unfold n2kx_654. reflexivity. Qed.
Lemma n2qr654 : n2q_653 = PRun (AsanStartupCertNCm.NCM.pr_stops n2q_653) (AsanStartupCertNCm.NCM.pr_k n2q_653).
Proof. vm_cast_no_check (@eq_refl plan n2q_653). Qed.
Lemma n2fk654 : fresh_ok 453 n2st_653 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2lq654 : Nat.leb (120 + (120 + (120)))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e654 : CK 2708 n2st_653 n2q_653 = CK 2707 n2st_654 n2q_654.
Proof. pose proof n2cc654 as H0. unfold n2fs_654 in H0. refine (eq_trans (f_equal (fun p => CK 2708 n2st_653 p) n2qr654) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF 2707 n2st_653 (AsanStartupCertNCm.NCM.pr_stops n2q_653) (AsanStartupCertNCm.NCM.pr_k n2q_653) (120 + (120 + (120)))%nat n2bc_654 n2kx_654 n2l_654_3 n2st_654 n2bk654 n2kk654 n2fk654 n2lq654 n2ra654 H0) as H. change (AsanStartupCertNCm.NCM.pr_k n2q_653) with n2q_654 in H. exact H. Qed.
Definition n2r_655 : cres := CK 2707 n2st_654 (StartupHSMach.HSM.cutl HZ 1 n2q_654).
Local Strategy expand [n2r_655].
Definition n2st_655 : acs := StartupHSMach.HSM.hole_st n2r_655 n2st_654.
Local Strategy expand [n2st_655].
Definition n2q_655 : plan := StartupHSMach.HSM.rest 1 n2q_654.
Local Strategy expand [n2q_655].
Lemma n2pc655 : n2r_655 = CErr 4 (PHandoff HZ) n2st_655.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_655)). Qed.
Lemma n2ln655 : StartupHSMach.HSM.lin 1 n2q_654 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e655 : CK 2707 n2st_654 n2q_654 = CK 2706 n2st_655 n2q_655.
Proof. pose proof n2pc655 as H0. unfold n2r_655 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2706 2707 None n2st_654 n2q_654 n2st_655 hz2 n2ln655 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_654) with n2q_655 in H. exact H. Qed.
Definition n2r_656 : cres := CK 2706 n2st_655 (StartupHSMach.HSM.cutl HZ 1 n2q_655).
Local Strategy expand [n2r_656].
Definition n2st_656 : acs := StartupHSMach.HSM.hole_st n2r_656 n2st_655.
Local Strategy expand [n2st_656].
Definition n2q_656 : plan := StartupHSMach.HSM.rest 1 n2q_655.
Local Strategy expand [n2q_656].
Lemma n2pc656 : n2r_656 = CErr 4 (PHandoff HZ) n2st_656.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_656)). Qed.
Lemma n2ln656 : StartupHSMach.HSM.lin 1 n2q_655 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e656 : CK 2706 n2st_655 n2q_655 = CK 2705 n2st_656 n2q_656.
Proof. pose proof n2pc656 as H0. unfold n2r_656 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2705 2706 None n2st_655 n2q_655 n2st_656 hz2 n2ln656 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_655) with n2q_656 in H. exact H. Qed.
Definition n2r_657 : cres := CK 2705 n2st_656 (StartupHSMach.HSM.cutl HZ 1 n2q_656).
Local Strategy expand [n2r_657].
Definition n2st_657 : acs := StartupHSMach.HSM.hole_st n2r_657 n2st_656.
Local Strategy expand [n2st_657].
Definition n2q_657 : plan := StartupHSMach.HSM.rest 1 n2q_656.
Local Strategy expand [n2q_657].
Lemma n2pc657 : n2r_657 = CErr 4 (PHandoff HZ) n2st_657.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_657)). Qed.
Lemma n2ln657 : StartupHSMach.HSM.lin 1 n2q_656 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e657 : CK 2705 n2st_656 n2q_656 = CK 2704 n2st_657 n2q_657.
Proof. pose proof n2pc657 as H0. unfold n2r_657 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2704 2705 None n2st_656 n2q_656 n2st_657 hz2 n2ln657 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_656) with n2q_657 in H. exact H. Qed.
Definition n2r_658 : cres := CK 2704 n2st_657 (StartupHSMach.HSM.cutl HZ 1 n2q_657).
Local Strategy expand [n2r_658].
Definition n2st_658 : acs := StartupHSMach.HSM.hole_st n2r_658 n2st_657.
Local Strategy expand [n2st_658].
Definition n2q_658 : plan := StartupHSMach.HSM.rest 1 n2q_657.
Local Strategy expand [n2q_658].
Lemma n2pc658 : n2r_658 = CErr 4 (PHandoff HZ) n2st_658.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_658)). Qed.
Lemma n2ln658 : StartupHSMach.HSM.lin 1 n2q_657 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e658 : CK 2704 n2st_657 n2q_657 = CK 2703 n2st_658 n2q_658.
Proof. pose proof n2pc658 as H0. unfold n2r_658 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2703 2704 None n2st_657 n2q_657 n2st_658 hz2 n2ln658 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_657) with n2q_658 in H. exact H. Qed.
Definition n2r_659 : cres := CK 2703 n2st_658 (StartupHSMach.HSM.cutl HZ 1 n2q_658).
Local Strategy expand [n2r_659].
Definition n2st_659 : acs := StartupHSMach.HSM.hole_st n2r_659 n2st_658.
Local Strategy expand [n2st_659].
Definition n2q_659 : plan := StartupHSMach.HSM.rest 1 n2q_658.
Local Strategy expand [n2q_659].
Lemma n2pc659 : n2r_659 = CErr 4 (PHandoff HZ) n2st_659.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_659)). Qed.
Lemma n2ln659 : StartupHSMach.HSM.lin 1 n2q_658 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e659 : CK 2703 n2st_658 n2q_658 = CK 2702 n2st_659 n2q_659.
Proof. pose proof n2pc659 as H0. unfold n2r_659 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2702 2703 None n2st_658 n2q_658 n2st_659 hz2 n2ln659 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_658) with n2q_659 in H. exact H. Qed.
Definition n2r_660 : cres := CK 2702 n2st_659 (StartupHSMach.HSM.cutl HZ 1 n2q_659).
Local Strategy expand [n2r_660].
Definition n2st_660 : acs := StartupHSMach.HSM.hole_st n2r_660 n2st_659.
Local Strategy expand [n2st_660].
Definition n2q_660 : plan := StartupHSMach.HSM.rest 1 n2q_659.
Local Strategy expand [n2q_660].
Lemma n2pc660 : n2r_660 = CErr 4 (PHandoff HZ) n2st_660.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_660)). Qed.
Lemma n2ln660 : StartupHSMach.HSM.lin 1 n2q_659 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e660 : CK 2702 n2st_659 n2q_659 = CK 2701 n2st_660 n2q_660.
Proof. pose proof n2pc660 as H0. unfold n2r_660 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2701 2702 None n2st_659 n2q_659 n2st_660 hz2 n2ln660 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_659) with n2q_660 in H. exact H. Qed.
Definition n2r_661 : cres := CK 2701 n2st_660 (StartupHSMach.HSM.cutl HZ 1 n2q_660).
Local Strategy expand [n2r_661].
Definition n2st_661 : acs := StartupHSMach.HSM.hole_st n2r_661 n2st_660.
Local Strategy expand [n2st_661].
Definition n2q_661 : plan := StartupHSMach.HSM.rest 1 n2q_660.
Local Strategy expand [n2q_661].
Lemma n2pc661 : n2r_661 = CErr 4 (PHandoff HZ) n2st_661.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_661)). Qed.
Lemma n2ln661 : StartupHSMach.HSM.lin 1 n2q_660 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e661 : CK 2701 n2st_660 n2q_660 = CK 2700 n2st_661 n2q_661.
Proof. pose proof n2pc661 as H0. unfold n2r_661 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2700 2701 None n2st_660 n2q_660 n2st_661 hz2 n2ln661 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_660) with n2q_661 in H. exact H. Qed.
Definition n2r_662 : cres := CK 2700 n2st_661 (StartupHSMach.HSM.cutl HZ 1 n2q_661).
Local Strategy expand [n2r_662].
Definition n2st_662 : acs := StartupHSMach.HSM.hole_st n2r_662 n2st_661.
Local Strategy expand [n2st_662].
Definition n2q_662 : plan := StartupHSMach.HSM.rest 1 n2q_661.
Local Strategy expand [n2q_662].
Lemma n2pc662 : n2r_662 = CErr 4 (PHandoff HZ) n2st_662.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_662)). Qed.
Lemma n2ln662 : StartupHSMach.HSM.lin 1 n2q_661 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e662 : CK 2700 n2st_661 n2q_661 = CK 2699 n2st_662 n2q_662.
Proof. pose proof n2pc662 as H0. unfold n2r_662 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2699 2700 None n2st_661 n2q_661 n2st_662 hz2 n2ln662 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_661) with n2q_662 in H. exact H. Qed.
Definition n2r_663 : cres := CK 2699 n2st_662 (StartupHSMach.HSM.cutl HZ 1 n2q_662).
Local Strategy expand [n2r_663].
Definition n2st_663 : acs := StartupHSMach.HSM.hole_st n2r_663 n2st_662.
Local Strategy expand [n2st_663].
Definition n2q_663 : plan := StartupHSMach.HSM.rest 1 n2q_662.
Local Strategy expand [n2q_663].
Lemma n2pc663 : n2r_663 = CErr 4 (PHandoff HZ) n2st_663.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_663)). Qed.
Lemma n2ln663 : StartupHSMach.HSM.lin 1 n2q_662 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e663 : CK 2699 n2st_662 n2q_662 = CK 2698 n2st_663 n2q_663.
Proof. pose proof n2pc663 as H0. unfold n2r_663 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2698 2699 None n2st_662 n2q_662 n2st_663 hz2 n2ln663 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_662) with n2q_663 in H. exact H. Qed.
Definition n2r_664 : cres := CK 2698 n2st_663 (StartupHSMach.HSM.cutl HZ 1 n2q_663).
Local Strategy expand [n2r_664].
Definition n2st_664 : acs := StartupHSMach.HSM.hole_st n2r_664 n2st_663.
Local Strategy expand [n2st_664].
Definition n2q_664 : plan := StartupHSMach.HSM.rest 1 n2q_663.
Local Strategy expand [n2q_664].
Lemma n2pc664 : n2r_664 = CErr 4 (PHandoff HZ) n2st_664.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_664)). Qed.
Lemma n2ln664 : StartupHSMach.HSM.lin 1 n2q_663 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e664 : CK 2698 n2st_663 n2q_663 = CK 2697 n2st_664 n2q_664.
Proof. pose proof n2pc664 as H0. unfold n2r_664 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2697 2698 None n2st_663 n2q_663 n2st_664 hz2 n2ln664 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_663) with n2q_664 in H. exact H. Qed.
Definition n2r_665 : cres := CK 2697 n2st_664 (StartupHSMach.HSM.cutl HZ 1 n2q_664).
Local Strategy expand [n2r_665].
Definition n2st_665 : acs := StartupHSMach.HSM.hole_st n2r_665 n2st_664.
Local Strategy expand [n2st_665].
Definition n2q_665 : plan := StartupHSMach.HSM.rest 1 n2q_664.
Local Strategy expand [n2q_665].
Lemma n2pc665 : n2r_665 = CErr 4 (PHandoff HZ) n2st_665.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_665)). Qed.
Lemma n2ln665 : StartupHSMach.HSM.lin 1 n2q_664 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e665 : CK 2697 n2st_664 n2q_664 = CK 2696 n2st_665 n2q_665.
Proof. pose proof n2pc665 as H0. unfold n2r_665 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2696 2697 None n2st_664 n2q_664 n2st_665 hz2 n2ln665 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_664) with n2q_665 in H. exact H. Qed.
Definition n2r_666 : cres := CK 2696 n2st_665 (StartupHSMach.HSM.cutl HZ 1 n2q_665).
Local Strategy expand [n2r_666].
Definition n2st_666 : acs := StartupHSMach.HSM.hole_st n2r_666 n2st_665.
Local Strategy expand [n2st_666].
Definition n2q_666 : plan := StartupHSMach.HSM.rest 1 n2q_665.
Local Strategy expand [n2q_666].
Lemma n2pc666 : n2r_666 = CErr 4 (PHandoff HZ) n2st_666.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_666)). Qed.
Lemma n2ln666 : StartupHSMach.HSM.lin 1 n2q_665 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e666 : CK 2696 n2st_665 n2q_665 = CK 2695 n2st_666 n2q_666.
Proof. pose proof n2pc666 as H0. unfold n2r_666 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2695 2696 None n2st_665 n2q_665 n2st_666 hz2 n2ln666 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_665) with n2q_666 in H. exact H. Qed.
Definition n2r_667 : cres := CK 2695 n2st_666 (StartupHSMach.HSM.cutl HZ 1 n2q_666).
Local Strategy expand [n2r_667].
Definition n2st_667 : acs := StartupHSMach.HSM.hole_st n2r_667 n2st_666.
Local Strategy expand [n2st_667].
Definition n2q_667 : plan := StartupHSMach.HSM.rest 1 n2q_666.
Local Strategy expand [n2q_667].
Lemma n2pc667 : n2r_667 = CErr 4 (PHandoff HZ) n2st_667.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_667)). Qed.
Lemma n2ln667 : StartupHSMach.HSM.lin 1 n2q_666 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e667 : CK 2695 n2st_666 n2q_666 = CK 2694 n2st_667 n2q_667.
Proof. pose proof n2pc667 as H0. unfold n2r_667 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2694 2695 None n2st_666 n2q_666 n2st_667 hz2 n2ln667 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_666) with n2q_667 in H. exact H. Qed.
Definition n2r_668 : cres := CK 2694 n2st_667 (StartupHSMach.HSM.cutl HZ 1 n2q_667).
Local Strategy expand [n2r_668].
Definition n2st_668 : acs := StartupHSMach.HSM.hole_st n2r_668 n2st_667.
Local Strategy expand [n2st_668].
Definition n2q_668 : plan := StartupHSMach.HSM.rest 1 n2q_667.
Local Strategy expand [n2q_668].
Lemma n2pc668 : n2r_668 = CErr 4 (PHandoff HZ) n2st_668.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_668)). Qed.
Lemma n2ln668 : StartupHSMach.HSM.lin 1 n2q_667 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e668 : CK 2694 n2st_667 n2q_667 = CK 2693 n2st_668 n2q_668.
Proof. pose proof n2pc668 as H0. unfold n2r_668 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2693 2694 None n2st_667 n2q_667 n2st_668 hz2 n2ln668 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_667) with n2q_668 in H. exact H. Qed.
Definition n2r_669 : cres := CK 2693 n2st_668 (StartupHSMach.HSM.cutl HZ 1 n2q_668).
Local Strategy expand [n2r_669].
Definition n2st_669 : acs := StartupHSMach.HSM.hole_st n2r_669 n2st_668.
Local Strategy expand [n2st_669].
Definition n2q_669 : plan := StartupHSMach.HSM.rest 1 n2q_668.
Local Strategy expand [n2q_669].
Lemma n2pc669 : n2r_669 = CErr 4 (PHandoff HZ) n2st_669.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_669)). Qed.
Lemma n2ln669 : StartupHSMach.HSM.lin 1 n2q_668 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e669 : CK 2693 n2st_668 n2q_668 = CK 2692 n2st_669 n2q_669.
Proof. pose proof n2pc669 as H0. unfold n2r_669 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2692 2693 None n2st_668 n2q_668 n2st_669 hz2 n2ln669 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_668) with n2q_669 in H. exact H. Qed.
Definition n2r_670 : cres := CK 2692 n2st_669 (StartupHSMach.HSM.cutl HZ 1 n2q_669).
Local Strategy expand [n2r_670].
Definition n2st_670 : acs := StartupHSMach.HSM.hole_st n2r_670 n2st_669.
Local Strategy expand [n2st_670].
Definition n2q_670 : plan := StartupHSMach.HSM.rest 1 n2q_669.
Local Strategy expand [n2q_670].
Lemma n2pc670 : n2r_670 = CErr 4 (PHandoff HZ) n2st_670.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_670)). Qed.
Lemma n2ln670 : StartupHSMach.HSM.lin 1 n2q_669 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e670 : CK 2692 n2st_669 n2q_669 = CK 2691 n2st_670 n2q_670.
Proof. pose proof n2pc670 as H0. unfold n2r_670 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2691 2692 None n2st_669 n2q_669 n2st_670 hz2 n2ln670 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_669) with n2q_670 in H. exact H. Qed.
Definition n2r_671 : cres := CK 2691 n2st_670 (StartupHSMach.HSM.cutl HZ 1 n2q_670).
Local Strategy expand [n2r_671].
Definition n2st_671 : acs := StartupHSMach.HSM.hole_st n2r_671 n2st_670.
Local Strategy expand [n2st_671].
Definition n2q_671 : plan := StartupHSMach.HSM.rest 1 n2q_670.
Local Strategy expand [n2q_671].
Lemma n2pc671 : n2r_671 = CErr 4 (PHandoff HZ) n2st_671.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_671)). Qed.
Lemma n2ln671 : StartupHSMach.HSM.lin 1 n2q_670 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e671 : CK 2691 n2st_670 n2q_670 = CK 2690 n2st_671 n2q_671.
Proof. pose proof n2pc671 as H0. unfold n2r_671 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2690 2691 None n2st_670 n2q_670 n2st_671 hz2 n2ln671 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_670) with n2q_671 in H. exact H. Qed.
Definition n2r_672 : cres := CK 2690 n2st_671 (StartupHSMach.HSM.cutl HZ 1 n2q_671).
Local Strategy expand [n2r_672].
Definition n2st_672 : acs := StartupHSMach.HSM.hole_st n2r_672 n2st_671.
Local Strategy expand [n2st_672].
Definition n2q_672 : plan := StartupHSMach.HSM.rest 1 n2q_671.
Local Strategy expand [n2q_672].
Lemma n2pc672 : n2r_672 = CErr 4 (PHandoff HZ) n2st_672.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_672)). Qed.
Lemma n2ln672 : StartupHSMach.HSM.lin 1 n2q_671 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e672 : CK 2690 n2st_671 n2q_671 = CK 2689 n2st_672 n2q_672.
Proof. pose proof n2pc672 as H0. unfold n2r_672 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2689 2690 None n2st_671 n2q_671 n2st_672 hz2 n2ln672 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_671) with n2q_672 in H. exact H. Qed.
Definition n2r_673 : cres := CK 2689 n2st_672 (StartupHSMach.HSM.cutl HZ 1 n2q_672).
Local Strategy expand [n2r_673].
Definition n2st_673 : acs := StartupHSMach.HSM.hole_st n2r_673 n2st_672.
Local Strategy expand [n2st_673].
Definition n2q_673 : plan := StartupHSMach.HSM.rest 1 n2q_672.
Local Strategy expand [n2q_673].
Lemma n2pc673 : n2r_673 = CErr 4 (PHandoff HZ) n2st_673.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_673)). Qed.
Lemma n2ln673 : StartupHSMach.HSM.lin 1 n2q_672 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e673 : CK 2689 n2st_672 n2q_672 = CK 2688 n2st_673 n2q_673.
Proof. pose proof n2pc673 as H0. unfold n2r_673 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2688 2689 None n2st_672 n2q_672 n2st_673 hz2 n2ln673 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_672) with n2q_673 in H. exact H. Qed.
Definition n2r_674 : cres := CK 2688 n2st_673 (StartupHSMach.HSM.cutl HZ 1 n2q_673).
Local Strategy expand [n2r_674].
Definition n2st_674 : acs := StartupHSMach.HSM.hole_st n2r_674 n2st_673.
Local Strategy expand [n2st_674].
Definition n2q_674 : plan := StartupHSMach.HSM.rest 1 n2q_673.
Local Strategy expand [n2q_674].
Lemma n2pc674 : n2r_674 = CErr 4 (PHandoff HZ) n2st_674.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_674)). Qed.
Lemma n2ln674 : StartupHSMach.HSM.lin 1 n2q_673 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e674 : CK 2688 n2st_673 n2q_673 = CK 2687 n2st_674 n2q_674.
Proof. pose proof n2pc674 as H0. unfold n2r_674 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2687 2688 None n2st_673 n2q_673 n2st_674 hz2 n2ln674 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_673) with n2q_674 in H. exact H. Qed.
Definition n2r_675 : cres := CK 2687 n2st_674 (StartupHSMach.HSM.cutl HZ 1 n2q_674).
Local Strategy expand [n2r_675].
Definition n2st_675 : acs := StartupHSMach.HSM.hole_st n2r_675 n2st_674.
Local Strategy expand [n2st_675].
Definition n2q_675 : plan := StartupHSMach.HSM.rest 1 n2q_674.
Local Strategy expand [n2q_675].
Lemma n2pc675 : n2r_675 = CErr 4 (PHandoff HZ) n2st_675.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_675)). Qed.
Lemma n2ln675 : StartupHSMach.HSM.lin 1 n2q_674 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e675 : CK 2687 n2st_674 n2q_674 = CK 2686 n2st_675 n2q_675.
Proof. pose proof n2pc675 as H0. unfold n2r_675 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2686 2687 None n2st_674 n2q_674 n2st_675 hz2 n2ln675 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_674) with n2q_675 in H. exact H. Qed.
Definition n2r_676 : cres := CK 2686 n2st_675 (StartupHSMach.HSM.cutl HZ 1 n2q_675).
Local Strategy expand [n2r_676].
Definition n2st_676 : acs := StartupHSMach.HSM.hole_st n2r_676 n2st_675.
Local Strategy expand [n2st_676].
Definition n2q_676 : plan := StartupHSMach.HSM.rest 1 n2q_675.
Local Strategy expand [n2q_676].
Lemma n2pc676 : n2r_676 = CErr 4 (PHandoff HZ) n2st_676.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_676)). Qed.
Lemma n2ln676 : StartupHSMach.HSM.lin 1 n2q_675 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e676 : CK 2686 n2st_675 n2q_675 = CK 2685 n2st_676 n2q_676.
Proof. pose proof n2pc676 as H0. unfold n2r_676 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2685 2686 None n2st_675 n2q_675 n2st_676 hz2 n2ln676 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_675) with n2q_676 in H. exact H. Qed.
Definition n2r_677 : cres := CK 2685 n2st_676 (StartupHSMach.HSM.cutl HZ 1 n2q_676).
Local Strategy expand [n2r_677].
Definition n2st_677 : acs := StartupHSMach.HSM.hole_st n2r_677 n2st_676.
Local Strategy expand [n2st_677].
Definition n2q_677 : plan := StartupHSMach.HSM.rest 1 n2q_676.
Local Strategy expand [n2q_677].
Lemma n2pc677 : n2r_677 = CErr 4 (PHandoff HZ) n2st_677.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_677)). Qed.
Lemma n2ln677 : StartupHSMach.HSM.lin 1 n2q_676 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e677 : CK 2685 n2st_676 n2q_676 = CK 2684 n2st_677 n2q_677.
Proof. pose proof n2pc677 as H0. unfold n2r_677 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2684 2685 None n2st_676 n2q_676 n2st_677 hz2 n2ln677 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_676) with n2q_677 in H. exact H. Qed.
Definition n2r_678 : cres := CK 2684 n2st_677 (StartupHSMach.HSM.cutl HZ 1 n2q_677).
Local Strategy expand [n2r_678].
Definition n2st_678 : acs := StartupHSMach.HSM.hole_st n2r_678 n2st_677.
Local Strategy expand [n2st_678].
Definition n2q_678 : plan := StartupHSMach.HSM.rest 1 n2q_677.
Local Strategy expand [n2q_678].
Lemma n2pc678 : n2r_678 = CErr 4 (PHandoff HZ) n2st_678.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_678)). Qed.
Lemma n2ln678 : StartupHSMach.HSM.lin 1 n2q_677 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e678 : CK 2684 n2st_677 n2q_677 = CK 2683 n2st_678 n2q_678.
Proof. pose proof n2pc678 as H0. unfold n2r_678 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2683 2684 None n2st_677 n2q_677 n2st_678 hz2 n2ln678 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_677) with n2q_678 in H. exact H. Qed.
Definition n2r_679 : cres := CK 2683 n2st_678 (StartupHSMach.HSM.cutl HZ 1 n2q_678).
Local Strategy expand [n2r_679].
Definition n2st_679 : acs := StartupHSMach.HSM.hole_st n2r_679 n2st_678.
Local Strategy expand [n2st_679].
Definition n2q_679 : plan := StartupHSMach.HSM.rest 1 n2q_678.
Local Strategy expand [n2q_679].
Lemma n2pc679 : n2r_679 = CErr 4 (PHandoff HZ) n2st_679.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_679)). Qed.
Lemma n2ln679 : StartupHSMach.HSM.lin 1 n2q_678 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e679 : CK 2683 n2st_678 n2q_678 = CK 2682 n2st_679 n2q_679.
Proof. pose proof n2pc679 as H0. unfold n2r_679 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2682 2683 None n2st_678 n2q_678 n2st_679 hz2 n2ln679 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_678) with n2q_679 in H. exact H. Qed.
Definition n2r_680 : cres := CK 2682 n2st_679 (StartupHSMach.HSM.cutl HZ 1 n2q_679).
Local Strategy expand [n2r_680].
Definition n2st_680 : acs := StartupHSMach.HSM.hole_st n2r_680 n2st_679.
Local Strategy expand [n2st_680].
Definition n2q_680 : plan := StartupHSMach.HSM.rest 1 n2q_679.
Local Strategy expand [n2q_680].
Lemma n2pc680 : n2r_680 = CErr 4 (PHandoff HZ) n2st_680.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_680)). Qed.
Lemma n2ln680 : StartupHSMach.HSM.lin 1 n2q_679 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e680 : CK 2682 n2st_679 n2q_679 = CK 2681 n2st_680 n2q_680.
Proof. pose proof n2pc680 as H0. unfold n2r_680 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2681 2682 None n2st_679 n2q_679 n2st_680 hz2 n2ln680 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_679) with n2q_680 in H. exact H. Qed.
Definition n2r_681 : cres := CK 2681 n2st_680 (StartupHSMach.HSM.cutl HZ 1 n2q_680).
Local Strategy expand [n2r_681].
Definition n2st_681 : acs := StartupHSMach.HSM.hole_st n2r_681 n2st_680.
Local Strategy expand [n2st_681].
Definition n2q_681 : plan := StartupHSMach.HSM.rest 1 n2q_680.
Local Strategy expand [n2q_681].
Lemma n2pc681 : n2r_681 = CErr 4 (PHandoff HZ) n2st_681.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_681)). Qed.
Lemma n2ln681 : StartupHSMach.HSM.lin 1 n2q_680 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e681 : CK 2681 n2st_680 n2q_680 = CK 2680 n2st_681 n2q_681.
Proof. pose proof n2pc681 as H0. unfold n2r_681 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2680 2681 None n2st_680 n2q_680 n2st_681 hz2 n2ln681 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_680) with n2q_681 in H. exact H. Qed.
Definition n2r_682 : cres := CK 2680 n2st_681 (StartupHSMach.HSM.cutl HZ 1 n2q_681).
Local Strategy expand [n2r_682].
Definition n2st_682 : acs := StartupHSMach.HSM.hole_st n2r_682 n2st_681.
Local Strategy expand [n2st_682].
Definition n2q_682 : plan := StartupHSMach.HSM.rest 1 n2q_681.
Local Strategy expand [n2q_682].
Lemma n2pc682 : n2r_682 = CErr 4 (PHandoff HZ) n2st_682.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_682)). Qed.
Lemma n2ln682 : StartupHSMach.HSM.lin 1 n2q_681 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e682 : CK 2680 n2st_681 n2q_681 = CK 2679 n2st_682 n2q_682.
Proof. pose proof n2pc682 as H0. unfold n2r_682 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2679 2680 None n2st_681 n2q_681 n2st_682 hz2 n2ln682 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_681) with n2q_682 in H. exact H. Qed.
Definition n2r_683 : cres := CK 2679 n2st_682 (StartupHSMach.HSM.cutl HZ 1 n2q_682).
Local Strategy expand [n2r_683].
Definition n2st_683 : acs := StartupHSMach.HSM.hole_st n2r_683 n2st_682.
Local Strategy expand [n2st_683].
Definition n2q_683 : plan := StartupHSMach.HSM.rest 1 n2q_682.
Local Strategy expand [n2q_683].
Lemma n2pc683 : n2r_683 = CErr 4 (PHandoff HZ) n2st_683.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_683)). Qed.
Lemma n2ln683 : StartupHSMach.HSM.lin 1 n2q_682 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e683 : CK 2679 n2st_682 n2q_682 = CK 2678 n2st_683 n2q_683.
Proof. pose proof n2pc683 as H0. unfold n2r_683 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2678 2679 None n2st_682 n2q_682 n2st_683 hz2 n2ln683 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_682) with n2q_683 in H. exact H. Qed.
Definition n2r_684 : cres := CK 2678 n2st_683 (StartupHSMach.HSM.cutl HZ 1 n2q_683).
Local Strategy expand [n2r_684].
Definition n2st_684 : acs := StartupHSMach.HSM.hole_st n2r_684 n2st_683.
Local Strategy expand [n2st_684].
Definition n2q_684 : plan := StartupHSMach.HSM.rest 1 n2q_683.
Local Strategy expand [n2q_684].
Lemma n2pc684 : n2r_684 = CErr 4 (PHandoff HZ) n2st_684.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_684)). Qed.
Lemma n2ln684 : StartupHSMach.HSM.lin 1 n2q_683 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e684 : CK 2678 n2st_683 n2q_683 = CK 2677 n2st_684 n2q_684.
Proof. pose proof n2pc684 as H0. unfold n2r_684 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2677 2678 None n2st_683 n2q_683 n2st_684 hz2 n2ln684 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_683) with n2q_684 in H. exact H. Qed.
Definition n2r_685 : cres := CK 2677 n2st_684 (StartupHSMach.HSM.cutl HZ 1 n2q_684).
Local Strategy expand [n2r_685].
Definition n2st_685 : acs := StartupHSMach.HSM.hole_st n2r_685 n2st_684.
Local Strategy expand [n2st_685].
Definition n2q_685 : plan := StartupHSMach.HSM.rest 1 n2q_684.
Local Strategy expand [n2q_685].
Lemma n2pc685 : n2r_685 = CErr 4 (PHandoff HZ) n2st_685.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_685)). Qed.
Lemma n2ln685 : StartupHSMach.HSM.lin 1 n2q_684 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e685 : CK 2677 n2st_684 n2q_684 = CK 2676 n2st_685 n2q_685.
Proof. pose proof n2pc685 as H0. unfold n2r_685 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2676 2677 None n2st_684 n2q_684 n2st_685 hz2 n2ln685 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_684) with n2q_685 in H. exact H. Qed.
Definition n2r_686 : cres := CK 2676 n2st_685 (StartupHSMach.HSM.cutl HZ 1 n2q_685).
Local Strategy expand [n2r_686].
Definition n2st_686 : acs := StartupHSMach.HSM.hole_st n2r_686 n2st_685.
Local Strategy expand [n2st_686].
Definition n2q_686 : plan := StartupHSMach.HSM.rest 1 n2q_685.
Local Strategy expand [n2q_686].
Lemma n2pc686 : n2r_686 = CErr 4 (PHandoff HZ) n2st_686.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_686)). Qed.
Lemma n2ln686 : StartupHSMach.HSM.lin 1 n2q_685 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e686 : CK 2676 n2st_685 n2q_685 = CK 2675 n2st_686 n2q_686.
Proof. pose proof n2pc686 as H0. unfold n2r_686 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2675 2676 None n2st_685 n2q_685 n2st_686 hz2 n2ln686 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_685) with n2q_686 in H. exact H. Qed.
Definition n2r_687 : cres := CK 2675 n2st_686 (StartupHSMach.HSM.cutl HZ 1 n2q_686).
Local Strategy expand [n2r_687].
Definition n2st_687 : acs := StartupHSMach.HSM.hole_st n2r_687 n2st_686.
Local Strategy expand [n2st_687].
Definition n2q_687 : plan := StartupHSMach.HSM.rest 1 n2q_686.
Local Strategy expand [n2q_687].
Lemma n2pc687 : n2r_687 = CErr 4 (PHandoff HZ) n2st_687.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_687)). Qed.
Lemma n2ln687 : StartupHSMach.HSM.lin 1 n2q_686 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e687 : CK 2675 n2st_686 n2q_686 = CK 2674 n2st_687 n2q_687.
Proof. pose proof n2pc687 as H0. unfold n2r_687 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2674 2675 None n2st_686 n2q_686 n2st_687 hz2 n2ln687 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_686) with n2q_687 in H. exact H. Qed.
Definition n2r_688 : cres := CK 2674 n2st_687 (StartupHSMach.HSM.cutl HZ 1 n2q_687).
Local Strategy expand [n2r_688].
Definition n2st_688 : acs := StartupHSMach.HSM.hole_st n2r_688 n2st_687.
Local Strategy expand [n2st_688].
Definition n2q_688 : plan := StartupHSMach.HSM.rest 1 n2q_687.
Local Strategy expand [n2q_688].
Lemma n2pc688 : n2r_688 = CErr 4 (PHandoff HZ) n2st_688.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_688)). Qed.
Lemma n2ln688 : StartupHSMach.HSM.lin 1 n2q_687 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e688 : CK 2674 n2st_687 n2q_687 = CK 2673 n2st_688 n2q_688.
Proof. pose proof n2pc688 as H0. unfold n2r_688 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2673 2674 None n2st_687 n2q_687 n2st_688 hz2 n2ln688 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_687) with n2q_688 in H. exact H. Qed.
Definition n2r_689 : cres := CK 2673 n2st_688 (StartupHSMach.HSM.cutl HZ 1 n2q_688).
Local Strategy expand [n2r_689].
Definition n2st_689 : acs := StartupHSMach.HSM.hole_st n2r_689 n2st_688.
Local Strategy expand [n2st_689].
Definition n2q_689 : plan := StartupHSMach.HSM.rest 1 n2q_688.
Local Strategy expand [n2q_689].
Lemma n2pc689 : n2r_689 = CErr 4 (PHandoff HZ) n2st_689.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_689)). Qed.
Lemma n2ln689 : StartupHSMach.HSM.lin 1 n2q_688 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e689 : CK 2673 n2st_688 n2q_688 = CK 2672 n2st_689 n2q_689.
Proof. pose proof n2pc689 as H0. unfold n2r_689 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2672 2673 None n2st_688 n2q_688 n2st_689 hz2 n2ln689 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_688) with n2q_689 in H. exact H. Qed.
Definition n2r_690 : cres := CK 2672 n2st_689 (StartupHSMach.HSM.cutl HZ 1 n2q_689).
Local Strategy expand [n2r_690].
Definition n2st_690 : acs := StartupHSMach.HSM.hole_st n2r_690 n2st_689.
Local Strategy expand [n2st_690].
Definition n2q_690 : plan := StartupHSMach.HSM.rest 1 n2q_689.
Local Strategy expand [n2q_690].
Lemma n2pc690 : n2r_690 = CErr 4 (PHandoff HZ) n2st_690.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_690)). Qed.
Lemma n2ln690 : StartupHSMach.HSM.lin 1 n2q_689 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e690 : CK 2672 n2st_689 n2q_689 = CK 2671 n2st_690 n2q_690.
Proof. pose proof n2pc690 as H0. unfold n2r_690 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2671 2672 None n2st_689 n2q_689 n2st_690 hz2 n2ln690 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_689) with n2q_690 in H. exact H. Qed.
Definition n2r_691 : cres := CK 2671 n2st_690 (StartupHSMach.HSM.cutl HZ 1 n2q_690).
Local Strategy expand [n2r_691].
Definition n2st_691 : acs := StartupHSMach.HSM.hole_st n2r_691 n2st_690.
Local Strategy expand [n2st_691].
Definition n2q_691 : plan := StartupHSMach.HSM.rest 1 n2q_690.
Local Strategy expand [n2q_691].
Lemma n2pc691 : n2r_691 = CErr 4 (PHandoff HZ) n2st_691.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_691)). Qed.
Lemma n2ln691 : StartupHSMach.HSM.lin 1 n2q_690 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e691 : CK 2671 n2st_690 n2q_690 = CK 2670 n2st_691 n2q_691.
Proof. pose proof n2pc691 as H0. unfold n2r_691 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2670 2671 None n2st_690 n2q_690 n2st_691 hz2 n2ln691 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_690) with n2q_691 in H. exact H. Qed.
Definition n2r_692 : cres := CK 2670 n2st_691 (StartupHSMach.HSM.cutl HZ 1 n2q_691).
Local Strategy expand [n2r_692].
Definition n2st_692 : acs := StartupHSMach.HSM.hole_st n2r_692 n2st_691.
Local Strategy expand [n2st_692].
Definition n2q_692 : plan := StartupHSMach.HSM.rest 1 n2q_691.
Local Strategy expand [n2q_692].
Lemma n2pc692 : n2r_692 = CErr 4 (PHandoff HZ) n2st_692.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_692)). Qed.
Lemma n2ln692 : StartupHSMach.HSM.lin 1 n2q_691 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e692 : CK 2670 n2st_691 n2q_691 = CK 2669 n2st_692 n2q_692.
Proof. pose proof n2pc692 as H0. unfold n2r_692 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2669 2670 None n2st_691 n2q_691 n2st_692 hz2 n2ln692 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_691) with n2q_692 in H. exact H. Qed.
Definition n2r_693 : cres := CK 2669 n2st_692 (StartupHSMach.HSM.cutl HZ 1 n2q_692).
Local Strategy expand [n2r_693].
Definition n2st_693 : acs := StartupHSMach.HSM.hole_st n2r_693 n2st_692.
Local Strategy expand [n2st_693].
Definition n2q_693 : plan := StartupHSMach.HSM.rest 1 n2q_692.
Local Strategy expand [n2q_693].
Lemma n2pc693 : n2r_693 = CErr 4 (PHandoff HZ) n2st_693.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_693)). Qed.
Lemma n2ln693 : StartupHSMach.HSM.lin 1 n2q_692 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e693 : CK 2669 n2st_692 n2q_692 = CK 2668 n2st_693 n2q_693.
Proof. pose proof n2pc693 as H0. unfold n2r_693 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2668 2669 None n2st_692 n2q_692 n2st_693 hz2 n2ln693 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_692) with n2q_693 in H. exact H. Qed.
Definition n2r_694 : cres := CK 2668 n2st_693 (StartupHSMach.HSM.cutl HZ 1 n2q_693).
Local Strategy expand [n2r_694].
Definition n2st_694 : acs := StartupHSMach.HSM.hole_st n2r_694 n2st_693.
Local Strategy expand [n2st_694].
Definition n2q_694 : plan := StartupHSMach.HSM.rest 1 n2q_693.
Local Strategy expand [n2q_694].
Lemma n2pc694 : n2r_694 = CErr 4 (PHandoff HZ) n2st_694.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_694)). Qed.
Lemma n2ln694 : StartupHSMach.HSM.lin 1 n2q_693 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e694 : CK 2668 n2st_693 n2q_693 = CK 2667 n2st_694 n2q_694.
Proof. pose proof n2pc694 as H0. unfold n2r_694 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2667 2668 None n2st_693 n2q_693 n2st_694 hz2 n2ln694 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_693) with n2q_694 in H. exact H. Qed.
Definition n2r_695 : cres := CK 2667 n2st_694 (StartupHSMach.HSM.cutl HZ 1 n2q_694).
Local Strategy expand [n2r_695].
Definition n2st_695 : acs := StartupHSMach.HSM.hole_st n2r_695 n2st_694.
Local Strategy expand [n2st_695].
Definition n2q_695 : plan := StartupHSMach.HSM.rest 1 n2q_694.
Local Strategy expand [n2q_695].
Lemma n2pc695 : n2r_695 = CErr 4 (PHandoff HZ) n2st_695.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_695)). Qed.
Lemma n2ln695 : StartupHSMach.HSM.lin 1 n2q_694 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e695 : CK 2667 n2st_694 n2q_694 = CK 2666 n2st_695 n2q_695.
Proof. pose proof n2pc695 as H0. unfold n2r_695 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2666 2667 None n2st_694 n2q_694 n2st_695 hz2 n2ln695 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_694) with n2q_695 in H. exact H. Qed.
Definition n2r_696 : cres := CK 2666 n2st_695 (StartupHSMach.HSM.cutl HZ 1 n2q_695).
Local Strategy expand [n2r_696].
Definition n2st_696 : acs := StartupHSMach.HSM.hole_st n2r_696 n2st_695.
Local Strategy expand [n2st_696].
Definition n2q_696 : plan := StartupHSMach.HSM.rest 1 n2q_695.
Local Strategy expand [n2q_696].
Lemma n2pc696 : n2r_696 = CErr 4 (PHandoff HZ) n2st_696.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_696)). Qed.
Lemma n2ln696 : StartupHSMach.HSM.lin 1 n2q_695 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e696 : CK 2666 n2st_695 n2q_695 = CK 2665 n2st_696 n2q_696.
Proof. pose proof n2pc696 as H0. unfold n2r_696 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2665 2666 None n2st_695 n2q_695 n2st_696 hz2 n2ln696 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_695) with n2q_696 in H. exact H. Qed.
Definition n2r_697 : cres := CK 2665 n2st_696 (StartupHSMach.HSM.cutl HZ 1 n2q_696).
Local Strategy expand [n2r_697].
Definition n2st_697 : acs := StartupHSMach.HSM.hole_st n2r_697 n2st_696.
Local Strategy expand [n2st_697].
Definition n2q_697 : plan := StartupHSMach.HSM.rest 1 n2q_696.
Local Strategy expand [n2q_697].
Lemma n2pc697 : n2r_697 = CErr 4 (PHandoff HZ) n2st_697.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_697)). Qed.
Lemma n2ln697 : StartupHSMach.HSM.lin 1 n2q_696 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e697 : CK 2665 n2st_696 n2q_696 = CK 2664 n2st_697 n2q_697.
Proof. pose proof n2pc697 as H0. unfold n2r_697 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2664 2665 None n2st_696 n2q_696 n2st_697 hz2 n2ln697 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_696) with n2q_697 in H. exact H. Qed.
Definition n2r_698 : cres := CK 2664 n2st_697 (StartupHSMach.HSM.cutl HZ 1 n2q_697).
Local Strategy expand [n2r_698].
Definition n2st_698 : acs := StartupHSMach.HSM.hole_st n2r_698 n2st_697.
Local Strategy expand [n2st_698].
Definition n2q_698 : plan := StartupHSMach.HSM.rest 1 n2q_697.
Local Strategy expand [n2q_698].
Lemma n2pc698 : n2r_698 = CErr 4 (PHandoff HZ) n2st_698.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_698)). Qed.
Lemma n2ln698 : StartupHSMach.HSM.lin 1 n2q_697 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e698 : CK 2664 n2st_697 n2q_697 = CK 2663 n2st_698 n2q_698.
Proof. pose proof n2pc698 as H0. unfold n2r_698 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2663 2664 None n2st_697 n2q_697 n2st_698 hz2 n2ln698 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_697) with n2q_698 in H. exact H. Qed.
Definition n2r_699 : cres := CK 2663 n2st_698 (StartupHSMach.HSM.cutl HZ 1 n2q_698).
Local Strategy expand [n2r_699].
Definition n2st_699 : acs := StartupHSMach.HSM.hole_st n2r_699 n2st_698.
Local Strategy expand [n2st_699].
Definition n2q_699 : plan := StartupHSMach.HSM.rest 1 n2q_698.
Local Strategy expand [n2q_699].
Lemma n2pc699 : n2r_699 = CErr 4 (PHandoff HZ) n2st_699.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_699)). Qed.
Lemma n2ln699 : StartupHSMach.HSM.lin 1 n2q_698 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e699 : CK 2663 n2st_698 n2q_698 = CK 2662 n2st_699 n2q_699.
Proof. pose proof n2pc699 as H0. unfold n2r_699 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2662 2663 None n2st_698 n2q_698 n2st_699 hz2 n2ln699 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_698) with n2q_699 in H. exact H. Qed.
Definition n2r_700 : cres := CK 2662 n2st_699 (StartupHSMach.HSM.cutl HZ 1 n2q_699).
Local Strategy expand [n2r_700].
Definition n2st_700 : acs := StartupHSMach.HSM.hole_st n2r_700 n2st_699.
Local Strategy expand [n2st_700].
Definition n2q_700 : plan := StartupHSMach.HSM.rest 1 n2q_699.
Local Strategy expand [n2q_700].
Lemma n2pc700 : n2r_700 = CErr 4 (PHandoff HZ) n2st_700.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_700)). Qed.
Lemma n2ln700 : StartupHSMach.HSM.lin 1 n2q_699 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e700 : CK 2662 n2st_699 n2q_699 = CK 2661 n2st_700 n2q_700.
Proof. pose proof n2pc700 as H0. unfold n2r_700 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2661 2662 None n2st_699 n2q_699 n2st_700 hz2 n2ln700 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_699) with n2q_700 in H. exact H. Qed.
Definition n2r_701 : cres := CK 2661 n2st_700 (StartupHSMach.HSM.cutl HZ 1 n2q_700).
Local Strategy expand [n2r_701].
Definition n2st_701 : acs := StartupHSMach.HSM.hole_st n2r_701 n2st_700.
Local Strategy expand [n2st_701].
Definition n2q_701 : plan := StartupHSMach.HSM.rest 1 n2q_700.
Local Strategy expand [n2q_701].
Lemma n2pc701 : n2r_701 = CErr 4 (PHandoff HZ) n2st_701.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_701)). Qed.
Lemma n2ln701 : StartupHSMach.HSM.lin 1 n2q_700 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e701 : CK 2661 n2st_700 n2q_700 = CK 2660 n2st_701 n2q_701.
Proof. pose proof n2pc701 as H0. unfold n2r_701 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2660 2661 None n2st_700 n2q_700 n2st_701 hz2 n2ln701 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_700) with n2q_701 in H. exact H. Qed.
Definition n2bc_702 := StartupHSRunCut.RCUT.rcut_bc n2st_701.
Local Strategy expand [n2bc_702].
Definition n2kx_702 := StartupHSRunCut.RCUT.rcut_kx n2st_701.
Local Strategy expand [n2kx_702].
Definition n2l_702_1 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_702 n2kx_702 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_701 ++ STOPS BOTH) 120 (StartupHSRunCut.RCUT.rcut_start n2st_701).
Local Strategy expand [n2l_702_1].
Lemma n2w702_1 : AsanStartupCertNCm.NCM.warm_rcl n2l_702_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_702_2 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_702 n2kx_702 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_701 ++ STOPS BOTH) 120 n2l_702_1.
Local Strategy expand [n2l_702_2].
Lemma n2w702_2 : AsanStartupCertNCm.NCM.warm_rcl n2l_702_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_702_3 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_702 n2kx_702 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_701 ++ STOPS BOTH) 120 n2l_702_2.
Local Strategy expand [n2l_702_3].
Lemma n2w702_3 : AsanStartupCertNCm.NCM.warm_rcl n2l_702_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2fs_702 : sym_state := StartupHSRunCut.RCUT.rcut_fin SEGS n2bc_702 n2kx_702 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_701 ++ STOPS BOTH) (BF - (120 + (120 + (120)))%nat) n2l_702_3.
Local Strategy expand [n2fs_702].
Lemma n2wf702 : StartupHSMach.HSM.warm_ss n2fs_702 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2lg_702 : list sentry := StartupHSMach.HSM.cl_log n2fs_702.
Local Strategy expand [n2lg_702].
Lemma n2wg702 : StartupHSMach.HSM.warm_list n2lg_702 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_702_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [n2xc_702_8].
Definition n2xc_702_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_702 (StartupHSMach.HSM.win n2lg_702 7 8 (length n2lg_702)) n2xc_702_8.
Local Strategy expand [n2xc_702_7].
Lemma n2wx702_7 : StartupHSMach.HSM.warm_pair n2xc_702_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_702_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_702 (StartupHSMach.HSM.win n2lg_702 6 8 (length n2lg_702)) n2xc_702_7.
Local Strategy expand [n2xc_702_6].
Lemma n2wx702_6 : StartupHSMach.HSM.warm_pair n2xc_702_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_702_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_702 (StartupHSMach.HSM.win n2lg_702 5 8 (length n2lg_702)) n2xc_702_6.
Local Strategy expand [n2xc_702_5].
Lemma n2wx702_5 : StartupHSMach.HSM.warm_pair n2xc_702_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_702_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_702 (StartupHSMach.HSM.win n2lg_702 4 8 (length n2lg_702)) n2xc_702_5.
Local Strategy expand [n2xc_702_4].
Lemma n2wx702_4 : StartupHSMach.HSM.warm_pair n2xc_702_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_702_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_702 (StartupHSMach.HSM.win n2lg_702 3 8 (length n2lg_702)) n2xc_702_4.
Local Strategy expand [n2xc_702_3].
Lemma n2wx702_3 : StartupHSMach.HSM.warm_pair n2xc_702_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_702_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_702 (StartupHSMach.HSM.win n2lg_702 2 8 (length n2lg_702)) n2xc_702_3.
Local Strategy expand [n2xc_702_2].
Lemma n2wx702_2 : StartupHSMach.HSM.warm_pair n2xc_702_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_702_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_702 (StartupHSMach.HSM.win n2lg_702 1 8 (length n2lg_702)) n2xc_702_2.
Local Strategy expand [n2xc_702_1].
Lemma n2wx702_1 : StartupHSMach.HSM.warm_pair n2xc_702_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_702_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_702 (StartupHSMach.HSM.win n2lg_702 0 8 (length n2lg_702)) n2xc_702_1.
Local Strategy expand [n2xc_702_0].
Lemma n2wx702_0 : StartupHSMach.HSM.warm_pair n2xc_702_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2xE702 : AxSymExec3B.AX2B.mk_stxs n2bc_702 n2lg_702 AxSymExec3B.AX2B.nt_empty = n2xc_702_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win n2bc_702 n2lg_702 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition n2sc_702 := StartupHSMach.HSM.cl_scan n2bc_702 n2fs_702 n2xc_702_0.
Local Strategy expand [n2sc_702].
Lemma n2ws702 : StartupHSMach.HSM.warm_pair n2sc_702 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2gl_702 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_702)) (fst n2xc_702_0).
Local Strategy expand [n2gl_702].
Lemma n2wl702 : AsanStartupCertN2k.N2K.warm_pt n2gl_702 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_702_0 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_702 (fst n2xc_702_0) n2gl_702 (StartupHSMach.HSM.win (s_know n2fs_702) 0 16 (length (s_know n2fs_702))) (StartupHSMach.HSM.win (fst (fst n2sc_702)) 0 16 (length (s_know n2fs_702))).
Local Strategy expand [n2en_702_0].
Lemma n2we702_0 : StartupHSMach.HSM.warm_list n2en_702_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_702_1 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_702 (fst n2xc_702_0) n2gl_702 (StartupHSMach.HSM.win (s_know n2fs_702) 1 16 (length (s_know n2fs_702))) (StartupHSMach.HSM.win (fst (fst n2sc_702)) 1 16 (length (s_know n2fs_702))).
Local Strategy expand [n2en_702_1].
Lemma n2we702_1 : StartupHSMach.HSM.warm_list n2en_702_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_702_2 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_702 (fst n2xc_702_0) n2gl_702 (StartupHSMach.HSM.win (s_know n2fs_702) 2 16 (length (s_know n2fs_702))) (StartupHSMach.HSM.win (fst (fst n2sc_702)) 2 16 (length (s_know n2fs_702))).
Local Strategy expand [n2en_702_2].
Lemma n2we702_2 : StartupHSMach.HSM.warm_list n2en_702_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_702_3 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_702 (fst n2xc_702_0) n2gl_702 (StartupHSMach.HSM.win (s_know n2fs_702) 3 16 (length (s_know n2fs_702))) (StartupHSMach.HSM.win (fst (fst n2sc_702)) 3 16 (length (s_know n2fs_702))).
Local Strategy expand [n2en_702_3].
Lemma n2we702_3 : StartupHSMach.HSM.warm_list n2en_702_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_702_4 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_702 (fst n2xc_702_0) n2gl_702 (StartupHSMach.HSM.win (s_know n2fs_702) 4 16 (length (s_know n2fs_702))) (StartupHSMach.HSM.win (fst (fst n2sc_702)) 4 16 (length (s_know n2fs_702))).
Local Strategy expand [n2en_702_4].
Lemma n2we702_4 : StartupHSMach.HSM.warm_list n2en_702_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_702_5 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_702 (fst n2xc_702_0) n2gl_702 (StartupHSMach.HSM.win (s_know n2fs_702) 5 16 (length (s_know n2fs_702))) (StartupHSMach.HSM.win (fst (fst n2sc_702)) 5 16 (length (s_know n2fs_702))).
Local Strategy expand [n2en_702_5].
Lemma n2we702_5 : StartupHSMach.HSM.warm_list n2en_702_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_702_6 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_702 (fst n2xc_702_0) n2gl_702 (StartupHSMach.HSM.win (s_know n2fs_702) 6 16 (length (s_know n2fs_702))) (StartupHSMach.HSM.win (fst (fst n2sc_702)) 6 16 (length (s_know n2fs_702))).
Local Strategy expand [n2en_702_6].
Lemma n2we702_6 : StartupHSMach.HSM.warm_list n2en_702_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_702_7 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_702 (fst n2xc_702_0) n2gl_702 (StartupHSMach.HSM.win (s_know n2fs_702) 7 16 (length (s_know n2fs_702))) (StartupHSMach.HSM.win (fst (fst n2sc_702)) 7 16 (length (s_know n2fs_702))).
Local Strategy expand [n2en_702_7].
Lemma n2we702_7 : StartupHSMach.HSM.warm_list n2en_702_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_702_8 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_702 (fst n2xc_702_0) n2gl_702 (StartupHSMach.HSM.win (s_know n2fs_702) 8 16 (length (s_know n2fs_702))) (StartupHSMach.HSM.win (fst (fst n2sc_702)) 8 16 (length (s_know n2fs_702))).
Local Strategy expand [n2en_702_8].
Lemma n2we702_8 : StartupHSMach.HSM.warm_list n2en_702_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_702_9 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_702 (fst n2xc_702_0) n2gl_702 (StartupHSMach.HSM.win (s_know n2fs_702) 9 16 (length (s_know n2fs_702))) (StartupHSMach.HSM.win (fst (fst n2sc_702)) 9 16 (length (s_know n2fs_702))).
Local Strategy expand [n2en_702_9].
Lemma n2we702_9 : StartupHSMach.HSM.warm_list n2en_702_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_702_10 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_702 (fst n2xc_702_0) n2gl_702 (StartupHSMach.HSM.win (s_know n2fs_702) 10 16 (length (s_know n2fs_702))) (StartupHSMach.HSM.win (fst (fst n2sc_702)) 10 16 (length (s_know n2fs_702))).
Local Strategy expand [n2en_702_10].
Lemma n2we702_10 : StartupHSMach.HSM.warm_list n2en_702_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_702_11 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_702 (fst n2xc_702_0) n2gl_702 (StartupHSMach.HSM.win (s_know n2fs_702) 11 16 (length (s_know n2fs_702))) (StartupHSMach.HSM.win (fst (fst n2sc_702)) 11 16 (length (s_know n2fs_702))).
Local Strategy expand [n2en_702_11].
Lemma n2we702_11 : StartupHSMach.HSM.warm_list n2en_702_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_702_12 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_702 (fst n2xc_702_0) n2gl_702 (StartupHSMach.HSM.win (s_know n2fs_702) 12 16 (length (s_know n2fs_702))) (StartupHSMach.HSM.win (fst (fst n2sc_702)) 12 16 (length (s_know n2fs_702))).
Local Strategy expand [n2en_702_12].
Lemma n2we702_12 : StartupHSMach.HSM.warm_list n2en_702_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_702_13 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_702 (fst n2xc_702_0) n2gl_702 (StartupHSMach.HSM.win (s_know n2fs_702) 13 16 (length (s_know n2fs_702))) (StartupHSMach.HSM.win (fst (fst n2sc_702)) 13 16 (length (s_know n2fs_702))).
Local Strategy expand [n2en_702_13].
Lemma n2we702_13 : StartupHSMach.HSM.warm_list n2en_702_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_702_14 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_702 (fst n2xc_702_0) n2gl_702 (StartupHSMach.HSM.win (s_know n2fs_702) 14 16 (length (s_know n2fs_702))) (StartupHSMach.HSM.win (fst (fst n2sc_702)) 14 16 (length (s_know n2fs_702))).
Local Strategy expand [n2en_702_14].
Lemma n2we702_14 : StartupHSMach.HSM.warm_list n2en_702_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_702_15 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_702 (fst n2xc_702_0) n2gl_702 (StartupHSMach.HSM.win (s_know n2fs_702) 15 16 (length (s_know n2fs_702))) (StartupHSMach.HSM.win (fst (fst n2sc_702)) 15 16 (length (s_know n2fs_702))).
Local Strategy expand [n2en_702_15].
Lemma n2we702_15 : StartupHSMach.HSM.warm_list n2en_702_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_702 : list kentry := concat [n2en_702_0; n2en_702_1; n2en_702_2; n2en_702_3; n2en_702_4; n2en_702_5; n2en_702_6; n2en_702_7; n2en_702_8; n2en_702_9; n2en_702_10; n2en_702_11; n2en_702_12; n2en_702_13; n2en_702_14; n2en_702_15].
Local Strategy expand [n2en_702].
Lemma n2eE702 : AxSymExec3B.AX2B.entriesG n2bc_702 (fst n2xc_702_0) n2gl_702 (s_know n2fs_702) (fst (fst n2sc_702)) = n2en_702.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win n2bc_702 (fst n2xc_702_0) n2gl_702 (s_know n2fs_702) (fst (fst n2sc_702)) 16 eq_refl). reflexivity. Qed.
Definition n2st_702 : acs := StartupHSMach.HSM.cl_mk 453 n2st_701 n2fs_702 (StartupHSMach.HSM.cl_kn n2fs_702 n2lg_702 (StartupHSMach.HSM.cl_sp n2bc_702 n2xc_702_0) n2en_702).
Local Strategy expand [n2st_702].
Lemma n2wt702 : StartupHSMach.HSM.warm_acs n2st_702 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2q_702 : plan := StartupHSMach.HSM.rest 1 n2q_701.
Local Strategy expand [n2q_702].
Lemma n2gE702 : StartupHSMach.HSM.cl_log n2fs_702 = n2lg_702.
Proof. exact eq_refl. Qed.
Lemma n2xF702 : StartupHSMach.HSM.cl_stx n2bc_702 n2lg_702 = n2xc_702_0.
Proof. exact n2xE702. Qed.
Lemma n2sE702 : StartupHSMach.HSM.cl_scan n2bc_702 n2fs_702 n2xc_702_0 = n2sc_702.
Proof. exact eq_refl. Qed.
Lemma n2lE702 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_702)) (fst n2xc_702_0) = n2gl_702.
Proof. exact eq_refl. Qed.
Lemma n2eF702 : StartupHSMach.HSM.cl_en n2bc_702 n2fs_702 n2xc_702_0 (StartupHSMach.HSM.cl_scan n2bc_702 n2fs_702 n2xc_702_0) = n2en_702.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite n2sE702. rewrite n2lE702. exact n2eE702. Qed.
Lemma n2cc702 : StartupHSRunCut.RCUT.rcut_close 453 n2bc_702 n2st_701 n2fs_702 = Some n2st_702.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts 453 n2bc_702 n2st_701 n2fs_702). rewrite n2gE702. rewrite n2xF702. rewrite n2eF702. exact eq_refl. Qed.
Lemma n2ra702 : StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_702 n2kx_702 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_701 ++ STOPS BOTH) (120 + (120 + (120)))%nat (StartupHSRunCut.RCUT.rcut_start n2st_701) = n2l_702_3.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_702_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_702_2; reflexivity|]. unfold n2l_702_3; reflexivity. Qed.
Lemma n2bk702 : StartupHSRunCut.RCUT.rcut_bc n2st_701 = n2bc_702.
Proof. unfold n2bc_702. reflexivity. Qed.
Lemma n2kk702 : StartupHSRunCut.RCUT.rcut_kx n2st_701 = n2kx_702.
Proof. unfold n2kx_702. reflexivity. Qed.
Lemma n2qr702 : n2q_701 = PRun (AsanStartupCertNCm.NCM.pr_stops n2q_701) (AsanStartupCertNCm.NCM.pr_k n2q_701).
Proof. vm_cast_no_check (@eq_refl plan n2q_701). Qed.
Lemma n2fk702 : fresh_ok 453 n2st_701 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2lq702 : Nat.leb (120 + (120 + (120)))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e702 : CK 2660 n2st_701 n2q_701 = CK 2659 n2st_702 n2q_702.
Proof. pose proof n2cc702 as H0. unfold n2fs_702 in H0. refine (eq_trans (f_equal (fun p => CK 2660 n2st_701 p) n2qr702) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF 2659 n2st_701 (AsanStartupCertNCm.NCM.pr_stops n2q_701) (AsanStartupCertNCm.NCM.pr_k n2q_701) (120 + (120 + (120)))%nat n2bc_702 n2kx_702 n2l_702_3 n2st_702 n2bk702 n2kk702 n2fk702 n2lq702 n2ra702 H0) as H. change (AsanStartupCertNCm.NCM.pr_k n2q_701) with n2q_702 in H. exact H. Qed.
Definition n2r_703 : cres := CK 2659 n2st_702 (StartupHSMach.HSM.cutl HZ 1 n2q_702).
Local Strategy expand [n2r_703].
Definition n2st_703 : acs := StartupHSMach.HSM.hole_st n2r_703 n2st_702.
Local Strategy expand [n2st_703].
Definition n2q_703 : plan := StartupHSMach.HSM.rest 1 n2q_702.
Local Strategy expand [n2q_703].
Lemma n2pc703 : n2r_703 = CErr 4 (PHandoff HZ) n2st_703.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_703)). Qed.
Lemma n2ln703 : StartupHSMach.HSM.lin 1 n2q_702 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e703 : CK 2659 n2st_702 n2q_702 = CK 2658 n2st_703 n2q_703.
Proof. pose proof n2pc703 as H0. unfold n2r_703 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2658 2659 None n2st_702 n2q_702 n2st_703 hz2 n2ln703 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_702) with n2q_703 in H. exact H. Qed.
Definition n2bc_704 := StartupHSRunCut.RCUT.rcut_bc n2st_703.
Local Strategy expand [n2bc_704].
Definition n2kx_704 := StartupHSRunCut.RCUT.rcut_kx n2st_703.
Local Strategy expand [n2kx_704].
Definition n2l_704_1 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_704 n2kx_704 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_703 ++ STOPS BOTH) 120 (StartupHSRunCut.RCUT.rcut_start n2st_703).
Local Strategy expand [n2l_704_1].
Lemma n2w704_1 : AsanStartupCertNCm.NCM.warm_rcl n2l_704_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_704_2 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_704 n2kx_704 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_703 ++ STOPS BOTH) 120 n2l_704_1.
Local Strategy expand [n2l_704_2].
Lemma n2w704_2 : AsanStartupCertNCm.NCM.warm_rcl n2l_704_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_704_3 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_704 n2kx_704 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_703 ++ STOPS BOTH) 120 n2l_704_2.
Local Strategy expand [n2l_704_3].
Lemma n2w704_3 : AsanStartupCertNCm.NCM.warm_rcl n2l_704_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2fs_704 : sym_state := StartupHSRunCut.RCUT.rcut_fin SEGS n2bc_704 n2kx_704 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_703 ++ STOPS BOTH) (BF - (120 + (120 + (120)))%nat) n2l_704_3.
Local Strategy expand [n2fs_704].
Lemma n2wf704 : StartupHSMach.HSM.warm_ss n2fs_704 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2lg_704 : list sentry := StartupHSMach.HSM.cl_log n2fs_704.
Local Strategy expand [n2lg_704].
Lemma n2wg704 : StartupHSMach.HSM.warm_list n2lg_704 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_704_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [n2xc_704_8].
Definition n2xc_704_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_704 (StartupHSMach.HSM.win n2lg_704 7 8 (length n2lg_704)) n2xc_704_8.
Local Strategy expand [n2xc_704_7].
Lemma n2wx704_7 : StartupHSMach.HSM.warm_pair n2xc_704_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_704_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_704 (StartupHSMach.HSM.win n2lg_704 6 8 (length n2lg_704)) n2xc_704_7.
Local Strategy expand [n2xc_704_6].
Lemma n2wx704_6 : StartupHSMach.HSM.warm_pair n2xc_704_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_704_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_704 (StartupHSMach.HSM.win n2lg_704 5 8 (length n2lg_704)) n2xc_704_6.
Local Strategy expand [n2xc_704_5].
Lemma n2wx704_5 : StartupHSMach.HSM.warm_pair n2xc_704_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_704_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_704 (StartupHSMach.HSM.win n2lg_704 4 8 (length n2lg_704)) n2xc_704_5.
Local Strategy expand [n2xc_704_4].
Lemma n2wx704_4 : StartupHSMach.HSM.warm_pair n2xc_704_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_704_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_704 (StartupHSMach.HSM.win n2lg_704 3 8 (length n2lg_704)) n2xc_704_4.
Local Strategy expand [n2xc_704_3].
Lemma n2wx704_3 : StartupHSMach.HSM.warm_pair n2xc_704_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_704_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_704 (StartupHSMach.HSM.win n2lg_704 2 8 (length n2lg_704)) n2xc_704_3.
Local Strategy expand [n2xc_704_2].
Lemma n2wx704_2 : StartupHSMach.HSM.warm_pair n2xc_704_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_704_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_704 (StartupHSMach.HSM.win n2lg_704 1 8 (length n2lg_704)) n2xc_704_2.
Local Strategy expand [n2xc_704_1].
Lemma n2wx704_1 : StartupHSMach.HSM.warm_pair n2xc_704_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_704_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_704 (StartupHSMach.HSM.win n2lg_704 0 8 (length n2lg_704)) n2xc_704_1.
Local Strategy expand [n2xc_704_0].
Lemma n2wx704_0 : StartupHSMach.HSM.warm_pair n2xc_704_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2xE704 : AxSymExec3B.AX2B.mk_stxs n2bc_704 n2lg_704 AxSymExec3B.AX2B.nt_empty = n2xc_704_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win n2bc_704 n2lg_704 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition n2sc_704 := StartupHSMach.HSM.cl_scan n2bc_704 n2fs_704 n2xc_704_0.
Local Strategy expand [n2sc_704].
Lemma n2ws704 : StartupHSMach.HSM.warm_pair n2sc_704 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2gl_704 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_704)) (fst n2xc_704_0).
Local Strategy expand [n2gl_704].
Lemma n2wl704 : AsanStartupCertN2k.N2K.warm_pt n2gl_704 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_704_0 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_704 (fst n2xc_704_0) n2gl_704 (StartupHSMach.HSM.win (s_know n2fs_704) 0 16 (length (s_know n2fs_704))) (StartupHSMach.HSM.win (fst (fst n2sc_704)) 0 16 (length (s_know n2fs_704))).
Local Strategy expand [n2en_704_0].
Lemma n2we704_0 : StartupHSMach.HSM.warm_list n2en_704_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_704_1 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_704 (fst n2xc_704_0) n2gl_704 (StartupHSMach.HSM.win (s_know n2fs_704) 1 16 (length (s_know n2fs_704))) (StartupHSMach.HSM.win (fst (fst n2sc_704)) 1 16 (length (s_know n2fs_704))).
Local Strategy expand [n2en_704_1].
Lemma n2we704_1 : StartupHSMach.HSM.warm_list n2en_704_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_704_2 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_704 (fst n2xc_704_0) n2gl_704 (StartupHSMach.HSM.win (s_know n2fs_704) 2 16 (length (s_know n2fs_704))) (StartupHSMach.HSM.win (fst (fst n2sc_704)) 2 16 (length (s_know n2fs_704))).
Local Strategy expand [n2en_704_2].
Lemma n2we704_2 : StartupHSMach.HSM.warm_list n2en_704_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_704_3 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_704 (fst n2xc_704_0) n2gl_704 (StartupHSMach.HSM.win (s_know n2fs_704) 3 16 (length (s_know n2fs_704))) (StartupHSMach.HSM.win (fst (fst n2sc_704)) 3 16 (length (s_know n2fs_704))).
Local Strategy expand [n2en_704_3].
Lemma n2we704_3 : StartupHSMach.HSM.warm_list n2en_704_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_704_4 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_704 (fst n2xc_704_0) n2gl_704 (StartupHSMach.HSM.win (s_know n2fs_704) 4 16 (length (s_know n2fs_704))) (StartupHSMach.HSM.win (fst (fst n2sc_704)) 4 16 (length (s_know n2fs_704))).
Local Strategy expand [n2en_704_4].
Lemma n2we704_4 : StartupHSMach.HSM.warm_list n2en_704_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_704_5 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_704 (fst n2xc_704_0) n2gl_704 (StartupHSMach.HSM.win (s_know n2fs_704) 5 16 (length (s_know n2fs_704))) (StartupHSMach.HSM.win (fst (fst n2sc_704)) 5 16 (length (s_know n2fs_704))).
Local Strategy expand [n2en_704_5].
Lemma n2we704_5 : StartupHSMach.HSM.warm_list n2en_704_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_704_6 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_704 (fst n2xc_704_0) n2gl_704 (StartupHSMach.HSM.win (s_know n2fs_704) 6 16 (length (s_know n2fs_704))) (StartupHSMach.HSM.win (fst (fst n2sc_704)) 6 16 (length (s_know n2fs_704))).
Local Strategy expand [n2en_704_6].
Lemma n2we704_6 : StartupHSMach.HSM.warm_list n2en_704_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_704_7 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_704 (fst n2xc_704_0) n2gl_704 (StartupHSMach.HSM.win (s_know n2fs_704) 7 16 (length (s_know n2fs_704))) (StartupHSMach.HSM.win (fst (fst n2sc_704)) 7 16 (length (s_know n2fs_704))).
Local Strategy expand [n2en_704_7].
Lemma n2we704_7 : StartupHSMach.HSM.warm_list n2en_704_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_704_8 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_704 (fst n2xc_704_0) n2gl_704 (StartupHSMach.HSM.win (s_know n2fs_704) 8 16 (length (s_know n2fs_704))) (StartupHSMach.HSM.win (fst (fst n2sc_704)) 8 16 (length (s_know n2fs_704))).
Local Strategy expand [n2en_704_8].
Lemma n2we704_8 : StartupHSMach.HSM.warm_list n2en_704_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_704_9 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_704 (fst n2xc_704_0) n2gl_704 (StartupHSMach.HSM.win (s_know n2fs_704) 9 16 (length (s_know n2fs_704))) (StartupHSMach.HSM.win (fst (fst n2sc_704)) 9 16 (length (s_know n2fs_704))).
Local Strategy expand [n2en_704_9].
Lemma n2we704_9 : StartupHSMach.HSM.warm_list n2en_704_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_704_10 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_704 (fst n2xc_704_0) n2gl_704 (StartupHSMach.HSM.win (s_know n2fs_704) 10 16 (length (s_know n2fs_704))) (StartupHSMach.HSM.win (fst (fst n2sc_704)) 10 16 (length (s_know n2fs_704))).
Local Strategy expand [n2en_704_10].
Lemma n2we704_10 : StartupHSMach.HSM.warm_list n2en_704_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_704_11 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_704 (fst n2xc_704_0) n2gl_704 (StartupHSMach.HSM.win (s_know n2fs_704) 11 16 (length (s_know n2fs_704))) (StartupHSMach.HSM.win (fst (fst n2sc_704)) 11 16 (length (s_know n2fs_704))).
Local Strategy expand [n2en_704_11].
Lemma n2we704_11 : StartupHSMach.HSM.warm_list n2en_704_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_704_12 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_704 (fst n2xc_704_0) n2gl_704 (StartupHSMach.HSM.win (s_know n2fs_704) 12 16 (length (s_know n2fs_704))) (StartupHSMach.HSM.win (fst (fst n2sc_704)) 12 16 (length (s_know n2fs_704))).
Local Strategy expand [n2en_704_12].
Lemma n2we704_12 : StartupHSMach.HSM.warm_list n2en_704_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_704_13 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_704 (fst n2xc_704_0) n2gl_704 (StartupHSMach.HSM.win (s_know n2fs_704) 13 16 (length (s_know n2fs_704))) (StartupHSMach.HSM.win (fst (fst n2sc_704)) 13 16 (length (s_know n2fs_704))).
Local Strategy expand [n2en_704_13].
Lemma n2we704_13 : StartupHSMach.HSM.warm_list n2en_704_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_704_14 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_704 (fst n2xc_704_0) n2gl_704 (StartupHSMach.HSM.win (s_know n2fs_704) 14 16 (length (s_know n2fs_704))) (StartupHSMach.HSM.win (fst (fst n2sc_704)) 14 16 (length (s_know n2fs_704))).
Local Strategy expand [n2en_704_14].
Lemma n2we704_14 : StartupHSMach.HSM.warm_list n2en_704_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_704_15 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_704 (fst n2xc_704_0) n2gl_704 (StartupHSMach.HSM.win (s_know n2fs_704) 15 16 (length (s_know n2fs_704))) (StartupHSMach.HSM.win (fst (fst n2sc_704)) 15 16 (length (s_know n2fs_704))).
Local Strategy expand [n2en_704_15].
Lemma n2we704_15 : StartupHSMach.HSM.warm_list n2en_704_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_704 : list kentry := concat [n2en_704_0; n2en_704_1; n2en_704_2; n2en_704_3; n2en_704_4; n2en_704_5; n2en_704_6; n2en_704_7; n2en_704_8; n2en_704_9; n2en_704_10; n2en_704_11; n2en_704_12; n2en_704_13; n2en_704_14; n2en_704_15].
Local Strategy expand [n2en_704].
Lemma n2eE704 : AxSymExec3B.AX2B.entriesG n2bc_704 (fst n2xc_704_0) n2gl_704 (s_know n2fs_704) (fst (fst n2sc_704)) = n2en_704.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win n2bc_704 (fst n2xc_704_0) n2gl_704 (s_know n2fs_704) (fst (fst n2sc_704)) 16 eq_refl). reflexivity. Qed.
Definition n2st_704 : acs := StartupHSMach.HSM.cl_mk 453 n2st_703 n2fs_704 (StartupHSMach.HSM.cl_kn n2fs_704 n2lg_704 (StartupHSMach.HSM.cl_sp n2bc_704 n2xc_704_0) n2en_704).
Local Strategy expand [n2st_704].
Lemma n2wt704 : StartupHSMach.HSM.warm_acs n2st_704 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2q_704 : plan := StartupHSMach.HSM.rest 1 n2q_703.
Local Strategy expand [n2q_704].
Lemma n2gE704 : StartupHSMach.HSM.cl_log n2fs_704 = n2lg_704.
Proof. exact eq_refl. Qed.
Lemma n2xF704 : StartupHSMach.HSM.cl_stx n2bc_704 n2lg_704 = n2xc_704_0.
Proof. exact n2xE704. Qed.
Lemma n2sE704 : StartupHSMach.HSM.cl_scan n2bc_704 n2fs_704 n2xc_704_0 = n2sc_704.
Proof. exact eq_refl. Qed.
Lemma n2lE704 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_704)) (fst n2xc_704_0) = n2gl_704.
Proof. exact eq_refl. Qed.
Lemma n2eF704 : StartupHSMach.HSM.cl_en n2bc_704 n2fs_704 n2xc_704_0 (StartupHSMach.HSM.cl_scan n2bc_704 n2fs_704 n2xc_704_0) = n2en_704.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite n2sE704. rewrite n2lE704. exact n2eE704. Qed.
Lemma n2cc704 : StartupHSRunCut.RCUT.rcut_close 453 n2bc_704 n2st_703 n2fs_704 = Some n2st_704.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts 453 n2bc_704 n2st_703 n2fs_704). rewrite n2gE704. rewrite n2xF704. rewrite n2eF704. exact eq_refl. Qed.
Lemma n2ra704 : StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_704 n2kx_704 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_703 ++ STOPS BOTH) (120 + (120 + (120)))%nat (StartupHSRunCut.RCUT.rcut_start n2st_703) = n2l_704_3.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_704_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_704_2; reflexivity|]. unfold n2l_704_3; reflexivity. Qed.
Lemma n2bk704 : StartupHSRunCut.RCUT.rcut_bc n2st_703 = n2bc_704.
Proof. unfold n2bc_704. reflexivity. Qed.
Lemma n2kk704 : StartupHSRunCut.RCUT.rcut_kx n2st_703 = n2kx_704.
Proof. unfold n2kx_704. reflexivity. Qed.
Lemma n2qr704 : n2q_703 = PRun (AsanStartupCertNCm.NCM.pr_stops n2q_703) (AsanStartupCertNCm.NCM.pr_k n2q_703).
Proof. vm_cast_no_check (@eq_refl plan n2q_703). Qed.
Lemma n2fk704 : fresh_ok 453 n2st_703 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2lq704 : Nat.leb (120 + (120 + (120)))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e704 : CK 2658 n2st_703 n2q_703 = CK 2657 n2st_704 n2q_704.
Proof. pose proof n2cc704 as H0. unfold n2fs_704 in H0. refine (eq_trans (f_equal (fun p => CK 2658 n2st_703 p) n2qr704) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF 2657 n2st_703 (AsanStartupCertNCm.NCM.pr_stops n2q_703) (AsanStartupCertNCm.NCM.pr_k n2q_703) (120 + (120 + (120)))%nat n2bc_704 n2kx_704 n2l_704_3 n2st_704 n2bk704 n2kk704 n2fk704 n2lq704 n2ra704 H0) as H. change (AsanStartupCertNCm.NCM.pr_k n2q_703) with n2q_704 in H. exact H. Qed.
Definition n2r_705 : cres := CK 2657 n2st_704 (StartupHSMach.HSM.cutl HZ 1 n2q_704).
Local Strategy expand [n2r_705].
Definition n2st_705 : acs := StartupHSMach.HSM.hole_st n2r_705 n2st_704.
Local Strategy expand [n2st_705].
Definition n2q_705 : plan := StartupHSMach.HSM.rest 1 n2q_704.
Local Strategy expand [n2q_705].
Lemma n2pc705 : n2r_705 = CErr 4 (PHandoff HZ) n2st_705.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_705)). Qed.
Lemma n2ln705 : StartupHSMach.HSM.lin 1 n2q_704 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e705 : CK 2657 n2st_704 n2q_704 = CK 2656 n2st_705 n2q_705.
Proof. pose proof n2pc705 as H0. unfold n2r_705 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2656 2657 None n2st_704 n2q_704 n2st_705 hz2 n2ln705 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_704) with n2q_705 in H. exact H. Qed.
Definition n2r_706 : cres := CK 2656 n2st_705 (StartupHSMach.HSM.cutl HZ 1 n2q_705).
Local Strategy expand [n2r_706].
Definition n2st_706 : acs := StartupHSMach.HSM.hole_st n2r_706 n2st_705.
Local Strategy expand [n2st_706].
Definition n2q_706 : plan := StartupHSMach.HSM.rest 1 n2q_705.
Local Strategy expand [n2q_706].
Lemma n2pc706 : n2r_706 = CErr 4 (PHandoff HZ) n2st_706.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_706)). Qed.
Lemma n2ln706 : StartupHSMach.HSM.lin 1 n2q_705 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e706 : CK 2656 n2st_705 n2q_705 = CK 2655 n2st_706 n2q_706.
Proof. pose proof n2pc706 as H0. unfold n2r_706 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2655 2656 None n2st_705 n2q_705 n2st_706 hz2 n2ln706 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_705) with n2q_706 in H. exact H. Qed.
Definition n2r_707 : cres := CK 2655 n2st_706 (StartupHSMach.HSM.cutl HZ 1 n2q_706).
Local Strategy expand [n2r_707].
Definition n2st_707 : acs := StartupHSMach.HSM.hole_st n2r_707 n2st_706.
Local Strategy expand [n2st_707].
Definition n2q_707 : plan := StartupHSMach.HSM.rest 1 n2q_706.
Local Strategy expand [n2q_707].
Lemma n2pc707 : n2r_707 = CErr 4 (PHandoff HZ) n2st_707.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_707)). Qed.
Lemma n2ln707 : StartupHSMach.HSM.lin 1 n2q_706 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e707 : CK 2655 n2st_706 n2q_706 = CK 2654 n2st_707 n2q_707.
Proof. pose proof n2pc707 as H0. unfold n2r_707 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2654 2655 None n2st_706 n2q_706 n2st_707 hz2 n2ln707 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_706) with n2q_707 in H. exact H. Qed.
Definition n2r_708 : cres := CK 2654 n2st_707 (StartupHSMach.HSM.cutl HZ 1 n2q_707).
Local Strategy expand [n2r_708].
Definition n2st_708 : acs := StartupHSMach.HSM.hole_st n2r_708 n2st_707.
Local Strategy expand [n2st_708].
Definition n2q_708 : plan := StartupHSMach.HSM.rest 1 n2q_707.
Local Strategy expand [n2q_708].
Lemma n2pc708 : n2r_708 = CErr 4 (PHandoff HZ) n2st_708.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_708)). Qed.
Lemma n2ln708 : StartupHSMach.HSM.lin 1 n2q_707 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e708 : CK 2654 n2st_707 n2q_707 = CK 2653 n2st_708 n2q_708.
Proof. pose proof n2pc708 as H0. unfold n2r_708 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2653 2654 None n2st_707 n2q_707 n2st_708 hz2 n2ln708 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_707) with n2q_708 in H. exact H. Qed.
Definition n2r_709 : cres := CK 2653 n2st_708 (StartupHSMach.HSM.cutl HZ 1 n2q_708).
Local Strategy expand [n2r_709].
Definition n2st_709 : acs := StartupHSMach.HSM.hole_st n2r_709 n2st_708.
Local Strategy expand [n2st_709].
Definition n2q_709 : plan := StartupHSMach.HSM.rest 1 n2q_708.
Local Strategy expand [n2q_709].
Lemma n2pc709 : n2r_709 = CErr 4 (PHandoff HZ) n2st_709.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_709)). Qed.
Lemma n2ln709 : StartupHSMach.HSM.lin 1 n2q_708 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e709 : CK 2653 n2st_708 n2q_708 = CK 2652 n2st_709 n2q_709.
Proof. pose proof n2pc709 as H0. unfold n2r_709 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2652 2653 None n2st_708 n2q_708 n2st_709 hz2 n2ln709 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_708) with n2q_709 in H. exact H. Qed.
Definition n2r_710 : cres := CK 2652 n2st_709 (StartupHSMach.HSM.cutl HZ 1 n2q_709).
Local Strategy expand [n2r_710].
Definition n2st_710 : acs := StartupHSMach.HSM.hole_st n2r_710 n2st_709.
Local Strategy expand [n2st_710].
Definition n2q_710 : plan := StartupHSMach.HSM.rest 1 n2q_709.
Local Strategy expand [n2q_710].
Lemma n2pc710 : n2r_710 = CErr 4 (PHandoff HZ) n2st_710.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_710)). Qed.
Lemma n2ln710 : StartupHSMach.HSM.lin 1 n2q_709 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e710 : CK 2652 n2st_709 n2q_709 = CK 2651 n2st_710 n2q_710.
Proof. pose proof n2pc710 as H0. unfold n2r_710 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2651 2652 None n2st_709 n2q_709 n2st_710 hz2 n2ln710 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_709) with n2q_710 in H. exact H. Qed.
Definition n2r_711 : cres := CK 2651 n2st_710 (StartupHSMach.HSM.cutl HZ 1 n2q_710).
Local Strategy expand [n2r_711].
Definition n2st_711 : acs := StartupHSMach.HSM.hole_st n2r_711 n2st_710.
Local Strategy expand [n2st_711].
Definition n2q_711 : plan := StartupHSMach.HSM.rest 1 n2q_710.
Local Strategy expand [n2q_711].
Lemma n2pc711 : n2r_711 = CErr 4 (PHandoff HZ) n2st_711.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_711)). Qed.
Lemma n2ln711 : StartupHSMach.HSM.lin 1 n2q_710 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e711 : CK 2651 n2st_710 n2q_710 = CK 2650 n2st_711 n2q_711.
Proof. pose proof n2pc711 as H0. unfold n2r_711 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2650 2651 None n2st_710 n2q_710 n2st_711 hz2 n2ln711 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_710) with n2q_711 in H. exact H. Qed.
Definition n2r_712 : cres := CK 2650 n2st_711 (StartupHSMach.HSM.cutl HZ 1 n2q_711).
Local Strategy expand [n2r_712].
Definition n2st_712 : acs := StartupHSMach.HSM.hole_st n2r_712 n2st_711.
Local Strategy expand [n2st_712].
Definition n2q_712 : plan := StartupHSMach.HSM.rest 1 n2q_711.
Local Strategy expand [n2q_712].
Lemma n2pc712 : n2r_712 = CErr 4 (PHandoff HZ) n2st_712.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_712)). Qed.
Lemma n2ln712 : StartupHSMach.HSM.lin 1 n2q_711 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e712 : CK 2650 n2st_711 n2q_711 = CK 2649 n2st_712 n2q_712.
Proof. pose proof n2pc712 as H0. unfold n2r_712 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2649 2650 None n2st_711 n2q_711 n2st_712 hz2 n2ln712 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_711) with n2q_712 in H. exact H. Qed.
Definition n2r_713 : cres := CK 2649 n2st_712 (StartupHSMach.HSM.cutl HZ 1 n2q_712).
Local Strategy expand [n2r_713].
Definition n2st_713 : acs := StartupHSMach.HSM.hole_st n2r_713 n2st_712.
Local Strategy expand [n2st_713].
Definition n2q_713 : plan := StartupHSMach.HSM.rest 1 n2q_712.
Local Strategy expand [n2q_713].
Lemma n2pc713 : n2r_713 = CErr 4 (PHandoff HZ) n2st_713.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_713)). Qed.
Lemma n2ln713 : StartupHSMach.HSM.lin 1 n2q_712 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e713 : CK 2649 n2st_712 n2q_712 = CK 2648 n2st_713 n2q_713.
Proof. pose proof n2pc713 as H0. unfold n2r_713 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2648 2649 None n2st_712 n2q_712 n2st_713 hz2 n2ln713 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_712) with n2q_713 in H. exact H. Qed.
Definition n2r_714 : cres := CK 2648 n2st_713 (StartupHSMach.HSM.cutl HZ 1 n2q_713).
Local Strategy expand [n2r_714].
Definition n2st_714 : acs := StartupHSMach.HSM.hole_st n2r_714 n2st_713.
Local Strategy expand [n2st_714].
Definition n2q_714 : plan := StartupHSMach.HSM.rest 1 n2q_713.
Local Strategy expand [n2q_714].
Lemma n2pc714 : n2r_714 = CErr 4 (PHandoff HZ) n2st_714.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_714)). Qed.
Lemma n2ln714 : StartupHSMach.HSM.lin 1 n2q_713 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e714 : CK 2648 n2st_713 n2q_713 = CK 2647 n2st_714 n2q_714.
Proof. pose proof n2pc714 as H0. unfold n2r_714 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2647 2648 None n2st_713 n2q_713 n2st_714 hz2 n2ln714 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_713) with n2q_714 in H. exact H. Qed.
Definition n2r_715 : cres := CK 2647 n2st_714 (StartupHSMach.HSM.cutl HZ 1 n2q_714).
Local Strategy expand [n2r_715].
Definition n2st_715 : acs := StartupHSMach.HSM.hole_st n2r_715 n2st_714.
Local Strategy expand [n2st_715].
Definition n2q_715 : plan := StartupHSMach.HSM.rest 1 n2q_714.
Local Strategy expand [n2q_715].
Lemma n2pc715 : n2r_715 = CErr 4 (PHandoff HZ) n2st_715.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_715)). Qed.
Lemma n2ln715 : StartupHSMach.HSM.lin 1 n2q_714 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e715 : CK 2647 n2st_714 n2q_714 = CK 2646 n2st_715 n2q_715.
Proof. pose proof n2pc715 as H0. unfold n2r_715 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2646 2647 None n2st_714 n2q_714 n2st_715 hz2 n2ln715 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_714) with n2q_715 in H. exact H. Qed.
Definition n2r_716 : cres := CK 2646 n2st_715 (StartupHSMach.HSM.cutl HZ 1 n2q_715).
Local Strategy expand [n2r_716].
Definition n2st_716 : acs := StartupHSMach.HSM.hole_st n2r_716 n2st_715.
Local Strategy expand [n2st_716].
Definition n2q_716 : plan := StartupHSMach.HSM.rest 1 n2q_715.
Local Strategy expand [n2q_716].
Lemma n2pc716 : n2r_716 = CErr 4 (PHandoff HZ) n2st_716.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_716)). Qed.
Lemma n2ln716 : StartupHSMach.HSM.lin 1 n2q_715 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e716 : CK 2646 n2st_715 n2q_715 = CK 2645 n2st_716 n2q_716.
Proof. pose proof n2pc716 as H0. unfold n2r_716 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2645 2646 None n2st_715 n2q_715 n2st_716 hz2 n2ln716 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_715) with n2q_716 in H. exact H. Qed.
Definition n2r_717 : cres := CK 2645 n2st_716 (StartupHSMach.HSM.cutl HZ 1 n2q_716).
Local Strategy expand [n2r_717].
Definition n2st_717 : acs := StartupHSMach.HSM.hole_st n2r_717 n2st_716.
Local Strategy expand [n2st_717].
Definition n2q_717 : plan := StartupHSMach.HSM.rest 1 n2q_716.
Local Strategy expand [n2q_717].
Lemma n2pc717 : n2r_717 = CErr 4 (PHandoff HZ) n2st_717.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_717)). Qed.
Lemma n2ln717 : StartupHSMach.HSM.lin 1 n2q_716 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e717 : CK 2645 n2st_716 n2q_716 = CK 2644 n2st_717 n2q_717.
Proof. pose proof n2pc717 as H0. unfold n2r_717 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2644 2645 None n2st_716 n2q_716 n2st_717 hz2 n2ln717 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_716) with n2q_717 in H. exact H. Qed.
Definition n2r_718 : cres := CK 2644 n2st_717 (StartupHSMach.HSM.cutl HZ 1 n2q_717).
Local Strategy expand [n2r_718].
Definition n2st_718 : acs := StartupHSMach.HSM.hole_st n2r_718 n2st_717.
Local Strategy expand [n2st_718].
Definition n2q_718 : plan := StartupHSMach.HSM.rest 1 n2q_717.
Local Strategy expand [n2q_718].
Lemma n2pc718 : n2r_718 = CErr 4 (PHandoff HZ) n2st_718.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_718)). Qed.
Lemma n2ln718 : StartupHSMach.HSM.lin 1 n2q_717 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e718 : CK 2644 n2st_717 n2q_717 = CK 2643 n2st_718 n2q_718.
Proof. pose proof n2pc718 as H0. unfold n2r_718 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2643 2644 None n2st_717 n2q_717 n2st_718 hz2 n2ln718 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_717) with n2q_718 in H. exact H. Qed.
Definition n2r_719 : cres := CK 2643 n2st_718 (StartupHSMach.HSM.cutl HZ 1 n2q_718).
Local Strategy expand [n2r_719].
Definition n2st_719 : acs := StartupHSMach.HSM.hole_st n2r_719 n2st_718.
Local Strategy expand [n2st_719].
Definition n2q_719 : plan := StartupHSMach.HSM.rest 1 n2q_718.
Local Strategy expand [n2q_719].
Lemma n2pc719 : n2r_719 = CErr 4 (PHandoff HZ) n2st_719.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_719)). Qed.
Lemma n2ln719 : StartupHSMach.HSM.lin 1 n2q_718 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e719 : CK 2643 n2st_718 n2q_718 = CK 2642 n2st_719 n2q_719.
Proof. pose proof n2pc719 as H0. unfold n2r_719 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2642 2643 None n2st_718 n2q_718 n2st_719 hz2 n2ln719 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_718) with n2q_719 in H. exact H. Qed.
Definition n2r_720 : cres := CK 2642 n2st_719 (StartupHSMach.HSM.cutl HZ 1 n2q_719).
Local Strategy expand [n2r_720].
Definition n2st_720 : acs := StartupHSMach.HSM.hole_st n2r_720 n2st_719.
Local Strategy expand [n2st_720].
Definition n2q_720 : plan := StartupHSMach.HSM.rest 1 n2q_719.
Local Strategy expand [n2q_720].
Lemma n2pc720 : n2r_720 = CErr 4 (PHandoff HZ) n2st_720.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_720)). Qed.
Lemma n2ln720 : StartupHSMach.HSM.lin 1 n2q_719 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e720 : CK 2642 n2st_719 n2q_719 = CK 2641 n2st_720 n2q_720.
Proof. pose proof n2pc720 as H0. unfold n2r_720 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2641 2642 None n2st_719 n2q_719 n2st_720 hz2 n2ln720 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_719) with n2q_720 in H. exact H. Qed.
Definition n2r_721 : cres := CK 2641 n2st_720 (StartupHSMach.HSM.cutl HZ 1 n2q_720).
Local Strategy expand [n2r_721].
Definition n2st_721 : acs := StartupHSMach.HSM.hole_st n2r_721 n2st_720.
Local Strategy expand [n2st_721].
Definition n2q_721 : plan := StartupHSMach.HSM.rest 1 n2q_720.
Local Strategy expand [n2q_721].
Lemma n2pc721 : n2r_721 = CErr 4 (PHandoff HZ) n2st_721.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_721)). Qed.
Lemma n2ln721 : StartupHSMach.HSM.lin 1 n2q_720 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e721 : CK 2641 n2st_720 n2q_720 = CK 2640 n2st_721 n2q_721.
Proof. pose proof n2pc721 as H0. unfold n2r_721 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2640 2641 None n2st_720 n2q_720 n2st_721 hz2 n2ln721 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_720) with n2q_721 in H. exact H. Qed.
Definition n2r_722 : cres := CK 2640 n2st_721 (StartupHSMach.HSM.cutl HZ 1 n2q_721).
Local Strategy expand [n2r_722].
Definition n2st_722 : acs := StartupHSMach.HSM.hole_st n2r_722 n2st_721.
Local Strategy expand [n2st_722].
Definition n2q_722 : plan := StartupHSMach.HSM.rest 1 n2q_721.
Local Strategy expand [n2q_722].
Lemma n2pc722 : n2r_722 = CErr 4 (PHandoff HZ) n2st_722.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_722)). Qed.
Lemma n2ln722 : StartupHSMach.HSM.lin 1 n2q_721 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e722 : CK 2640 n2st_721 n2q_721 = CK 2639 n2st_722 n2q_722.
Proof. pose proof n2pc722 as H0. unfold n2r_722 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2639 2640 None n2st_721 n2q_721 n2st_722 hz2 n2ln722 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_721) with n2q_722 in H. exact H. Qed.
Definition n2r_723 : cres := CK 2639 n2st_722 (StartupHSMach.HSM.cutl HZ 1 n2q_722).
Local Strategy expand [n2r_723].
Definition n2st_723 : acs := StartupHSMach.HSM.hole_st n2r_723 n2st_722.
Local Strategy expand [n2st_723].
Definition n2q_723 : plan := StartupHSMach.HSM.rest 1 n2q_722.
Local Strategy expand [n2q_723].
Lemma n2pc723 : n2r_723 = CErr 4 (PHandoff HZ) n2st_723.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_723)). Qed.
Lemma n2ln723 : StartupHSMach.HSM.lin 1 n2q_722 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e723 : CK 2639 n2st_722 n2q_722 = CK 2638 n2st_723 n2q_723.
Proof. pose proof n2pc723 as H0. unfold n2r_723 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2638 2639 None n2st_722 n2q_722 n2st_723 hz2 n2ln723 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_722) with n2q_723 in H. exact H. Qed.
Definition n2bc_724 := StartupHSRunCut.RCUT.rcut_bc n2st_723.
Local Strategy expand [n2bc_724].
Definition n2kx_724 := StartupHSRunCut.RCUT.rcut_kx n2st_723.
Local Strategy expand [n2kx_724].
Definition n2l_724_1 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_724 n2kx_724 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_723 ++ STOPS BOTH) 300 (StartupHSRunCut.RCUT.rcut_start n2st_723).
Local Strategy expand [n2l_724_1].
Lemma n2w724_1 : AsanStartupCertNCm.NCM.warm_rcl n2l_724_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_724_2 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_724 n2kx_724 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_723 ++ STOPS BOTH) 300 n2l_724_1.
Local Strategy expand [n2l_724_2].
Lemma n2w724_2 : AsanStartupCertNCm.NCM.warm_rcl n2l_724_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_724_3 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_724 n2kx_724 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_723 ++ STOPS BOTH) 300 n2l_724_2.
Local Strategy expand [n2l_724_3].
Lemma n2w724_3 : AsanStartupCertNCm.NCM.warm_rcl n2l_724_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2l_724_4 := StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_724 n2kx_724 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_723 ++ STOPS BOTH) 300 n2l_724_3.
Local Strategy expand [n2l_724_4].
Lemma n2w724_4 : AsanStartupCertNCm.NCM.warm_rcl n2l_724_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2fs_724 : sym_state := StartupHSRunCut.RCUT.rcut_fin SEGS n2bc_724 n2kx_724 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_723 ++ STOPS BOTH) (BF - (300 + (300 + (300 + (300))))%nat) n2l_724_4.
Local Strategy expand [n2fs_724].
Lemma n2wf724 : StartupHSMach.HSM.warm_ss n2fs_724 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2lg_724 : list sentry := StartupHSMach.HSM.cl_log n2fs_724.
Local Strategy expand [n2lg_724].
Lemma n2wg724 : StartupHSMach.HSM.warm_list n2lg_724 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_724_8 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := (@nil AxSymExec3B.AX2B.stx, AxSymExec3B.AX2B.nt_empty).
Local Strategy expand [n2xc_724_8].
Definition n2xc_724_7 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_724 (StartupHSMach.HSM.win n2lg_724 7 8 (length n2lg_724)) n2xc_724_8.
Local Strategy expand [n2xc_724_7].
Lemma n2wx724_7 : StartupHSMach.HSM.warm_pair n2xc_724_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_724_6 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_724 (StartupHSMach.HSM.win n2lg_724 6 8 (length n2lg_724)) n2xc_724_7.
Local Strategy expand [n2xc_724_6].
Lemma n2wx724_6 : StartupHSMach.HSM.warm_pair n2xc_724_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_724_5 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_724 (StartupHSMach.HSM.win n2lg_724 5 8 (length n2lg_724)) n2xc_724_6.
Local Strategy expand [n2xc_724_5].
Lemma n2wx724_5 : StartupHSMach.HSM.warm_pair n2xc_724_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_724_4 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_724 (StartupHSMach.HSM.win n2lg_724 4 8 (length n2lg_724)) n2xc_724_5.
Local Strategy expand [n2xc_724_4].
Lemma n2wx724_4 : StartupHSMach.HSM.warm_pair n2xc_724_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_724_3 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_724 (StartupHSMach.HSM.win n2lg_724 3 8 (length n2lg_724)) n2xc_724_4.
Local Strategy expand [n2xc_724_3].
Lemma n2wx724_3 : StartupHSMach.HSM.warm_pair n2xc_724_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_724_2 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_724 (StartupHSMach.HSM.win n2lg_724 2 8 (length n2lg_724)) n2xc_724_3.
Local Strategy expand [n2xc_724_2].
Lemma n2wx724_2 : StartupHSMach.HSM.warm_pair n2xc_724_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_724_1 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_724 (StartupHSMach.HSM.win n2lg_724 1 8 (length n2lg_724)) n2xc_724_2.
Local Strategy expand [n2xc_724_1].
Lemma n2wx724_1 : StartupHSMach.HSM.warm_pair n2xc_724_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2xc_724_0 : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab := AsanStartupCertN2k.N2K.sxs n2bc_724 (StartupHSMach.HSM.win n2lg_724 0 8 (length n2lg_724)) n2xc_724_1.
Local Strategy expand [n2xc_724_0].
Lemma n2wx724_0 : StartupHSMach.HSM.warm_pair n2xc_724_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2xE724 : AxSymExec3B.AX2B.mk_stxs n2bc_724 n2lg_724 AxSymExec3B.AX2B.nt_empty = n2xc_724_0.
Proof. rewrite (AsanStartupCertN2k.N2K.stx_win n2bc_724 n2lg_724 8 AxSymExec3B.AX2B.nt_empty eq_refl). reflexivity. Qed.
Definition n2sc_724 := StartupHSMach.HSM.cl_scan n2bc_724 n2fs_724 n2xc_724_0.
Local Strategy expand [n2sc_724].
Lemma n2ws724 : StartupHSMach.HSM.warm_pair n2sc_724 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2gl_724 := AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_724)) (fst n2xc_724_0).
Local Strategy expand [n2gl_724].
Lemma n2wl724 : AsanStartupCertN2k.N2K.warm_pt n2gl_724 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_724_0 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_724 (fst n2xc_724_0) n2gl_724 (StartupHSMach.HSM.win (s_know n2fs_724) 0 16 (length (s_know n2fs_724))) (StartupHSMach.HSM.win (fst (fst n2sc_724)) 0 16 (length (s_know n2fs_724))).
Local Strategy expand [n2en_724_0].
Lemma n2we724_0 : StartupHSMach.HSM.warm_list n2en_724_0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_724_1 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_724 (fst n2xc_724_0) n2gl_724 (StartupHSMach.HSM.win (s_know n2fs_724) 1 16 (length (s_know n2fs_724))) (StartupHSMach.HSM.win (fst (fst n2sc_724)) 1 16 (length (s_know n2fs_724))).
Local Strategy expand [n2en_724_1].
Lemma n2we724_1 : StartupHSMach.HSM.warm_list n2en_724_1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_724_2 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_724 (fst n2xc_724_0) n2gl_724 (StartupHSMach.HSM.win (s_know n2fs_724) 2 16 (length (s_know n2fs_724))) (StartupHSMach.HSM.win (fst (fst n2sc_724)) 2 16 (length (s_know n2fs_724))).
Local Strategy expand [n2en_724_2].
Lemma n2we724_2 : StartupHSMach.HSM.warm_list n2en_724_2 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_724_3 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_724 (fst n2xc_724_0) n2gl_724 (StartupHSMach.HSM.win (s_know n2fs_724) 3 16 (length (s_know n2fs_724))) (StartupHSMach.HSM.win (fst (fst n2sc_724)) 3 16 (length (s_know n2fs_724))).
Local Strategy expand [n2en_724_3].
Lemma n2we724_3 : StartupHSMach.HSM.warm_list n2en_724_3 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_724_4 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_724 (fst n2xc_724_0) n2gl_724 (StartupHSMach.HSM.win (s_know n2fs_724) 4 16 (length (s_know n2fs_724))) (StartupHSMach.HSM.win (fst (fst n2sc_724)) 4 16 (length (s_know n2fs_724))).
Local Strategy expand [n2en_724_4].
Lemma n2we724_4 : StartupHSMach.HSM.warm_list n2en_724_4 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_724_5 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_724 (fst n2xc_724_0) n2gl_724 (StartupHSMach.HSM.win (s_know n2fs_724) 5 16 (length (s_know n2fs_724))) (StartupHSMach.HSM.win (fst (fst n2sc_724)) 5 16 (length (s_know n2fs_724))).
Local Strategy expand [n2en_724_5].
Lemma n2we724_5 : StartupHSMach.HSM.warm_list n2en_724_5 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_724_6 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_724 (fst n2xc_724_0) n2gl_724 (StartupHSMach.HSM.win (s_know n2fs_724) 6 16 (length (s_know n2fs_724))) (StartupHSMach.HSM.win (fst (fst n2sc_724)) 6 16 (length (s_know n2fs_724))).
Local Strategy expand [n2en_724_6].
Lemma n2we724_6 : StartupHSMach.HSM.warm_list n2en_724_6 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_724_7 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_724 (fst n2xc_724_0) n2gl_724 (StartupHSMach.HSM.win (s_know n2fs_724) 7 16 (length (s_know n2fs_724))) (StartupHSMach.HSM.win (fst (fst n2sc_724)) 7 16 (length (s_know n2fs_724))).
Local Strategy expand [n2en_724_7].
Lemma n2we724_7 : StartupHSMach.HSM.warm_list n2en_724_7 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_724_8 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_724 (fst n2xc_724_0) n2gl_724 (StartupHSMach.HSM.win (s_know n2fs_724) 8 16 (length (s_know n2fs_724))) (StartupHSMach.HSM.win (fst (fst n2sc_724)) 8 16 (length (s_know n2fs_724))).
Local Strategy expand [n2en_724_8].
Lemma n2we724_8 : StartupHSMach.HSM.warm_list n2en_724_8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_724_9 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_724 (fst n2xc_724_0) n2gl_724 (StartupHSMach.HSM.win (s_know n2fs_724) 9 16 (length (s_know n2fs_724))) (StartupHSMach.HSM.win (fst (fst n2sc_724)) 9 16 (length (s_know n2fs_724))).
Local Strategy expand [n2en_724_9].
Lemma n2we724_9 : StartupHSMach.HSM.warm_list n2en_724_9 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_724_10 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_724 (fst n2xc_724_0) n2gl_724 (StartupHSMach.HSM.win (s_know n2fs_724) 10 16 (length (s_know n2fs_724))) (StartupHSMach.HSM.win (fst (fst n2sc_724)) 10 16 (length (s_know n2fs_724))).
Local Strategy expand [n2en_724_10].
Lemma n2we724_10 : StartupHSMach.HSM.warm_list n2en_724_10 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_724_11 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_724 (fst n2xc_724_0) n2gl_724 (StartupHSMach.HSM.win (s_know n2fs_724) 11 16 (length (s_know n2fs_724))) (StartupHSMach.HSM.win (fst (fst n2sc_724)) 11 16 (length (s_know n2fs_724))).
Local Strategy expand [n2en_724_11].
Lemma n2we724_11 : StartupHSMach.HSM.warm_list n2en_724_11 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_724_12 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_724 (fst n2xc_724_0) n2gl_724 (StartupHSMach.HSM.win (s_know n2fs_724) 12 16 (length (s_know n2fs_724))) (StartupHSMach.HSM.win (fst (fst n2sc_724)) 12 16 (length (s_know n2fs_724))).
Local Strategy expand [n2en_724_12].
Lemma n2we724_12 : StartupHSMach.HSM.warm_list n2en_724_12 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_724_13 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_724 (fst n2xc_724_0) n2gl_724 (StartupHSMach.HSM.win (s_know n2fs_724) 13 16 (length (s_know n2fs_724))) (StartupHSMach.HSM.win (fst (fst n2sc_724)) 13 16 (length (s_know n2fs_724))).
Local Strategy expand [n2en_724_13].
Lemma n2we724_13 : StartupHSMach.HSM.warm_list n2en_724_13 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_724_14 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_724 (fst n2xc_724_0) n2gl_724 (StartupHSMach.HSM.win (s_know n2fs_724) 14 16 (length (s_know n2fs_724))) (StartupHSMach.HSM.win (fst (fst n2sc_724)) 14 16 (length (s_know n2fs_724))).
Local Strategy expand [n2en_724_14].
Lemma n2we724_14 : StartupHSMach.HSM.warm_list n2en_724_14 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_724_15 : list kentry := AxSymExec3B.AX2B.entriesG n2bc_724 (fst n2xc_724_0) n2gl_724 (StartupHSMach.HSM.win (s_know n2fs_724) 15 16 (length (s_know n2fs_724))) (StartupHSMach.HSM.win (fst (fst n2sc_724)) 15 16 (length (s_know n2fs_724))).
Local Strategy expand [n2en_724_15].
Lemma n2we724_15 : StartupHSMach.HSM.warm_list n2en_724_15 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2en_724 : list kentry := concat [n2en_724_0; n2en_724_1; n2en_724_2; n2en_724_3; n2en_724_4; n2en_724_5; n2en_724_6; n2en_724_7; n2en_724_8; n2en_724_9; n2en_724_10; n2en_724_11; n2en_724_12; n2en_724_13; n2en_724_14; n2en_724_15].
Local Strategy expand [n2en_724].
Lemma n2eE724 : AxSymExec3B.AX2B.entriesG n2bc_724 (fst n2xc_724_0) n2gl_724 (s_know n2fs_724) (fst (fst n2sc_724)) = n2en_724.
Proof. rewrite (AsanStartupCertN2k.N2K.eG_win n2bc_724 (fst n2xc_724_0) n2gl_724 (s_know n2fs_724) (fst (fst n2sc_724)) 16 eq_refl). reflexivity. Qed.
Definition n2st_724 : acs := StartupHSMach.HSM.cl_mk 453 n2st_723 n2fs_724 (StartupHSMach.HSM.cl_kn n2fs_724 n2lg_724 (StartupHSMach.HSM.cl_sp n2bc_724 n2xc_724_0) n2en_724).
Local Strategy expand [n2st_724].
Lemma n2wt724 : StartupHSMach.HSM.warm_acs n2st_724 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Definition n2q_724 : plan := StartupHSMach.HSM.rest 1 n2q_723.
Local Strategy expand [n2q_724].
Lemma n2gE724 : StartupHSMach.HSM.cl_log n2fs_724 = n2lg_724.
Proof. exact eq_refl. Qed.
Lemma n2xF724 : StartupHSMach.HSM.cl_stx n2bc_724 n2lg_724 = n2xc_724_0.
Proof. exact n2xE724. Qed.
Lemma n2sE724 : StartupHSMach.HSM.cl_scan n2bc_724 n2fs_724 n2xc_724_0 = n2sc_724.
Proof. exact eq_refl. Qed.
Lemma n2lE724 : AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd n2sc_724)) (fst n2xc_724_0) = n2gl_724.
Proof. exact eq_refl. Qed.
Lemma n2eF724 : StartupHSMach.HSM.cl_en n2bc_724 n2fs_724 n2xc_724_0 (StartupHSMach.HSM.cl_scan n2bc_724 n2fs_724 n2xc_724_0) = n2en_724.
Proof. unfold StartupHSMach.HSM.cl_en. rewrite n2sE724. rewrite n2lE724. exact n2eE724. Qed.
Lemma n2cc724 : StartupHSRunCut.RCUT.rcut_close 453 n2bc_724 n2st_723 n2fs_724 = Some n2st_724.
Proof. unfold StartupHSRunCut.RCUT.rcut_close. rewrite (StartupHSMach.HSM.close_parts 453 n2bc_724 n2st_723 n2fs_724). rewrite n2gE724. rewrite n2xF724. rewrite n2eF724. exact eq_refl. Qed.
Lemma n2ra724 : StartupHSRunCut.RCUT.rcut_steps SEGS n2bc_724 n2kx_724 ITv 0 (AsanStartupCertNCm.NCM.pr_stops n2q_723 ++ STOPS BOTH) (300 + (300 + (300 + (300))))%nat (StartupHSRunCut.RCUT.rcut_start n2st_723) = n2l_724_4.
Proof. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_724_1; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_724_2; reflexivity|]. eapply StartupHSRunCut.RCUT.rcut_steps_chain; [unfold n2l_724_3; reflexivity|]. unfold n2l_724_4; reflexivity. Qed.
Lemma n2bk724 : StartupHSRunCut.RCUT.rcut_bc n2st_723 = n2bc_724.
Proof. unfold n2bc_724. reflexivity. Qed.
Lemma n2kk724 : StartupHSRunCut.RCUT.rcut_kx n2st_723 = n2kx_724.
Proof. unfold n2kx_724. reflexivity. Qed.
Lemma n2qr724 : n2q_723 = PRun (AsanStartupCertNCm.NCM.pr_stops n2q_723) (AsanStartupCertNCm.NCM.pr_k n2q_723).
Proof. vm_cast_no_check (@eq_refl plan n2q_723). Qed.
Lemma n2fk724 : fresh_ok 453 n2st_723 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2lq724 : Nat.leb (300 + (300 + (300 + (300))))%nat BF = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e724 : CK 2638 n2st_723 n2q_723 = CK 2637 n2st_724 n2q_724.
Proof. pose proof n2cc724 as H0. unfold n2fs_724 in H0. refine (eq_trans (f_equal (fun p => CK 2638 n2st_723 p) n2qr724) _). pose proof (StartupHSRunCut.RCUT.rcut_prun_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF 2637 n2st_723 (AsanStartupCertNCm.NCM.pr_stops n2q_723) (AsanStartupCertNCm.NCM.pr_k n2q_723) (300 + (300 + (300 + (300))))%nat n2bc_724 n2kx_724 n2l_724_4 n2st_724 n2bk724 n2kk724 n2fk724 n2lq724 n2ra724 H0) as H. change (AsanStartupCertNCm.NCM.pr_k n2q_723) with n2q_724 in H. exact H. Qed.
Definition n2r_725 : cres := CK 2637 n2st_724 (StartupHSMach.HSM.cutl HZ 1 n2q_724).
Local Strategy expand [n2r_725].
Definition n2st_725 : acs := StartupHSMach.HSM.hole_st n2r_725 n2st_724.
Local Strategy expand [n2st_725].
Definition n2q_725 : plan := StartupHSMach.HSM.rest 1 n2q_724.
Local Strategy expand [n2q_725].
Lemma n2pc725 : n2r_725 = CErr 4 (PHandoff HZ) n2st_725.
Proof. vm_cast_no_check (@eq_refl cres (CErr 4 (PHandoff HZ) n2st_725)). Qed.
Lemma n2ln725 : StartupHSMach.HSM.lin 1 n2q_724 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2e725 : CK 2637 n2st_724 n2q_724 = CK 2636 n2st_725 n2q_725.
Proof. pose proof n2pc725 as H0. unfold n2r_725 in H0. pose proof (StartupHSMach.HSM.cut_step SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF HZ 1 2636 2637 None n2st_724 n2q_724 n2st_725 hz2 n2ln725 eq_refl H0) as H. change (StartupHSMach.HSM.rest 1 n2q_724) with n2q_725 in H. exact H. Qed.
Lemma n2hq2 : n2q_725 = PHandoff (StartupHSMach.HSM.leaf_h n2q_725).
Proof. vm_cast_no_check (@eq_refl plan n2q_725). Qed.
Definition n2ch_2 : acs := StartupHSMach.HSM.opt_st (HSr (StartupHSMach.HSM.leaf_h n2q_725)) n2st_725.
Local Strategy expand [n2ch_2].
Lemma n2hh2 : HSr (StartupHSMach.HSM.leaf_h n2q_725) = Some n2ch_2.
Proof. vm_cast_no_check (@eq_refl (option acs) (Some n2ch_2)). Qed.
Lemma n2hp2 : StartupHSMach.HSM.ent_pre n2st_725 (Some n2ch_2) = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw2_0 : StartupHSMach.HSM.ent_win n2st_725 (Some n2ch_2) 0 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw2_1 : StartupHSMach.HSM.ent_win n2st_725 (Some n2ch_2) 1 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw2_2 : StartupHSMach.HSM.ent_win n2st_725 (Some n2ch_2) 2 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw2_3 : StartupHSMach.HSM.ent_win n2st_725 (Some n2ch_2) 3 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw2_4 : StartupHSMach.HSM.ent_win n2st_725 (Some n2ch_2) 4 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw2_5 : StartupHSMach.HSM.ent_win n2st_725 (Some n2ch_2) 5 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw2_6 : StartupHSMach.HSM.ent_win n2st_725 (Some n2ch_2) 6 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw2_7 : StartupHSMach.HSM.ent_win n2st_725 (Some n2ch_2) 7 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw2_8 : StartupHSMach.HSM.ent_win n2st_725 (Some n2ch_2) 8 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw2_9 : StartupHSMach.HSM.ent_win n2st_725 (Some n2ch_2) 9 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw2_10 : StartupHSMach.HSM.ent_win n2st_725 (Some n2ch_2) 10 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw2_11 : StartupHSMach.HSM.ent_win n2st_725 (Some n2ch_2) 11 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw2_12 : StartupHSMach.HSM.ent_win n2st_725 (Some n2ch_2) 12 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw2_13 : StartupHSMach.HSM.ent_win n2st_725 (Some n2ch_2) 13 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw2_14 : StartupHSMach.HSM.ent_win n2st_725 (Some n2ch_2) 14 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2hw2_15 : StartupHSMach.HSM.ent_win n2st_725 (Some n2ch_2) 15 16 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
Lemma n2ha2 : forallb (fun b => b) (map (fun i => StartupHSMach.HSM.ent_win n2st_725 (Some n2ch_2) i 16) (seq 0 16)) = true.
Proof. cbn [seq map forallb]. rewrite n2hw2_0, n2hw2_1, n2hw2_2, n2hw2_3, n2hw2_4, n2hw2_5, n2hw2_6, n2hw2_7, n2hw2_8, n2hw2_9, n2hw2_10, n2hw2_11, n2hw2_12, n2hw2_13, n2hw2_14, n2hw2_15. reflexivity. Qed.
Lemma n2lf2 : CK 2636 n2st_725 n2q_725 = COk (AsanStartupCertNCm.NCM.lf_sh n2q_725).
Proof. refine (eq_trans (f_equal (fun p => CK 2636 n2st_725 p) n2hq2) _). refine (eq_trans (AsanStartupCertN2k.N2K.leaf_ok SEGS ITv BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB HSr 0 BF 2635 n2st_725 (StartupHSMach.HSM.leaf_h n2q_725) n2ch_2 16 eq_refl n2hh2 n2hp2 n2ha2) _). vm_cast_no_check (@eq_refl cres (COk (AsanStartupCertNCm.NCM.lf_sh n2q_725))). Qed.
Lemma n2pt_T_1 : CK 2998 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2sa_1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2qa_1 = COk (AsanStartupCertNCm.NCM.lf_sh OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2q_363).
Proof. exact (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e2 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e3 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e4 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e5 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e6 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e8 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e9 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e10 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e13 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e15 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e19 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e22 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e25 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e28 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e31 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e33 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e35 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e37 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e40 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e43 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e46 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e49 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e51 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e54 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e57 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e59 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e61 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e63 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e65 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e67 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e69 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e71 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e73 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e75 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e77 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e79 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e81 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e83 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e85 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e87 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e89 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e91 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e93 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e95 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e97 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e99 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e101 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e103 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e105 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e107 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e109 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e111 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e113 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e115 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e117 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e119 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e120 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e121 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e123 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e125 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e127 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e129 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e131 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e133 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e135 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e137 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e139 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e141 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e143 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e145 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e147 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e149 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e151 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e153 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e155 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e157 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e159 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e161 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e163 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e165 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e167 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e169 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e171 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e173 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e175 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e177 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e179 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e181 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e183 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e185 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e187 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e189 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e191 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e193 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e195 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e197 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e199 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e201 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e203 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e205 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e207 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e209 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e211 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e213 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e215 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e217 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e219 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e221 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e223 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e225 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xe_1 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e227 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e229 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e231 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e233 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e235 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e237 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e239 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e241 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e243 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e245 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e247 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e249 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e251 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e253 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e255 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e257 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e259 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e261 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e263 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e265 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e267 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e269 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e271 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e273 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e275 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e277 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e279 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e281 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e283 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e285 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e287 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e288 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e289 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e290 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e291 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e292 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e293 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e294 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e295 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e296 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e297 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e298 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e299 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e300 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e301 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e302 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e303 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e304 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e305 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e306 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e307 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e308 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e309 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e310 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e311 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e312 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e313 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e314 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e315 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e316 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e317 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e318 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e319 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e320 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e321 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e322 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e323 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e324 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2e325 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT2.n2xe_2 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e326 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e327 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e328 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e329 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e330 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e331 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e332 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e333 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e334 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e335 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e336 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e337 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e338 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e339 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e340 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e341 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e342 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e343 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e344 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e345 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e346 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e347 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e348 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e349 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e350 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e351 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e352 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e353 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e354 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e355 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e356 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e357 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e358 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e359 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e360 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e361 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e362 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e363 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2lf1))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))). Qed.
Lemma n2pt_T_2 : CK 2998 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2sb_1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2qb_1 = COk (AsanStartupCertNCm.NCM.lf_sh n2q_725).
Proof. exact (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xe_3 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e364 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e365 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e366 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e367 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e368 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e370 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e371 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e372 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e375 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e377 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e381 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e384 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e387 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e390 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e393 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e396 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e399 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e402 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e405 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e408 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e411 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e414 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e417 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e419 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e421 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e423 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e425 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e427 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e429 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e431 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e433 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e435 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e437 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e439 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e441 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e443 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e445 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e447 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e449 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e451 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e453 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e455 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e457 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e459 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e461 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e463 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e465 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e467 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e469 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e471 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e473 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e475 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e477 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e479 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e481 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e483 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e485 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e487 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e489 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e491 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e493 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e495 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e497 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e499 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e501 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e503 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e505 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2e507 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2xe_4 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e509 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e511 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e513 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e515 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e517 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e519 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e521 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e523 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e525 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e527 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e529 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e531 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e533 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e535 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e537 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e539 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e541 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e543 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e545 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e547 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e549 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e551 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e553 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e555 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e557 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e559 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e561 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e563 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e565 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e567 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e569 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e571 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e573 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e575 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e577 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e579 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e581 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e583 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e585 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e587 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e589 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e591 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e593 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e595 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e597 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e599 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e601 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e603 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e604 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e605 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e607 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e609 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e611 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e613 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e615 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e617 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e619 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e621 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e623 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e625 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e627 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e629 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e631 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e633 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e635 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e637 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e639 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e641 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e643 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e645 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e647 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e649 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e650 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2e651 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT4.n2xe_5 (eq_trans n2e652 (eq_trans n2e653 (eq_trans n2e654 (eq_trans n2e655 (eq_trans n2e656 (eq_trans n2e657 (eq_trans n2e658 (eq_trans n2e659 (eq_trans n2e660 (eq_trans n2e661 (eq_trans n2e662 (eq_trans n2e663 (eq_trans n2e664 (eq_trans n2e665 (eq_trans n2e666 (eq_trans n2e667 (eq_trans n2e668 (eq_trans n2e669 (eq_trans n2e670 (eq_trans n2e671 (eq_trans n2e672 (eq_trans n2e673 (eq_trans n2e674 (eq_trans n2e675 (eq_trans n2e676 (eq_trans n2e677 (eq_trans n2e678 (eq_trans n2e679 (eq_trans n2e680 (eq_trans n2e681 (eq_trans n2e682 (eq_trans n2e683 (eq_trans n2e684 (eq_trans n2e685 (eq_trans n2e686 (eq_trans n2e687 (eq_trans n2e688 (eq_trans n2e689 (eq_trans n2e690 (eq_trans n2e691 (eq_trans n2e692 (eq_trans n2e693 (eq_trans n2e694 (eq_trans n2e695 (eq_trans n2e696 (eq_trans n2e697 (eq_trans n2e698 (eq_trans n2e699 (eq_trans n2e700 (eq_trans n2e701 (eq_trans n2e702 (eq_trans n2e703 (eq_trans n2e704 (eq_trans n2e705 (eq_trans n2e706 (eq_trans n2e707 (eq_trans n2e708 (eq_trans n2e709 (eq_trans n2e710 (eq_trans n2e711 (eq_trans n2e712 (eq_trans n2e713 (eq_trans n2e714 (eq_trans n2e715 (eq_trans n2e716 (eq_trans n2e717 (eq_trans n2e718 (eq_trans n2e719 (eq_trans n2e720 (eq_trans n2e721 (eq_trans n2e722 (eq_trans n2e723 (eq_trans n2e724 (eq_trans n2e725 n2lf2))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))). Qed.
Lemma n2pt_T : CK 3000 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2st_0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2q_0 = COk (SCase OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2E_1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2M_1 (AsanStartupCertNCm.NCM.lf_sh OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2q_363) (AsanStartupCertNCm.NCM.lf_sh n2q_725)).
Proof. exact (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2e1 (eq_trans OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2sp1 (eq_trans (f_equal2 (AsanStartupCertNCm.NCM.comb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2E_1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2M_1) n2pt_T_1 n2pt_T_2) (AsanStartupCertNCm.NCM.comb_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2E_1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2M_1 (AsanStartupCertNCm.NCM.lf_sh OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2q_363) (AsanStartupCertNCm.NCM.lf_sh n2q_725))))). Qed.
Local Strategy expand [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2st_0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2q_0].
Definition n2sh_f : shape := (SCase OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2E_1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2M_1 (AsanStartupCertNCm.NCM.lf_sh OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT3.n2q_363) (AsanStartupCertNCm.NCM.lf_sh n2q_725)).
Local Strategy expand [n2sh_f].
Lemma n2cert_f : check SEGS IT2n BOTH 453 LIMIT_T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2xnsT XE XB
  (AHC.HS2 false) 0 BF 3000 None (AHC.st2 false) startup2_plan = COk n2sh_f.
Proof.
  rewrite StartupHSTab2_4.HST2L.IT2nL_eq. change (AHC.st2 false) with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2st_0. change startup2_plan with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanStartupCertN2fT1.n2q_0.
  fold StartupHSMach.HSM.BFUEL. exact n2pt_T.
Qed.
