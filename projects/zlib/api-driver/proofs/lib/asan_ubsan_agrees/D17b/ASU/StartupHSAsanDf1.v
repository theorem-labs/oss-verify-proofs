(* SPDX-License-Identifier: MIT *)
(* Stage D (startup_plan_segC) of the start-up hole states, CONFIG_RSEQ = f, part 1 of 1, in pieces of at most 2 s
   (plain mode).
   [fin] is the stage's settled hole map. Every value is computed here; no layout value is typed. *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlanCore AsanPlan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import StartupPlanAsan StartupHSAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import StartupPlan2Asan StartupHS2Asan AsanRelayout AsanHoleStates.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import StartupHSMach StartupHSRunCut.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import StartupHSTabs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require StartupHSAsanCf1.
Import ListNotations. Import AX2. Import APC. Import AP. Import AHS.
Open Scope Z_scope.
(* table warm-up (VM values do not cross files), one chunk per sentence *)
Definition w_1 : bool := Eval vm_compute in HSM.warm HST.ITDv.
(* the warm-up of a block-run loop state (it matches, so it forces) *)
Definition wl (l : StartupHSRunCut.RCUT.rcl) : bool := match l with StartupHSRunCut.RCUT.RCDone _ => true | StartupHSRunCut.RCUT.RCMore _ _ _ => true end.
(* chain pieces: HS = hs_get m_0 (None at HZ; no hand-off before a leaf) *)
Definition m_0 : list (nat * acs) := Eval vm_compute in [(0%nat, RL false HS_asanD_0)].
Definition st_0 : acs := Eval vm_compute in get0 StartupHSAsanCf1.fin 12.
Definition q_0 : plan := startup_plan_segC.
Definition F_0 : nat := 3000.
Definition er_1 : option (Z * Z) := HSM.split_er q_0 st_0.
Definition v_er_1 : bool := Eval vm_compute in HSM.warm_opt er_1.
Definition cs_1 : nat := HSM.split_case q_0 er_1.
Definition sc1_1 : acs := HSM.split_lo q_0 er_1 st_0.
Definition v_sc1_1 : bool := Eval vm_compute in HSM.warm_acs sc1_1.
Definition sc2_1 : acs := HSM.split_hi q_0 er_1 st_0.
Definition v_sc2_1 : bool := Eval vm_compute in HSM.warm_acs sc2_1.
Definition qa_1 : plan := HSM.kid1 q_0.
Definition qb_1 : plan := HSM.kid2 q_0.
Definition st_1 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2999 None sc1_1 (HSM.cutl HSM.HZ 1 qa_1)) sc1_1.
Definition v_st_1 : bool := Eval vm_compute in HSM.warm_acs st_1.
Definition q_1 : plan := HSM.rest 1 qa_1.
Definition F_1 : nat := 2998.
Definition st_2 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2998 None st_1 (HSM.cutl HSM.HZ 1 q_1)) st_1.
Definition v_st_2 : bool := Eval vm_compute in HSM.warm_acs st_2.
Definition q_2 : plan := HSM.rest 1 q_1.
Definition F_2 : nat := 2997.
Definition st_3 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2997 None st_2 (HSM.cutl HSM.HZ 1 q_2)) st_2.
Definition v_st_3 : bool := Eval vm_compute in HSM.warm_acs st_3.
Definition q_3 : plan := HSM.rest 1 q_2.
Definition F_3 : nat := 2996.
Definition st_4 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2996 None st_3 (HSM.cutl HSM.HZ 1 q_3)) st_3.
Definition v_st_4 : bool := Eval vm_compute in HSM.warm_acs st_4.
Definition q_4 : plan := HSM.rest 1 q_3.
Definition F_4 : nat := 2995.
Definition st_5 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2995 None st_4 (HSM.cutl HSM.HZ 1 q_4)) st_4.
Definition v_st_5 : bool := Eval vm_compute in HSM.warm_acs st_5.
Definition q_5 : plan := HSM.rest 1 q_4.
Definition F_5 : nat := 2994.
Definition be_2 : bool := is_ecall_at SEGS st_5.
Definition bo_2 : option (acs * acs) := node_brk2 BOTH LIM st_5.
Definition v_bo_2 : bool := Eval vm_compute in HSM.warm_opt bo_2.
Definition sc1_2 : acs := HSM.brk_a bo_2 st_5.
Definition v_sc1_2 : bool := Eval vm_compute in HSM.warm_acs sc1_2.
Definition sc2_2 : acs := HSM.brk_b bo_2 st_5.
Definition v_sc2_2 : bool := Eval vm_compute in HSM.warm_acs sc2_2.
Definition qa_2 : plan := HSM.kid1 q_5.
Definition qb_2 : plan := HSM.kid2 q_5.
Definition st_6 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2993 None sc1_2 (HSM.cutl HSM.HZ 1 qa_2)) sc1_2.
Definition v_st_6 : bool := Eval vm_compute in HSM.warm_acs st_6.
Definition q_6 : plan := HSM.rest 1 qa_2.
Definition F_6 : nat := 2992.
Definition st_7 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2992 None st_6 (HSM.cutl HSM.HZ 1 q_6)) st_6.
Definition v_st_7 : bool := Eval vm_compute in HSM.warm_acs st_7.
Definition q_7 : plan := HSM.rest 1 q_6.
Definition F_7 : nat := 2991.
Definition st_8 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2991 None st_7 (HSM.cutl HSM.HZ 1 q_7)) st_7.
Definition v_st_8 : bool := Eval vm_compute in HSM.warm_acs st_8.
Definition q_8 : plan := HSM.rest 1 q_7.
Definition F_8 : nat := 2990.
Definition st_9 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2990 None st_8 (HSM.cutl HSM.HZ 1 q_8)) st_8.
Definition v_st_9 : bool := Eval vm_compute in HSM.warm_acs st_9.
Definition q_9 : plan := HSM.rest 1 q_8.
Definition F_9 : nat := 2989.
Definition st_10 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2989 None st_9 (HSM.cutl HSM.HZ 1 q_9)) st_9.
Definition v_st_10 : bool := Eval vm_compute in HSM.warm_acs st_10.
Definition q_10 : plan := HSM.rest 1 q_9.
Definition F_10 : nat := 2988.
Definition bc_11 := StartupHSRunCut.RCUT.rcut_bc st_10.
Definition kx_11 := StartupHSRunCut.RCUT.rcut_kx st_10.
Definition l_11_0 := StartupHSRunCut.RCUT.rcut_start st_10.
Definition v_l_11_0 : bool := Eval vm_compute in wl l_11_0.
Definition l_11_1 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_11 kx_11 HST.ITDv 0 (HSM.pstops q_10 ++ STOPS BOTH) 200 l_11_0.
Definition v_l_11_1 : bool := Eval vm_compute in wl l_11_1.
Definition l_11_2 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_11 kx_11 HST.ITDv 0 (HSM.pstops q_10 ++ STOPS BOTH) 200 l_11_1.
Definition v_l_11_2 : bool := Eval vm_compute in wl l_11_2.
Definition l_11_3 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_11 kx_11 HST.ITDv 0 (HSM.pstops q_10 ++ STOPS BOTH) 200 l_11_2.
Definition v_l_11_3 : bool := Eval vm_compute in wl l_11_3.
Definition l_11_4 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_11 kx_11 HST.ITDv 0 (HSM.pstops q_10 ++ STOPS BOTH) 200 l_11_3.
Definition v_l_11_4 : bool := Eval vm_compute in wl l_11_4.
Definition l_11_5 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_11 kx_11 HST.ITDv 0 (HSM.pstops q_10 ++ STOPS BOTH) 200 l_11_4.
Definition v_l_11_5 : bool := Eval vm_compute in wl l_11_5.
Definition fs_11 := StartupHSRunCut.RCUT.rcut_fin SEGS bc_11 kx_11 HST.ITDv 0 (HSM.pstops q_10 ++ STOPS BOTH) (HSM.BFUEL - (5 * 200)) l_11_5.
Definition v_fs_11 : bool := Eval vm_compute in HSM.warm_ss fs_11.
Definition lg_11 := HSM.cl_log fs_11.
Definition v_lg_11 : bool := Eval vm_compute in HSM.warm_list lg_11.
Definition sx_11 := HSM.cl_stx bc_11 lg_11.
Definition v_sx_11 : bool := Eval vm_compute in HSM.warm_pair sx_11.
Definition sc_11 := HSM.cl_scan bc_11 fs_11 sx_11.
Definition v_sc_11 : bool := Eval vm_compute in HSM.warm_pair sc_11.
Definition sp_11 := HSM.cl_sp bc_11 sx_11.
Definition v_sp_11 : bool := Eval vm_compute in HSM.warm_list sp_11.
Definition gl_11 := HSM.cl_gl sx_11 sc_11.
Definition en_11_0 := HSM.cl_en_part bc_11 fs_11 sx_11 gl_11 sc_11 0 4.
Definition v_en_11_0 : bool := Eval vm_compute in HSM.warm_list en_11_0.
Definition en_11_1 := HSM.cl_en_part bc_11 fs_11 sx_11 gl_11 sc_11 1 4.
Definition v_en_11_1 : bool := Eval vm_compute in HSM.warm_list en_11_1.
Definition en_11_2 := HSM.cl_en_part bc_11 fs_11 sx_11 gl_11 sc_11 2 4.
Definition v_en_11_2 : bool := Eval vm_compute in HSM.warm_list en_11_2.
Definition en_11_3 := HSM.cl_en_part bc_11 fs_11 sx_11 gl_11 sc_11 3 4.
Definition v_en_11_3 : bool := Eval vm_compute in HSM.warm_list en_11_3.
Definition en_11 := HSM.cl_cat [en_11_0; en_11_1; en_11_2; en_11_3].
Definition v_en_11 : bool := Eval vm_compute in HSM.warm_list en_11.
Definition kn_11 := HSM.cl_kn fs_11 lg_11 sp_11 en_11.
Definition v_kn_11 : bool := Eval vm_compute in HSM.warm_list kn_11.
Definition st_11 : acs := HSM.cl_mk 394 st_10 fs_11 kn_11.
Definition v_st_11 : bool := Eval vm_compute in HSM.warm_acs st_11.
Definition q_11 : plan := HSM.rest 1 q_10.
Definition F_11 : nat := 2987.
Definition st_12 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2987 None st_11 (HSM.cutl HSM.HZ 1 q_11)) st_11.
Definition v_st_12 : bool := Eval vm_compute in HSM.warm_acs st_12.
Definition q_12 : plan := HSM.rest 1 q_11.
Definition F_12 : nat := 2986.
Definition st_13 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2986 None st_12 (HSM.cutl HSM.HZ 1 q_12)) st_12.
Definition v_st_13 : bool := Eval vm_compute in HSM.warm_acs st_13.
Definition q_13 : plan := HSM.rest 1 q_12.
Definition F_13 : nat := 2985.
Definition st_14 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2985 None st_13 (HSM.cutl HSM.HZ 1 q_13)) st_13.
Definition v_st_14 : bool := Eval vm_compute in HSM.warm_acs st_14.
Definition q_14 : plan := HSM.rest 1 q_13.
Definition F_14 : nat := 2984.
Definition st_15 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2984 None st_14 (HSM.cutl HSM.HZ 1 q_14)) st_14.
Definition v_st_15 : bool := Eval vm_compute in HSM.warm_acs st_15.
Definition q_15 : plan := HSM.rest 1 q_14.
Definition F_15 : nat := 2983.
Definition bc_16 := StartupHSRunCut.RCUT.rcut_bc st_15.
Definition kx_16 := StartupHSRunCut.RCUT.rcut_kx st_15.
Definition l_16_0 := StartupHSRunCut.RCUT.rcut_start st_15.
Definition v_l_16_0 : bool := Eval vm_compute in wl l_16_0.
Definition l_16_1 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_16 kx_16 HST.ITDv 0 (HSM.pstops q_15 ++ STOPS BOTH) 200 l_16_0.
Definition v_l_16_1 : bool := Eval vm_compute in wl l_16_1.
Definition l_16_2 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_16 kx_16 HST.ITDv 0 (HSM.pstops q_15 ++ STOPS BOTH) 200 l_16_1.
Definition v_l_16_2 : bool := Eval vm_compute in wl l_16_2.
Definition l_16_3 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_16 kx_16 HST.ITDv 0 (HSM.pstops q_15 ++ STOPS BOTH) 200 l_16_2.
Definition v_l_16_3 : bool := Eval vm_compute in wl l_16_3.
Definition l_16_4 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_16 kx_16 HST.ITDv 0 (HSM.pstops q_15 ++ STOPS BOTH) 200 l_16_3.
Definition v_l_16_4 : bool := Eval vm_compute in wl l_16_4.
Definition l_16_5 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_16 kx_16 HST.ITDv 0 (HSM.pstops q_15 ++ STOPS BOTH) 200 l_16_4.
Definition v_l_16_5 : bool := Eval vm_compute in wl l_16_5.
Definition fs_16 := StartupHSRunCut.RCUT.rcut_fin SEGS bc_16 kx_16 HST.ITDv 0 (HSM.pstops q_15 ++ STOPS BOTH) (HSM.BFUEL - (5 * 200)) l_16_5.
Definition v_fs_16 : bool := Eval vm_compute in HSM.warm_ss fs_16.
Definition lg_16 := HSM.cl_log fs_16.
Definition v_lg_16 : bool := Eval vm_compute in HSM.warm_list lg_16.
Definition sx_16 := HSM.cl_stx bc_16 lg_16.
Definition v_sx_16 : bool := Eval vm_compute in HSM.warm_pair sx_16.
Definition sc_16 := HSM.cl_scan bc_16 fs_16 sx_16.
Definition v_sc_16 : bool := Eval vm_compute in HSM.warm_pair sc_16.
Definition sp_16 := HSM.cl_sp bc_16 sx_16.
Definition v_sp_16 : bool := Eval vm_compute in HSM.warm_list sp_16.
Definition gl_16 := HSM.cl_gl sx_16 sc_16.
Definition en_16_0 := HSM.cl_en_part bc_16 fs_16 sx_16 gl_16 sc_16 0 4.
Definition v_en_16_0 : bool := Eval vm_compute in HSM.warm_list en_16_0.
Definition en_16_1 := HSM.cl_en_part bc_16 fs_16 sx_16 gl_16 sc_16 1 4.
Definition v_en_16_1 : bool := Eval vm_compute in HSM.warm_list en_16_1.
Definition en_16_2 := HSM.cl_en_part bc_16 fs_16 sx_16 gl_16 sc_16 2 4.
Definition v_en_16_2 : bool := Eval vm_compute in HSM.warm_list en_16_2.
Definition en_16_3 := HSM.cl_en_part bc_16 fs_16 sx_16 gl_16 sc_16 3 4.
Definition v_en_16_3 : bool := Eval vm_compute in HSM.warm_list en_16_3.
Definition en_16 := HSM.cl_cat [en_16_0; en_16_1; en_16_2; en_16_3].
Definition v_en_16 : bool := Eval vm_compute in HSM.warm_list en_16.
Definition kn_16 := HSM.cl_kn fs_16 lg_16 sp_16 en_16.
Definition v_kn_16 : bool := Eval vm_compute in HSM.warm_list kn_16.
Definition st_16 : acs := HSM.cl_mk 394 st_15 fs_16 kn_16.
Definition v_st_16 : bool := Eval vm_compute in HSM.warm_acs st_16.
Definition q_16 : plan := HSM.rest 1 q_15.
Definition F_16 : nat := 2982.
Definition st_17 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2982 None st_16 (HSM.cutl HSM.HZ 1 q_16)) st_16.
Definition v_st_17 : bool := Eval vm_compute in HSM.warm_acs st_17.
Definition q_17 : plan := HSM.rest 1 q_16.
Definition F_17 : nat := 2981.
Definition st_18 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2981 None st_17 (HSM.cutl HSM.HZ 1 q_17)) st_17.
Definition v_st_18 : bool := Eval vm_compute in HSM.warm_acs st_18.
Definition q_18 : plan := HSM.rest 1 q_17.
Definition F_18 : nat := 2980.
Definition st_19 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2980 None st_18 (HSM.cutl HSM.HZ 1 q_18)) st_18.
Definition v_st_19 : bool := Eval vm_compute in HSM.warm_acs st_19.
Definition q_19 : plan := HSM.rest 1 q_18.
Definition F_19 : nat := 2979.
Definition st_20 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2979 None st_19 (HSM.cutl HSM.HZ 1 q_19)) st_19.
Definition v_st_20 : bool := Eval vm_compute in HSM.warm_acs st_20.
Definition q_20 : plan := HSM.rest 1 q_19.
Definition F_20 : nat := 2978.
Definition st_21 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2978 None st_20 (HSM.cutl HSM.HZ 1 q_20)) st_20.
Definition v_st_21 : bool := Eval vm_compute in HSM.warm_acs st_21.
Definition q_21 : plan := HSM.rest 1 q_20.
Definition F_21 : nat := 2977.
Definition st_22 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2977 None st_21 (HSM.cutl HSM.HZ 1 q_21)) st_21.
Definition v_st_22 : bool := Eval vm_compute in HSM.warm_acs st_22.
Definition q_22 : plan := HSM.rest 1 q_21.
Definition F_22 : nat := 2976.
Definition st_23 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2976 None st_22 (HSM.cutl HSM.HZ 1 q_22)) st_22.
Definition v_st_23 : bool := Eval vm_compute in HSM.warm_acs st_23.
Definition q_23 : plan := HSM.rest 1 q_22.
Definition F_23 : nat := 2975.
Definition st_24 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2975 None st_23 (HSM.cutl HSM.HZ 1 q_23)) st_23.
Definition v_st_24 : bool := Eval vm_compute in HSM.warm_acs st_24.
Definition q_24 : plan := HSM.rest 1 q_23.
Definition F_24 : nat := 2974.
Definition st_25 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2974 None st_24 (HSM.cutl HSM.HZ 1 q_24)) st_24.
Definition v_st_25 : bool := Eval vm_compute in HSM.warm_acs st_25.
Definition q_25 : plan := HSM.rest 1 q_24.
Definition F_25 : nat := 2973.
Definition st_26 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2973 None st_25 (HSM.cutl HSM.HZ 1 q_25)) st_25.
Definition v_st_26 : bool := Eval vm_compute in HSM.warm_acs st_26.
Definition q_26 : plan := HSM.rest 1 q_25.
Definition F_26 : nat := 2972.
Definition st_27 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2972 None st_26 (HSM.cutl HSM.HZ 1 q_26)) st_26.
Definition v_st_27 : bool := Eval vm_compute in HSM.warm_acs st_27.
Definition q_27 : plan := HSM.rest 1 q_26.
Definition F_27 : nat := 2971.
Definition st_28 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2971 None st_27 (HSM.cutl HSM.HZ 1 q_27)) st_27.
Definition v_st_28 : bool := Eval vm_compute in HSM.warm_acs st_28.
Definition q_28 : plan := HSM.rest 1 q_27.
Definition F_28 : nat := 2970.
Definition st_29 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2970 None st_28 (HSM.cutl HSM.HZ 1 q_28)) st_28.
Definition v_st_29 : bool := Eval vm_compute in HSM.warm_acs st_29.
Definition q_29 : plan := HSM.rest 1 q_28.
Definition F_29 : nat := 2969.
Definition st_30 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2969 None st_29 (HSM.cutl HSM.HZ 1 q_29)) st_29.
Definition v_st_30 : bool := Eval vm_compute in HSM.warm_acs st_30.
Definition q_30 : plan := HSM.rest 1 q_29.
Definition F_30 : nat := 2968.
Definition st_31 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2968 None st_30 (HSM.cutl HSM.HZ 1 q_30)) st_30.
Definition v_st_31 : bool := Eval vm_compute in HSM.warm_acs st_31.
Definition q_31 : plan := HSM.rest 1 q_30.
Definition F_31 : nat := 2967.
Definition st_32 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2967 None st_31 (HSM.cutl HSM.HZ 1 q_31)) st_31.
Definition v_st_32 : bool := Eval vm_compute in HSM.warm_acs st_32.
Definition q_32 : plan := HSM.rest 1 q_31.
Definition F_32 : nat := 2966.
Definition st_33 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2966 None st_32 (HSM.cutl HSM.HZ 1 q_32)) st_32.
Definition v_st_33 : bool := Eval vm_compute in HSM.warm_acs st_33.
Definition q_33 : plan := HSM.rest 1 q_32.
Definition F_33 : nat := 2965.
Definition st_34 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2965 None st_33 (HSM.cutl HSM.HZ 1 q_33)) st_33.
Definition v_st_34 : bool := Eval vm_compute in HSM.warm_acs st_34.
Definition q_34 : plan := HSM.rest 1 q_33.
Definition F_34 : nat := 2964.
Definition st_35 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2964 None st_34 (HSM.cutl HSM.HZ 1 q_34)) st_34.
Definition v_st_35 : bool := Eval vm_compute in HSM.warm_acs st_35.
Definition q_35 : plan := HSM.rest 1 q_34.
Definition F_35 : nat := 2963.
Definition st_36 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2963 None st_35 (HSM.cutl HSM.HZ 1 q_35)) st_35.
Definition v_st_36 : bool := Eval vm_compute in HSM.warm_acs st_36.
Definition q_36 : plan := HSM.rest 1 q_35.
Definition F_36 : nat := 2962.
Definition st_37 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2962 None st_36 (HSM.cutl HSM.HZ 1 q_36)) st_36.
Definition v_st_37 : bool := Eval vm_compute in HSM.warm_acs st_37.
Definition q_37 : plan := HSM.rest 1 q_36.
Definition F_37 : nat := 2961.
Definition st_38 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2961 None st_37 (HSM.cutl HSM.HZ 1 q_37)) st_37.
Definition v_st_38 : bool := Eval vm_compute in HSM.warm_acs st_38.
Definition q_38 : plan := HSM.rest 1 q_37.
Definition F_38 : nat := 2960.
Definition st_39 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2960 None st_38 (HSM.cutl HSM.HZ 1 q_38)) st_38.
Definition v_st_39 : bool := Eval vm_compute in HSM.warm_acs st_39.
Definition q_39 : plan := HSM.rest 1 q_38.
Definition F_39 : nat := 2959.
Definition st_40 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2959 None st_39 (HSM.cutl HSM.HZ 1 q_39)) st_39.
Definition v_st_40 : bool := Eval vm_compute in HSM.warm_acs st_40.
Definition q_40 : plan := HSM.rest 1 q_39.
Definition F_40 : nat := 2958.
Definition st_41 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2958 None st_40 (HSM.cutl HSM.HZ 1 q_40)) st_40.
Definition v_st_41 : bool := Eval vm_compute in HSM.warm_acs st_41.
Definition q_41 : plan := HSM.rest 1 q_40.
Definition F_41 : nat := 2957.
Definition st_42 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2957 None st_41 (HSM.cutl HSM.HZ 1 q_41)) st_41.
Definition v_st_42 : bool := Eval vm_compute in HSM.warm_acs st_42.
Definition q_42 : plan := HSM.rest 1 q_41.
Definition F_42 : nat := 2956.
Definition st_43 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2956 None st_42 (HSM.cutl HSM.HZ 1 q_42)) st_42.
Definition v_st_43 : bool := Eval vm_compute in HSM.warm_acs st_43.
Definition q_43 : plan := HSM.rest 1 q_42.
Definition F_43 : nat := 2955.
Definition st_44 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2955 None st_43 (HSM.cutl HSM.HZ 1 q_43)) st_43.
Definition v_st_44 : bool := Eval vm_compute in HSM.warm_acs st_44.
Definition q_44 : plan := HSM.rest 1 q_43.
Definition F_44 : nat := 2954.
Definition st_45 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2954 None st_44 (HSM.cutl HSM.HZ 1 q_44)) st_44.
Definition v_st_45 : bool := Eval vm_compute in HSM.warm_acs st_45.
Definition q_45 : plan := HSM.rest 1 q_44.
Definition F_45 : nat := 2953.
Definition st_46 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2953 None st_45 (HSM.cutl HSM.HZ 1 q_45)) st_45.
Definition v_st_46 : bool := Eval vm_compute in HSM.warm_acs st_46.
Definition q_46 : plan := HSM.rest 1 q_45.
Definition F_46 : nat := 2952.
Definition st_47 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2952 None st_46 (HSM.cutl HSM.HZ 1 q_46)) st_46.
Definition v_st_47 : bool := Eval vm_compute in HSM.warm_acs st_47.
Definition q_47 : plan := HSM.rest 1 q_46.
Definition F_47 : nat := 2951.
Definition st_48 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2951 None st_47 (HSM.cutl HSM.HZ 1 q_47)) st_47.
Definition v_st_48 : bool := Eval vm_compute in HSM.warm_acs st_48.
Definition q_48 : plan := HSM.rest 1 q_47.
Definition F_48 : nat := 2950.
Definition st_49 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2950 None st_48 (HSM.cutl HSM.HZ 1 q_48)) st_48.
Definition v_st_49 : bool := Eval vm_compute in HSM.warm_acs st_49.
Definition q_49 : plan := HSM.rest 1 q_48.
Definition F_49 : nat := 2949.
Definition st_50 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2949 None st_49 (HSM.cutl HSM.HZ 1 q_49)) st_49.
Definition v_st_50 : bool := Eval vm_compute in HSM.warm_acs st_50.
Definition q_50 : plan := HSM.rest 1 q_49.
Definition F_50 : nat := 2948.
Definition st_51 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2948 None st_50 (HSM.cutl HSM.HZ 1 q_50)) st_50.
Definition v_st_51 : bool := Eval vm_compute in HSM.warm_acs st_51.
Definition q_51 : plan := HSM.rest 1 q_50.
Definition F_51 : nat := 2947.
Definition st_52 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2947 None st_51 (HSM.cutl HSM.HZ 1 q_51)) st_51.
Definition v_st_52 : bool := Eval vm_compute in HSM.warm_acs st_52.
Definition q_52 : plan := HSM.rest 1 q_51.
Definition F_52 : nat := 2946.
Definition st_53 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2946 None st_52 (HSM.cutl HSM.HZ 1 q_52)) st_52.
Definition v_st_53 : bool := Eval vm_compute in HSM.warm_acs st_53.
Definition q_53 : plan := HSM.rest 1 q_52.
Definition F_53 : nat := 2945.
Definition st_54 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2945 None st_53 (HSM.cutl HSM.HZ 1 q_53)) st_53.
Definition v_st_54 : bool := Eval vm_compute in HSM.warm_acs st_54.
Definition q_54 : plan := HSM.rest 1 q_53.
Definition F_54 : nat := 2944.
Definition st_55 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2944 None st_54 (HSM.cutl HSM.HZ 1 q_54)) st_54.
Definition v_st_55 : bool := Eval vm_compute in HSM.warm_acs st_55.
Definition q_55 : plan := HSM.rest 1 q_54.
Definition F_55 : nat := 2943.
Definition st_56 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2943 None st_55 (HSM.cutl HSM.HZ 1 q_55)) st_55.
Definition v_st_56 : bool := Eval vm_compute in HSM.warm_acs st_56.
Definition q_56 : plan := HSM.rest 1 q_55.
Definition F_56 : nat := 2942.
Definition st_57 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2942 None st_56 (HSM.cutl HSM.HZ 1 q_56)) st_56.
Definition v_st_57 : bool := Eval vm_compute in HSM.warm_acs st_57.
Definition q_57 : plan := HSM.rest 1 q_56.
Definition F_57 : nat := 2941.
Definition st_58 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2941 None st_57 (HSM.cutl HSM.HZ 1 q_57)) st_57.
Definition v_st_58 : bool := Eval vm_compute in HSM.warm_acs st_58.
Definition q_58 : plan := HSM.rest 1 q_57.
Definition F_58 : nat := 2940.
Definition st_59 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2940 None st_58 (HSM.cutl HSM.HZ 1 q_58)) st_58.
Definition v_st_59 : bool := Eval vm_compute in HSM.warm_acs st_59.
Definition q_59 : plan := HSM.rest 1 q_58.
Definition F_59 : nat := 2939.
Definition st_60 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2939 None st_59 (HSM.cutl HSM.HZ 1 q_59)) st_59.
Definition v_st_60 : bool := Eval vm_compute in HSM.warm_acs st_60.
Definition q_60 : plan := HSM.rest 1 q_59.
Definition F_60 : nat := 2938.
Definition st_61 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2938 None st_60 (HSM.cutl HSM.HZ 1 q_60)) st_60.
Definition v_st_61 : bool := Eval vm_compute in HSM.warm_acs st_61.
Definition q_61 : plan := HSM.rest 1 q_60.
Definition F_61 : nat := 2937.
Definition st_62 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2937 None st_61 (HSM.cutl HSM.HZ 1 q_61)) st_61.
Definition v_st_62 : bool := Eval vm_compute in HSM.warm_acs st_62.
Definition q_62 : plan := HSM.rest 1 q_61.
Definition F_62 : nat := 2936.
Definition st_63 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2936 None st_62 (HSM.cutl HSM.HZ 1 q_62)) st_62.
Definition v_st_63 : bool := Eval vm_compute in HSM.warm_acs st_63.
Definition q_63 : plan := HSM.rest 1 q_62.
Definition F_63 : nat := 2935.
Definition st_64 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2935 None st_63 (HSM.cutl HSM.HZ 1 q_63)) st_63.
Definition v_st_64 : bool := Eval vm_compute in HSM.warm_acs st_64.
Definition q_64 : plan := HSM.rest 1 q_63.
Definition F_64 : nat := 2934.
Definition st_65 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2993 None sc2_2 (HSM.cutl HSM.HZ 1 qb_2)) sc2_2.
Definition v_st_65 : bool := Eval vm_compute in HSM.warm_acs st_65.
Definition q_65 : plan := HSM.rest 1 qb_2.
Definition F_65 : nat := 2992.
Definition st_66 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2992 None st_65 (HSM.cutl HSM.HZ 1 q_65)) st_65.
Definition v_st_66 : bool := Eval vm_compute in HSM.warm_acs st_66.
Definition q_66 : plan := HSM.rest 1 q_65.
Definition F_66 : nat := 2991.
Definition st_67 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2991 None st_66 (HSM.cutl HSM.HZ 1 q_66)) st_66.
Definition v_st_67 : bool := Eval vm_compute in HSM.warm_acs st_67.
Definition q_67 : plan := HSM.rest 1 q_66.
Definition F_67 : nat := 2990.
Definition st_68 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2990 None st_67 (HSM.cutl HSM.HZ 1 q_67)) st_67.
Definition v_st_68 : bool := Eval vm_compute in HSM.warm_acs st_68.
Definition q_68 : plan := HSM.rest 1 q_67.
Definition F_68 : nat := 2989.
Definition st_69 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2989 None st_68 (HSM.cutl HSM.HZ 1 q_68)) st_68.
Definition v_st_69 : bool := Eval vm_compute in HSM.warm_acs st_69.
Definition q_69 : plan := HSM.rest 1 q_68.
Definition F_69 : nat := 2988.
Definition st_70 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2988 None st_69 (HSM.cutl HSM.HZ 1 q_69)) st_69.
Definition v_st_70 : bool := Eval vm_compute in HSM.warm_acs st_70.
Definition q_70 : plan := HSM.rest 1 q_69.
Definition F_70 : nat := 2987.
Definition bc_71 := StartupHSRunCut.RCUT.rcut_bc st_70.
Definition kx_71 := StartupHSRunCut.RCUT.rcut_kx st_70.
Definition l_71_0 := StartupHSRunCut.RCUT.rcut_start st_70.
Definition v_l_71_0 : bool := Eval vm_compute in wl l_71_0.
Definition l_71_1 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_71 kx_71 HST.ITDv 0 (HSM.pstops q_70 ++ STOPS BOTH) 200 l_71_0.
Definition v_l_71_1 : bool := Eval vm_compute in wl l_71_1.
Definition l_71_2 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_71 kx_71 HST.ITDv 0 (HSM.pstops q_70 ++ STOPS BOTH) 200 l_71_1.
Definition v_l_71_2 : bool := Eval vm_compute in wl l_71_2.
Definition l_71_3 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_71 kx_71 HST.ITDv 0 (HSM.pstops q_70 ++ STOPS BOTH) 200 l_71_2.
Definition v_l_71_3 : bool := Eval vm_compute in wl l_71_3.
Definition l_71_4 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_71 kx_71 HST.ITDv 0 (HSM.pstops q_70 ++ STOPS BOTH) 200 l_71_3.
Definition v_l_71_4 : bool := Eval vm_compute in wl l_71_4.
Definition l_71_5 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_71 kx_71 HST.ITDv 0 (HSM.pstops q_70 ++ STOPS BOTH) 200 l_71_4.
Definition v_l_71_5 : bool := Eval vm_compute in wl l_71_5.
Definition fs_71 := StartupHSRunCut.RCUT.rcut_fin SEGS bc_71 kx_71 HST.ITDv 0 (HSM.pstops q_70 ++ STOPS BOTH) (HSM.BFUEL - (5 * 200)) l_71_5.
Definition v_fs_71 : bool := Eval vm_compute in HSM.warm_ss fs_71.
Definition lg_71 := HSM.cl_log fs_71.
Definition v_lg_71 : bool := Eval vm_compute in HSM.warm_list lg_71.
Definition sx_71 := HSM.cl_stx bc_71 lg_71.
Definition v_sx_71 : bool := Eval vm_compute in HSM.warm_pair sx_71.
Definition sc_71 := HSM.cl_scan bc_71 fs_71 sx_71.
Definition v_sc_71 : bool := Eval vm_compute in HSM.warm_pair sc_71.
Definition sp_71 := HSM.cl_sp bc_71 sx_71.
Definition v_sp_71 : bool := Eval vm_compute in HSM.warm_list sp_71.
Definition gl_71 := HSM.cl_gl sx_71 sc_71.
Definition en_71_0 := HSM.cl_en_part bc_71 fs_71 sx_71 gl_71 sc_71 0 4.
Definition v_en_71_0 : bool := Eval vm_compute in HSM.warm_list en_71_0.
Definition en_71_1 := HSM.cl_en_part bc_71 fs_71 sx_71 gl_71 sc_71 1 4.
Definition v_en_71_1 : bool := Eval vm_compute in HSM.warm_list en_71_1.
Definition en_71_2 := HSM.cl_en_part bc_71 fs_71 sx_71 gl_71 sc_71 2 4.
Definition v_en_71_2 : bool := Eval vm_compute in HSM.warm_list en_71_2.
Definition en_71_3 := HSM.cl_en_part bc_71 fs_71 sx_71 gl_71 sc_71 3 4.
Definition v_en_71_3 : bool := Eval vm_compute in HSM.warm_list en_71_3.
Definition en_71 := HSM.cl_cat [en_71_0; en_71_1; en_71_2; en_71_3].
Definition v_en_71 : bool := Eval vm_compute in HSM.warm_list en_71.
Definition kn_71 := HSM.cl_kn fs_71 lg_71 sp_71 en_71.
Definition v_kn_71 : bool := Eval vm_compute in HSM.warm_list kn_71.
Definition st_71 : acs := HSM.cl_mk 394 st_70 fs_71 kn_71.
Definition v_st_71 : bool := Eval vm_compute in HSM.warm_acs st_71.
Definition q_71 : plan := HSM.rest 1 q_70.
Definition F_71 : nat := 2986.
Definition st_72 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2986 None st_71 (HSM.cutl HSM.HZ 1 q_71)) st_71.
Definition v_st_72 : bool := Eval vm_compute in HSM.warm_acs st_72.
Definition q_72 : plan := HSM.rest 1 q_71.
Definition F_72 : nat := 2985.
Definition st_73 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2985 None st_72 (HSM.cutl HSM.HZ 1 q_72)) st_72.
Definition v_st_73 : bool := Eval vm_compute in HSM.warm_acs st_73.
Definition q_73 : plan := HSM.rest 1 q_72.
Definition F_73 : nat := 2984.
Definition bc_74 := StartupHSRunCut.RCUT.rcut_bc st_73.
Definition kx_74 := StartupHSRunCut.RCUT.rcut_kx st_73.
Definition l_74_0 := StartupHSRunCut.RCUT.rcut_start st_73.
Definition v_l_74_0 : bool := Eval vm_compute in wl l_74_0.
Definition l_74_1 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_74 kx_74 HST.ITDv 0 (HSM.pstops q_73 ++ STOPS BOTH) 200 l_74_0.
Definition v_l_74_1 : bool := Eval vm_compute in wl l_74_1.
Definition l_74_2 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_74 kx_74 HST.ITDv 0 (HSM.pstops q_73 ++ STOPS BOTH) 200 l_74_1.
Definition v_l_74_2 : bool := Eval vm_compute in wl l_74_2.
Definition l_74_3 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_74 kx_74 HST.ITDv 0 (HSM.pstops q_73 ++ STOPS BOTH) 200 l_74_2.
Definition v_l_74_3 : bool := Eval vm_compute in wl l_74_3.
Definition l_74_4 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_74 kx_74 HST.ITDv 0 (HSM.pstops q_73 ++ STOPS BOTH) 200 l_74_3.
Definition v_l_74_4 : bool := Eval vm_compute in wl l_74_4.
Definition l_74_5 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_74 kx_74 HST.ITDv 0 (HSM.pstops q_73 ++ STOPS BOTH) 200 l_74_4.
Definition v_l_74_5 : bool := Eval vm_compute in wl l_74_5.
Definition fs_74 := StartupHSRunCut.RCUT.rcut_fin SEGS bc_74 kx_74 HST.ITDv 0 (HSM.pstops q_73 ++ STOPS BOTH) (HSM.BFUEL - (5 * 200)) l_74_5.
Definition v_fs_74 : bool := Eval vm_compute in HSM.warm_ss fs_74.
Definition lg_74 := HSM.cl_log fs_74.
Definition v_lg_74 : bool := Eval vm_compute in HSM.warm_list lg_74.
Definition sx_74 := HSM.cl_stx bc_74 lg_74.
Definition v_sx_74 : bool := Eval vm_compute in HSM.warm_pair sx_74.
Definition sc_74 := HSM.cl_scan bc_74 fs_74 sx_74.
Definition v_sc_74 : bool := Eval vm_compute in HSM.warm_pair sc_74.
Definition sp_74 := HSM.cl_sp bc_74 sx_74.
Definition v_sp_74 : bool := Eval vm_compute in HSM.warm_list sp_74.
Definition gl_74 := HSM.cl_gl sx_74 sc_74.
Definition en_74_0 := HSM.cl_en_part bc_74 fs_74 sx_74 gl_74 sc_74 0 4.
Definition v_en_74_0 : bool := Eval vm_compute in HSM.warm_list en_74_0.
Definition en_74_1 := HSM.cl_en_part bc_74 fs_74 sx_74 gl_74 sc_74 1 4.
Definition v_en_74_1 : bool := Eval vm_compute in HSM.warm_list en_74_1.
Definition en_74_2 := HSM.cl_en_part bc_74 fs_74 sx_74 gl_74 sc_74 2 4.
Definition v_en_74_2 : bool := Eval vm_compute in HSM.warm_list en_74_2.
Definition en_74_3 := HSM.cl_en_part bc_74 fs_74 sx_74 gl_74 sc_74 3 4.
Definition v_en_74_3 : bool := Eval vm_compute in HSM.warm_list en_74_3.
Definition en_74 := HSM.cl_cat [en_74_0; en_74_1; en_74_2; en_74_3].
Definition v_en_74 : bool := Eval vm_compute in HSM.warm_list en_74.
Definition kn_74 := HSM.cl_kn fs_74 lg_74 sp_74 en_74.
Definition v_kn_74 : bool := Eval vm_compute in HSM.warm_list kn_74.
Definition st_74 : acs := HSM.cl_mk 394 st_73 fs_74 kn_74.
Definition v_st_74 : bool := Eval vm_compute in HSM.warm_acs st_74.
Definition q_74 : plan := HSM.rest 1 q_73.
Definition F_74 : nat := 2983.
Definition st_75 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2983 None st_74 (HSM.cutl HSM.HZ 1 q_74)) st_74.
Definition v_st_75 : bool := Eval vm_compute in HSM.warm_acs st_75.
Definition q_75 : plan := HSM.rest 1 q_74.
Definition F_75 : nat := 2982.
Definition st_76 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2982 None st_75 (HSM.cutl HSM.HZ 1 q_75)) st_75.
Definition v_st_76 : bool := Eval vm_compute in HSM.warm_acs st_76.
Definition q_76 : plan := HSM.rest 1 q_75.
Definition F_76 : nat := 2981.
Definition st_77 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2981 None st_76 (HSM.cutl HSM.HZ 1 q_76)) st_76.
Definition v_st_77 : bool := Eval vm_compute in HSM.warm_acs st_77.
Definition q_77 : plan := HSM.rest 1 q_76.
Definition F_77 : nat := 2980.
Definition st_78 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2980 None st_77 (HSM.cutl HSM.HZ 1 q_77)) st_77.
Definition v_st_78 : bool := Eval vm_compute in HSM.warm_acs st_78.
Definition q_78 : plan := HSM.rest 1 q_77.
Definition F_78 : nat := 2979.
Definition st_79 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2979 None st_78 (HSM.cutl HSM.HZ 1 q_78)) st_78.
Definition v_st_79 : bool := Eval vm_compute in HSM.warm_acs st_79.
Definition q_79 : plan := HSM.rest 1 q_78.
Definition F_79 : nat := 2978.
Definition st_80 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2978 None st_79 (HSM.cutl HSM.HZ 1 q_79)) st_79.
Definition v_st_80 : bool := Eval vm_compute in HSM.warm_acs st_80.
Definition q_80 : plan := HSM.rest 1 q_79.
Definition F_80 : nat := 2977.
Definition st_81 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2977 None st_80 (HSM.cutl HSM.HZ 1 q_80)) st_80.
Definition v_st_81 : bool := Eval vm_compute in HSM.warm_acs st_81.
Definition q_81 : plan := HSM.rest 1 q_80.
Definition F_81 : nat := 2976.
Definition st_82 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2976 None st_81 (HSM.cutl HSM.HZ 1 q_81)) st_81.
Definition v_st_82 : bool := Eval vm_compute in HSM.warm_acs st_82.
Definition q_82 : plan := HSM.rest 1 q_81.
Definition F_82 : nat := 2975.
Definition st_83 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2975 None st_82 (HSM.cutl HSM.HZ 1 q_82)) st_82.
Definition v_st_83 : bool := Eval vm_compute in HSM.warm_acs st_83.
Definition q_83 : plan := HSM.rest 1 q_82.
Definition F_83 : nat := 2974.
Definition st_84 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2974 None st_83 (HSM.cutl HSM.HZ 1 q_83)) st_83.
Definition v_st_84 : bool := Eval vm_compute in HSM.warm_acs st_84.
Definition q_84 : plan := HSM.rest 1 q_83.
Definition F_84 : nat := 2973.
Definition st_85 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2973 None st_84 (HSM.cutl HSM.HZ 1 q_84)) st_84.
Definition v_st_85 : bool := Eval vm_compute in HSM.warm_acs st_85.
Definition q_85 : plan := HSM.rest 1 q_84.
Definition F_85 : nat := 2972.
Definition st_86 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2972 None st_85 (HSM.cutl HSM.HZ 1 q_85)) st_85.
Definition v_st_86 : bool := Eval vm_compute in HSM.warm_acs st_86.
Definition q_86 : plan := HSM.rest 1 q_85.
Definition F_86 : nat := 2971.
Definition st_87 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2971 None st_86 (HSM.cutl HSM.HZ 1 q_86)) st_86.
Definition v_st_87 : bool := Eval vm_compute in HSM.warm_acs st_87.
Definition q_87 : plan := HSM.rest 1 q_86.
Definition F_87 : nat := 2970.
Definition st_88 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2970 None st_87 (HSM.cutl HSM.HZ 1 q_87)) st_87.
Definition v_st_88 : bool := Eval vm_compute in HSM.warm_acs st_88.
Definition q_88 : plan := HSM.rest 1 q_87.
Definition F_88 : nat := 2969.
Definition st_89 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2969 None st_88 (HSM.cutl HSM.HZ 1 q_88)) st_88.
Definition v_st_89 : bool := Eval vm_compute in HSM.warm_acs st_89.
Definition q_89 : plan := HSM.rest 1 q_88.
Definition F_89 : nat := 2968.
Definition st_90 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2968 None st_89 (HSM.cutl HSM.HZ 1 q_89)) st_89.
Definition v_st_90 : bool := Eval vm_compute in HSM.warm_acs st_90.
Definition q_90 : plan := HSM.rest 1 q_89.
Definition F_90 : nat := 2967.
Definition st_91 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2967 None st_90 (HSM.cutl HSM.HZ 1 q_90)) st_90.
Definition v_st_91 : bool := Eval vm_compute in HSM.warm_acs st_91.
Definition q_91 : plan := HSM.rest 1 q_90.
Definition F_91 : nat := 2966.
Definition st_92 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2966 None st_91 (HSM.cutl HSM.HZ 1 q_91)) st_91.
Definition v_st_92 : bool := Eval vm_compute in HSM.warm_acs st_92.
Definition q_92 : plan := HSM.rest 1 q_91.
Definition F_92 : nat := 2965.
Definition st_93 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2965 None st_92 (HSM.cutl HSM.HZ 1 q_92)) st_92.
Definition v_st_93 : bool := Eval vm_compute in HSM.warm_acs st_93.
Definition q_93 : plan := HSM.rest 1 q_92.
Definition F_93 : nat := 2964.
Definition st_94 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2964 None st_93 (HSM.cutl HSM.HZ 1 q_93)) st_93.
Definition v_st_94 : bool := Eval vm_compute in HSM.warm_acs st_94.
Definition q_94 : plan := HSM.rest 1 q_93.
Definition F_94 : nat := 2963.
Definition st_95 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2963 None st_94 (HSM.cutl HSM.HZ 1 q_94)) st_94.
Definition v_st_95 : bool := Eval vm_compute in HSM.warm_acs st_95.
Definition q_95 : plan := HSM.rest 1 q_94.
Definition F_95 : nat := 2962.
Definition st_96 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2962 None st_95 (HSM.cutl HSM.HZ 1 q_95)) st_95.
Definition v_st_96 : bool := Eval vm_compute in HSM.warm_acs st_96.
Definition q_96 : plan := HSM.rest 1 q_95.
Definition F_96 : nat := 2961.
Definition st_97 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2961 None st_96 (HSM.cutl HSM.HZ 1 q_96)) st_96.
Definition v_st_97 : bool := Eval vm_compute in HSM.warm_acs st_97.
Definition q_97 : plan := HSM.rest 1 q_96.
Definition F_97 : nat := 2960.
Definition st_98 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2960 None st_97 (HSM.cutl HSM.HZ 1 q_97)) st_97.
Definition v_st_98 : bool := Eval vm_compute in HSM.warm_acs st_98.
Definition q_98 : plan := HSM.rest 1 q_97.
Definition F_98 : nat := 2959.
Definition st_99 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2959 None st_98 (HSM.cutl HSM.HZ 1 q_98)) st_98.
Definition v_st_99 : bool := Eval vm_compute in HSM.warm_acs st_99.
Definition q_99 : plan := HSM.rest 1 q_98.
Definition F_99 : nat := 2958.
Definition st_100 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2958 None st_99 (HSM.cutl HSM.HZ 1 q_99)) st_99.
Definition v_st_100 : bool := Eval vm_compute in HSM.warm_acs st_100.
Definition q_100 : plan := HSM.rest 1 q_99.
Definition F_100 : nat := 2957.
Definition st_101 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2957 None st_100 (HSM.cutl HSM.HZ 1 q_100)) st_100.
Definition v_st_101 : bool := Eval vm_compute in HSM.warm_acs st_101.
Definition q_101 : plan := HSM.rest 1 q_100.
Definition F_101 : nat := 2956.
Definition st_102 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2956 None st_101 (HSM.cutl HSM.HZ 1 q_101)) st_101.
Definition v_st_102 : bool := Eval vm_compute in HSM.warm_acs st_102.
Definition q_102 : plan := HSM.rest 1 q_101.
Definition F_102 : nat := 2955.
Definition st_103 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2955 None st_102 (HSM.cutl HSM.HZ 1 q_102)) st_102.
Definition v_st_103 : bool := Eval vm_compute in HSM.warm_acs st_103.
Definition q_103 : plan := HSM.rest 1 q_102.
Definition F_103 : nat := 2954.
Definition st_104 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2954 None st_103 (HSM.cutl HSM.HZ 1 q_103)) st_103.
Definition v_st_104 : bool := Eval vm_compute in HSM.warm_acs st_104.
Definition q_104 : plan := HSM.rest 1 q_103.
Definition F_104 : nat := 2953.
Definition st_105 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2953 None st_104 (HSM.cutl HSM.HZ 1 q_104)) st_104.
Definition v_st_105 : bool := Eval vm_compute in HSM.warm_acs st_105.
Definition q_105 : plan := HSM.rest 1 q_104.
Definition F_105 : nat := 2952.
Definition st_106 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2952 None st_105 (HSM.cutl HSM.HZ 1 q_105)) st_105.
Definition v_st_106 : bool := Eval vm_compute in HSM.warm_acs st_106.
Definition q_106 : plan := HSM.rest 1 q_105.
Definition F_106 : nat := 2951.
Definition st_107 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2951 None st_106 (HSM.cutl HSM.HZ 1 q_106)) st_106.
Definition v_st_107 : bool := Eval vm_compute in HSM.warm_acs st_107.
Definition q_107 : plan := HSM.rest 1 q_106.
Definition F_107 : nat := 2950.
Definition st_108 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2950 None st_107 (HSM.cutl HSM.HZ 1 q_107)) st_107.
Definition v_st_108 : bool := Eval vm_compute in HSM.warm_acs st_108.
Definition q_108 : plan := HSM.rest 1 q_107.
Definition F_108 : nat := 2949.
Definition st_109 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2949 None st_108 (HSM.cutl HSM.HZ 1 q_108)) st_108.
Definition v_st_109 : bool := Eval vm_compute in HSM.warm_acs st_109.
Definition q_109 : plan := HSM.rest 1 q_108.
Definition F_109 : nat := 2948.
Definition st_110 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2948 None st_109 (HSM.cutl HSM.HZ 1 q_109)) st_109.
Definition v_st_110 : bool := Eval vm_compute in HSM.warm_acs st_110.
Definition q_110 : plan := HSM.rest 1 q_109.
Definition F_110 : nat := 2947.
Definition st_111 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2947 None st_110 (HSM.cutl HSM.HZ 1 q_110)) st_110.
Definition v_st_111 : bool := Eval vm_compute in HSM.warm_acs st_111.
Definition q_111 : plan := HSM.rest 1 q_110.
Definition F_111 : nat := 2946.
Definition st_112 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2946 None st_111 (HSM.cutl HSM.HZ 1 q_111)) st_111.
Definition v_st_112 : bool := Eval vm_compute in HSM.warm_acs st_112.
Definition q_112 : plan := HSM.rest 1 q_111.
Definition F_112 : nat := 2945.
Definition st_113 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2945 None st_112 (HSM.cutl HSM.HZ 1 q_112)) st_112.
Definition v_st_113 : bool := Eval vm_compute in HSM.warm_acs st_113.
Definition q_113 : plan := HSM.rest 1 q_112.
Definition F_113 : nat := 2944.
Definition st_114 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2944 None st_113 (HSM.cutl HSM.HZ 1 q_113)) st_113.
Definition v_st_114 : bool := Eval vm_compute in HSM.warm_acs st_114.
Definition q_114 : plan := HSM.rest 1 q_113.
Definition F_114 : nat := 2943.
Definition st_115 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2943 None st_114 (HSM.cutl HSM.HZ 1 q_114)) st_114.
Definition v_st_115 : bool := Eval vm_compute in HSM.warm_acs st_115.
Definition q_115 : plan := HSM.rest 1 q_114.
Definition F_115 : nat := 2942.
Definition st_116 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2942 None st_115 (HSM.cutl HSM.HZ 1 q_115)) st_115.
Definition v_st_116 : bool := Eval vm_compute in HSM.warm_acs st_116.
Definition q_116 : plan := HSM.rest 1 q_115.
Definition F_116 : nat := 2941.
Definition st_117 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2941 None st_116 (HSM.cutl HSM.HZ 1 q_116)) st_116.
Definition v_st_117 : bool := Eval vm_compute in HSM.warm_acs st_117.
Definition q_117 : plan := HSM.rest 1 q_116.
Definition F_117 : nat := 2940.
Definition st_118 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2940 None st_117 (HSM.cutl HSM.HZ 1 q_117)) st_117.
Definition v_st_118 : bool := Eval vm_compute in HSM.warm_acs st_118.
Definition q_118 : plan := HSM.rest 1 q_117.
Definition F_118 : nat := 2939.
Definition st_119 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2939 None st_118 (HSM.cutl HSM.HZ 1 q_118)) st_118.
Definition v_st_119 : bool := Eval vm_compute in HSM.warm_acs st_119.
Definition q_119 : plan := HSM.rest 1 q_118.
Definition F_119 : nat := 2938.
Definition st_120 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2938 None st_119 (HSM.cutl HSM.HZ 1 q_119)) st_119.
Definition v_st_120 : bool := Eval vm_compute in HSM.warm_acs st_120.
Definition q_120 : plan := HSM.rest 1 q_119.
Definition F_120 : nat := 2937.
Definition st_121 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2937 None st_120 (HSM.cutl HSM.HZ 1 q_120)) st_120.
Definition v_st_121 : bool := Eval vm_compute in HSM.warm_acs st_121.
Definition q_121 : plan := HSM.rest 1 q_120.
Definition F_121 : nat := 2936.
Definition st_122 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2936 None st_121 (HSM.cutl HSM.HZ 1 q_121)) st_121.
Definition v_st_122 : bool := Eval vm_compute in HSM.warm_acs st_122.
Definition q_122 : plan := HSM.rest 1 q_121.
Definition F_122 : nat := 2935.
Definition st_123 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2999 None sc2_1 (HSM.cutl HSM.HZ 1 qb_1)) sc2_1.
Definition v_st_123 : bool := Eval vm_compute in HSM.warm_acs st_123.
Definition q_123 : plan := HSM.rest 1 qb_1.
Definition F_123 : nat := 2998.
Definition st_124 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2998 None st_123 (HSM.cutl HSM.HZ 1 q_123)) st_123.
Definition v_st_124 : bool := Eval vm_compute in HSM.warm_acs st_124.
Definition q_124 : plan := HSM.rest 1 q_123.
Definition F_124 : nat := 2997.
Definition st_125 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2997 None st_124 (HSM.cutl HSM.HZ 1 q_124)) st_124.
Definition v_st_125 : bool := Eval vm_compute in HSM.warm_acs st_125.
Definition q_125 : plan := HSM.rest 1 q_124.
Definition F_125 : nat := 2996.
Definition st_126 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2996 None st_125 (HSM.cutl HSM.HZ 1 q_125)) st_125.
Definition v_st_126 : bool := Eval vm_compute in HSM.warm_acs st_126.
Definition q_126 : plan := HSM.rest 1 q_125.
Definition F_126 : nat := 2995.
Definition st_127 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2995 None st_126 (HSM.cutl HSM.HZ 1 q_126)) st_126.
Definition v_st_127 : bool := Eval vm_compute in HSM.warm_acs st_127.
Definition q_127 : plan := HSM.rest 1 q_126.
Definition F_127 : nat := 2994.
Definition st_128 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2994 None st_127 (HSM.cutl HSM.HZ 1 q_127)) st_127.
Definition v_st_128 : bool := Eval vm_compute in HSM.warm_acs st_128.
Definition q_128 : plan := HSM.rest 1 q_127.
Definition F_128 : nat := 2993.
Definition st_129 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2993 None st_128 (HSM.cutl HSM.HZ 1 q_128)) st_128.
Definition v_st_129 : bool := Eval vm_compute in HSM.warm_acs st_129.
Definition q_129 : plan := HSM.rest 1 q_128.
Definition F_129 : nat := 2992.
Definition st_130 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2992 None st_129 (HSM.cutl HSM.HZ 1 q_129)) st_129.
Definition v_st_130 : bool := Eval vm_compute in HSM.warm_acs st_130.
Definition q_130 : plan := HSM.rest 1 q_129.
Definition F_130 : nat := 2991.
Definition st_131 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2991 None st_130 (HSM.cutl HSM.HZ 1 q_130)) st_130.
Definition v_st_131 : bool := Eval vm_compute in HSM.warm_acs st_131.
Definition q_131 : plan := HSM.rest 1 q_130.
Definition F_131 : nat := 2990.
Definition st_132 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2990 None st_131 (HSM.cutl HSM.HZ 1 q_131)) st_131.
Definition v_st_132 : bool := Eval vm_compute in HSM.warm_acs st_132.
Definition q_132 : plan := HSM.rest 1 q_131.
Definition F_132 : nat := 2989.
Definition st_133 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2989 None st_132 (HSM.cutl HSM.HZ 1 q_132)) st_132.
Definition v_st_133 : bool := Eval vm_compute in HSM.warm_acs st_133.
Definition q_133 : plan := HSM.rest 1 q_132.
Definition F_133 : nat := 2988.
Definition bc_134 := StartupHSRunCut.RCUT.rcut_bc st_133.
Definition kx_134 := StartupHSRunCut.RCUT.rcut_kx st_133.
Definition l_134_0 := StartupHSRunCut.RCUT.rcut_start st_133.
Definition v_l_134_0 : bool := Eval vm_compute in wl l_134_0.
Definition l_134_1 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_134 kx_134 HST.ITDv 0 (HSM.pstops q_133 ++ STOPS BOTH) 200 l_134_0.
Definition v_l_134_1 : bool := Eval vm_compute in wl l_134_1.
Definition l_134_2 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_134 kx_134 HST.ITDv 0 (HSM.pstops q_133 ++ STOPS BOTH) 200 l_134_1.
Definition v_l_134_2 : bool := Eval vm_compute in wl l_134_2.
Definition l_134_3 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_134 kx_134 HST.ITDv 0 (HSM.pstops q_133 ++ STOPS BOTH) 200 l_134_2.
Definition v_l_134_3 : bool := Eval vm_compute in wl l_134_3.
Definition l_134_4 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_134 kx_134 HST.ITDv 0 (HSM.pstops q_133 ++ STOPS BOTH) 200 l_134_3.
Definition v_l_134_4 : bool := Eval vm_compute in wl l_134_4.
Definition l_134_5 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_134 kx_134 HST.ITDv 0 (HSM.pstops q_133 ++ STOPS BOTH) 200 l_134_4.
Definition v_l_134_5 : bool := Eval vm_compute in wl l_134_5.
Definition fs_134 := StartupHSRunCut.RCUT.rcut_fin SEGS bc_134 kx_134 HST.ITDv 0 (HSM.pstops q_133 ++ STOPS BOTH) (HSM.BFUEL - (5 * 200)) l_134_5.
Definition v_fs_134 : bool := Eval vm_compute in HSM.warm_ss fs_134.
Definition lg_134 := HSM.cl_log fs_134.
Definition v_lg_134 : bool := Eval vm_compute in HSM.warm_list lg_134.
Definition sx_134 := HSM.cl_stx bc_134 lg_134.
Definition v_sx_134 : bool := Eval vm_compute in HSM.warm_pair sx_134.
Definition sc_134 := HSM.cl_scan bc_134 fs_134 sx_134.
Definition v_sc_134 : bool := Eval vm_compute in HSM.warm_pair sc_134.
Definition sp_134 := HSM.cl_sp bc_134 sx_134.
Definition v_sp_134 : bool := Eval vm_compute in HSM.warm_list sp_134.
Definition gl_134 := HSM.cl_gl sx_134 sc_134.
Definition en_134_0 := HSM.cl_en_part bc_134 fs_134 sx_134 gl_134 sc_134 0 4.
Definition v_en_134_0 : bool := Eval vm_compute in HSM.warm_list en_134_0.
Definition en_134_1 := HSM.cl_en_part bc_134 fs_134 sx_134 gl_134 sc_134 1 4.
Definition v_en_134_1 : bool := Eval vm_compute in HSM.warm_list en_134_1.
Definition en_134_2 := HSM.cl_en_part bc_134 fs_134 sx_134 gl_134 sc_134 2 4.
Definition v_en_134_2 : bool := Eval vm_compute in HSM.warm_list en_134_2.
Definition en_134_3 := HSM.cl_en_part bc_134 fs_134 sx_134 gl_134 sc_134 3 4.
Definition v_en_134_3 : bool := Eval vm_compute in HSM.warm_list en_134_3.
Definition en_134 := HSM.cl_cat [en_134_0; en_134_1; en_134_2; en_134_3].
Definition v_en_134 : bool := Eval vm_compute in HSM.warm_list en_134.
Definition kn_134 := HSM.cl_kn fs_134 lg_134 sp_134 en_134.
Definition v_kn_134 : bool := Eval vm_compute in HSM.warm_list kn_134.
Definition st_134 : acs := HSM.cl_mk 394 st_133 fs_134 kn_134.
Definition v_st_134 : bool := Eval vm_compute in HSM.warm_acs st_134.
Definition q_134 : plan := HSM.rest 1 q_133.
Definition F_134 : nat := 2987.
Definition st_135 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2987 None st_134 (HSM.cutl HSM.HZ 1 q_134)) st_134.
Definition v_st_135 : bool := Eval vm_compute in HSM.warm_acs st_135.
Definition q_135 : plan := HSM.rest 1 q_134.
Definition F_135 : nat := 2986.
Definition st_136 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2986 None st_135 (HSM.cutl HSM.HZ 1 q_135)) st_135.
Definition v_st_136 : bool := Eval vm_compute in HSM.warm_acs st_136.
Definition q_136 : plan := HSM.rest 1 q_135.
Definition F_136 : nat := 2985.
Definition st_137 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2985 None st_136 (HSM.cutl HSM.HZ 1 q_136)) st_136.
Definition v_st_137 : bool := Eval vm_compute in HSM.warm_acs st_137.
Definition q_137 : plan := HSM.rest 1 q_136.
Definition F_137 : nat := 2984.
Definition st_138 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2984 None st_137 (HSM.cutl HSM.HZ 1 q_137)) st_137.
Definition v_st_138 : bool := Eval vm_compute in HSM.warm_acs st_138.
Definition q_138 : plan := HSM.rest 1 q_137.
Definition F_138 : nat := 2983.
Definition bc_139 := StartupHSRunCut.RCUT.rcut_bc st_138.
Definition kx_139 := StartupHSRunCut.RCUT.rcut_kx st_138.
Definition l_139_0 := StartupHSRunCut.RCUT.rcut_start st_138.
Definition v_l_139_0 : bool := Eval vm_compute in wl l_139_0.
Definition l_139_1 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_139 kx_139 HST.ITDv 0 (HSM.pstops q_138 ++ STOPS BOTH) 200 l_139_0.
Definition v_l_139_1 : bool := Eval vm_compute in wl l_139_1.
Definition l_139_2 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_139 kx_139 HST.ITDv 0 (HSM.pstops q_138 ++ STOPS BOTH) 200 l_139_1.
Definition v_l_139_2 : bool := Eval vm_compute in wl l_139_2.
Definition l_139_3 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_139 kx_139 HST.ITDv 0 (HSM.pstops q_138 ++ STOPS BOTH) 200 l_139_2.
Definition v_l_139_3 : bool := Eval vm_compute in wl l_139_3.
Definition l_139_4 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_139 kx_139 HST.ITDv 0 (HSM.pstops q_138 ++ STOPS BOTH) 200 l_139_3.
Definition v_l_139_4 : bool := Eval vm_compute in wl l_139_4.
Definition l_139_5 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_139 kx_139 HST.ITDv 0 (HSM.pstops q_138 ++ STOPS BOTH) 200 l_139_4.
Definition v_l_139_5 : bool := Eval vm_compute in wl l_139_5.
Definition fs_139 := StartupHSRunCut.RCUT.rcut_fin SEGS bc_139 kx_139 HST.ITDv 0 (HSM.pstops q_138 ++ STOPS BOTH) (HSM.BFUEL - (5 * 200)) l_139_5.
Definition v_fs_139 : bool := Eval vm_compute in HSM.warm_ss fs_139.
Definition lg_139 := HSM.cl_log fs_139.
Definition v_lg_139 : bool := Eval vm_compute in HSM.warm_list lg_139.
Definition sx_139 := HSM.cl_stx bc_139 lg_139.
Definition v_sx_139 : bool := Eval vm_compute in HSM.warm_pair sx_139.
Definition sc_139 := HSM.cl_scan bc_139 fs_139 sx_139.
Definition v_sc_139 : bool := Eval vm_compute in HSM.warm_pair sc_139.
Definition sp_139 := HSM.cl_sp bc_139 sx_139.
Definition v_sp_139 : bool := Eval vm_compute in HSM.warm_list sp_139.
Definition gl_139 := HSM.cl_gl sx_139 sc_139.
Definition en_139_0 := HSM.cl_en_part bc_139 fs_139 sx_139 gl_139 sc_139 0 4.
Definition v_en_139_0 : bool := Eval vm_compute in HSM.warm_list en_139_0.
Definition en_139_1 := HSM.cl_en_part bc_139 fs_139 sx_139 gl_139 sc_139 1 4.
Definition v_en_139_1 : bool := Eval vm_compute in HSM.warm_list en_139_1.
Definition en_139_2 := HSM.cl_en_part bc_139 fs_139 sx_139 gl_139 sc_139 2 4.
Definition v_en_139_2 : bool := Eval vm_compute in HSM.warm_list en_139_2.
Definition en_139_3 := HSM.cl_en_part bc_139 fs_139 sx_139 gl_139 sc_139 3 4.
Definition v_en_139_3 : bool := Eval vm_compute in HSM.warm_list en_139_3.
Definition en_139 := HSM.cl_cat [en_139_0; en_139_1; en_139_2; en_139_3].
Definition v_en_139 : bool := Eval vm_compute in HSM.warm_list en_139.
Definition kn_139 := HSM.cl_kn fs_139 lg_139 sp_139 en_139.
Definition v_kn_139 : bool := Eval vm_compute in HSM.warm_list kn_139.
Definition st_139 : acs := HSM.cl_mk 394 st_138 fs_139 kn_139.
Definition v_st_139 : bool := Eval vm_compute in HSM.warm_acs st_139.
Definition q_139 : plan := HSM.rest 1 q_138.
Definition F_139 : nat := 2982.
Definition st_140 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2982 None st_139 (HSM.cutl HSM.HZ 1 q_139)) st_139.
Definition v_st_140 : bool := Eval vm_compute in HSM.warm_acs st_140.
Definition q_140 : plan := HSM.rest 1 q_139.
Definition F_140 : nat := 2981.
Definition st_141 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2981 None st_140 (HSM.cutl HSM.HZ 1 q_140)) st_140.
Definition v_st_141 : bool := Eval vm_compute in HSM.warm_acs st_141.
Definition q_141 : plan := HSM.rest 1 q_140.
Definition F_141 : nat := 2980.
Definition st_142 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2980 None st_141 (HSM.cutl HSM.HZ 1 q_141)) st_141.
Definition v_st_142 : bool := Eval vm_compute in HSM.warm_acs st_142.
Definition q_142 : plan := HSM.rest 1 q_141.
Definition F_142 : nat := 2979.
Definition st_143 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2979 None st_142 (HSM.cutl HSM.HZ 1 q_142)) st_142.
Definition v_st_143 : bool := Eval vm_compute in HSM.warm_acs st_143.
Definition q_143 : plan := HSM.rest 1 q_142.
Definition F_143 : nat := 2978.
Definition st_144 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2978 None st_143 (HSM.cutl HSM.HZ 1 q_143)) st_143.
Definition v_st_144 : bool := Eval vm_compute in HSM.warm_acs st_144.
Definition q_144 : plan := HSM.rest 1 q_143.
Definition F_144 : nat := 2977.
Definition st_145 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2977 None st_144 (HSM.cutl HSM.HZ 1 q_144)) st_144.
Definition v_st_145 : bool := Eval vm_compute in HSM.warm_acs st_145.
Definition q_145 : plan := HSM.rest 1 q_144.
Definition F_145 : nat := 2976.
Definition st_146 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2976 None st_145 (HSM.cutl HSM.HZ 1 q_145)) st_145.
Definition v_st_146 : bool := Eval vm_compute in HSM.warm_acs st_146.
Definition q_146 : plan := HSM.rest 1 q_145.
Definition F_146 : nat := 2975.
Definition st_147 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2975 None st_146 (HSM.cutl HSM.HZ 1 q_146)) st_146.
Definition v_st_147 : bool := Eval vm_compute in HSM.warm_acs st_147.
Definition q_147 : plan := HSM.rest 1 q_146.
Definition F_147 : nat := 2974.
Definition st_148 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2974 None st_147 (HSM.cutl HSM.HZ 1 q_147)) st_147.
Definition v_st_148 : bool := Eval vm_compute in HSM.warm_acs st_148.
Definition q_148 : plan := HSM.rest 1 q_147.
Definition F_148 : nat := 2973.
Definition st_149 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2973 None st_148 (HSM.cutl HSM.HZ 1 q_148)) st_148.
Definition v_st_149 : bool := Eval vm_compute in HSM.warm_acs st_149.
Definition q_149 : plan := HSM.rest 1 q_148.
Definition F_149 : nat := 2972.
Definition st_150 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2972 None st_149 (HSM.cutl HSM.HZ 1 q_149)) st_149.
Definition v_st_150 : bool := Eval vm_compute in HSM.warm_acs st_150.
Definition q_150 : plan := HSM.rest 1 q_149.
Definition F_150 : nat := 2971.
Definition st_151 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2971 None st_150 (HSM.cutl HSM.HZ 1 q_150)) st_150.
Definition v_st_151 : bool := Eval vm_compute in HSM.warm_acs st_151.
Definition q_151 : plan := HSM.rest 1 q_150.
Definition F_151 : nat := 2970.
Definition st_152 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2970 None st_151 (HSM.cutl HSM.HZ 1 q_151)) st_151.
Definition v_st_152 : bool := Eval vm_compute in HSM.warm_acs st_152.
Definition q_152 : plan := HSM.rest 1 q_151.
Definition F_152 : nat := 2969.
Definition st_153 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2969 None st_152 (HSM.cutl HSM.HZ 1 q_152)) st_152.
Definition v_st_153 : bool := Eval vm_compute in HSM.warm_acs st_153.
Definition q_153 : plan := HSM.rest 1 q_152.
Definition F_153 : nat := 2968.
Definition st_154 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2968 None st_153 (HSM.cutl HSM.HZ 1 q_153)) st_153.
Definition v_st_154 : bool := Eval vm_compute in HSM.warm_acs st_154.
Definition q_154 : plan := HSM.rest 1 q_153.
Definition F_154 : nat := 2967.
Definition st_155 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2967 None st_154 (HSM.cutl HSM.HZ 1 q_154)) st_154.
Definition v_st_155 : bool := Eval vm_compute in HSM.warm_acs st_155.
Definition q_155 : plan := HSM.rest 1 q_154.
Definition F_155 : nat := 2966.
Definition st_156 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2966 None st_155 (HSM.cutl HSM.HZ 1 q_155)) st_155.
Definition v_st_156 : bool := Eval vm_compute in HSM.warm_acs st_156.
Definition q_156 : plan := HSM.rest 1 q_155.
Definition F_156 : nat := 2965.
Definition st_157 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2965 None st_156 (HSM.cutl HSM.HZ 1 q_156)) st_156.
Definition v_st_157 : bool := Eval vm_compute in HSM.warm_acs st_157.
Definition q_157 : plan := HSM.rest 1 q_156.
Definition F_157 : nat := 2964.
Definition st_158 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2964 None st_157 (HSM.cutl HSM.HZ 1 q_157)) st_157.
Definition v_st_158 : bool := Eval vm_compute in HSM.warm_acs st_158.
Definition q_158 : plan := HSM.rest 1 q_157.
Definition F_158 : nat := 2963.
Definition st_159 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2963 None st_158 (HSM.cutl HSM.HZ 1 q_158)) st_158.
Definition v_st_159 : bool := Eval vm_compute in HSM.warm_acs st_159.
Definition q_159 : plan := HSM.rest 1 q_158.
Definition F_159 : nat := 2962.
Definition st_160 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2962 None st_159 (HSM.cutl HSM.HZ 1 q_159)) st_159.
Definition v_st_160 : bool := Eval vm_compute in HSM.warm_acs st_160.
Definition q_160 : plan := HSM.rest 1 q_159.
Definition F_160 : nat := 2961.
Definition st_161 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2961 None st_160 (HSM.cutl HSM.HZ 1 q_160)) st_160.
Definition v_st_161 : bool := Eval vm_compute in HSM.warm_acs st_161.
Definition q_161 : plan := HSM.rest 1 q_160.
Definition F_161 : nat := 2960.
Definition st_162 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2960 None st_161 (HSM.cutl HSM.HZ 1 q_161)) st_161.
Definition v_st_162 : bool := Eval vm_compute in HSM.warm_acs st_162.
Definition q_162 : plan := HSM.rest 1 q_161.
Definition F_162 : nat := 2959.
Definition st_163 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2959 None st_162 (HSM.cutl HSM.HZ 1 q_162)) st_162.
Definition v_st_163 : bool := Eval vm_compute in HSM.warm_acs st_163.
Definition q_163 : plan := HSM.rest 1 q_162.
Definition F_163 : nat := 2958.
Definition st_164 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2958 None st_163 (HSM.cutl HSM.HZ 1 q_163)) st_163.
Definition v_st_164 : bool := Eval vm_compute in HSM.warm_acs st_164.
Definition q_164 : plan := HSM.rest 1 q_163.
Definition F_164 : nat := 2957.
Definition st_165 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2957 None st_164 (HSM.cutl HSM.HZ 1 q_164)) st_164.
Definition v_st_165 : bool := Eval vm_compute in HSM.warm_acs st_165.
Definition q_165 : plan := HSM.rest 1 q_164.
Definition F_165 : nat := 2956.
Definition st_166 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2956 None st_165 (HSM.cutl HSM.HZ 1 q_165)) st_165.
Definition v_st_166 : bool := Eval vm_compute in HSM.warm_acs st_166.
Definition q_166 : plan := HSM.rest 1 q_165.
Definition F_166 : nat := 2955.
Definition st_167 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2955 None st_166 (HSM.cutl HSM.HZ 1 q_166)) st_166.
Definition v_st_167 : bool := Eval vm_compute in HSM.warm_acs st_167.
Definition q_167 : plan := HSM.rest 1 q_166.
Definition F_167 : nat := 2954.
Definition st_168 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2954 None st_167 (HSM.cutl HSM.HZ 1 q_167)) st_167.
Definition v_st_168 : bool := Eval vm_compute in HSM.warm_acs st_168.
Definition q_168 : plan := HSM.rest 1 q_167.
Definition F_168 : nat := 2953.
Definition st_169 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2953 None st_168 (HSM.cutl HSM.HZ 1 q_168)) st_168.
Definition v_st_169 : bool := Eval vm_compute in HSM.warm_acs st_169.
Definition q_169 : plan := HSM.rest 1 q_168.
Definition F_169 : nat := 2952.
Definition st_170 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2952 None st_169 (HSM.cutl HSM.HZ 1 q_169)) st_169.
Definition v_st_170 : bool := Eval vm_compute in HSM.warm_acs st_170.
Definition q_170 : plan := HSM.rest 1 q_169.
Definition F_170 : nat := 2951.
Definition st_171 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2951 None st_170 (HSM.cutl HSM.HZ 1 q_170)) st_170.
Definition v_st_171 : bool := Eval vm_compute in HSM.warm_acs st_171.
Definition q_171 : plan := HSM.rest 1 q_170.
Definition F_171 : nat := 2950.
Definition st_172 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2950 None st_171 (HSM.cutl HSM.HZ 1 q_171)) st_171.
Definition v_st_172 : bool := Eval vm_compute in HSM.warm_acs st_172.
Definition q_172 : plan := HSM.rest 1 q_171.
Definition F_172 : nat := 2949.
Definition st_173 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2949 None st_172 (HSM.cutl HSM.HZ 1 q_172)) st_172.
Definition v_st_173 : bool := Eval vm_compute in HSM.warm_acs st_173.
Definition q_173 : plan := HSM.rest 1 q_172.
Definition F_173 : nat := 2948.
Definition st_174 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2948 None st_173 (HSM.cutl HSM.HZ 1 q_173)) st_173.
Definition v_st_174 : bool := Eval vm_compute in HSM.warm_acs st_174.
Definition q_174 : plan := HSM.rest 1 q_173.
Definition F_174 : nat := 2947.
Definition st_175 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2947 None st_174 (HSM.cutl HSM.HZ 1 q_174)) st_174.
Definition v_st_175 : bool := Eval vm_compute in HSM.warm_acs st_175.
Definition q_175 : plan := HSM.rest 1 q_174.
Definition F_175 : nat := 2946.
Definition st_176 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2946 None st_175 (HSM.cutl HSM.HZ 1 q_175)) st_175.
Definition v_st_176 : bool := Eval vm_compute in HSM.warm_acs st_176.
Definition q_176 : plan := HSM.rest 1 q_175.
Definition F_176 : nat := 2945.
Definition st_177 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2945 None st_176 (HSM.cutl HSM.HZ 1 q_176)) st_176.
Definition v_st_177 : bool := Eval vm_compute in HSM.warm_acs st_177.
Definition q_177 : plan := HSM.rest 1 q_176.
Definition F_177 : nat := 2944.
Definition st_178 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2944 None st_177 (HSM.cutl HSM.HZ 1 q_177)) st_177.
Definition v_st_178 : bool := Eval vm_compute in HSM.warm_acs st_178.
Definition q_178 : plan := HSM.rest 1 q_177.
Definition F_178 : nat := 2943.
Definition st_179 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2943 None st_178 (HSM.cutl HSM.HZ 1 q_178)) st_178.
Definition v_st_179 : bool := Eval vm_compute in HSM.warm_acs st_179.
Definition q_179 : plan := HSM.rest 1 q_178.
Definition F_179 : nat := 2942.
Definition st_180 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2942 None st_179 (HSM.cutl HSM.HZ 1 q_179)) st_179.
Definition v_st_180 : bool := Eval vm_compute in HSM.warm_acs st_180.
Definition q_180 : plan := HSM.rest 1 q_179.
Definition F_180 : nat := 2941.
Definition st_181 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2941 None st_180 (HSM.cutl HSM.HZ 1 q_180)) st_180.
Definition v_st_181 : bool := Eval vm_compute in HSM.warm_acs st_181.
Definition q_181 : plan := HSM.rest 1 q_180.
Definition F_181 : nat := 2940.
Definition st_182 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2940 None st_181 (HSM.cutl HSM.HZ 1 q_181)) st_181.
Definition v_st_182 : bool := Eval vm_compute in HSM.warm_acs st_182.
Definition q_182 : plan := HSM.rest 1 q_181.
Definition F_182 : nat := 2939.
Definition st_183 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2939 None st_182 (HSM.cutl HSM.HZ 1 q_182)) st_182.
Definition v_st_183 : bool := Eval vm_compute in HSM.warm_acs st_183.
Definition q_183 : plan := HSM.rest 1 q_182.
Definition F_183 : nat := 2938.
Definition st_184 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2938 None st_183 (HSM.cutl HSM.HZ 1 q_183)) st_183.
Definition v_st_184 : bool := Eval vm_compute in HSM.warm_acs st_184.
Definition q_184 : plan := HSM.rest 1 q_183.
Definition F_184 : nat := 2937.
Definition st_185 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2937 None st_184 (HSM.cutl HSM.HZ 1 q_184)) st_184.
Definition v_st_185 : bool := Eval vm_compute in HSM.warm_acs st_185.
Definition q_185 : plan := HSM.rest 1 q_184.
Definition F_185 : nat := 2936.
Definition st_186 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2936 None st_185 (HSM.cutl HSM.HZ 1 q_185)) st_185.
Definition v_st_186 : bool := Eval vm_compute in HSM.warm_acs st_186.
Definition q_186 : plan := HSM.rest 1 q_185.
Definition F_186 : nat := 2935.
Definition st_187 : acs := 
  HSM.hole_st (check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2935 None st_186 (HSM.cutl HSM.HZ 1 q_186)) st_186.
Definition v_st_187 : bool := Eval vm_compute in HSM.warm_acs st_187.
Definition q_187 : plan := HSM.rest 1 q_186.
Definition F_187 : nat := 2934.

(* settle round 0 *)
Definition Rl_0_0 : cres := check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2934 None st_64 q_64.
Definition v_Rl_0_0 : bool := Eval vm_compute in HSM.warm_cres Rl_0_0.
Definition Rl_1_0 : cres := check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2935 None st_122 q_122.
Definition v_Rl_1_0 : bool := Eval vm_compute in HSM.warm_cres Rl_1_0.
Definition Rl_2_0 : cres := check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_0) 0 HSM.BFUEL 2934 None st_187 q_187.
Definition v_Rl_2_0 : bool := Eval vm_compute in HSM.warm_cres Rl_2_0.
Definition R_0 : cres := (HSM.comb q_0 (HSM.comb_eq q_5 st_5 Rl_0_0 Rl_1_0) Rl_2_0).
Definition v_R_0 : bool := Eval vm_compute in HSM.warm_cres R_0.
Definition m_1 : list (nat * acs) := HSM.upd_with (hs_upd m_0) R_0 m_0.
Definition v_m_1 : bool := Eval vm_compute in HSM.warm_list m_1.

(* settle round 1 *)
Definition Rl_0_1 : cres := check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_1) 0 HSM.BFUEL 2934 None st_64 q_64.
Definition v_Rl_0_1 : bool := Eval vm_compute in HSM.warm_cres Rl_0_1.
Definition Rl_1_1 : cres := check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_1) 0 HSM.BFUEL 2935 None st_122 q_122.
Definition v_Rl_1_1 : bool := Eval vm_compute in HSM.warm_cres Rl_1_1.
Definition Rl_2_1 : cres := check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_1) 0 HSM.BFUEL 2934 None st_187 q_187.
Definition v_Rl_2_1 : bool := Eval vm_compute in HSM.warm_cres Rl_2_1.
Definition R_1 : cres := (HSM.comb q_0 (HSM.comb_eq q_5 st_5 Rl_0_1 Rl_1_1) Rl_2_1).
Definition v_R_1 : bool := Eval vm_compute in HSM.warm_cres R_1.
Definition m_2 : list (nat * acs) := HSM.upd_with (hs_upd m_1) R_1 m_1.
Definition v_m_2 : bool := Eval vm_compute in HSM.warm_list m_2.

(* settle round 2 *)
Definition Rl_0_2 : cres := check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_2) 0 HSM.BFUEL 2934 None st_64 q_64.
Definition v_Rl_0_2 : bool := Eval vm_compute in HSM.warm_cres Rl_0_2.
Definition Rl_1_2 : cres := check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_2) 0 HSM.BFUEL 2935 None st_122 q_122.
Definition v_Rl_1_2 : bool := Eval vm_compute in HSM.warm_cres Rl_1_2.
Definition Rl_2_2 : cres := check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_2) 0 HSM.BFUEL 2934 None st_187 q_187.
Definition v_Rl_2_2 : bool := Eval vm_compute in HSM.warm_cres Rl_2_2.
Definition R_2 : cres := (HSM.comb q_0 (HSM.comb_eq q_5 st_5 Rl_0_2 Rl_1_2) Rl_2_2).
Definition v_R_2 : bool := Eval vm_compute in HSM.warm_cres R_2.
Definition m_3 : list (nat * acs) := HSM.upd_with (hs_upd m_2) R_2 m_2.
Definition v_m_3 : bool := Eval vm_compute in HSM.warm_list m_3.

(* settle round 3 *)
Definition Rl_0_3 : cres := check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_3) 0 HSM.BFUEL 2934 None st_64 q_64.
Definition v_Rl_0_3 : bool := Eval vm_compute in HSM.warm_cres Rl_0_3.
Definition Rl_1_3 : cres := check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_3) 0 HSM.BFUEL 2935 None st_122 q_122.
Definition v_Rl_1_3 : bool := Eval vm_compute in HSM.warm_cres Rl_1_3.
Definition Rl_2_3 : cres := check SEGS HST.ITDv BOTH 394 LIM (XNSc 394) XE XB (hs_get m_3) 0 HSM.BFUEL 2934 None st_187 q_187.
Definition v_Rl_2_3 : bool := Eval vm_compute in HSM.warm_cres Rl_2_3.
Definition R_3 : cres := (HSM.comb q_0 (HSM.comb_eq q_5 st_5 Rl_0_3 Rl_1_3) Rl_2_3).
Definition v_R_3 : bool := Eval vm_compute in HSM.warm_cres R_3.
Definition m_4 : list (nat * acs) := HSM.upd_with (hs_upd m_3) R_3 m_3.
Definition v_m_4 : bool := Eval vm_compute in HSM.warm_list m_4.
Definition fin : list (nat * acs) := Eval vm_compute in m_4.
