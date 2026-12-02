(* SPDX-License-Identifier: MIT *)
(* Stage C (startup_plan_segB) of the start-up hole states, CONFIG_RSEQ = t, part 1 of 1, in pieces of at most 2 s
   (plain mode).
   [fin] is the stage's settled hole map. Every value is computed here; no layout value is typed. *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlanCore AsanPlan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import StartupPlanAsan StartupHSAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import StartupPlan2Asan StartupHS2Asan AsanRelayout AsanHoleStates.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import StartupHSMach StartupHSRunCut.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import StartupHSTabs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require StartupHSAsanBt1.
Import ListNotations. Import AX2. Import APC. Import AP. Import AHS.
Open Scope Z_scope.
(* table warm-up (VM values do not cross files), one chunk per sentence *)
Definition w_1 : bool := Eval vm_compute in HSM.warm HST.ITCv.
(* the warm-up of a block-run loop state (it matches, so it forces) *)
Definition wl (l : StartupHSRunCut.RCUT.rcl) : bool := match l with StartupHSRunCut.RCUT.RCDone _ => true | StartupHSRunCut.RCUT.RCMore _ _ _ => true end.
(* chain pieces: HS = hs_get m_0 (None at HZ; no hand-off before a leaf) *)
Definition m_0 : list (nat * acs) := Eval vm_compute in [(12%nat, RL true HS_asanC_12)].
Definition st_0 : acs := Eval vm_compute in get0 StartupHSAsanBt1.fin 11.
Definition q_0 : plan := startup_plan_segB.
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
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2999 None sc1_1 (HSM.cutl HSM.HZ 1 qa_1)) sc1_1.
Definition v_st_1 : bool := Eval vm_compute in HSM.warm_acs st_1.
Definition q_1 : plan := HSM.rest 1 qa_1.
Definition F_1 : nat := 2998.
Definition st_2 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2998 None st_1 (HSM.cutl HSM.HZ 1 q_1)) st_1.
Definition v_st_2 : bool := Eval vm_compute in HSM.warm_acs st_2.
Definition q_2 : plan := HSM.rest 1 q_1.
Definition F_2 : nat := 2997.
Definition st_3 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2997 None st_2 (HSM.cutl HSM.HZ 1 q_2)) st_2.
Definition v_st_3 : bool := Eval vm_compute in HSM.warm_acs st_3.
Definition q_3 : plan := HSM.rest 1 q_2.
Definition F_3 : nat := 2996.
Definition st_4 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2996 None st_3 (HSM.cutl HSM.HZ 1 q_3)) st_3.
Definition v_st_4 : bool := Eval vm_compute in HSM.warm_acs st_4.
Definition q_4 : plan := HSM.rest 1 q_3.
Definition F_4 : nat := 2995.
Definition st_5 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2995 None st_4 (HSM.cutl HSM.HZ 1 q_4)) st_4.
Definition v_st_5 : bool := Eval vm_compute in HSM.warm_acs st_5.
Definition q_5 : plan := HSM.rest 1 q_4.
Definition F_5 : nat := 2994.
Definition st_6 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2994 None st_5 (HSM.cutl HSM.HZ 1 q_5)) st_5.
Definition v_st_6 : bool := Eval vm_compute in HSM.warm_acs st_6.
Definition q_6 : plan := HSM.rest 1 q_5.
Definition F_6 : nat := 2993.
Definition st_7 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2993 None st_6 (HSM.cutl HSM.HZ 1 q_6)) st_6.
Definition v_st_7 : bool := Eval vm_compute in HSM.warm_acs st_7.
Definition q_7 : plan := HSM.rest 1 q_6.
Definition F_7 : nat := 2992.
Definition st_8 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2992 None st_7 (HSM.cutl HSM.HZ 1 q_7)) st_7.
Definition v_st_8 : bool := Eval vm_compute in HSM.warm_acs st_8.
Definition q_8 : plan := HSM.rest 1 q_7.
Definition F_8 : nat := 2991.
Definition st_9 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2991 None st_8 (HSM.cutl HSM.HZ 1 q_8)) st_8.
Definition v_st_9 : bool := Eval vm_compute in HSM.warm_acs st_9.
Definition q_9 : plan := HSM.rest 1 q_8.
Definition F_9 : nat := 2990.
Definition st_10 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2990 None st_9 (HSM.cutl HSM.HZ 1 q_9)) st_9.
Definition v_st_10 : bool := Eval vm_compute in HSM.warm_acs st_10.
Definition q_10 : plan := HSM.rest 1 q_9.
Definition F_10 : nat := 2989.
Definition st_11 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2989 None st_10 (HSM.cutl HSM.HZ 1 q_10)) st_10.
Definition v_st_11 : bool := Eval vm_compute in HSM.warm_acs st_11.
Definition q_11 : plan := HSM.rest 1 q_10.
Definition F_11 : nat := 2988.
Definition bc_12 := StartupHSRunCut.RCUT.rcut_bc st_11.
Definition kx_12 := StartupHSRunCut.RCUT.rcut_kx st_11.
Definition l_12_0 := StartupHSRunCut.RCUT.rcut_start st_11.
Definition v_l_12_0 : bool := Eval vm_compute in wl l_12_0.
Definition l_12_1 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_12 kx_12 HST.ITCv 0 (HSM.pstops q_11 ++ STOPS BOTH) 250 l_12_0.
Definition v_l_12_1 : bool := Eval vm_compute in wl l_12_1.
Definition l_12_2 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_12 kx_12 HST.ITCv 0 (HSM.pstops q_11 ++ STOPS BOTH) 250 l_12_1.
Definition v_l_12_2 : bool := Eval vm_compute in wl l_12_2.
Definition l_12_3 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_12 kx_12 HST.ITCv 0 (HSM.pstops q_11 ++ STOPS BOTH) 8 l_12_2.
Definition v_l_12_3 : bool := Eval vm_compute in wl l_12_3.
Definition l_12_4 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_12 kx_12 HST.ITCv 0 (HSM.pstops q_11 ++ STOPS BOTH) 8 l_12_3.
Definition v_l_12_4 : bool := Eval vm_compute in wl l_12_4.
Definition l_12_5 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_12 kx_12 HST.ITCv 0 (HSM.pstops q_11 ++ STOPS BOTH) 8 l_12_4.
Definition v_l_12_5 : bool := Eval vm_compute in wl l_12_5.
Definition l_12_6 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_12 kx_12 HST.ITCv 0 (HSM.pstops q_11 ++ STOPS BOTH) 8 l_12_5.
Definition v_l_12_6 : bool := Eval vm_compute in wl l_12_6.
Definition l_12_7 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_12 kx_12 HST.ITCv 0 (HSM.pstops q_11 ++ STOPS BOTH) 8 l_12_6.
Definition v_l_12_7 : bool := Eval vm_compute in wl l_12_7.
Definition l_12_8 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_12 kx_12 HST.ITCv 0 (HSM.pstops q_11 ++ STOPS BOTH) 8 l_12_7.
Definition v_l_12_8 : bool := Eval vm_compute in wl l_12_8.
Definition l_12_9 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_12 kx_12 HST.ITCv 0 (HSM.pstops q_11 ++ STOPS BOTH) 8 l_12_8.
Definition v_l_12_9 : bool := Eval vm_compute in wl l_12_9.
Definition l_12_10 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_12 kx_12 HST.ITCv 0 (HSM.pstops q_11 ++ STOPS BOTH) 8 l_12_9.
Definition v_l_12_10 : bool := Eval vm_compute in wl l_12_10.
Definition l_12_11 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_12 kx_12 HST.ITCv 0 (HSM.pstops q_11 ++ STOPS BOTH) 8 l_12_10.
Definition v_l_12_11 : bool := Eval vm_compute in wl l_12_11.
Definition l_12_12 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_12 kx_12 HST.ITCv 0 (HSM.pstops q_11 ++ STOPS BOTH) 8 l_12_11.
Definition v_l_12_12 : bool := Eval vm_compute in wl l_12_12.
Definition l_12_13 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_12 kx_12 HST.ITCv 0 (HSM.pstops q_11 ++ STOPS BOTH) 8 l_12_12.
Definition v_l_12_13 : bool := Eval vm_compute in wl l_12_13.
Definition l_12_14 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_12 kx_12 HST.ITCv 0 (HSM.pstops q_11 ++ STOPS BOTH) 8 l_12_13.
Definition v_l_12_14 : bool := Eval vm_compute in wl l_12_14.
Definition l_12_15 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_12 kx_12 HST.ITCv 0 (HSM.pstops q_11 ++ STOPS BOTH) 8 l_12_14.
Definition v_l_12_15 : bool := Eval vm_compute in wl l_12_15.
Definition l_12_16 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_12 kx_12 HST.ITCv 0 (HSM.pstops q_11 ++ STOPS BOTH) 8 l_12_15.
Definition v_l_12_16 : bool := Eval vm_compute in wl l_12_16.
Definition l_12_17 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_12 kx_12 HST.ITCv 0 (HSM.pstops q_11 ++ STOPS BOTH) 8 l_12_16.
Definition v_l_12_17 : bool := Eval vm_compute in wl l_12_17.
Definition l_12_18 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_12 kx_12 HST.ITCv 0 (HSM.pstops q_11 ++ STOPS BOTH) 8 l_12_17.
Definition v_l_12_18 : bool := Eval vm_compute in wl l_12_18.
Definition l_12_19 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_12 kx_12 HST.ITCv 0 (HSM.pstops q_11 ++ STOPS BOTH) 8 l_12_18.
Definition v_l_12_19 : bool := Eval vm_compute in wl l_12_19.
Definition l_12_20 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_12 kx_12 HST.ITCv 0 (HSM.pstops q_11 ++ STOPS BOTH) 8 l_12_19.
Definition v_l_12_20 : bool := Eval vm_compute in wl l_12_20.
Definition l_12_21 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_12 kx_12 HST.ITCv 0 (HSM.pstops q_11 ++ STOPS BOTH) 8 l_12_20.
Definition v_l_12_21 : bool := Eval vm_compute in wl l_12_21.
Definition l_12_22 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_12 kx_12 HST.ITCv 0 (HSM.pstops q_11 ++ STOPS BOTH) 8 l_12_21.
Definition v_l_12_22 : bool := Eval vm_compute in wl l_12_22.
Definition l_12_23 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_12 kx_12 HST.ITCv 0 (HSM.pstops q_11 ++ STOPS BOTH) 8 l_12_22.
Definition v_l_12_23 : bool := Eval vm_compute in wl l_12_23.
Definition l_12_24 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_12 kx_12 HST.ITCv 0 (HSM.pstops q_11 ++ STOPS BOTH) 8 l_12_23.
Definition v_l_12_24 : bool := Eval vm_compute in wl l_12_24.
Definition l_12_25 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_12 kx_12 HST.ITCv 0 (HSM.pstops q_11 ++ STOPS BOTH) 8 l_12_24.
Definition v_l_12_25 : bool := Eval vm_compute in wl l_12_25.
Definition fs_12 := StartupHSRunCut.RCUT.rcut_fin SEGS bc_12 kx_12 HST.ITCv 0 (HSM.pstops q_11 ++ STOPS BOTH) (HSM.BFUEL - (2 * 250 + 23 * 8)) l_12_25.
Definition v_fs_12 : bool := Eval vm_compute in HSM.warm_ss fs_12.
Definition lg_12 := HSM.cl_log fs_12.
Definition v_lg_12 : bool := Eval vm_compute in HSM.warm_list lg_12.
Definition sx_12 := HSM.cl_stx bc_12 lg_12.
Definition v_sx_12 : bool := Eval vm_compute in HSM.warm_pair sx_12.
Definition sc_12 := HSM.cl_scan bc_12 fs_12 sx_12.
Definition v_sc_12 : bool := Eval vm_compute in HSM.warm_pair sc_12.
Definition sp_12 := HSM.cl_sp bc_12 sx_12.
Definition v_sp_12 : bool := Eval vm_compute in HSM.warm_list sp_12.
Definition gl_12 := HSM.cl_gl sx_12 sc_12.
Definition en_12_0 := HSM.cl_en_part bc_12 fs_12 sx_12 gl_12 sc_12 0 4.
Definition v_en_12_0 : bool := Eval vm_compute in HSM.warm_list en_12_0.
Definition en_12_1 := HSM.cl_en_part bc_12 fs_12 sx_12 gl_12 sc_12 1 4.
Definition v_en_12_1 : bool := Eval vm_compute in HSM.warm_list en_12_1.
Definition en_12_2 := HSM.cl_en_part bc_12 fs_12 sx_12 gl_12 sc_12 2 4.
Definition v_en_12_2 : bool := Eval vm_compute in HSM.warm_list en_12_2.
Definition en_12_3 := HSM.cl_en_part bc_12 fs_12 sx_12 gl_12 sc_12 3 4.
Definition v_en_12_3 : bool := Eval vm_compute in HSM.warm_list en_12_3.
Definition en_12 := HSM.cl_cat [en_12_0; en_12_1; en_12_2; en_12_3].
Definition v_en_12 : bool := Eval vm_compute in HSM.warm_list en_12.
Definition kn_12 := HSM.cl_kn fs_12 lg_12 sp_12 en_12.
Definition v_kn_12 : bool := Eval vm_compute in HSM.warm_list kn_12.
Definition st_12 : acs := HSM.cl_mk 344 st_11 fs_12 kn_12.
Definition v_st_12 : bool := Eval vm_compute in HSM.warm_acs st_12.
Definition q_12 : plan := HSM.rest 1 q_11.
Definition F_12 : nat := 2987.
Definition er_2 : option (Z * Z) := HSM.split_er q_12 st_12.
Definition v_er_2 : bool := Eval vm_compute in HSM.warm_opt er_2.
Definition cs_2 : nat := HSM.split_case q_12 er_2.
Definition sc1_2 : acs := HSM.split_lo q_12 er_2 st_12.
Definition v_sc1_2 : bool := Eval vm_compute in HSM.warm_acs sc1_2.
Definition sc2_2 : acs := HSM.split_hi q_12 er_2 st_12.
Definition v_sc2_2 : bool := Eval vm_compute in HSM.warm_acs sc2_2.
Definition qa_2 : plan := HSM.kid1 q_12.
Definition qb_2 : plan := HSM.kid2 q_12.
Definition st_13 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2986 None sc1_2 (HSM.cutl HSM.HZ 1 qa_2)) sc1_2.
Definition v_st_13 : bool := Eval vm_compute in HSM.warm_acs st_13.
Definition q_13 : plan := HSM.rest 1 qa_2.
Definition F_13 : nat := 2985.
Definition st_14 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2985 None st_13 (HSM.cutl HSM.HZ 1 q_13)) st_13.
Definition v_st_14 : bool := Eval vm_compute in HSM.warm_acs st_14.
Definition q_14 : plan := HSM.rest 1 q_13.
Definition F_14 : nat := 2984.
Definition st_15 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2984 None st_14 (HSM.cutl HSM.HZ 1 q_14)) st_14.
Definition v_st_15 : bool := Eval vm_compute in HSM.warm_acs st_15.
Definition q_15 : plan := HSM.rest 1 q_14.
Definition F_15 : nat := 2983.
Definition st_16 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2983 None st_15 (HSM.cutl HSM.HZ 1 q_15)) st_15.
Definition v_st_16 : bool := Eval vm_compute in HSM.warm_acs st_16.
Definition q_16 : plan := HSM.rest 1 q_15.
Definition F_16 : nat := 2982.
Definition er_3 : option (Z * Z) := HSM.split_er qb_2 sc2_2.
Definition v_er_3 : bool := Eval vm_compute in HSM.warm_opt er_3.
Definition cs_3 : nat := HSM.split_case qb_2 er_3.
Definition sc1_3 : acs := HSM.split_lo qb_2 er_3 sc2_2.
Definition v_sc1_3 : bool := Eval vm_compute in HSM.warm_acs sc1_3.
Definition sc2_3 : acs := HSM.split_hi qb_2 er_3 sc2_2.
Definition v_sc2_3 : bool := Eval vm_compute in HSM.warm_acs sc2_3.
Definition qa_3 : plan := HSM.kid1 qb_2.
Definition qb_3 : plan := HSM.kid2 qb_2.
Definition st_17 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2985 None sc1_3 (HSM.cutl HSM.HZ 1 qa_3)) sc1_3.
Definition v_st_17 : bool := Eval vm_compute in HSM.warm_acs st_17.
Definition q_17 : plan := HSM.rest 1 qa_3.
Definition F_17 : nat := 2984.
Definition st_18 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2984 None st_17 (HSM.cutl HSM.HZ 1 q_17)) st_17.
Definition v_st_18 : bool := Eval vm_compute in HSM.warm_acs st_18.
Definition q_18 : plan := HSM.rest 1 q_17.
Definition F_18 : nat := 2983.
Definition st_19 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2983 None st_18 (HSM.cutl HSM.HZ 1 q_18)) st_18.
Definition v_st_19 : bool := Eval vm_compute in HSM.warm_acs st_19.
Definition q_19 : plan := HSM.rest 1 q_18.
Definition F_19 : nat := 2982.
Definition st_20 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2982 None st_19 (HSM.cutl HSM.HZ 1 q_19)) st_19.
Definition v_st_20 : bool := Eval vm_compute in HSM.warm_acs st_20.
Definition q_20 : plan := HSM.rest 1 q_19.
Definition F_20 : nat := 2981.
Definition st_21 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2981 None st_20 (HSM.cutl HSM.HZ 1 q_20)) st_20.
Definition v_st_21 : bool := Eval vm_compute in HSM.warm_acs st_21.
Definition q_21 : plan := HSM.rest 1 q_20.
Definition F_21 : nat := 2980.
Definition st_22 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2980 None st_21 (HSM.cutl HSM.HZ 1 q_21)) st_21.
Definition v_st_22 : bool := Eval vm_compute in HSM.warm_acs st_22.
Definition q_22 : plan := HSM.rest 1 q_21.
Definition F_22 : nat := 2979.
Definition er_4 : option (Z * Z) := HSM.split_er qb_3 sc2_3.
Definition v_er_4 : bool := Eval vm_compute in HSM.warm_opt er_4.
Definition cs_4 : nat := HSM.split_case qb_3 er_4.
Definition sc1_4 : acs := HSM.split_lo qb_3 er_4 sc2_3.
Definition v_sc1_4 : bool := Eval vm_compute in HSM.warm_acs sc1_4.
Definition sc2_4 : acs := HSM.split_hi qb_3 er_4 sc2_3.
Definition v_sc2_4 : bool := Eval vm_compute in HSM.warm_acs sc2_4.
Definition qa_4 : plan := HSM.kid1 qb_3.
Definition qb_4 : plan := HSM.kid2 qb_3.
Definition st_23 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2984 None sc1_4 (HSM.cutl HSM.HZ 1 qa_4)) sc1_4.
Definition v_st_23 : bool := Eval vm_compute in HSM.warm_acs st_23.
Definition q_23 : plan := HSM.rest 1 qa_4.
Definition F_23 : nat := 2983.
Definition st_24 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2983 None st_23 (HSM.cutl HSM.HZ 1 q_23)) st_23.
Definition v_st_24 : bool := Eval vm_compute in HSM.warm_acs st_24.
Definition q_24 : plan := HSM.rest 1 q_23.
Definition F_24 : nat := 2982.
Definition st_25 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2982 None st_24 (HSM.cutl HSM.HZ 1 q_24)) st_24.
Definition v_st_25 : bool := Eval vm_compute in HSM.warm_acs st_25.
Definition q_25 : plan := HSM.rest 1 q_24.
Definition F_25 : nat := 2981.
Definition st_26 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2981 None st_25 (HSM.cutl HSM.HZ 1 q_25)) st_25.
Definition v_st_26 : bool := Eval vm_compute in HSM.warm_acs st_26.
Definition q_26 : plan := HSM.rest 1 q_25.
Definition F_26 : nat := 2980.
Definition st_27 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2980 None st_26 (HSM.cutl HSM.HZ 1 q_26)) st_26.
Definition v_st_27 : bool := Eval vm_compute in HSM.warm_acs st_27.
Definition q_27 : plan := HSM.rest 1 q_26.
Definition F_27 : nat := 2979.
Definition st_28 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2979 None st_27 (HSM.cutl HSM.HZ 1 q_27)) st_27.
Definition v_st_28 : bool := Eval vm_compute in HSM.warm_acs st_28.
Definition q_28 : plan := HSM.rest 1 q_27.
Definition F_28 : nat := 2978.
Definition er_5 : option (Z * Z) := HSM.split_er qb_4 sc2_4.
Definition v_er_5 : bool := Eval vm_compute in HSM.warm_opt er_5.
Definition cs_5 : nat := HSM.split_case qb_4 er_5.
Definition sc1_5 : acs := HSM.split_lo qb_4 er_5 sc2_4.
Definition v_sc1_5 : bool := Eval vm_compute in HSM.warm_acs sc1_5.
Definition sc2_5 : acs := HSM.split_hi qb_4 er_5 sc2_4.
Definition v_sc2_5 : bool := Eval vm_compute in HSM.warm_acs sc2_5.
Definition qa_5 : plan := HSM.kid1 qb_4.
Definition qb_5 : plan := HSM.kid2 qb_4.
Definition st_29 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2983 None sc1_5 (HSM.cutl HSM.HZ 1 qa_5)) sc1_5.
Definition v_st_29 : bool := Eval vm_compute in HSM.warm_acs st_29.
Definition q_29 : plan := HSM.rest 1 qa_5.
Definition F_29 : nat := 2982.
Definition st_30 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2982 None st_29 (HSM.cutl HSM.HZ 1 q_29)) st_29.
Definition v_st_30 : bool := Eval vm_compute in HSM.warm_acs st_30.
Definition q_30 : plan := HSM.rest 1 q_29.
Definition F_30 : nat := 2981.
Definition st_31 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2981 None st_30 (HSM.cutl HSM.HZ 1 q_30)) st_30.
Definition v_st_31 : bool := Eval vm_compute in HSM.warm_acs st_31.
Definition q_31 : plan := HSM.rest 1 q_30.
Definition F_31 : nat := 2980.
Definition st_32 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2980 None st_31 (HSM.cutl HSM.HZ 1 q_31)) st_31.
Definition v_st_32 : bool := Eval vm_compute in HSM.warm_acs st_32.
Definition q_32 : plan := HSM.rest 1 q_31.
Definition F_32 : nat := 2979.
Definition st_33 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2979 None st_32 (HSM.cutl HSM.HZ 1 q_32)) st_32.
Definition v_st_33 : bool := Eval vm_compute in HSM.warm_acs st_33.
Definition q_33 : plan := HSM.rest 1 q_32.
Definition F_33 : nat := 2978.
Definition st_34 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2978 None st_33 (HSM.cutl HSM.HZ 1 q_33)) st_33.
Definition v_st_34 : bool := Eval vm_compute in HSM.warm_acs st_34.
Definition q_34 : plan := HSM.rest 1 q_33.
Definition F_34 : nat := 2977.
Definition er_6 : option (Z * Z) := HSM.split_er qb_5 sc2_5.
Definition v_er_6 : bool := Eval vm_compute in HSM.warm_opt er_6.
Definition cs_6 : nat := HSM.split_case qb_5 er_6.
Definition sc1_6 : acs := HSM.split_lo qb_5 er_6 sc2_5.
Definition v_sc1_6 : bool := Eval vm_compute in HSM.warm_acs sc1_6.
Definition sc2_6 : acs := HSM.split_hi qb_5 er_6 sc2_5.
Definition v_sc2_6 : bool := Eval vm_compute in HSM.warm_acs sc2_6.
Definition qa_6 : plan := HSM.kid1 qb_5.
Definition qb_6 : plan := HSM.kid2 qb_5.
Definition st_35 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2982 None sc1_6 (HSM.cutl HSM.HZ 1 qa_6)) sc1_6.
Definition v_st_35 : bool := Eval vm_compute in HSM.warm_acs st_35.
Definition q_35 : plan := HSM.rest 1 qa_6.
Definition F_35 : nat := 2981.
Definition st_36 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2981 None st_35 (HSM.cutl HSM.HZ 1 q_35)) st_35.
Definition v_st_36 : bool := Eval vm_compute in HSM.warm_acs st_36.
Definition q_36 : plan := HSM.rest 1 q_35.
Definition F_36 : nat := 2980.
Definition st_37 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2980 None st_36 (HSM.cutl HSM.HZ 1 q_36)) st_36.
Definition v_st_37 : bool := Eval vm_compute in HSM.warm_acs st_37.
Definition q_37 : plan := HSM.rest 1 q_36.
Definition F_37 : nat := 2979.
Definition st_38 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2979 None st_37 (HSM.cutl HSM.HZ 1 q_37)) st_37.
Definition v_st_38 : bool := Eval vm_compute in HSM.warm_acs st_38.
Definition q_38 : plan := HSM.rest 1 q_37.
Definition F_38 : nat := 2978.
Definition st_39 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2978 None st_38 (HSM.cutl HSM.HZ 1 q_38)) st_38.
Definition v_st_39 : bool := Eval vm_compute in HSM.warm_acs st_39.
Definition q_39 : plan := HSM.rest 1 q_38.
Definition F_39 : nat := 2977.
Definition st_40 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2977 None st_39 (HSM.cutl HSM.HZ 1 q_39)) st_39.
Definition v_st_40 : bool := Eval vm_compute in HSM.warm_acs st_40.
Definition q_40 : plan := HSM.rest 1 q_39.
Definition F_40 : nat := 2976.
Definition er_7 : option (Z * Z) := HSM.split_er qb_6 sc2_6.
Definition v_er_7 : bool := Eval vm_compute in HSM.warm_opt er_7.
Definition cs_7 : nat := HSM.split_case qb_6 er_7.
Definition qa_7 : plan := HSM.kid1 qb_6.
Definition st_41 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2981 None sc2_6 (HSM.cutl HSM.HZ 1 qa_7)) sc2_6.
Definition v_st_41 : bool := Eval vm_compute in HSM.warm_acs st_41.
Definition q_41 : plan := HSM.rest 1 qa_7.
Definition F_41 : nat := 2980.
Definition st_42 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2980 None st_41 (HSM.cutl HSM.HZ 1 q_41)) st_41.
Definition v_st_42 : bool := Eval vm_compute in HSM.warm_acs st_42.
Definition q_42 : plan := HSM.rest 1 q_41.
Definition F_42 : nat := 2979.
Definition st_43 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2979 None st_42 (HSM.cutl HSM.HZ 1 q_42)) st_42.
Definition v_st_43 : bool := Eval vm_compute in HSM.warm_acs st_43.
Definition q_43 : plan := HSM.rest 1 q_42.
Definition F_43 : nat := 2978.
Definition st_44 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2978 None st_43 (HSM.cutl HSM.HZ 1 q_43)) st_43.
Definition v_st_44 : bool := Eval vm_compute in HSM.warm_acs st_44.
Definition q_44 : plan := HSM.rest 1 q_43.
Definition F_44 : nat := 2977.
Definition st_45 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2977 None st_44 (HSM.cutl HSM.HZ 1 q_44)) st_44.
Definition v_st_45 : bool := Eval vm_compute in HSM.warm_acs st_45.
Definition q_45 : plan := HSM.rest 1 q_44.
Definition F_45 : nat := 2976.
Definition st_46 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2976 None st_45 (HSM.cutl HSM.HZ 1 q_45)) st_45.
Definition v_st_46 : bool := Eval vm_compute in HSM.warm_acs st_46.
Definition q_46 : plan := HSM.rest 1 q_45.
Definition F_46 : nat := 2975.
Definition st_47 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2999 None sc2_1 (HSM.cutl HSM.HZ 1 qb_1)) sc2_1.
Definition v_st_47 : bool := Eval vm_compute in HSM.warm_acs st_47.
Definition q_47 : plan := HSM.rest 1 qb_1.
Definition F_47 : nat := 2998.
Definition st_48 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2998 None st_47 (HSM.cutl HSM.HZ 1 q_47)) st_47.
Definition v_st_48 : bool := Eval vm_compute in HSM.warm_acs st_48.
Definition q_48 : plan := HSM.rest 1 q_47.
Definition F_48 : nat := 2997.
Definition st_49 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2997 None st_48 (HSM.cutl HSM.HZ 1 q_48)) st_48.
Definition v_st_49 : bool := Eval vm_compute in HSM.warm_acs st_49.
Definition q_49 : plan := HSM.rest 1 q_48.
Definition F_49 : nat := 2996.
Definition st_50 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2996 None st_49 (HSM.cutl HSM.HZ 1 q_49)) st_49.
Definition v_st_50 : bool := Eval vm_compute in HSM.warm_acs st_50.
Definition q_50 : plan := HSM.rest 1 q_49.
Definition F_50 : nat := 2995.
Definition st_51 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2995 None st_50 (HSM.cutl HSM.HZ 1 q_50)) st_50.
Definition v_st_51 : bool := Eval vm_compute in HSM.warm_acs st_51.
Definition q_51 : plan := HSM.rest 1 q_50.
Definition F_51 : nat := 2994.
Definition st_52 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2994 None st_51 (HSM.cutl HSM.HZ 1 q_51)) st_51.
Definition v_st_52 : bool := Eval vm_compute in HSM.warm_acs st_52.
Definition q_52 : plan := HSM.rest 1 q_51.
Definition F_52 : nat := 2993.
Definition st_53 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2993 None st_52 (HSM.cutl HSM.HZ 1 q_52)) st_52.
Definition v_st_53 : bool := Eval vm_compute in HSM.warm_acs st_53.
Definition q_53 : plan := HSM.rest 1 q_52.
Definition F_53 : nat := 2992.
Definition st_54 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2992 None st_53 (HSM.cutl HSM.HZ 1 q_53)) st_53.
Definition v_st_54 : bool := Eval vm_compute in HSM.warm_acs st_54.
Definition q_54 : plan := HSM.rest 1 q_53.
Definition F_54 : nat := 2991.
Definition st_55 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2991 None st_54 (HSM.cutl HSM.HZ 1 q_54)) st_54.
Definition v_st_55 : bool := Eval vm_compute in HSM.warm_acs st_55.
Definition q_55 : plan := HSM.rest 1 q_54.
Definition F_55 : nat := 2990.
Definition st_56 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2990 None st_55 (HSM.cutl HSM.HZ 1 q_55)) st_55.
Definition v_st_56 : bool := Eval vm_compute in HSM.warm_acs st_56.
Definition q_56 : plan := HSM.rest 1 q_55.
Definition F_56 : nat := 2989.
Definition st_57 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2989 None st_56 (HSM.cutl HSM.HZ 1 q_56)) st_56.
Definition v_st_57 : bool := Eval vm_compute in HSM.warm_acs st_57.
Definition q_57 : plan := HSM.rest 1 q_56.
Definition F_57 : nat := 2988.
Definition bc_58 := StartupHSRunCut.RCUT.rcut_bc st_57.
Definition kx_58 := StartupHSRunCut.RCUT.rcut_kx st_57.
Definition l_58_0 := StartupHSRunCut.RCUT.rcut_start st_57.
Definition v_l_58_0 : bool := Eval vm_compute in wl l_58_0.
Definition l_58_1 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_58 kx_58 HST.ITCv 0 (HSM.pstops q_57 ++ STOPS BOTH) 250 l_58_0.
Definition v_l_58_1 : bool := Eval vm_compute in wl l_58_1.
Definition l_58_2 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_58 kx_58 HST.ITCv 0 (HSM.pstops q_57 ++ STOPS BOTH) 250 l_58_1.
Definition v_l_58_2 : bool := Eval vm_compute in wl l_58_2.
Definition l_58_3 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_58 kx_58 HST.ITCv 0 (HSM.pstops q_57 ++ STOPS BOTH) 8 l_58_2.
Definition v_l_58_3 : bool := Eval vm_compute in wl l_58_3.
Definition l_58_4 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_58 kx_58 HST.ITCv 0 (HSM.pstops q_57 ++ STOPS BOTH) 8 l_58_3.
Definition v_l_58_4 : bool := Eval vm_compute in wl l_58_4.
Definition l_58_5 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_58 kx_58 HST.ITCv 0 (HSM.pstops q_57 ++ STOPS BOTH) 8 l_58_4.
Definition v_l_58_5 : bool := Eval vm_compute in wl l_58_5.
Definition l_58_6 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_58 kx_58 HST.ITCv 0 (HSM.pstops q_57 ++ STOPS BOTH) 8 l_58_5.
Definition v_l_58_6 : bool := Eval vm_compute in wl l_58_6.
Definition l_58_7 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_58 kx_58 HST.ITCv 0 (HSM.pstops q_57 ++ STOPS BOTH) 8 l_58_6.
Definition v_l_58_7 : bool := Eval vm_compute in wl l_58_7.
Definition l_58_8 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_58 kx_58 HST.ITCv 0 (HSM.pstops q_57 ++ STOPS BOTH) 8 l_58_7.
Definition v_l_58_8 : bool := Eval vm_compute in wl l_58_8.
Definition l_58_9 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_58 kx_58 HST.ITCv 0 (HSM.pstops q_57 ++ STOPS BOTH) 8 l_58_8.
Definition v_l_58_9 : bool := Eval vm_compute in wl l_58_9.
Definition l_58_10 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_58 kx_58 HST.ITCv 0 (HSM.pstops q_57 ++ STOPS BOTH) 8 l_58_9.
Definition v_l_58_10 : bool := Eval vm_compute in wl l_58_10.
Definition l_58_11 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_58 kx_58 HST.ITCv 0 (HSM.pstops q_57 ++ STOPS BOTH) 8 l_58_10.
Definition v_l_58_11 : bool := Eval vm_compute in wl l_58_11.
Definition l_58_12 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_58 kx_58 HST.ITCv 0 (HSM.pstops q_57 ++ STOPS BOTH) 8 l_58_11.
Definition v_l_58_12 : bool := Eval vm_compute in wl l_58_12.
Definition l_58_13 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_58 kx_58 HST.ITCv 0 (HSM.pstops q_57 ++ STOPS BOTH) 8 l_58_12.
Definition v_l_58_13 : bool := Eval vm_compute in wl l_58_13.
Definition l_58_14 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_58 kx_58 HST.ITCv 0 (HSM.pstops q_57 ++ STOPS BOTH) 8 l_58_13.
Definition v_l_58_14 : bool := Eval vm_compute in wl l_58_14.
Definition l_58_15 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_58 kx_58 HST.ITCv 0 (HSM.pstops q_57 ++ STOPS BOTH) 8 l_58_14.
Definition v_l_58_15 : bool := Eval vm_compute in wl l_58_15.
Definition l_58_16 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_58 kx_58 HST.ITCv 0 (HSM.pstops q_57 ++ STOPS BOTH) 8 l_58_15.
Definition v_l_58_16 : bool := Eval vm_compute in wl l_58_16.
Definition l_58_17 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_58 kx_58 HST.ITCv 0 (HSM.pstops q_57 ++ STOPS BOTH) 8 l_58_16.
Definition v_l_58_17 : bool := Eval vm_compute in wl l_58_17.
Definition l_58_18 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_58 kx_58 HST.ITCv 0 (HSM.pstops q_57 ++ STOPS BOTH) 8 l_58_17.
Definition v_l_58_18 : bool := Eval vm_compute in wl l_58_18.
Definition l_58_19 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_58 kx_58 HST.ITCv 0 (HSM.pstops q_57 ++ STOPS BOTH) 8 l_58_18.
Definition v_l_58_19 : bool := Eval vm_compute in wl l_58_19.
Definition l_58_20 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_58 kx_58 HST.ITCv 0 (HSM.pstops q_57 ++ STOPS BOTH) 8 l_58_19.
Definition v_l_58_20 : bool := Eval vm_compute in wl l_58_20.
Definition l_58_21 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_58 kx_58 HST.ITCv 0 (HSM.pstops q_57 ++ STOPS BOTH) 8 l_58_20.
Definition v_l_58_21 : bool := Eval vm_compute in wl l_58_21.
Definition l_58_22 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_58 kx_58 HST.ITCv 0 (HSM.pstops q_57 ++ STOPS BOTH) 8 l_58_21.
Definition v_l_58_22 : bool := Eval vm_compute in wl l_58_22.
Definition l_58_23 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_58 kx_58 HST.ITCv 0 (HSM.pstops q_57 ++ STOPS BOTH) 8 l_58_22.
Definition v_l_58_23 : bool := Eval vm_compute in wl l_58_23.
Definition l_58_24 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_58 kx_58 HST.ITCv 0 (HSM.pstops q_57 ++ STOPS BOTH) 8 l_58_23.
Definition v_l_58_24 : bool := Eval vm_compute in wl l_58_24.
Definition l_58_25 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_58 kx_58 HST.ITCv 0 (HSM.pstops q_57 ++ STOPS BOTH) 8 l_58_24.
Definition v_l_58_25 : bool := Eval vm_compute in wl l_58_25.
Definition fs_58 := StartupHSRunCut.RCUT.rcut_fin SEGS bc_58 kx_58 HST.ITCv 0 (HSM.pstops q_57 ++ STOPS BOTH) (HSM.BFUEL - (2 * 250 + 23 * 8)) l_58_25.
Definition v_fs_58 : bool := Eval vm_compute in HSM.warm_ss fs_58.
Definition lg_58 := HSM.cl_log fs_58.
Definition v_lg_58 : bool := Eval vm_compute in HSM.warm_list lg_58.
Definition sx_58 := HSM.cl_stx bc_58 lg_58.
Definition v_sx_58 : bool := Eval vm_compute in HSM.warm_pair sx_58.
Definition sc_58 := HSM.cl_scan bc_58 fs_58 sx_58.
Definition v_sc_58 : bool := Eval vm_compute in HSM.warm_pair sc_58.
Definition sp_58 := HSM.cl_sp bc_58 sx_58.
Definition v_sp_58 : bool := Eval vm_compute in HSM.warm_list sp_58.
Definition gl_58 := HSM.cl_gl sx_58 sc_58.
Definition en_58_0 := HSM.cl_en_part bc_58 fs_58 sx_58 gl_58 sc_58 0 4.
Definition v_en_58_0 : bool := Eval vm_compute in HSM.warm_list en_58_0.
Definition en_58_1 := HSM.cl_en_part bc_58 fs_58 sx_58 gl_58 sc_58 1 4.
Definition v_en_58_1 : bool := Eval vm_compute in HSM.warm_list en_58_1.
Definition en_58_2 := HSM.cl_en_part bc_58 fs_58 sx_58 gl_58 sc_58 2 4.
Definition v_en_58_2 : bool := Eval vm_compute in HSM.warm_list en_58_2.
Definition en_58_3 := HSM.cl_en_part bc_58 fs_58 sx_58 gl_58 sc_58 3 4.
Definition v_en_58_3 : bool := Eval vm_compute in HSM.warm_list en_58_3.
Definition en_58 := HSM.cl_cat [en_58_0; en_58_1; en_58_2; en_58_3].
Definition v_en_58 : bool := Eval vm_compute in HSM.warm_list en_58.
Definition kn_58 := HSM.cl_kn fs_58 lg_58 sp_58 en_58.
Definition v_kn_58 : bool := Eval vm_compute in HSM.warm_list kn_58.
Definition st_58 : acs := HSM.cl_mk 344 st_57 fs_58 kn_58.
Definition v_st_58 : bool := Eval vm_compute in HSM.warm_acs st_58.
Definition q_58 : plan := HSM.rest 1 q_57.
Definition F_58 : nat := 2987.
Definition er_8 : option (Z * Z) := HSM.split_er q_58 st_58.
Definition v_er_8 : bool := Eval vm_compute in HSM.warm_opt er_8.
Definition cs_8 : nat := HSM.split_case q_58 er_8.
Definition sc1_8 : acs := HSM.split_lo q_58 er_8 st_58.
Definition v_sc1_8 : bool := Eval vm_compute in HSM.warm_acs sc1_8.
Definition sc2_8 : acs := HSM.split_hi q_58 er_8 st_58.
Definition v_sc2_8 : bool := Eval vm_compute in HSM.warm_acs sc2_8.
Definition qa_8 : plan := HSM.kid1 q_58.
Definition qb_8 : plan := HSM.kid2 q_58.
Definition st_59 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2986 None sc1_8 (HSM.cutl HSM.HZ 1 qa_8)) sc1_8.
Definition v_st_59 : bool := Eval vm_compute in HSM.warm_acs st_59.
Definition q_59 : plan := HSM.rest 1 qa_8.
Definition F_59 : nat := 2985.
Definition st_60 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2985 None st_59 (HSM.cutl HSM.HZ 1 q_59)) st_59.
Definition v_st_60 : bool := Eval vm_compute in HSM.warm_acs st_60.
Definition q_60 : plan := HSM.rest 1 q_59.
Definition F_60 : nat := 2984.
Definition st_61 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2984 None st_60 (HSM.cutl HSM.HZ 1 q_60)) st_60.
Definition v_st_61 : bool := Eval vm_compute in HSM.warm_acs st_61.
Definition q_61 : plan := HSM.rest 1 q_60.
Definition F_61 : nat := 2983.
Definition st_62 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2983 None st_61 (HSM.cutl HSM.HZ 1 q_61)) st_61.
Definition v_st_62 : bool := Eval vm_compute in HSM.warm_acs st_62.
Definition q_62 : plan := HSM.rest 1 q_61.
Definition F_62 : nat := 2982.
Definition er_9 : option (Z * Z) := HSM.split_er qb_8 sc2_8.
Definition v_er_9 : bool := Eval vm_compute in HSM.warm_opt er_9.
Definition cs_9 : nat := HSM.split_case qb_8 er_9.
Definition sc1_9 : acs := HSM.split_lo qb_8 er_9 sc2_8.
Definition v_sc1_9 : bool := Eval vm_compute in HSM.warm_acs sc1_9.
Definition sc2_9 : acs := HSM.split_hi qb_8 er_9 sc2_8.
Definition v_sc2_9 : bool := Eval vm_compute in HSM.warm_acs sc2_9.
Definition qa_9 : plan := HSM.kid1 qb_8.
Definition qb_9 : plan := HSM.kid2 qb_8.
Definition st_63 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2985 None sc1_9 (HSM.cutl HSM.HZ 1 qa_9)) sc1_9.
Definition v_st_63 : bool := Eval vm_compute in HSM.warm_acs st_63.
Definition q_63 : plan := HSM.rest 1 qa_9.
Definition F_63 : nat := 2984.
Definition st_64 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2984 None st_63 (HSM.cutl HSM.HZ 1 q_63)) st_63.
Definition v_st_64 : bool := Eval vm_compute in HSM.warm_acs st_64.
Definition q_64 : plan := HSM.rest 1 q_63.
Definition F_64 : nat := 2983.
Definition st_65 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2983 None st_64 (HSM.cutl HSM.HZ 1 q_64)) st_64.
Definition v_st_65 : bool := Eval vm_compute in HSM.warm_acs st_65.
Definition q_65 : plan := HSM.rest 1 q_64.
Definition F_65 : nat := 2982.
Definition st_66 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2982 None st_65 (HSM.cutl HSM.HZ 1 q_65)) st_65.
Definition v_st_66 : bool := Eval vm_compute in HSM.warm_acs st_66.
Definition q_66 : plan := HSM.rest 1 q_65.
Definition F_66 : nat := 2981.
Definition st_67 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2981 None st_66 (HSM.cutl HSM.HZ 1 q_66)) st_66.
Definition v_st_67 : bool := Eval vm_compute in HSM.warm_acs st_67.
Definition q_67 : plan := HSM.rest 1 q_66.
Definition F_67 : nat := 2980.
Definition st_68 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2980 None st_67 (HSM.cutl HSM.HZ 1 q_67)) st_67.
Definition v_st_68 : bool := Eval vm_compute in HSM.warm_acs st_68.
Definition q_68 : plan := HSM.rest 1 q_67.
Definition F_68 : nat := 2979.
Definition er_10 : option (Z * Z) := HSM.split_er qb_9 sc2_9.
Definition v_er_10 : bool := Eval vm_compute in HSM.warm_opt er_10.
Definition cs_10 : nat := HSM.split_case qb_9 er_10.
Definition sc1_10 : acs := HSM.split_lo qb_9 er_10 sc2_9.
Definition v_sc1_10 : bool := Eval vm_compute in HSM.warm_acs sc1_10.
Definition sc2_10 : acs := HSM.split_hi qb_9 er_10 sc2_9.
Definition v_sc2_10 : bool := Eval vm_compute in HSM.warm_acs sc2_10.
Definition qa_10 : plan := HSM.kid1 qb_9.
Definition qb_10 : plan := HSM.kid2 qb_9.
Definition st_69 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2984 None sc1_10 (HSM.cutl HSM.HZ 1 qa_10)) sc1_10.
Definition v_st_69 : bool := Eval vm_compute in HSM.warm_acs st_69.
Definition q_69 : plan := HSM.rest 1 qa_10.
Definition F_69 : nat := 2983.
Definition st_70 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2983 None st_69 (HSM.cutl HSM.HZ 1 q_69)) st_69.
Definition v_st_70 : bool := Eval vm_compute in HSM.warm_acs st_70.
Definition q_70 : plan := HSM.rest 1 q_69.
Definition F_70 : nat := 2982.
Definition st_71 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2982 None st_70 (HSM.cutl HSM.HZ 1 q_70)) st_70.
Definition v_st_71 : bool := Eval vm_compute in HSM.warm_acs st_71.
Definition q_71 : plan := HSM.rest 1 q_70.
Definition F_71 : nat := 2981.
Definition st_72 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2981 None st_71 (HSM.cutl HSM.HZ 1 q_71)) st_71.
Definition v_st_72 : bool := Eval vm_compute in HSM.warm_acs st_72.
Definition q_72 : plan := HSM.rest 1 q_71.
Definition F_72 : nat := 2980.
Definition st_73 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2980 None st_72 (HSM.cutl HSM.HZ 1 q_72)) st_72.
Definition v_st_73 : bool := Eval vm_compute in HSM.warm_acs st_73.
Definition q_73 : plan := HSM.rest 1 q_72.
Definition F_73 : nat := 2979.
Definition st_74 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2979 None st_73 (HSM.cutl HSM.HZ 1 q_73)) st_73.
Definition v_st_74 : bool := Eval vm_compute in HSM.warm_acs st_74.
Definition q_74 : plan := HSM.rest 1 q_73.
Definition F_74 : nat := 2978.
Definition er_11 : option (Z * Z) := HSM.split_er qb_10 sc2_10.
Definition v_er_11 : bool := Eval vm_compute in HSM.warm_opt er_11.
Definition cs_11 : nat := HSM.split_case qb_10 er_11.
Definition sc1_11 : acs := HSM.split_lo qb_10 er_11 sc2_10.
Definition v_sc1_11 : bool := Eval vm_compute in HSM.warm_acs sc1_11.
Definition sc2_11 : acs := HSM.split_hi qb_10 er_11 sc2_10.
Definition v_sc2_11 : bool := Eval vm_compute in HSM.warm_acs sc2_11.
Definition qa_11 : plan := HSM.kid1 qb_10.
Definition qb_11 : plan := HSM.kid2 qb_10.
Definition st_75 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2983 None sc1_11 (HSM.cutl HSM.HZ 1 qa_11)) sc1_11.
Definition v_st_75 : bool := Eval vm_compute in HSM.warm_acs st_75.
Definition q_75 : plan := HSM.rest 1 qa_11.
Definition F_75 : nat := 2982.
Definition st_76 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2982 None st_75 (HSM.cutl HSM.HZ 1 q_75)) st_75.
Definition v_st_76 : bool := Eval vm_compute in HSM.warm_acs st_76.
Definition q_76 : plan := HSM.rest 1 q_75.
Definition F_76 : nat := 2981.
Definition st_77 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2981 None st_76 (HSM.cutl HSM.HZ 1 q_76)) st_76.
Definition v_st_77 : bool := Eval vm_compute in HSM.warm_acs st_77.
Definition q_77 : plan := HSM.rest 1 q_76.
Definition F_77 : nat := 2980.
Definition st_78 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2980 None st_77 (HSM.cutl HSM.HZ 1 q_77)) st_77.
Definition v_st_78 : bool := Eval vm_compute in HSM.warm_acs st_78.
Definition q_78 : plan := HSM.rest 1 q_77.
Definition F_78 : nat := 2979.
Definition st_79 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2979 None st_78 (HSM.cutl HSM.HZ 1 q_78)) st_78.
Definition v_st_79 : bool := Eval vm_compute in HSM.warm_acs st_79.
Definition q_79 : plan := HSM.rest 1 q_78.
Definition F_79 : nat := 2978.
Definition st_80 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2978 None st_79 (HSM.cutl HSM.HZ 1 q_79)) st_79.
Definition v_st_80 : bool := Eval vm_compute in HSM.warm_acs st_80.
Definition q_80 : plan := HSM.rest 1 q_79.
Definition F_80 : nat := 2977.
Definition er_12 : option (Z * Z) := HSM.split_er qb_11 sc2_11.
Definition v_er_12 : bool := Eval vm_compute in HSM.warm_opt er_12.
Definition cs_12 : nat := HSM.split_case qb_11 er_12.
Definition sc1_12 : acs := HSM.split_lo qb_11 er_12 sc2_11.
Definition v_sc1_12 : bool := Eval vm_compute in HSM.warm_acs sc1_12.
Definition sc2_12 : acs := HSM.split_hi qb_11 er_12 sc2_11.
Definition v_sc2_12 : bool := Eval vm_compute in HSM.warm_acs sc2_12.
Definition qa_12 : plan := HSM.kid1 qb_11.
Definition qb_12 : plan := HSM.kid2 qb_11.
Definition st_81 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2982 None sc1_12 (HSM.cutl HSM.HZ 1 qa_12)) sc1_12.
Definition v_st_81 : bool := Eval vm_compute in HSM.warm_acs st_81.
Definition q_81 : plan := HSM.rest 1 qa_12.
Definition F_81 : nat := 2981.
Definition st_82 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2981 None st_81 (HSM.cutl HSM.HZ 1 q_81)) st_81.
Definition v_st_82 : bool := Eval vm_compute in HSM.warm_acs st_82.
Definition q_82 : plan := HSM.rest 1 q_81.
Definition F_82 : nat := 2980.
Definition st_83 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2980 None st_82 (HSM.cutl HSM.HZ 1 q_82)) st_82.
Definition v_st_83 : bool := Eval vm_compute in HSM.warm_acs st_83.
Definition q_83 : plan := HSM.rest 1 q_82.
Definition F_83 : nat := 2979.
Definition st_84 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2979 None st_83 (HSM.cutl HSM.HZ 1 q_83)) st_83.
Definition v_st_84 : bool := Eval vm_compute in HSM.warm_acs st_84.
Definition q_84 : plan := HSM.rest 1 q_83.
Definition F_84 : nat := 2978.
Definition st_85 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2978 None st_84 (HSM.cutl HSM.HZ 1 q_84)) st_84.
Definition v_st_85 : bool := Eval vm_compute in HSM.warm_acs st_85.
Definition q_85 : plan := HSM.rest 1 q_84.
Definition F_85 : nat := 2977.
Definition st_86 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2977 None st_85 (HSM.cutl HSM.HZ 1 q_85)) st_85.
Definition v_st_86 : bool := Eval vm_compute in HSM.warm_acs st_86.
Definition q_86 : plan := HSM.rest 1 q_85.
Definition F_86 : nat := 2976.
Definition er_13 : option (Z * Z) := HSM.split_er qb_12 sc2_12.
Definition v_er_13 : bool := Eval vm_compute in HSM.warm_opt er_13.
Definition cs_13 : nat := HSM.split_case qb_12 er_13.
Definition qa_13 : plan := HSM.kid1 qb_12.
Definition st_87 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2981 None sc2_12 (HSM.cutl HSM.HZ 1 qa_13)) sc2_12.
Definition v_st_87 : bool := Eval vm_compute in HSM.warm_acs st_87.
Definition q_87 : plan := HSM.rest 1 qa_13.
Definition F_87 : nat := 2980.
Definition st_88 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2980 None st_87 (HSM.cutl HSM.HZ 1 q_87)) st_87.
Definition v_st_88 : bool := Eval vm_compute in HSM.warm_acs st_88.
Definition q_88 : plan := HSM.rest 1 q_87.
Definition F_88 : nat := 2979.
Definition st_89 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2979 None st_88 (HSM.cutl HSM.HZ 1 q_88)) st_88.
Definition v_st_89 : bool := Eval vm_compute in HSM.warm_acs st_89.
Definition q_89 : plan := HSM.rest 1 q_88.
Definition F_89 : nat := 2978.
Definition st_90 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2978 None st_89 (HSM.cutl HSM.HZ 1 q_89)) st_89.
Definition v_st_90 : bool := Eval vm_compute in HSM.warm_acs st_90.
Definition q_90 : plan := HSM.rest 1 q_89.
Definition F_90 : nat := 2977.
Definition st_91 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2977 None st_90 (HSM.cutl HSM.HZ 1 q_90)) st_90.
Definition v_st_91 : bool := Eval vm_compute in HSM.warm_acs st_91.
Definition q_91 : plan := HSM.rest 1 q_90.
Definition F_91 : nat := 2976.
Definition st_92 : acs := 
  HSM.hole_st (check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2976 None st_91 (HSM.cutl HSM.HZ 1 q_91)) st_91.
Definition v_st_92 : bool := Eval vm_compute in HSM.warm_acs st_92.
Definition q_92 : plan := HSM.rest 1 q_91.
Definition F_92 : nat := 2975.

(* settle round 0 *)
Definition Rl_0_0 : cres := check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2982 None st_16 q_16.
Definition v_Rl_0_0 : bool := Eval vm_compute in HSM.warm_cres Rl_0_0.
Definition Rl_1_0 : cres := check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2979 None st_22 q_22.
Definition v_Rl_1_0 : bool := Eval vm_compute in HSM.warm_cres Rl_1_0.
Definition Rl_2_0 : cres := check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2978 None st_28 q_28.
Definition v_Rl_2_0 : bool := Eval vm_compute in HSM.warm_cres Rl_2_0.
Definition Rl_3_0 : cres := check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2977 None st_34 q_34.
Definition v_Rl_3_0 : bool := Eval vm_compute in HSM.warm_cres Rl_3_0.
Definition Rl_4_0 : cres := check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2976 None st_40 q_40.
Definition v_Rl_4_0 : bool := Eval vm_compute in HSM.warm_cres Rl_4_0.
Definition Rl_5_0 : cres := check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2975 None st_46 q_46.
Definition v_Rl_5_0 : bool := Eval vm_compute in HSM.warm_cres Rl_5_0.
Definition Rl_6_0 : cres := check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2982 None st_62 q_62.
Definition v_Rl_6_0 : bool := Eval vm_compute in HSM.warm_cres Rl_6_0.
Definition Rl_7_0 : cres := check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2979 None st_68 q_68.
Definition v_Rl_7_0 : bool := Eval vm_compute in HSM.warm_cres Rl_7_0.
Definition Rl_8_0 : cres := check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2978 None st_74 q_74.
Definition v_Rl_8_0 : bool := Eval vm_compute in HSM.warm_cres Rl_8_0.
Definition Rl_9_0 : cres := check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2977 None st_80 q_80.
Definition v_Rl_9_0 : bool := Eval vm_compute in HSM.warm_cres Rl_9_0.
Definition Rl_10_0 : cres := check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2976 None st_86 q_86.
Definition v_Rl_10_0 : bool := Eval vm_compute in HSM.warm_cres Rl_10_0.
Definition Rl_11_0 : cres := check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_0) 0 HSM.BFUEL 2975 None st_92 q_92.
Definition v_Rl_11_0 : bool := Eval vm_compute in HSM.warm_cres Rl_11_0.
Definition R_0 : cres := (HSM.comb q_0 (HSM.comb q_12 Rl_0_0 (HSM.comb qb_2 Rl_1_0 (HSM.comb qb_3 Rl_2_0 (HSM.comb qb_4 Rl_3_0 (HSM.comb qb_5 Rl_4_0 Rl_5_0))))) (HSM.comb q_58 Rl_6_0 (HSM.comb qb_8 Rl_7_0 (HSM.comb qb_9 Rl_8_0 (HSM.comb qb_10 Rl_9_0 (HSM.comb qb_11 Rl_10_0 Rl_11_0)))))).
Definition v_R_0 : bool := Eval vm_compute in HSM.warm_cres R_0.
Definition m_1 : list (nat * acs) := HSM.upd_with (hs_upd m_0) R_0 m_0.
Definition v_m_1 : bool := Eval vm_compute in HSM.warm_list m_1.

(* settle round 1 *)
Definition Rl_0_1 : cres := check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_1) 0 HSM.BFUEL 2982 None st_16 q_16.
Definition v_Rl_0_1 : bool := Eval vm_compute in HSM.warm_cres Rl_0_1.
Definition Rl_1_1 : cres := check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_1) 0 HSM.BFUEL 2979 None st_22 q_22.
Definition v_Rl_1_1 : bool := Eval vm_compute in HSM.warm_cres Rl_1_1.
Definition Rl_2_1 : cres := check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_1) 0 HSM.BFUEL 2978 None st_28 q_28.
Definition v_Rl_2_1 : bool := Eval vm_compute in HSM.warm_cres Rl_2_1.
Definition Rl_3_1 : cres := check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_1) 0 HSM.BFUEL 2977 None st_34 q_34.
Definition v_Rl_3_1 : bool := Eval vm_compute in HSM.warm_cres Rl_3_1.
Definition Rl_4_1 : cres := check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_1) 0 HSM.BFUEL 2976 None st_40 q_40.
Definition v_Rl_4_1 : bool := Eval vm_compute in HSM.warm_cres Rl_4_1.
Definition Rl_5_1 : cres := check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_1) 0 HSM.BFUEL 2975 None st_46 q_46.
Definition v_Rl_5_1 : bool := Eval vm_compute in HSM.warm_cres Rl_5_1.
Definition Rl_6_1 : cres := check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_1) 0 HSM.BFUEL 2982 None st_62 q_62.
Definition v_Rl_6_1 : bool := Eval vm_compute in HSM.warm_cres Rl_6_1.
Definition Rl_7_1 : cres := check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_1) 0 HSM.BFUEL 2979 None st_68 q_68.
Definition v_Rl_7_1 : bool := Eval vm_compute in HSM.warm_cres Rl_7_1.
Definition Rl_8_1 : cres := check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_1) 0 HSM.BFUEL 2978 None st_74 q_74.
Definition v_Rl_8_1 : bool := Eval vm_compute in HSM.warm_cres Rl_8_1.
Definition Rl_9_1 : cres := check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_1) 0 HSM.BFUEL 2977 None st_80 q_80.
Definition v_Rl_9_1 : bool := Eval vm_compute in HSM.warm_cres Rl_9_1.
Definition Rl_10_1 : cres := check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_1) 0 HSM.BFUEL 2976 None st_86 q_86.
Definition v_Rl_10_1 : bool := Eval vm_compute in HSM.warm_cres Rl_10_1.
Definition Rl_11_1 : cres := check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_1) 0 HSM.BFUEL 2975 None st_92 q_92.
Definition v_Rl_11_1 : bool := Eval vm_compute in HSM.warm_cres Rl_11_1.
Definition R_1 : cres := (HSM.comb q_0 (HSM.comb q_12 Rl_0_1 (HSM.comb qb_2 Rl_1_1 (HSM.comb qb_3 Rl_2_1 (HSM.comb qb_4 Rl_3_1 (HSM.comb qb_5 Rl_4_1 Rl_5_1))))) (HSM.comb q_58 Rl_6_1 (HSM.comb qb_8 Rl_7_1 (HSM.comb qb_9 Rl_8_1 (HSM.comb qb_10 Rl_9_1 (HSM.comb qb_11 Rl_10_1 Rl_11_1)))))).
Definition v_R_1 : bool := Eval vm_compute in HSM.warm_cres R_1.
Definition m_2 : list (nat * acs) := HSM.upd_with (hs_upd m_1) R_1 m_1.
Definition v_m_2 : bool := Eval vm_compute in HSM.warm_list m_2.

(* settle round 2 *)
Definition Rl_0_2 : cres := check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_2) 0 HSM.BFUEL 2982 None st_16 q_16.
Definition v_Rl_0_2 : bool := Eval vm_compute in HSM.warm_cres Rl_0_2.
Definition Rl_1_2 : cres := check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_2) 0 HSM.BFUEL 2979 None st_22 q_22.
Definition v_Rl_1_2 : bool := Eval vm_compute in HSM.warm_cres Rl_1_2.
Definition Rl_2_2 : cres := check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_2) 0 HSM.BFUEL 2978 None st_28 q_28.
Definition v_Rl_2_2 : bool := Eval vm_compute in HSM.warm_cres Rl_2_2.
Definition Rl_3_2 : cres := check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_2) 0 HSM.BFUEL 2977 None st_34 q_34.
Definition v_Rl_3_2 : bool := Eval vm_compute in HSM.warm_cres Rl_3_2.
Definition Rl_4_2 : cres := check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_2) 0 HSM.BFUEL 2976 None st_40 q_40.
Definition v_Rl_4_2 : bool := Eval vm_compute in HSM.warm_cres Rl_4_2.
Definition Rl_5_2 : cres := check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_2) 0 HSM.BFUEL 2975 None st_46 q_46.
Definition v_Rl_5_2 : bool := Eval vm_compute in HSM.warm_cres Rl_5_2.
Definition Rl_6_2 : cres := check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_2) 0 HSM.BFUEL 2982 None st_62 q_62.
Definition v_Rl_6_2 : bool := Eval vm_compute in HSM.warm_cres Rl_6_2.
Definition Rl_7_2 : cres := check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_2) 0 HSM.BFUEL 2979 None st_68 q_68.
Definition v_Rl_7_2 : bool := Eval vm_compute in HSM.warm_cres Rl_7_2.
Definition Rl_8_2 : cres := check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_2) 0 HSM.BFUEL 2978 None st_74 q_74.
Definition v_Rl_8_2 : bool := Eval vm_compute in HSM.warm_cres Rl_8_2.
Definition Rl_9_2 : cres := check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_2) 0 HSM.BFUEL 2977 None st_80 q_80.
Definition v_Rl_9_2 : bool := Eval vm_compute in HSM.warm_cres Rl_9_2.
Definition Rl_10_2 : cres := check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_2) 0 HSM.BFUEL 2976 None st_86 q_86.
Definition v_Rl_10_2 : bool := Eval vm_compute in HSM.warm_cres Rl_10_2.
Definition Rl_11_2 : cres := check SEGS HST.ITCv BOTH 344 LIM (XNSc 344) XE XB (hs_get m_2) 0 HSM.BFUEL 2975 None st_92 q_92.
Definition v_Rl_11_2 : bool := Eval vm_compute in HSM.warm_cres Rl_11_2.
Definition R_2 : cres := (HSM.comb q_0 (HSM.comb q_12 Rl_0_2 (HSM.comb qb_2 Rl_1_2 (HSM.comb qb_3 Rl_2_2 (HSM.comb qb_4 Rl_3_2 (HSM.comb qb_5 Rl_4_2 Rl_5_2))))) (HSM.comb q_58 Rl_6_2 (HSM.comb qb_8 Rl_7_2 (HSM.comb qb_9 Rl_8_2 (HSM.comb qb_10 Rl_9_2 (HSM.comb qb_11 Rl_10_2 Rl_11_2)))))).
Definition v_R_2 : bool := Eval vm_compute in HSM.warm_cres R_2.
Definition m_3 : list (nat * acs) := HSM.upd_with (hs_upd m_2) R_2 m_2.
Definition v_m_3 : bool := Eval vm_compute in HSM.warm_list m_3.
Definition fin : list (nat * acs) := Eval vm_compute in m_3.
