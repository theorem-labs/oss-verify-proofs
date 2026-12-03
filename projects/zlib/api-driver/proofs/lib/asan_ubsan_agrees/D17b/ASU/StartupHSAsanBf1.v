(* SPDX-License-Identifier: MIT *)
(* Stage B (startup_plan_segA) of the start-up hole states, CONFIG_RSEQ = f, part 1 of 1, in pieces of at most 2 s
   (plain mode).
   [fin] is the stage's settled hole map. Every value is computed here; no layout value is typed. *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlanCore AsanPlan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import StartupPlanAsan StartupHSAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import StartupPlan2Asan StartupHS2Asan AsanRelayout AsanHoleStates.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import StartupHSMach StartupHSRunCut.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import StartupHSTabs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require StartupHSAsanAf1.
Import ListNotations. Import AX2. Import APC. Import AP. Import AHS.
Open Scope Z_scope.
(* table warm-up (VM values do not cross files), one chunk per sentence *)
Definition w_1 : bool := Eval vm_compute in HSM.warm HST.TB_1.
Definition w_2 : bool := Eval vm_compute in HSM.warm HST.TB_2a.
Definition w_3 : bool := Eval vm_compute in HSM.warm HST.TB_2.
Definition w_4 : bool := Eval vm_compute in HSM.warm HST.ITBv.
(* the warm-up of a block-run loop state (it matches, so it forces) *)
Definition wl (l : StartupHSRunCut.RCUT.rcl) : bool := match l with StartupHSRunCut.RCUT.RCDone _ => true | StartupHSRunCut.RCUT.RCMore _ _ _ => true end.
(* chain pieces: HS = hs_get m_0 (None at HZ; no hand-off before a leaf) *)
Definition m_0 : list (nat * acs) := Eval vm_compute in [(11%nat, RL false HS_asanB_11)].
Definition st_0 : acs := Eval vm_compute in get0 StartupHSAsanAf1.fin 10.
Definition q_0 : plan := startup_plan_segA.
Definition F_0 : nat := 3000.
Definition st_1 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 3000 None st_0 (HSM.cutl HSM.HZ 1 q_0)) st_0.
Definition v_st_1 : bool := Eval vm_compute in HSM.warm_acs st_1.
Definition q_1 : plan := HSM.rest 1 q_0.
Definition F_1 : nat := 2999.
Definition st_2 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2999 None st_1 (HSM.cutl HSM.HZ 1 q_1)) st_1.
Definition v_st_2 : bool := Eval vm_compute in HSM.warm_acs st_2.
Definition q_2 : plan := HSM.rest 1 q_1.
Definition F_2 : nat := 2998.
Definition st_3 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2998 None st_2 (HSM.cutl HSM.HZ 1 q_2)) st_2.
Definition v_st_3 : bool := Eval vm_compute in HSM.warm_acs st_3.
Definition q_3 : plan := HSM.rest 1 q_2.
Definition F_3 : nat := 2997.
Definition st_4 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2997 None st_3 (HSM.cutl HSM.HZ 1 q_3)) st_3.
Definition v_st_4 : bool := Eval vm_compute in HSM.warm_acs st_4.
Definition q_4 : plan := HSM.rest 1 q_3.
Definition F_4 : nat := 2996.
Definition st_5 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2996 None st_4 (HSM.cutl HSM.HZ 1 q_4)) st_4.
Definition v_st_5 : bool := Eval vm_compute in HSM.warm_acs st_5.
Definition q_5 : plan := HSM.rest 1 q_4.
Definition F_5 : nat := 2995.
Definition st_6 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2995 None st_5 (HSM.cutl HSM.HZ 1 q_5)) st_5.
Definition v_st_6 : bool := Eval vm_compute in HSM.warm_acs st_6.
Definition q_6 : plan := HSM.rest 1 q_5.
Definition F_6 : nat := 2994.
Definition bc_7 := StartupHSRunCut.RCUT.rcut_bc st_6.
Definition kx_7 := StartupHSRunCut.RCUT.rcut_kx st_6.
Definition l_7_0 := StartupHSRunCut.RCUT.rcut_start st_6.
Definition v_l_7_0 : bool := Eval vm_compute in wl l_7_0.
Definition l_7_1 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_7 kx_7 HST.ITBv 0 (HSM.pstops q_6 ++ STOPS BOTH) 2000 l_7_0.
Definition v_l_7_1 : bool := Eval vm_compute in wl l_7_1.
Definition l_7_2 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_7 kx_7 HST.ITBv 0 (HSM.pstops q_6 ++ STOPS BOTH) 2000 l_7_1.
Definition v_l_7_2 : bool := Eval vm_compute in wl l_7_2.
Definition l_7_3 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_7 kx_7 HST.ITBv 0 (HSM.pstops q_6 ++ STOPS BOTH) 2000 l_7_2.
Definition v_l_7_3 : bool := Eval vm_compute in wl l_7_3.
Definition l_7_4 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_7 kx_7 HST.ITBv 0 (HSM.pstops q_6 ++ STOPS BOTH) 2000 l_7_3.
Definition v_l_7_4 : bool := Eval vm_compute in wl l_7_4.
Definition l_7_5 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_7 kx_7 HST.ITBv 0 (HSM.pstops q_6 ++ STOPS BOTH) 2000 l_7_4.
Definition v_l_7_5 : bool := Eval vm_compute in wl l_7_5.
Definition l_7_6 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_7 kx_7 HST.ITBv 0 (HSM.pstops q_6 ++ STOPS BOTH) 2000 l_7_5.
Definition v_l_7_6 : bool := Eval vm_compute in wl l_7_6.
Definition l_7_7 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_7 kx_7 HST.ITBv 0 (HSM.pstops q_6 ++ STOPS BOTH) 2000 l_7_6.
Definition v_l_7_7 : bool := Eval vm_compute in wl l_7_7.
Definition l_7_8 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_7 kx_7 HST.ITBv 0 (HSM.pstops q_6 ++ STOPS BOTH) 2000 l_7_7.
Definition v_l_7_8 : bool := Eval vm_compute in wl l_7_8.
Definition l_7_9 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_7 kx_7 HST.ITBv 0 (HSM.pstops q_6 ++ STOPS BOTH) 2000 l_7_8.
Definition v_l_7_9 : bool := Eval vm_compute in wl l_7_9.
Definition l_7_10 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_7 kx_7 HST.ITBv 0 (HSM.pstops q_6 ++ STOPS BOTH) 2000 l_7_9.
Definition v_l_7_10 : bool := Eval vm_compute in wl l_7_10.
Definition l_7_11 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_7 kx_7 HST.ITBv 0 (HSM.pstops q_6 ++ STOPS BOTH) 2000 l_7_10.
Definition v_l_7_11 : bool := Eval vm_compute in wl l_7_11.
Definition l_7_12 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_7 kx_7 HST.ITBv 0 (HSM.pstops q_6 ++ STOPS BOTH) 2000 l_7_11.
Definition v_l_7_12 : bool := Eval vm_compute in wl l_7_12.
Definition l_7_13 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_7 kx_7 HST.ITBv 0 (HSM.pstops q_6 ++ STOPS BOTH) 2000 l_7_12.
Definition v_l_7_13 : bool := Eval vm_compute in wl l_7_13.
Definition l_7_14 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_7 kx_7 HST.ITBv 0 (HSM.pstops q_6 ++ STOPS BOTH) 2000 l_7_13.
Definition v_l_7_14 : bool := Eval vm_compute in wl l_7_14.
Definition l_7_15 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_7 kx_7 HST.ITBv 0 (HSM.pstops q_6 ++ STOPS BOTH) 2000 l_7_14.
Definition v_l_7_15 : bool := Eval vm_compute in wl l_7_15.
Definition l_7_16 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_7 kx_7 HST.ITBv 0 (HSM.pstops q_6 ++ STOPS BOTH) 2000 l_7_15.
Definition v_l_7_16 : bool := Eval vm_compute in wl l_7_16.
Definition l_7_17 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_7 kx_7 HST.ITBv 0 (HSM.pstops q_6 ++ STOPS BOTH) 2000 l_7_16.
Definition v_l_7_17 : bool := Eval vm_compute in wl l_7_17.
Definition l_7_18 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_7 kx_7 HST.ITBv 0 (HSM.pstops q_6 ++ STOPS BOTH) 2000 l_7_17.
Definition v_l_7_18 : bool := Eval vm_compute in wl l_7_18.
Definition l_7_19 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_7 kx_7 HST.ITBv 0 (HSM.pstops q_6 ++ STOPS BOTH) 2000 l_7_18.
Definition v_l_7_19 : bool := Eval vm_compute in wl l_7_19.
Definition l_7_20 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_7 kx_7 HST.ITBv 0 (HSM.pstops q_6 ++ STOPS BOTH) 2000 l_7_19.
Definition v_l_7_20 : bool := Eval vm_compute in wl l_7_20.
Definition l_7_21 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_7 kx_7 HST.ITBv 0 (HSM.pstops q_6 ++ STOPS BOTH) 2000 l_7_20.
Definition v_l_7_21 : bool := Eval vm_compute in wl l_7_21.
Definition l_7_22 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_7 kx_7 HST.ITBv 0 (HSM.pstops q_6 ++ STOPS BOTH) 2000 l_7_21.
Definition v_l_7_22 : bool := Eval vm_compute in wl l_7_22.
Definition l_7_23 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_7 kx_7 HST.ITBv 0 (HSM.pstops q_6 ++ STOPS BOTH) 2000 l_7_22.
Definition v_l_7_23 : bool := Eval vm_compute in wl l_7_23.
Definition l_7_24 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_7 kx_7 HST.ITBv 0 (HSM.pstops q_6 ++ STOPS BOTH) 2000 l_7_23.
Definition v_l_7_24 : bool := Eval vm_compute in wl l_7_24.
Definition l_7_25 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_7 kx_7 HST.ITBv 0 (HSM.pstops q_6 ++ STOPS BOTH) 2000 l_7_24.
Definition v_l_7_25 : bool := Eval vm_compute in wl l_7_25.
Definition l_7_26 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_7 kx_7 HST.ITBv 0 (HSM.pstops q_6 ++ STOPS BOTH) 2000 l_7_25.
Definition v_l_7_26 : bool := Eval vm_compute in wl l_7_26.
Definition l_7_27 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_7 kx_7 HST.ITBv 0 (HSM.pstops q_6 ++ STOPS BOTH) 2000 l_7_26.
Definition v_l_7_27 : bool := Eval vm_compute in wl l_7_27.
Definition l_7_28 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_7 kx_7 HST.ITBv 0 (HSM.pstops q_6 ++ STOPS BOTH) 2000 l_7_27.
Definition v_l_7_28 : bool := Eval vm_compute in wl l_7_28.
Definition l_7_29 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_7 kx_7 HST.ITBv 0 (HSM.pstops q_6 ++ STOPS BOTH) 2000 l_7_28.
Definition v_l_7_29 : bool := Eval vm_compute in wl l_7_29.
Definition l_7_30 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_7 kx_7 HST.ITBv 0 (HSM.pstops q_6 ++ STOPS BOTH) 2000 l_7_29.
Definition v_l_7_30 : bool := Eval vm_compute in wl l_7_30.
Definition l_7_31 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_7 kx_7 HST.ITBv 0 (HSM.pstops q_6 ++ STOPS BOTH) 2000 l_7_30.
Definition v_l_7_31 : bool := Eval vm_compute in wl l_7_31.
Definition l_7_32 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_7 kx_7 HST.ITBv 0 (HSM.pstops q_6 ++ STOPS BOTH) 2000 l_7_31.
Definition v_l_7_32 : bool := Eval vm_compute in wl l_7_32.
Definition l_7_33 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_7 kx_7 HST.ITBv 0 (HSM.pstops q_6 ++ STOPS BOTH) 2000 l_7_32.
Definition v_l_7_33 : bool := Eval vm_compute in wl l_7_33.
Definition l_7_34 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_7 kx_7 HST.ITBv 0 (HSM.pstops q_6 ++ STOPS BOTH) 2000 l_7_33.
Definition v_l_7_34 : bool := Eval vm_compute in wl l_7_34.
Definition l_7_35 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_7 kx_7 HST.ITBv 0 (HSM.pstops q_6 ++ STOPS BOTH) 2000 l_7_34.
Definition v_l_7_35 : bool := Eval vm_compute in wl l_7_35.
Definition l_7_36 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_7 kx_7 HST.ITBv 0 (HSM.pstops q_6 ++ STOPS BOTH) 2000 l_7_35.
Definition v_l_7_36 : bool := Eval vm_compute in wl l_7_36.
Definition l_7_37 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_7 kx_7 HST.ITBv 0 (HSM.pstops q_6 ++ STOPS BOTH) 2000 l_7_36.
Definition v_l_7_37 : bool := Eval vm_compute in wl l_7_37.
Definition l_7_38 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_7 kx_7 HST.ITBv 0 (HSM.pstops q_6 ++ STOPS BOTH) 2000 l_7_37.
Definition v_l_7_38 : bool := Eval vm_compute in wl l_7_38.
Definition l_7_39 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_7 kx_7 HST.ITBv 0 (HSM.pstops q_6 ++ STOPS BOTH) 2000 l_7_38.
Definition v_l_7_39 : bool := Eval vm_compute in wl l_7_39.
Definition l_7_40 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_7 kx_7 HST.ITBv 0 (HSM.pstops q_6 ++ STOPS BOTH) 2000 l_7_39.
Definition v_l_7_40 : bool := Eval vm_compute in wl l_7_40.
Definition l_7_41 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_7 kx_7 HST.ITBv 0 (HSM.pstops q_6 ++ STOPS BOTH) 2000 l_7_40.
Definition v_l_7_41 : bool := Eval vm_compute in wl l_7_41.
Definition l_7_42 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_7 kx_7 HST.ITBv 0 (HSM.pstops q_6 ++ STOPS BOTH) 2000 l_7_41.
Definition v_l_7_42 : bool := Eval vm_compute in wl l_7_42.
Definition l_7_43 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_7 kx_7 HST.ITBv 0 (HSM.pstops q_6 ++ STOPS BOTH) 2000 l_7_42.
Definition v_l_7_43 : bool := Eval vm_compute in wl l_7_43.
Definition l_7_44 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_7 kx_7 HST.ITBv 0 (HSM.pstops q_6 ++ STOPS BOTH) 2000 l_7_43.
Definition v_l_7_44 : bool := Eval vm_compute in wl l_7_44.
Definition l_7_45 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_7 kx_7 HST.ITBv 0 (HSM.pstops q_6 ++ STOPS BOTH) 2000 l_7_44.
Definition v_l_7_45 : bool := Eval vm_compute in wl l_7_45.
Definition l_7_46 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_7 kx_7 HST.ITBv 0 (HSM.pstops q_6 ++ STOPS BOTH) 2000 l_7_45.
Definition v_l_7_46 : bool := Eval vm_compute in wl l_7_46.
Definition fs_7 := StartupHSRunCut.RCUT.rcut_fin SEGS bc_7 kx_7 HST.ITBv 0 (HSM.pstops q_6 ++ STOPS BOTH) (HSM.BFUEL - (46 * 2000)) l_7_46.
Definition v_fs_7 : bool := Eval vm_compute in HSM.warm_ss fs_7.
Definition lg_7 := HSM.cl_log fs_7.
Definition v_lg_7 : bool := Eval vm_compute in HSM.warm_list lg_7.
Definition sx_7 := HSM.cl_stx bc_7 lg_7.
Definition v_sx_7 : bool := Eval vm_compute in HSM.warm_pair sx_7.
Definition sc_7 := HSM.cl_scan bc_7 fs_7 sx_7.
Definition v_sc_7 : bool := Eval vm_compute in HSM.warm_pair sc_7.
Definition sp_7 := HSM.cl_sp bc_7 sx_7.
Definition v_sp_7 : bool := Eval vm_compute in HSM.warm_list sp_7.
Definition gl_7 := HSM.cl_gl sx_7 sc_7.
Definition en_7_0 := HSM.cl_en_part bc_7 fs_7 sx_7 gl_7 sc_7 0 4.
Definition v_en_7_0 : bool := Eval vm_compute in HSM.warm_list en_7_0.
Definition en_7_1 := HSM.cl_en_part bc_7 fs_7 sx_7 gl_7 sc_7 1 4.
Definition v_en_7_1 : bool := Eval vm_compute in HSM.warm_list en_7_1.
Definition en_7_2 := HSM.cl_en_part bc_7 fs_7 sx_7 gl_7 sc_7 2 4.
Definition v_en_7_2 : bool := Eval vm_compute in HSM.warm_list en_7_2.
Definition en_7_3 := HSM.cl_en_part bc_7 fs_7 sx_7 gl_7 sc_7 3 4.
Definition v_en_7_3 : bool := Eval vm_compute in HSM.warm_list en_7_3.
Definition en_7 := HSM.cl_cat [en_7_0; en_7_1; en_7_2; en_7_3].
Definition v_en_7 : bool := Eval vm_compute in HSM.warm_list en_7.
Definition kn_7 := HSM.cl_kn fs_7 lg_7 sp_7 en_7.
Definition v_kn_7 : bool := Eval vm_compute in HSM.warm_list kn_7.
Definition st_7 : acs := HSM.cl_mk 207 st_6 fs_7 kn_7.
Definition v_st_7 : bool := Eval vm_compute in HSM.warm_acs st_7.
Definition q_7 : plan := HSM.rest 1 q_6.
Definition F_7 : nat := 2993.
Definition st_8 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2993 None st_7 (HSM.cutl HSM.HZ 1 q_7)) st_7.
Definition v_st_8 : bool := Eval vm_compute in HSM.warm_acs st_8.
Definition q_8 : plan := HSM.rest 1 q_7.
Definition F_8 : nat := 2992.
Definition st_9 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2992 None st_8 (HSM.cutl HSM.HZ 1 q_8)) st_8.
Definition v_st_9 : bool := Eval vm_compute in HSM.warm_acs st_9.
Definition q_9 : plan := HSM.rest 1 q_8.
Definition F_9 : nat := 2991.
Definition st_10 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2991 None st_9 (HSM.cutl HSM.HZ 1 q_9)) st_9.
Definition v_st_10 : bool := Eval vm_compute in HSM.warm_acs st_10.
Definition q_10 : plan := HSM.rest 1 q_9.
Definition F_10 : nat := 2990.
Definition st_11 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2990 None st_10 (HSM.cutl HSM.HZ 1 q_10)) st_10.
Definition v_st_11 : bool := Eval vm_compute in HSM.warm_acs st_11.
Definition q_11 : plan := HSM.rest 1 q_10.
Definition F_11 : nat := 2989.
Definition st_12 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2989 None st_11 (HSM.cutl HSM.HZ 1 q_11)) st_11.
Definition v_st_12 : bool := Eval vm_compute in HSM.warm_acs st_12.
Definition q_12 : plan := HSM.rest 1 q_11.
Definition F_12 : nat := 2988.
Definition st_13 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2988 None st_12 (HSM.cutl HSM.HZ 1 q_12)) st_12.
Definition v_st_13 : bool := Eval vm_compute in HSM.warm_acs st_13.
Definition q_13 : plan := HSM.rest 1 q_12.
Definition F_13 : nat := 2987.
Definition st_14 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2987 None st_13 (HSM.cutl HSM.HZ 1 q_13)) st_13.
Definition v_st_14 : bool := Eval vm_compute in HSM.warm_acs st_14.
Definition q_14 : plan := HSM.rest 1 q_13.
Definition F_14 : nat := 2986.
Definition st_15 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2986 None st_14 (HSM.cutl HSM.HZ 1 q_14)) st_14.
Definition v_st_15 : bool := Eval vm_compute in HSM.warm_acs st_15.
Definition q_15 : plan := HSM.rest 1 q_14.
Definition F_15 : nat := 2985.
Definition st_16 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2985 None st_15 (HSM.cutl HSM.HZ 1 q_15)) st_15.
Definition v_st_16 : bool := Eval vm_compute in HSM.warm_acs st_16.
Definition q_16 : plan := HSM.rest 1 q_15.
Definition F_16 : nat := 2984.
Definition st_17 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2984 None st_16 (HSM.cutl HSM.HZ 1 q_16)) st_16.
Definition v_st_17 : bool := Eval vm_compute in HSM.warm_acs st_17.
Definition q_17 : plan := HSM.rest 1 q_16.
Definition F_17 : nat := 2983.
Definition st_18 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2983 None st_17 (HSM.cutl HSM.HZ 1 q_17)) st_17.
Definition v_st_18 : bool := Eval vm_compute in HSM.warm_acs st_18.
Definition q_18 : plan := HSM.rest 1 q_17.
Definition F_18 : nat := 2982.
Definition st_19 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2982 None st_18 (HSM.cutl HSM.HZ 1 q_18)) st_18.
Definition v_st_19 : bool := Eval vm_compute in HSM.warm_acs st_19.
Definition q_19 : plan := HSM.rest 1 q_18.
Definition F_19 : nat := 2981.
Definition st_20 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2981 None st_19 (HSM.cutl HSM.HZ 1 q_19)) st_19.
Definition v_st_20 : bool := Eval vm_compute in HSM.warm_acs st_20.
Definition q_20 : plan := HSM.rest 1 q_19.
Definition F_20 : nat := 2980.
Definition st_21 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2980 None st_20 (HSM.cutl HSM.HZ 1 q_20)) st_20.
Definition v_st_21 : bool := Eval vm_compute in HSM.warm_acs st_21.
Definition q_21 : plan := HSM.rest 1 q_20.
Definition F_21 : nat := 2979.
Definition st_22 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2979 None st_21 (HSM.cutl HSM.HZ 1 q_21)) st_21.
Definition v_st_22 : bool := Eval vm_compute in HSM.warm_acs st_22.
Definition q_22 : plan := HSM.rest 1 q_21.
Definition F_22 : nat := 2978.
Definition st_23 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2978 None st_22 (HSM.cutl HSM.HZ 1 q_22)) st_22.
Definition v_st_23 : bool := Eval vm_compute in HSM.warm_acs st_23.
Definition q_23 : plan := HSM.rest 1 q_22.
Definition F_23 : nat := 2977.
Definition st_24 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2977 None st_23 (HSM.cutl HSM.HZ 1 q_23)) st_23.
Definition v_st_24 : bool := Eval vm_compute in HSM.warm_acs st_24.
Definition q_24 : plan := HSM.rest 1 q_23.
Definition F_24 : nat := 2976.
Definition st_25 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2976 None st_24 (HSM.cutl HSM.HZ 1 q_24)) st_24.
Definition v_st_25 : bool := Eval vm_compute in HSM.warm_acs st_25.
Definition q_25 : plan := HSM.rest 1 q_24.
Definition F_25 : nat := 2975.
Definition st_26 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2975 None st_25 (HSM.cutl HSM.HZ 1 q_25)) st_25.
Definition v_st_26 : bool := Eval vm_compute in HSM.warm_acs st_26.
Definition q_26 : plan := HSM.rest 1 q_25.
Definition F_26 : nat := 2974.
Definition st_27 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2974 None st_26 (HSM.cutl HSM.HZ 1 q_26)) st_26.
Definition v_st_27 : bool := Eval vm_compute in HSM.warm_acs st_27.
Definition q_27 : plan := HSM.rest 1 q_26.
Definition F_27 : nat := 2973.
Definition st_28 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2973 None st_27 (HSM.cutl HSM.HZ 1 q_27)) st_27.
Definition v_st_28 : bool := Eval vm_compute in HSM.warm_acs st_28.
Definition q_28 : plan := HSM.rest 1 q_27.
Definition F_28 : nat := 2972.
Definition er_1 : option (Z * Z) := HSM.case_er q_28 st_28.
Definition v_er_1 : bool := Eval vm_compute in HSM.warm_opt er_1.
Definition cs_1 : nat := HSM.case_kind q_28 er_1 st_28.
Definition sc1_1 : acs := HSM.case_lo q_28 er_1 st_28.
Definition v_sc1_1 : bool := Eval vm_compute in HSM.warm_acs sc1_1.
Definition sc2_1 : acs := HSM.case_hi q_28 er_1 st_28.
Definition v_sc2_1 : bool := Eval vm_compute in HSM.warm_acs sc2_1.
Definition qa_1 : plan := HSM.kid1 q_28.
Definition qb_1 : plan := HSM.kid2 q_28.
Definition st_29 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2971 None sc1_1 (HSM.cutl HSM.HZ 1 qa_1)) sc1_1.
Definition v_st_29 : bool := Eval vm_compute in HSM.warm_acs st_29.
Definition q_29 : plan := HSM.rest 1 qa_1.
Definition F_29 : nat := 2970.
Definition st_30 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2970 None st_29 (HSM.cutl HSM.HZ 1 q_29)) st_29.
Definition v_st_30 : bool := Eval vm_compute in HSM.warm_acs st_30.
Definition q_30 : plan := HSM.rest 1 q_29.
Definition F_30 : nat := 2969.
Definition st_31 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2969 None st_30 (HSM.cutl HSM.HZ 1 q_30)) st_30.
Definition v_st_31 : bool := Eval vm_compute in HSM.warm_acs st_31.
Definition q_31 : plan := HSM.rest 1 q_30.
Definition F_31 : nat := 2968.
Definition st_32 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2968 None st_31 (HSM.cutl HSM.HZ 1 q_31)) st_31.
Definition v_st_32 : bool := Eval vm_compute in HSM.warm_acs st_32.
Definition q_32 : plan := HSM.rest 1 q_31.
Definition F_32 : nat := 2967.
Definition st_33 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2967 None st_32 (HSM.cutl HSM.HZ 1 q_32)) st_32.
Definition v_st_33 : bool := Eval vm_compute in HSM.warm_acs st_33.
Definition q_33 : plan := HSM.rest 1 q_32.
Definition F_33 : nat := 2966.
Definition st_34 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2966 None st_33 (HSM.cutl HSM.HZ 1 q_33)) st_33.
Definition v_st_34 : bool := Eval vm_compute in HSM.warm_acs st_34.
Definition q_34 : plan := HSM.rest 1 q_33.
Definition F_34 : nat := 2965.
Definition st_35 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2965 None st_34 (HSM.cutl HSM.HZ 1 q_34)) st_34.
Definition v_st_35 : bool := Eval vm_compute in HSM.warm_acs st_35.
Definition q_35 : plan := HSM.rest 1 q_34.
Definition F_35 : nat := 2964.
Definition st_36 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2964 None st_35 (HSM.cutl HSM.HZ 1 q_35)) st_35.
Definition v_st_36 : bool := Eval vm_compute in HSM.warm_acs st_36.
Definition q_36 : plan := HSM.rest 1 q_35.
Definition F_36 : nat := 2963.
Definition st_37 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2963 None st_36 (HSM.cutl HSM.HZ 1 q_36)) st_36.
Definition v_st_37 : bool := Eval vm_compute in HSM.warm_acs st_37.
Definition q_37 : plan := HSM.rest 1 q_36.
Definition F_37 : nat := 2962.
Definition st_38 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2962 None st_37 (HSM.cutl HSM.HZ 1 q_37)) st_37.
Definition v_st_38 : bool := Eval vm_compute in HSM.warm_acs st_38.
Definition q_38 : plan := HSM.rest 1 q_37.
Definition F_38 : nat := 2961.
Definition st_39 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2961 None st_38 (HSM.cutl HSM.HZ 1 q_38)) st_38.
Definition v_st_39 : bool := Eval vm_compute in HSM.warm_acs st_39.
Definition q_39 : plan := HSM.rest 1 q_38.
Definition F_39 : nat := 2960.
Definition st_40 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2960 None st_39 (HSM.cutl HSM.HZ 1 q_39)) st_39.
Definition v_st_40 : bool := Eval vm_compute in HSM.warm_acs st_40.
Definition q_40 : plan := HSM.rest 1 q_39.
Definition F_40 : nat := 2959.
Definition bc_41 := StartupHSRunCut.RCUT.rcut_bc st_40.
Definition kx_41 := StartupHSRunCut.RCUT.rcut_kx st_40.
Definition l_41_0 := StartupHSRunCut.RCUT.rcut_start st_40.
Definition v_l_41_0 : bool := Eval vm_compute in wl l_41_0.
Definition l_41_1 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_41 kx_41 HST.ITBv 0 (HSM.pstops q_40 ++ STOPS BOTH) 150 l_41_0.
Definition v_l_41_1 : bool := Eval vm_compute in wl l_41_1.
Definition l_41_2 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_41 kx_41 HST.ITBv 0 (HSM.pstops q_40 ++ STOPS BOTH) 150 l_41_1.
Definition v_l_41_2 : bool := Eval vm_compute in wl l_41_2.
Definition l_41_3 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_41 kx_41 HST.ITBv 0 (HSM.pstops q_40 ++ STOPS BOTH) 150 l_41_2.
Definition v_l_41_3 : bool := Eval vm_compute in wl l_41_3.
Definition l_41_4 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_41 kx_41 HST.ITBv 0 (HSM.pstops q_40 ++ STOPS BOTH) 150 l_41_3.
Definition v_l_41_4 : bool := Eval vm_compute in wl l_41_4.
Definition fs_41 := StartupHSRunCut.RCUT.rcut_fin SEGS bc_41 kx_41 HST.ITBv 0 (HSM.pstops q_40 ++ STOPS BOTH) (HSM.BFUEL - (4 * 150)) l_41_4.
Definition v_fs_41 : bool := Eval vm_compute in HSM.warm_ss fs_41.
Definition lg_41 := HSM.cl_log fs_41.
Definition v_lg_41 : bool := Eval vm_compute in HSM.warm_list lg_41.
Definition sx_41 := HSM.cl_stx bc_41 lg_41.
Definition v_sx_41 : bool := Eval vm_compute in HSM.warm_pair sx_41.
Definition sc_41 := HSM.cl_scan bc_41 fs_41 sx_41.
Definition v_sc_41 : bool := Eval vm_compute in HSM.warm_pair sc_41.
Definition sp_41 := HSM.cl_sp bc_41 sx_41.
Definition v_sp_41 : bool := Eval vm_compute in HSM.warm_list sp_41.
Definition gl_41 := HSM.cl_gl sx_41 sc_41.
Definition en_41_0 := HSM.cl_en_part bc_41 fs_41 sx_41 gl_41 sc_41 0 4.
Definition v_en_41_0 : bool := Eval vm_compute in HSM.warm_list en_41_0.
Definition en_41_1 := HSM.cl_en_part bc_41 fs_41 sx_41 gl_41 sc_41 1 4.
Definition v_en_41_1 : bool := Eval vm_compute in HSM.warm_list en_41_1.
Definition en_41_2 := HSM.cl_en_part bc_41 fs_41 sx_41 gl_41 sc_41 2 4.
Definition v_en_41_2 : bool := Eval vm_compute in HSM.warm_list en_41_2.
Definition en_41_3 := HSM.cl_en_part bc_41 fs_41 sx_41 gl_41 sc_41 3 4.
Definition v_en_41_3 : bool := Eval vm_compute in HSM.warm_list en_41_3.
Definition en_41 := HSM.cl_cat [en_41_0; en_41_1; en_41_2; en_41_3].
Definition v_en_41 : bool := Eval vm_compute in HSM.warm_list en_41.
Definition kn_41 := HSM.cl_kn fs_41 lg_41 sp_41 en_41.
Definition v_kn_41 : bool := Eval vm_compute in HSM.warm_list kn_41.
Definition st_41 : acs := HSM.cl_mk 207 st_40 fs_41 kn_41.
Definition v_st_41 : bool := Eval vm_compute in HSM.warm_acs st_41.
Definition q_41 : plan := HSM.rest 1 q_40.
Definition F_41 : nat := 2958.
Definition st_42 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2958 None st_41 (HSM.cutl HSM.HZ 1 q_41)) st_41.
Definition v_st_42 : bool := Eval vm_compute in HSM.warm_acs st_42.
Definition q_42 : plan := HSM.rest 1 q_41.
Definition F_42 : nat := 2957.
Definition st_43 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2957 None st_42 (HSM.cutl HSM.HZ 1 q_42)) st_42.
Definition v_st_43 : bool := Eval vm_compute in HSM.warm_acs st_43.
Definition q_43 : plan := HSM.rest 1 q_42.
Definition F_43 : nat := 2956.
Definition st_44 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2956 None st_43 (HSM.cutl HSM.HZ 1 q_43)) st_43.
Definition v_st_44 : bool := Eval vm_compute in HSM.warm_acs st_44.
Definition q_44 : plan := HSM.rest 1 q_43.
Definition F_44 : nat := 2955.
Definition bc_45 := StartupHSRunCut.RCUT.rcut_bc st_44.
Definition kx_45 := StartupHSRunCut.RCUT.rcut_kx st_44.
Definition l_45_0 := StartupHSRunCut.RCUT.rcut_start st_44.
Definition v_l_45_0 : bool := Eval vm_compute in wl l_45_0.
Definition l_45_1 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_45 kx_45 HST.ITBv 0 (HSM.pstops q_44 ++ STOPS BOTH) 25 l_45_0.
Definition v_l_45_1 : bool := Eval vm_compute in wl l_45_1.
Definition l_45_2 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_45 kx_45 HST.ITBv 0 (HSM.pstops q_44 ++ STOPS BOTH) 25 l_45_1.
Definition v_l_45_2 : bool := Eval vm_compute in wl l_45_2.
Definition l_45_3 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_45 kx_45 HST.ITBv 0 (HSM.pstops q_44 ++ STOPS BOTH) 25 l_45_2.
Definition v_l_45_3 : bool := Eval vm_compute in wl l_45_3.
Definition l_45_4 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_45 kx_45 HST.ITBv 0 (HSM.pstops q_44 ++ STOPS BOTH) 25 l_45_3.
Definition v_l_45_4 : bool := Eval vm_compute in wl l_45_4.
Definition l_45_5 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_45 kx_45 HST.ITBv 0 (HSM.pstops q_44 ++ STOPS BOTH) 25 l_45_4.
Definition v_l_45_5 : bool := Eval vm_compute in wl l_45_5.
Definition l_45_6 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_45 kx_45 HST.ITBv 0 (HSM.pstops q_44 ++ STOPS BOTH) 25 l_45_5.
Definition v_l_45_6 : bool := Eval vm_compute in wl l_45_6.
Definition l_45_7 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_45 kx_45 HST.ITBv 0 (HSM.pstops q_44 ++ STOPS BOTH) 25 l_45_6.
Definition v_l_45_7 : bool := Eval vm_compute in wl l_45_7.
Definition l_45_8 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_45 kx_45 HST.ITBv 0 (HSM.pstops q_44 ++ STOPS BOTH) 25 l_45_7.
Definition v_l_45_8 : bool := Eval vm_compute in wl l_45_8.
Definition l_45_9 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_45 kx_45 HST.ITBv 0 (HSM.pstops q_44 ++ STOPS BOTH) 25 l_45_8.
Definition v_l_45_9 : bool := Eval vm_compute in wl l_45_9.
Definition l_45_10 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_45 kx_45 HST.ITBv 0 (HSM.pstops q_44 ++ STOPS BOTH) 25 l_45_9.
Definition v_l_45_10 : bool := Eval vm_compute in wl l_45_10.
Definition l_45_11 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_45 kx_45 HST.ITBv 0 (HSM.pstops q_44 ++ STOPS BOTH) 25 l_45_10.
Definition v_l_45_11 : bool := Eval vm_compute in wl l_45_11.
Definition l_45_12 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_45 kx_45 HST.ITBv 0 (HSM.pstops q_44 ++ STOPS BOTH) 25 l_45_11.
Definition v_l_45_12 : bool := Eval vm_compute in wl l_45_12.
Definition l_45_13 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_45 kx_45 HST.ITBv 0 (HSM.pstops q_44 ++ STOPS BOTH) 25 l_45_12.
Definition v_l_45_13 : bool := Eval vm_compute in wl l_45_13.
Definition l_45_14 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_45 kx_45 HST.ITBv 0 (HSM.pstops q_44 ++ STOPS BOTH) 25 l_45_13.
Definition v_l_45_14 : bool := Eval vm_compute in wl l_45_14.
Definition l_45_15 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_45 kx_45 HST.ITBv 0 (HSM.pstops q_44 ++ STOPS BOTH) 25 l_45_14.
Definition v_l_45_15 : bool := Eval vm_compute in wl l_45_15.
Definition l_45_16 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_45 kx_45 HST.ITBv 0 (HSM.pstops q_44 ++ STOPS BOTH) 25 l_45_15.
Definition v_l_45_16 : bool := Eval vm_compute in wl l_45_16.
Definition l_45_17 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_45 kx_45 HST.ITBv 0 (HSM.pstops q_44 ++ STOPS BOTH) 25 l_45_16.
Definition v_l_45_17 : bool := Eval vm_compute in wl l_45_17.
Definition l_45_18 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_45 kx_45 HST.ITBv 0 (HSM.pstops q_44 ++ STOPS BOTH) 25 l_45_17.
Definition v_l_45_18 : bool := Eval vm_compute in wl l_45_18.
Definition l_45_19 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_45 kx_45 HST.ITBv 0 (HSM.pstops q_44 ++ STOPS BOTH) 25 l_45_18.
Definition v_l_45_19 : bool := Eval vm_compute in wl l_45_19.
Definition l_45_20 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_45 kx_45 HST.ITBv 0 (HSM.pstops q_44 ++ STOPS BOTH) 25 l_45_19.
Definition v_l_45_20 : bool := Eval vm_compute in wl l_45_20.
Definition l_45_21 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_45 kx_45 HST.ITBv 0 (HSM.pstops q_44 ++ STOPS BOTH) 25 l_45_20.
Definition v_l_45_21 : bool := Eval vm_compute in wl l_45_21.
Definition l_45_22 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_45 kx_45 HST.ITBv 0 (HSM.pstops q_44 ++ STOPS BOTH) 25 l_45_21.
Definition v_l_45_22 : bool := Eval vm_compute in wl l_45_22.
Definition l_45_23 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_45 kx_45 HST.ITBv 0 (HSM.pstops q_44 ++ STOPS BOTH) 25 l_45_22.
Definition v_l_45_23 : bool := Eval vm_compute in wl l_45_23.
Definition l_45_24 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_45 kx_45 HST.ITBv 0 (HSM.pstops q_44 ++ STOPS BOTH) 25 l_45_23.
Definition v_l_45_24 : bool := Eval vm_compute in wl l_45_24.
Definition fs_45 := StartupHSRunCut.RCUT.rcut_fin SEGS bc_45 kx_45 HST.ITBv 0 (HSM.pstops q_44 ++ STOPS BOTH) (HSM.BFUEL - (24 * 25)) l_45_24.
Definition v_fs_45 : bool := Eval vm_compute in HSM.warm_ss fs_45.
Definition lg_45 := HSM.cl_log fs_45.
Definition v_lg_45 : bool := Eval vm_compute in HSM.warm_list lg_45.
Definition sx_45 := HSM.cl_stx bc_45 lg_45.
Definition v_sx_45 : bool := Eval vm_compute in HSM.warm_pair sx_45.
Definition sc_45 := HSM.cl_scan bc_45 fs_45 sx_45.
Definition v_sc_45 : bool := Eval vm_compute in HSM.warm_pair sc_45.
Definition sp_45 := HSM.cl_sp bc_45 sx_45.
Definition v_sp_45 : bool := Eval vm_compute in HSM.warm_list sp_45.
Definition gl_45 := HSM.cl_gl sx_45 sc_45.
Definition en_45_0 := HSM.cl_en_part bc_45 fs_45 sx_45 gl_45 sc_45 0 4.
Definition v_en_45_0 : bool := Eval vm_compute in HSM.warm_list en_45_0.
Definition en_45_1 := HSM.cl_en_part bc_45 fs_45 sx_45 gl_45 sc_45 1 4.
Definition v_en_45_1 : bool := Eval vm_compute in HSM.warm_list en_45_1.
Definition en_45_2 := HSM.cl_en_part bc_45 fs_45 sx_45 gl_45 sc_45 2 4.
Definition v_en_45_2 : bool := Eval vm_compute in HSM.warm_list en_45_2.
Definition en_45_3 := HSM.cl_en_part bc_45 fs_45 sx_45 gl_45 sc_45 3 4.
Definition v_en_45_3 : bool := Eval vm_compute in HSM.warm_list en_45_3.
Definition en_45 := HSM.cl_cat [en_45_0; en_45_1; en_45_2; en_45_3].
Definition v_en_45 : bool := Eval vm_compute in HSM.warm_list en_45.
Definition kn_45 := HSM.cl_kn fs_45 lg_45 sp_45 en_45.
Definition v_kn_45 : bool := Eval vm_compute in HSM.warm_list kn_45.
Definition st_45 : acs := HSM.cl_mk 207 st_44 fs_45 kn_45.
Definition v_st_45 : bool := Eval vm_compute in HSM.warm_acs st_45.
Definition q_45 : plan := HSM.rest 1 q_44.
Definition F_45 : nat := 2954.
Definition st_46 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2954 None st_45 (HSM.cutl HSM.HZ 1 q_45)) st_45.
Definition v_st_46 : bool := Eval vm_compute in HSM.warm_acs st_46.
Definition q_46 : plan := HSM.rest 1 q_45.
Definition F_46 : nat := 2953.
Definition st_47 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2953 None st_46 (HSM.cutl HSM.HZ 1 q_46)) st_46.
Definition v_st_47 : bool := Eval vm_compute in HSM.warm_acs st_47.
Definition q_47 : plan := HSM.rest 1 q_46.
Definition F_47 : nat := 2952.
Definition st_48 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2952 None st_47 (HSM.cutl HSM.HZ 1 q_47)) st_47.
Definition v_st_48 : bool := Eval vm_compute in HSM.warm_acs st_48.
Definition q_48 : plan := HSM.rest 1 q_47.
Definition F_48 : nat := 2951.
Definition bc_49 := StartupHSRunCut.RCUT.rcut_bc st_48.
Definition kx_49 := StartupHSRunCut.RCUT.rcut_kx st_48.
Definition l_49_0 := StartupHSRunCut.RCUT.rcut_start st_48.
Definition v_l_49_0 : bool := Eval vm_compute in wl l_49_0.
Definition l_49_1 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_49 kx_49 HST.ITBv 0 (HSM.pstops q_48 ++ STOPS BOTH) 150 l_49_0.
Definition v_l_49_1 : bool := Eval vm_compute in wl l_49_1.
Definition l_49_2 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_49 kx_49 HST.ITBv 0 (HSM.pstops q_48 ++ STOPS BOTH) 150 l_49_1.
Definition v_l_49_2 : bool := Eval vm_compute in wl l_49_2.
Definition l_49_3 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_49 kx_49 HST.ITBv 0 (HSM.pstops q_48 ++ STOPS BOTH) 150 l_49_2.
Definition v_l_49_3 : bool := Eval vm_compute in wl l_49_3.
Definition l_49_4 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_49 kx_49 HST.ITBv 0 (HSM.pstops q_48 ++ STOPS BOTH) 150 l_49_3.
Definition v_l_49_4 : bool := Eval vm_compute in wl l_49_4.
Definition fs_49 := StartupHSRunCut.RCUT.rcut_fin SEGS bc_49 kx_49 HST.ITBv 0 (HSM.pstops q_48 ++ STOPS BOTH) (HSM.BFUEL - (4 * 150)) l_49_4.
Definition v_fs_49 : bool := Eval vm_compute in HSM.warm_ss fs_49.
Definition lg_49 := HSM.cl_log fs_49.
Definition v_lg_49 : bool := Eval vm_compute in HSM.warm_list lg_49.
Definition sx_49 := HSM.cl_stx bc_49 lg_49.
Definition v_sx_49 : bool := Eval vm_compute in HSM.warm_pair sx_49.
Definition sc_49 := HSM.cl_scan bc_49 fs_49 sx_49.
Definition v_sc_49 : bool := Eval vm_compute in HSM.warm_pair sc_49.
Definition sp_49 := HSM.cl_sp bc_49 sx_49.
Definition v_sp_49 : bool := Eval vm_compute in HSM.warm_list sp_49.
Definition gl_49 := HSM.cl_gl sx_49 sc_49.
Definition en_49_0 := HSM.cl_en_part bc_49 fs_49 sx_49 gl_49 sc_49 0 4.
Definition v_en_49_0 : bool := Eval vm_compute in HSM.warm_list en_49_0.
Definition en_49_1 := HSM.cl_en_part bc_49 fs_49 sx_49 gl_49 sc_49 1 4.
Definition v_en_49_1 : bool := Eval vm_compute in HSM.warm_list en_49_1.
Definition en_49_2 := HSM.cl_en_part bc_49 fs_49 sx_49 gl_49 sc_49 2 4.
Definition v_en_49_2 : bool := Eval vm_compute in HSM.warm_list en_49_2.
Definition en_49_3 := HSM.cl_en_part bc_49 fs_49 sx_49 gl_49 sc_49 3 4.
Definition v_en_49_3 : bool := Eval vm_compute in HSM.warm_list en_49_3.
Definition en_49 := HSM.cl_cat [en_49_0; en_49_1; en_49_2; en_49_3].
Definition v_en_49 : bool := Eval vm_compute in HSM.warm_list en_49.
Definition kn_49 := HSM.cl_kn fs_49 lg_49 sp_49 en_49.
Definition v_kn_49 : bool := Eval vm_compute in HSM.warm_list kn_49.
Definition st_49 : acs := HSM.cl_mk 207 st_48 fs_49 kn_49.
Definition v_st_49 : bool := Eval vm_compute in HSM.warm_acs st_49.
Definition q_49 : plan := HSM.rest 1 q_48.
Definition F_49 : nat := 2950.
Definition st_50 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2950 None st_49 (HSM.cutl HSM.HZ 1 q_49)) st_49.
Definition v_st_50 : bool := Eval vm_compute in HSM.warm_acs st_50.
Definition q_50 : plan := HSM.rest 1 q_49.
Definition F_50 : nat := 2949.
Definition st_51 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2949 None st_50 (HSM.cutl HSM.HZ 1 q_50)) st_50.
Definition v_st_51 : bool := Eval vm_compute in HSM.warm_acs st_51.
Definition q_51 : plan := HSM.rest 1 q_50.
Definition F_51 : nat := 2948.
Definition st_52 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2948 None st_51 (HSM.cutl HSM.HZ 1 q_51)) st_51.
Definition v_st_52 : bool := Eval vm_compute in HSM.warm_acs st_52.
Definition q_52 : plan := HSM.rest 1 q_51.
Definition F_52 : nat := 2947.
Definition st_53 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2947 None st_52 (HSM.cutl HSM.HZ 1 q_52)) st_52.
Definition v_st_53 : bool := Eval vm_compute in HSM.warm_acs st_53.
Definition q_53 : plan := HSM.rest 1 q_52.
Definition F_53 : nat := 2946.
Definition st_54 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2946 None st_53 (HSM.cutl HSM.HZ 1 q_53)) st_53.
Definition v_st_54 : bool := Eval vm_compute in HSM.warm_acs st_54.
Definition q_54 : plan := HSM.rest 1 q_53.
Definition F_54 : nat := 2945.
Definition st_55 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2945 None st_54 (HSM.cutl HSM.HZ 1 q_54)) st_54.
Definition v_st_55 : bool := Eval vm_compute in HSM.warm_acs st_55.
Definition q_55 : plan := HSM.rest 1 q_54.
Definition F_55 : nat := 2944.
Definition st_56 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2944 None st_55 (HSM.cutl HSM.HZ 1 q_55)) st_55.
Definition v_st_56 : bool := Eval vm_compute in HSM.warm_acs st_56.
Definition q_56 : plan := HSM.rest 1 q_55.
Definition F_56 : nat := 2943.
Definition st_57 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2943 None st_56 (HSM.cutl HSM.HZ 1 q_56)) st_56.
Definition v_st_57 : bool := Eval vm_compute in HSM.warm_acs st_57.
Definition q_57 : plan := HSM.rest 1 q_56.
Definition F_57 : nat := 2942.
Definition st_58 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2942 None st_57 (HSM.cutl HSM.HZ 1 q_57)) st_57.
Definition v_st_58 : bool := Eval vm_compute in HSM.warm_acs st_58.
Definition q_58 : plan := HSM.rest 1 q_57.
Definition F_58 : nat := 2941.
Definition st_59 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2941 None st_58 (HSM.cutl HSM.HZ 1 q_58)) st_58.
Definition v_st_59 : bool := Eval vm_compute in HSM.warm_acs st_59.
Definition q_59 : plan := HSM.rest 1 q_58.
Definition F_59 : nat := 2940.
Definition st_60 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2940 None st_59 (HSM.cutl HSM.HZ 1 q_59)) st_59.
Definition v_st_60 : bool := Eval vm_compute in HSM.warm_acs st_60.
Definition q_60 : plan := HSM.rest 1 q_59.
Definition F_60 : nat := 2939.
Definition st_61 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2939 None st_60 (HSM.cutl HSM.HZ 1 q_60)) st_60.
Definition v_st_61 : bool := Eval vm_compute in HSM.warm_acs st_61.
Definition q_61 : plan := HSM.rest 1 q_60.
Definition F_61 : nat := 2938.
Definition st_62 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2938 None st_61 (HSM.cutl HSM.HZ 1 q_61)) st_61.
Definition v_st_62 : bool := Eval vm_compute in HSM.warm_acs st_62.
Definition q_62 : plan := HSM.rest 1 q_61.
Definition F_62 : nat := 2937.
Definition st_63 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2937 None st_62 (HSM.cutl HSM.HZ 1 q_62)) st_62.
Definition v_st_63 : bool := Eval vm_compute in HSM.warm_acs st_63.
Definition q_63 : plan := HSM.rest 1 q_62.
Definition F_63 : nat := 2936.
Definition st_64 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2936 None st_63 (HSM.cutl HSM.HZ 1 q_63)) st_63.
Definition v_st_64 : bool := Eval vm_compute in HSM.warm_acs st_64.
Definition q_64 : plan := HSM.rest 1 q_63.
Definition F_64 : nat := 2935.
Definition st_65 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2935 None st_64 (HSM.cutl HSM.HZ 1 q_64)) st_64.
Definition v_st_65 : bool := Eval vm_compute in HSM.warm_acs st_65.
Definition q_65 : plan := HSM.rest 1 q_64.
Definition F_65 : nat := 2934.
Definition st_66 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2971 None sc2_1 (HSM.cutl HSM.HZ 1 qb_1)) sc2_1.
Definition v_st_66 : bool := Eval vm_compute in HSM.warm_acs st_66.
Definition q_66 : plan := HSM.rest 1 qb_1.
Definition F_66 : nat := 2970.
Definition st_67 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2970 None st_66 (HSM.cutl HSM.HZ 1 q_66)) st_66.
Definition v_st_67 : bool := Eval vm_compute in HSM.warm_acs st_67.
Definition q_67 : plan := HSM.rest 1 q_66.
Definition F_67 : nat := 2969.
Definition st_68 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2969 None st_67 (HSM.cutl HSM.HZ 1 q_67)) st_67.
Definition v_st_68 : bool := Eval vm_compute in HSM.warm_acs st_68.
Definition q_68 : plan := HSM.rest 1 q_67.
Definition F_68 : nat := 2968.
Definition st_69 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2968 None st_68 (HSM.cutl HSM.HZ 1 q_68)) st_68.
Definition v_st_69 : bool := Eval vm_compute in HSM.warm_acs st_69.
Definition q_69 : plan := HSM.rest 1 q_68.
Definition F_69 : nat := 2967.
Definition st_70 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2967 None st_69 (HSM.cutl HSM.HZ 1 q_69)) st_69.
Definition v_st_70 : bool := Eval vm_compute in HSM.warm_acs st_70.
Definition q_70 : plan := HSM.rest 1 q_69.
Definition F_70 : nat := 2966.
Definition st_71 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2966 None st_70 (HSM.cutl HSM.HZ 1 q_70)) st_70.
Definition v_st_71 : bool := Eval vm_compute in HSM.warm_acs st_71.
Definition q_71 : plan := HSM.rest 1 q_70.
Definition F_71 : nat := 2965.
Definition st_72 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2965 None st_71 (HSM.cutl HSM.HZ 1 q_71)) st_71.
Definition v_st_72 : bool := Eval vm_compute in HSM.warm_acs st_72.
Definition q_72 : plan := HSM.rest 1 q_71.
Definition F_72 : nat := 2964.
Definition st_73 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2964 None st_72 (HSM.cutl HSM.HZ 1 q_72)) st_72.
Definition v_st_73 : bool := Eval vm_compute in HSM.warm_acs st_73.
Definition q_73 : plan := HSM.rest 1 q_72.
Definition F_73 : nat := 2963.
Definition st_74 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2963 None st_73 (HSM.cutl HSM.HZ 1 q_73)) st_73.
Definition v_st_74 : bool := Eval vm_compute in HSM.warm_acs st_74.
Definition q_74 : plan := HSM.rest 1 q_73.
Definition F_74 : nat := 2962.
Definition st_75 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2962 None st_74 (HSM.cutl HSM.HZ 1 q_74)) st_74.
Definition v_st_75 : bool := Eval vm_compute in HSM.warm_acs st_75.
Definition q_75 : plan := HSM.rest 1 q_74.
Definition F_75 : nat := 2961.
Definition st_76 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2961 None st_75 (HSM.cutl HSM.HZ 1 q_75)) st_75.
Definition v_st_76 : bool := Eval vm_compute in HSM.warm_acs st_76.
Definition q_76 : plan := HSM.rest 1 q_75.
Definition F_76 : nat := 2960.
Definition st_77 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2960 None st_76 (HSM.cutl HSM.HZ 1 q_76)) st_76.
Definition v_st_77 : bool := Eval vm_compute in HSM.warm_acs st_77.
Definition q_77 : plan := HSM.rest 1 q_76.
Definition F_77 : nat := 2959.
Definition st_78 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2959 None st_77 (HSM.cutl HSM.HZ 1 q_77)) st_77.
Definition v_st_78 : bool := Eval vm_compute in HSM.warm_acs st_78.
Definition q_78 : plan := HSM.rest 1 q_77.
Definition F_78 : nat := 2958.
Definition bc_79 := StartupHSRunCut.RCUT.rcut_bc st_78.
Definition kx_79 := StartupHSRunCut.RCUT.rcut_kx st_78.
Definition l_79_0 := StartupHSRunCut.RCUT.rcut_start st_78.
Definition v_l_79_0 : bool := Eval vm_compute in wl l_79_0.
Definition l_79_1 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_79 kx_79 HST.ITBv 0 (HSM.pstops q_78 ++ STOPS BOTH) 150 l_79_0.
Definition v_l_79_1 : bool := Eval vm_compute in wl l_79_1.
Definition l_79_2 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_79 kx_79 HST.ITBv 0 (HSM.pstops q_78 ++ STOPS BOTH) 150 l_79_1.
Definition v_l_79_2 : bool := Eval vm_compute in wl l_79_2.
Definition l_79_3 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_79 kx_79 HST.ITBv 0 (HSM.pstops q_78 ++ STOPS BOTH) 150 l_79_2.
Definition v_l_79_3 : bool := Eval vm_compute in wl l_79_3.
Definition l_79_4 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_79 kx_79 HST.ITBv 0 (HSM.pstops q_78 ++ STOPS BOTH) 150 l_79_3.
Definition v_l_79_4 : bool := Eval vm_compute in wl l_79_4.
Definition fs_79 := StartupHSRunCut.RCUT.rcut_fin SEGS bc_79 kx_79 HST.ITBv 0 (HSM.pstops q_78 ++ STOPS BOTH) (HSM.BFUEL - (4 * 150)) l_79_4.
Definition v_fs_79 : bool := Eval vm_compute in HSM.warm_ss fs_79.
Definition lg_79 := HSM.cl_log fs_79.
Definition v_lg_79 : bool := Eval vm_compute in HSM.warm_list lg_79.
Definition sx_79 := HSM.cl_stx bc_79 lg_79.
Definition v_sx_79 : bool := Eval vm_compute in HSM.warm_pair sx_79.
Definition sc_79 := HSM.cl_scan bc_79 fs_79 sx_79.
Definition v_sc_79 : bool := Eval vm_compute in HSM.warm_pair sc_79.
Definition sp_79 := HSM.cl_sp bc_79 sx_79.
Definition v_sp_79 : bool := Eval vm_compute in HSM.warm_list sp_79.
Definition gl_79 := HSM.cl_gl sx_79 sc_79.
Definition en_79_0 := HSM.cl_en_part bc_79 fs_79 sx_79 gl_79 sc_79 0 4.
Definition v_en_79_0 : bool := Eval vm_compute in HSM.warm_list en_79_0.
Definition en_79_1 := HSM.cl_en_part bc_79 fs_79 sx_79 gl_79 sc_79 1 4.
Definition v_en_79_1 : bool := Eval vm_compute in HSM.warm_list en_79_1.
Definition en_79_2 := HSM.cl_en_part bc_79 fs_79 sx_79 gl_79 sc_79 2 4.
Definition v_en_79_2 : bool := Eval vm_compute in HSM.warm_list en_79_2.
Definition en_79_3 := HSM.cl_en_part bc_79 fs_79 sx_79 gl_79 sc_79 3 4.
Definition v_en_79_3 : bool := Eval vm_compute in HSM.warm_list en_79_3.
Definition en_79 := HSM.cl_cat [en_79_0; en_79_1; en_79_2; en_79_3].
Definition v_en_79 : bool := Eval vm_compute in HSM.warm_list en_79.
Definition kn_79 := HSM.cl_kn fs_79 lg_79 sp_79 en_79.
Definition v_kn_79 : bool := Eval vm_compute in HSM.warm_list kn_79.
Definition st_79 : acs := HSM.cl_mk 207 st_78 fs_79 kn_79.
Definition v_st_79 : bool := Eval vm_compute in HSM.warm_acs st_79.
Definition q_79 : plan := HSM.rest 1 q_78.
Definition F_79 : nat := 2957.
Definition st_80 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2957 None st_79 (HSM.cutl HSM.HZ 1 q_79)) st_79.
Definition v_st_80 : bool := Eval vm_compute in HSM.warm_acs st_80.
Definition q_80 : plan := HSM.rest 1 q_79.
Definition F_80 : nat := 2956.
Definition st_81 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2956 None st_80 (HSM.cutl HSM.HZ 1 q_80)) st_80.
Definition v_st_81 : bool := Eval vm_compute in HSM.warm_acs st_81.
Definition q_81 : plan := HSM.rest 1 q_80.
Definition F_81 : nat := 2955.
Definition st_82 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2955 None st_81 (HSM.cutl HSM.HZ 1 q_81)) st_81.
Definition v_st_82 : bool := Eval vm_compute in HSM.warm_acs st_82.
Definition q_82 : plan := HSM.rest 1 q_81.
Definition F_82 : nat := 2954.
Definition bc_83 := StartupHSRunCut.RCUT.rcut_bc st_82.
Definition kx_83 := StartupHSRunCut.RCUT.rcut_kx st_82.
Definition l_83_0 := StartupHSRunCut.RCUT.rcut_start st_82.
Definition v_l_83_0 : bool := Eval vm_compute in wl l_83_0.
Definition l_83_1 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_83 kx_83 HST.ITBv 0 (HSM.pstops q_82 ++ STOPS BOTH) 25 l_83_0.
Definition v_l_83_1 : bool := Eval vm_compute in wl l_83_1.
Definition l_83_2 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_83 kx_83 HST.ITBv 0 (HSM.pstops q_82 ++ STOPS BOTH) 25 l_83_1.
Definition v_l_83_2 : bool := Eval vm_compute in wl l_83_2.
Definition l_83_3 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_83 kx_83 HST.ITBv 0 (HSM.pstops q_82 ++ STOPS BOTH) 25 l_83_2.
Definition v_l_83_3 : bool := Eval vm_compute in wl l_83_3.
Definition l_83_4 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_83 kx_83 HST.ITBv 0 (HSM.pstops q_82 ++ STOPS BOTH) 25 l_83_3.
Definition v_l_83_4 : bool := Eval vm_compute in wl l_83_4.
Definition l_83_5 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_83 kx_83 HST.ITBv 0 (HSM.pstops q_82 ++ STOPS BOTH) 25 l_83_4.
Definition v_l_83_5 : bool := Eval vm_compute in wl l_83_5.
Definition l_83_6 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_83 kx_83 HST.ITBv 0 (HSM.pstops q_82 ++ STOPS BOTH) 25 l_83_5.
Definition v_l_83_6 : bool := Eval vm_compute in wl l_83_6.
Definition l_83_7 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_83 kx_83 HST.ITBv 0 (HSM.pstops q_82 ++ STOPS BOTH) 25 l_83_6.
Definition v_l_83_7 : bool := Eval vm_compute in wl l_83_7.
Definition l_83_8 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_83 kx_83 HST.ITBv 0 (HSM.pstops q_82 ++ STOPS BOTH) 25 l_83_7.
Definition v_l_83_8 : bool := Eval vm_compute in wl l_83_8.
Definition l_83_9 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_83 kx_83 HST.ITBv 0 (HSM.pstops q_82 ++ STOPS BOTH) 25 l_83_8.
Definition v_l_83_9 : bool := Eval vm_compute in wl l_83_9.
Definition l_83_10 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_83 kx_83 HST.ITBv 0 (HSM.pstops q_82 ++ STOPS BOTH) 25 l_83_9.
Definition v_l_83_10 : bool := Eval vm_compute in wl l_83_10.
Definition l_83_11 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_83 kx_83 HST.ITBv 0 (HSM.pstops q_82 ++ STOPS BOTH) 25 l_83_10.
Definition v_l_83_11 : bool := Eval vm_compute in wl l_83_11.
Definition l_83_12 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_83 kx_83 HST.ITBv 0 (HSM.pstops q_82 ++ STOPS BOTH) 25 l_83_11.
Definition v_l_83_12 : bool := Eval vm_compute in wl l_83_12.
Definition l_83_13 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_83 kx_83 HST.ITBv 0 (HSM.pstops q_82 ++ STOPS BOTH) 25 l_83_12.
Definition v_l_83_13 : bool := Eval vm_compute in wl l_83_13.
Definition l_83_14 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_83 kx_83 HST.ITBv 0 (HSM.pstops q_82 ++ STOPS BOTH) 25 l_83_13.
Definition v_l_83_14 : bool := Eval vm_compute in wl l_83_14.
Definition l_83_15 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_83 kx_83 HST.ITBv 0 (HSM.pstops q_82 ++ STOPS BOTH) 25 l_83_14.
Definition v_l_83_15 : bool := Eval vm_compute in wl l_83_15.
Definition l_83_16 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_83 kx_83 HST.ITBv 0 (HSM.pstops q_82 ++ STOPS BOTH) 25 l_83_15.
Definition v_l_83_16 : bool := Eval vm_compute in wl l_83_16.
Definition l_83_17 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_83 kx_83 HST.ITBv 0 (HSM.pstops q_82 ++ STOPS BOTH) 25 l_83_16.
Definition v_l_83_17 : bool := Eval vm_compute in wl l_83_17.
Definition l_83_18 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_83 kx_83 HST.ITBv 0 (HSM.pstops q_82 ++ STOPS BOTH) 25 l_83_17.
Definition v_l_83_18 : bool := Eval vm_compute in wl l_83_18.
Definition l_83_19 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_83 kx_83 HST.ITBv 0 (HSM.pstops q_82 ++ STOPS BOTH) 25 l_83_18.
Definition v_l_83_19 : bool := Eval vm_compute in wl l_83_19.
Definition l_83_20 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_83 kx_83 HST.ITBv 0 (HSM.pstops q_82 ++ STOPS BOTH) 25 l_83_19.
Definition v_l_83_20 : bool := Eval vm_compute in wl l_83_20.
Definition l_83_21 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_83 kx_83 HST.ITBv 0 (HSM.pstops q_82 ++ STOPS BOTH) 25 l_83_20.
Definition v_l_83_21 : bool := Eval vm_compute in wl l_83_21.
Definition l_83_22 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_83 kx_83 HST.ITBv 0 (HSM.pstops q_82 ++ STOPS BOTH) 25 l_83_21.
Definition v_l_83_22 : bool := Eval vm_compute in wl l_83_22.
Definition l_83_23 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_83 kx_83 HST.ITBv 0 (HSM.pstops q_82 ++ STOPS BOTH) 25 l_83_22.
Definition v_l_83_23 : bool := Eval vm_compute in wl l_83_23.
Definition l_83_24 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_83 kx_83 HST.ITBv 0 (HSM.pstops q_82 ++ STOPS BOTH) 25 l_83_23.
Definition v_l_83_24 : bool := Eval vm_compute in wl l_83_24.
Definition fs_83 := StartupHSRunCut.RCUT.rcut_fin SEGS bc_83 kx_83 HST.ITBv 0 (HSM.pstops q_82 ++ STOPS BOTH) (HSM.BFUEL - (24 * 25)) l_83_24.
Definition v_fs_83 : bool := Eval vm_compute in HSM.warm_ss fs_83.
Definition lg_83 := HSM.cl_log fs_83.
Definition v_lg_83 : bool := Eval vm_compute in HSM.warm_list lg_83.
Definition sx_83 := HSM.cl_stx bc_83 lg_83.
Definition v_sx_83 : bool := Eval vm_compute in HSM.warm_pair sx_83.
Definition sc_83 := HSM.cl_scan bc_83 fs_83 sx_83.
Definition v_sc_83 : bool := Eval vm_compute in HSM.warm_pair sc_83.
Definition sp_83 := HSM.cl_sp bc_83 sx_83.
Definition v_sp_83 : bool := Eval vm_compute in HSM.warm_list sp_83.
Definition gl_83 := HSM.cl_gl sx_83 sc_83.
Definition en_83_0 := HSM.cl_en_part bc_83 fs_83 sx_83 gl_83 sc_83 0 4.
Definition v_en_83_0 : bool := Eval vm_compute in HSM.warm_list en_83_0.
Definition en_83_1 := HSM.cl_en_part bc_83 fs_83 sx_83 gl_83 sc_83 1 4.
Definition v_en_83_1 : bool := Eval vm_compute in HSM.warm_list en_83_1.
Definition en_83_2 := HSM.cl_en_part bc_83 fs_83 sx_83 gl_83 sc_83 2 4.
Definition v_en_83_2 : bool := Eval vm_compute in HSM.warm_list en_83_2.
Definition en_83_3 := HSM.cl_en_part bc_83 fs_83 sx_83 gl_83 sc_83 3 4.
Definition v_en_83_3 : bool := Eval vm_compute in HSM.warm_list en_83_3.
Definition en_83 := HSM.cl_cat [en_83_0; en_83_1; en_83_2; en_83_3].
Definition v_en_83 : bool := Eval vm_compute in HSM.warm_list en_83.
Definition kn_83 := HSM.cl_kn fs_83 lg_83 sp_83 en_83.
Definition v_kn_83 : bool := Eval vm_compute in HSM.warm_list kn_83.
Definition st_83 : acs := HSM.cl_mk 207 st_82 fs_83 kn_83.
Definition v_st_83 : bool := Eval vm_compute in HSM.warm_acs st_83.
Definition q_83 : plan := HSM.rest 1 q_82.
Definition F_83 : nat := 2953.
Definition st_84 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2953 None st_83 (HSM.cutl HSM.HZ 1 q_83)) st_83.
Definition v_st_84 : bool := Eval vm_compute in HSM.warm_acs st_84.
Definition q_84 : plan := HSM.rest 1 q_83.
Definition F_84 : nat := 2952.
Definition st_85 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2952 None st_84 (HSM.cutl HSM.HZ 1 q_84)) st_84.
Definition v_st_85 : bool := Eval vm_compute in HSM.warm_acs st_85.
Definition q_85 : plan := HSM.rest 1 q_84.
Definition F_85 : nat := 2951.
Definition st_86 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2951 None st_85 (HSM.cutl HSM.HZ 1 q_85)) st_85.
Definition v_st_86 : bool := Eval vm_compute in HSM.warm_acs st_86.
Definition q_86 : plan := HSM.rest 1 q_85.
Definition F_86 : nat := 2950.
Definition bc_87 := StartupHSRunCut.RCUT.rcut_bc st_86.
Definition kx_87 := StartupHSRunCut.RCUT.rcut_kx st_86.
Definition l_87_0 := StartupHSRunCut.RCUT.rcut_start st_86.
Definition v_l_87_0 : bool := Eval vm_compute in wl l_87_0.
Definition l_87_1 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_87 kx_87 HST.ITBv 0 (HSM.pstops q_86 ++ STOPS BOTH) 150 l_87_0.
Definition v_l_87_1 : bool := Eval vm_compute in wl l_87_1.
Definition l_87_2 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_87 kx_87 HST.ITBv 0 (HSM.pstops q_86 ++ STOPS BOTH) 150 l_87_1.
Definition v_l_87_2 : bool := Eval vm_compute in wl l_87_2.
Definition l_87_3 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_87 kx_87 HST.ITBv 0 (HSM.pstops q_86 ++ STOPS BOTH) 150 l_87_2.
Definition v_l_87_3 : bool := Eval vm_compute in wl l_87_3.
Definition l_87_4 := StartupHSRunCut.RCUT.rcut_steps SEGS bc_87 kx_87 HST.ITBv 0 (HSM.pstops q_86 ++ STOPS BOTH) 150 l_87_3.
Definition v_l_87_4 : bool := Eval vm_compute in wl l_87_4.
Definition fs_87 := StartupHSRunCut.RCUT.rcut_fin SEGS bc_87 kx_87 HST.ITBv 0 (HSM.pstops q_86 ++ STOPS BOTH) (HSM.BFUEL - (4 * 150)) l_87_4.
Definition v_fs_87 : bool := Eval vm_compute in HSM.warm_ss fs_87.
Definition lg_87 := HSM.cl_log fs_87.
Definition v_lg_87 : bool := Eval vm_compute in HSM.warm_list lg_87.
Definition sx_87 := HSM.cl_stx bc_87 lg_87.
Definition v_sx_87 : bool := Eval vm_compute in HSM.warm_pair sx_87.
Definition sc_87 := HSM.cl_scan bc_87 fs_87 sx_87.
Definition v_sc_87 : bool := Eval vm_compute in HSM.warm_pair sc_87.
Definition sp_87 := HSM.cl_sp bc_87 sx_87.
Definition v_sp_87 : bool := Eval vm_compute in HSM.warm_list sp_87.
Definition gl_87 := HSM.cl_gl sx_87 sc_87.
Definition en_87_0 := HSM.cl_en_part bc_87 fs_87 sx_87 gl_87 sc_87 0 4.
Definition v_en_87_0 : bool := Eval vm_compute in HSM.warm_list en_87_0.
Definition en_87_1 := HSM.cl_en_part bc_87 fs_87 sx_87 gl_87 sc_87 1 4.
Definition v_en_87_1 : bool := Eval vm_compute in HSM.warm_list en_87_1.
Definition en_87_2 := HSM.cl_en_part bc_87 fs_87 sx_87 gl_87 sc_87 2 4.
Definition v_en_87_2 : bool := Eval vm_compute in HSM.warm_list en_87_2.
Definition en_87_3 := HSM.cl_en_part bc_87 fs_87 sx_87 gl_87 sc_87 3 4.
Definition v_en_87_3 : bool := Eval vm_compute in HSM.warm_list en_87_3.
Definition en_87 := HSM.cl_cat [en_87_0; en_87_1; en_87_2; en_87_3].
Definition v_en_87 : bool := Eval vm_compute in HSM.warm_list en_87.
Definition kn_87 := HSM.cl_kn fs_87 lg_87 sp_87 en_87.
Definition v_kn_87 : bool := Eval vm_compute in HSM.warm_list kn_87.
Definition st_87 : acs := HSM.cl_mk 207 st_86 fs_87 kn_87.
Definition v_st_87 : bool := Eval vm_compute in HSM.warm_acs st_87.
Definition q_87 : plan := HSM.rest 1 q_86.
Definition F_87 : nat := 2949.
Definition st_88 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2949 None st_87 (HSM.cutl HSM.HZ 1 q_87)) st_87.
Definition v_st_88 : bool := Eval vm_compute in HSM.warm_acs st_88.
Definition q_88 : plan := HSM.rest 1 q_87.
Definition F_88 : nat := 2948.
Definition st_89 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2948 None st_88 (HSM.cutl HSM.HZ 1 q_88)) st_88.
Definition v_st_89 : bool := Eval vm_compute in HSM.warm_acs st_89.
Definition q_89 : plan := HSM.rest 1 q_88.
Definition F_89 : nat := 2947.
Definition st_90 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2947 None st_89 (HSM.cutl HSM.HZ 1 q_89)) st_89.
Definition v_st_90 : bool := Eval vm_compute in HSM.warm_acs st_90.
Definition q_90 : plan := HSM.rest 1 q_89.
Definition F_90 : nat := 2946.
Definition st_91 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2946 None st_90 (HSM.cutl HSM.HZ 1 q_90)) st_90.
Definition v_st_91 : bool := Eval vm_compute in HSM.warm_acs st_91.
Definition q_91 : plan := HSM.rest 1 q_90.
Definition F_91 : nat := 2945.
Definition st_92 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2945 None st_91 (HSM.cutl HSM.HZ 1 q_91)) st_91.
Definition v_st_92 : bool := Eval vm_compute in HSM.warm_acs st_92.
Definition q_92 : plan := HSM.rest 1 q_91.
Definition F_92 : nat := 2944.
Definition st_93 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2944 None st_92 (HSM.cutl HSM.HZ 1 q_92)) st_92.
Definition v_st_93 : bool := Eval vm_compute in HSM.warm_acs st_93.
Definition q_93 : plan := HSM.rest 1 q_92.
Definition F_93 : nat := 2943.
Definition st_94 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2943 None st_93 (HSM.cutl HSM.HZ 1 q_93)) st_93.
Definition v_st_94 : bool := Eval vm_compute in HSM.warm_acs st_94.
Definition q_94 : plan := HSM.rest 1 q_93.
Definition F_94 : nat := 2942.
Definition st_95 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2942 None st_94 (HSM.cutl HSM.HZ 1 q_94)) st_94.
Definition v_st_95 : bool := Eval vm_compute in HSM.warm_acs st_95.
Definition q_95 : plan := HSM.rest 1 q_94.
Definition F_95 : nat := 2941.
Definition st_96 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2941 None st_95 (HSM.cutl HSM.HZ 1 q_95)) st_95.
Definition v_st_96 : bool := Eval vm_compute in HSM.warm_acs st_96.
Definition q_96 : plan := HSM.rest 1 q_95.
Definition F_96 : nat := 2940.
Definition st_97 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2940 None st_96 (HSM.cutl HSM.HZ 1 q_96)) st_96.
Definition v_st_97 : bool := Eval vm_compute in HSM.warm_acs st_97.
Definition q_97 : plan := HSM.rest 1 q_96.
Definition F_97 : nat := 2939.
Definition st_98 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2939 None st_97 (HSM.cutl HSM.HZ 1 q_97)) st_97.
Definition v_st_98 : bool := Eval vm_compute in HSM.warm_acs st_98.
Definition q_98 : plan := HSM.rest 1 q_97.
Definition F_98 : nat := 2938.
Definition st_99 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2938 None st_98 (HSM.cutl HSM.HZ 1 q_98)) st_98.
Definition v_st_99 : bool := Eval vm_compute in HSM.warm_acs st_99.
Definition q_99 : plan := HSM.rest 1 q_98.
Definition F_99 : nat := 2937.
Definition st_100 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2937 None st_99 (HSM.cutl HSM.HZ 1 q_99)) st_99.
Definition v_st_100 : bool := Eval vm_compute in HSM.warm_acs st_100.
Definition q_100 : plan := HSM.rest 1 q_99.
Definition F_100 : nat := 2936.
Definition st_101 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2936 None st_100 (HSM.cutl HSM.HZ 1 q_100)) st_100.
Definition v_st_101 : bool := Eval vm_compute in HSM.warm_acs st_101.
Definition q_101 : plan := HSM.rest 1 q_100.
Definition F_101 : nat := 2935.
Definition st_102 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2935 None st_101 (HSM.cutl HSM.HZ 1 q_101)) st_101.
Definition v_st_102 : bool := Eval vm_compute in HSM.warm_acs st_102.
Definition q_102 : plan := HSM.rest 1 q_101.
Definition F_102 : nat := 2934.
Definition st_103 : acs := 
  HSM.hole_st (check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2934 None st_102 (HSM.cutl HSM.HZ 1 q_102)) st_102.
Definition v_st_103 : bool := Eval vm_compute in HSM.warm_acs st_103.
Definition q_103 : plan := HSM.rest 1 q_102.
Definition F_103 : nat := 2933.

(* settle round 0 *)
Definition Rl_0_0 : cres := check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2934 None st_65 q_65.
Definition v_Rl_0_0 : bool := Eval vm_compute in HSM.warm_cres Rl_0_0.
Definition Rl_1_0 : cres := check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_0) 0 HSM.BFUEL 2933 None st_103 q_103.
Definition v_Rl_1_0 : bool := Eval vm_compute in HSM.warm_cres Rl_1_0.
Definition R_0 : cres := (HSM.comb_eq q_28 st_28 Rl_0_0 Rl_1_0).
Definition v_R_0 : bool := Eval vm_compute in HSM.warm_cres R_0.
Definition m_1 : list (nat * acs) := HSM.upd_with (hs_upd m_0) R_0 m_0.
Definition v_m_1 : bool := Eval vm_compute in HSM.warm_list m_1.

(* settle round 1 *)
Definition Rl_0_1 : cres := check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_1) 0 HSM.BFUEL 2934 None st_65 q_65.
Definition v_Rl_0_1 : bool := Eval vm_compute in HSM.warm_cres Rl_0_1.
Definition Rl_1_1 : cres := check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_1) 0 HSM.BFUEL 2933 None st_103 q_103.
Definition v_Rl_1_1 : bool := Eval vm_compute in HSM.warm_cres Rl_1_1.
Definition R_1 : cres := (HSM.comb_eq q_28 st_28 Rl_0_1 Rl_1_1).
Definition v_R_1 : bool := Eval vm_compute in HSM.warm_cres R_1.
Definition m_2 : list (nat * acs) := HSM.upd_with (hs_upd m_1) R_1 m_1.
Definition v_m_2 : bool := Eval vm_compute in HSM.warm_list m_2.

(* settle round 2 *)
Definition Rl_0_2 : cres := check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_2) 0 HSM.BFUEL 2934 None st_65 q_65.
Definition v_Rl_0_2 : bool := Eval vm_compute in HSM.warm_cres Rl_0_2.
Definition Rl_1_2 : cres := check SEGS HST.ITBv BOTH 207 LIM (XNSc 207) XE XB (hs_get m_2) 0 HSM.BFUEL 2933 None st_103 q_103.
Definition v_Rl_1_2 : bool := Eval vm_compute in HSM.warm_cres Rl_1_2.
Definition R_2 : cres := (HSM.comb_eq q_28 st_28 Rl_0_2 Rl_1_2).
Definition v_R_2 : bool := Eval vm_compute in HSM.warm_cres R_2.
Definition m_3 : list (nat * acs) := HSM.upd_with (hs_upd m_2) R_2 m_2.
Definition v_m_3 : bool := Eval vm_compute in HSM.warm_list m_3.
Definition fin : list (nat * acs) := Eval vm_compute in m_3.
