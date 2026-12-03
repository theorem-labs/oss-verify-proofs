(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import AsanPlanCore AsanPlan StartupPlanAsan StartupHSAsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import StartupPlan2Asan StartupHS2Asan AsanRelayout AsanHoleStates.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import StartupHSMach StartupHSTabs StartupHSRunCut.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import StartupHSTab2_1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require StartupHSAsanDt1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import StartupHSMmap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require StartupHSAsan2t1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require StartupHSAsan2t1b.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require StartupHSAsan2t1c.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require StartupHSAsan2t2a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require StartupHSAsan2t2b.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require StartupHSAsan2t2.
Import ListNotations. Import AX2. Import APC. Import AP. Import AHS.
Open Scope Z_scope.
 
Definition w_1 : bool := Eval vm_compute in HSM.warm HST2.T2_0_0.
Definition w_2 : bool := Eval vm_compute in HSM.warm HST2.T2_0_1.
Definition w_3 : bool := Eval vm_compute in HSM.warm HST2.T2_0_2.
Definition w_4 : bool := Eval vm_compute in HSM.warm HST2.T2_0_3.
Definition w_5 : bool := Eval vm_compute in HSM.warm HST2.T2_0_4.
Definition w_6 : bool := Eval vm_compute in HSM.warm HST2.T2_0_5.
Definition w_7 : bool := Eval vm_compute in HSM.warm HST2.T2_0_6.
Definition w_8 : bool := Eval vm_compute in HSM.warm HST2.T2_0_7.
Definition w_9 : bool := Eval vm_compute in HSM.warm HST2.T2_0_8.
Definition w_10 : bool := Eval vm_compute in HSM.warm HST2.T2_0_9.
Definition w_11 : bool := Eval vm_compute in HSM.warm HST2.T2_0_10.
Definition w_12 : bool := Eval vm_compute in HSM.warm HST2.T2_0_11.
Definition w_13 : bool := Eval vm_compute in HSM.warm HST2.T2_0_12.
Definition w_14 : bool := Eval vm_compute in HSM.warm HST2.T2_0_13.
Definition w_15 : bool := Eval vm_compute in HSM.warm HST2.T2_0_14.
Definition w_16 : bool := Eval vm_compute in HSM.warm HST2.T2_0_15.
Definition w_17 : bool := Eval vm_compute in HSM.warm HST2.T2_0_16.
Definition w_18 : bool := Eval vm_compute in HSM.warm HST2.T2_0_17.
Definition w_19 : bool := Eval vm_compute in HSM.warm HST2.T2_0_18.
Definition w_20 : bool := Eval vm_compute in HSM.warm HST2.T2_0_19.
Definition w_21 : bool := Eval vm_compute in HSM.warm HST2.T2_0_20.
Definition w_22 : bool := Eval vm_compute in HSM.warm HST2.T2_0_21.
Definition w_23 : bool := Eval vm_compute in HSM.warm HST2.T2_0_22.
Definition w_24 : bool := Eval vm_compute in HSM.warm HST2.T2_0_23.
Definition w_25 : bool := Eval vm_compute in HSM.warm HST2.T2_0_24.
Definition w_26 : bool := Eval vm_compute in HSM.warm HST2.T2_0_25.
Definition w_27 : bool := Eval vm_compute in HSM.warm HST2.T2_0_26.
Definition w_28 : bool := Eval vm_compute in HSM.warm HST2.T2_0_27.
Definition w_29 : bool := Eval vm_compute in HSM.warm HST2.T2_0_28.
Definition w_30 : bool := Eval vm_compute in HSM.warm HST2.T2_0_29.
Definition w_31 : bool := Eval vm_compute in HSM.warm HST2.T2_0_30.
Definition w_32 : bool := Eval vm_compute in HSM.warm HST2.T2_0_31.
Definition w_33 : bool := Eval vm_compute in HSM.warm HST2.T2_0_32.
Definition w_34 : bool := Eval vm_compute in HSM.warm HST2.T2_0_33.
Definition w_35 : bool := Eval vm_compute in HSM.warm HST2.T2_0_34.
Definition w_36 : bool := Eval vm_compute in HSM.warm HST2.T2_0_35.
Definition w_37 : bool := Eval vm_compute in HSM.warm HST2.T2_0_36.
Definition w_38 : bool := Eval vm_compute in HSM.warm HST2.T2_0_37.
Definition w_39 : bool := Eval vm_compute in HSM.warm HST2.T2_1_0.
Definition w_40 : bool := Eval vm_compute in HSM.warm HST2.T2_1_1.
Definition w_41 : bool := Eval vm_compute in HSM.warm HST2.T2_1_2.
Definition w_42 : bool := Eval vm_compute in HSM.warm HST2.T2_1_3.
Definition w_43 : bool := Eval vm_compute in HSM.warm HST2.T2_1_4.
Definition w_44 : bool := Eval vm_compute in HSM.warm HST2.T2_1_5.
Definition w_45 : bool := Eval vm_compute in HSM.warm HST2.T2_1_6.
Definition w_46 : bool := Eval vm_compute in HSM.warm HST2.IT2v.
 
Definition wl (l : StartupHSRunCut.RCUT.rcl) : bool := match l with StartupHSRunCut.RCUT.RCDone _ => true | StartupHSRunCut.RCUT.RCMore _ _ _ => true end.
Definition st_504 : acs := 
  HSM.hole_st (check SEGS HST2.IT2v ASAN 453 LIM (XNSc 453) XE XB (hs_get StartupHSAsan2t1.m_0) 0 HSM.BFUEL 2496 None StartupHSAsan2t2.st_503_lit (HSM.cutl HSM.HZ 1 StartupHSAsan2t2.q_503)) StartupHSAsan2t2.st_503_lit.
Definition v_st_504 : bool := Eval vm_compute in HSM.warm_acs st_504.
Definition q_504 : plan := HSM.rest 1 StartupHSAsan2t2.q_503.
Definition F_504 : nat := 2495.
Definition st_505 : acs := 
  HSM.hole_st (check SEGS HST2.IT2v ASAN 453 LIM (XNSc 453) XE XB (hs_get StartupHSAsan2t1.m_0) 0 HSM.BFUEL 2495 None st_504 (HSM.cutl HSM.HZ 1 q_504)) st_504.
Definition v_st_505 : bool := Eval vm_compute in HSM.warm_acs st_505.
Definition q_505 : plan := HSM.rest 1 q_504.
Definition F_505 : nat := 2494.
Definition st_506 : acs := 
  HSM.hole_st (check SEGS HST2.IT2v ASAN 453 LIM (XNSc 453) XE XB (hs_get StartupHSAsan2t1.m_0) 0 HSM.BFUEL 2494 None st_505 (HSM.cutl HSM.HZ 1 q_505)) st_505.
Definition v_st_506 : bool := Eval vm_compute in HSM.warm_acs st_506.
Definition q_506 : plan := HSM.rest 1 q_505.
Definition F_506 : nat := 2493.
Definition st_507 : acs := 
  HSM.hole_st (check SEGS HST2.IT2v ASAN 453 LIM (XNSc 453) XE XB (hs_get StartupHSAsan2t1.m_0) 0 HSM.BFUEL 2493 None st_506 (HSM.cutl HSM.HZ 1 q_506)) st_506.
Definition v_st_507 : bool := Eval vm_compute in HSM.warm_acs st_507.
Definition q_507 : plan := HSM.rest 1 q_506.
Definition F_507 : nat := 2492.
Definition st_508 : acs := 
  HSM.hole_st (check SEGS HST2.IT2v ASAN 453 LIM (XNSc 453) XE XB (hs_get StartupHSAsan2t1.m_0) 0 HSM.BFUEL 2492 None st_507 (HSM.cutl HSM.HZ 1 q_507)) st_507.
Definition v_st_508 : bool := Eval vm_compute in HSM.warm_acs st_508.
Definition q_508 : plan := HSM.rest 1 q_507.
Definition F_508 : nat := 2491.
Definition st_509 : acs := 
  HSM.hole_st (check SEGS HST2.IT2v ASAN 453 LIM (XNSc 453) XE XB (hs_get StartupHSAsan2t1.m_0) 0 HSM.BFUEL 2491 None st_508 (HSM.cutl HSM.HZ 1 q_508)) st_508.
Definition v_st_509 : bool := Eval vm_compute in HSM.warm_acs st_509.
Definition q_509 : plan := HSM.rest 1 q_508.
Definition F_509 : nat := 2490.
Definition st_510 : acs := 
  HSM.hole_st (check SEGS HST2.IT2v ASAN 453 LIM (XNSc 453) XE XB (hs_get StartupHSAsan2t1.m_0) 0 HSM.BFUEL 2490 None st_509 (HSM.cutl HSM.HZ 1 q_509)) st_509.
Definition v_st_510 : bool := Eval vm_compute in HSM.warm_acs st_510.
Definition q_510 : plan := HSM.rest 1 q_509.
Definition F_510 : nat := 2489.
Definition st_511 : acs := 
  HSM.hole_st (check SEGS HST2.IT2v ASAN 453 LIM (XNSc 453) XE XB (hs_get StartupHSAsan2t1.m_0) 0 HSM.BFUEL 2489 None st_510 (HSM.cutl HSM.HZ 1 q_510)) st_510.
Definition v_st_511 : bool := Eval vm_compute in HSM.warm_acs st_511.
Definition q_511 : plan := HSM.rest 1 q_510.
Definition F_511 : nat := 2488.
Definition st_512 : acs := 
  HSM.hole_st (check SEGS HST2.IT2v ASAN 453 LIM (XNSc 453) XE XB (hs_get StartupHSAsan2t1.m_0) 0 HSM.BFUEL 2488 None st_511 (HSM.cutl HSM.HZ 1 q_511)) st_511.
Definition v_st_512 : bool := Eval vm_compute in HSM.warm_acs st_512.
Definition q_512 : plan := HSM.rest 1 q_511.
Definition F_512 : nat := 2487.
Definition st_513 : acs := 
  HSM.hole_st (check SEGS HST2.IT2v ASAN 453 LIM (XNSc 453) XE XB (hs_get StartupHSAsan2t1.m_0) 0 HSM.BFUEL 2487 None st_512 (HSM.cutl HSM.HZ 1 q_512)) st_512.
Definition v_st_513 : bool := Eval vm_compute in HSM.warm_acs st_513.
Definition q_513 : plan := HSM.rest 1 q_512.
Definition F_513 : nat := 2486.
Definition st_514 : acs := 
  HSM.hole_st (check SEGS HST2.IT2v ASAN 453 LIM (XNSc 453) XE XB (hs_get StartupHSAsan2t1.m_0) 0 HSM.BFUEL 2486 None st_513 (HSM.cutl HSM.HZ 1 q_513)) st_513.
Definition v_st_514 : bool := Eval vm_compute in HSM.warm_acs st_514.
Definition q_514 : plan := HSM.rest 1 q_513.
Definition F_514 : nat := 2485.
Definition st_515 : acs := 
  HSM.hole_st (check SEGS HST2.IT2v ASAN 453 LIM (XNSc 453) XE XB (hs_get StartupHSAsan2t1.m_0) 0 HSM.BFUEL 2485 None st_514 (HSM.cutl HSM.HZ 1 q_514)) st_514.
Definition v_st_515 : bool := Eval vm_compute in HSM.warm_acs st_515.
Definition q_515 : plan := HSM.rest 1 q_514.
Definition F_515 : nat := 2484.
Definition st_516 : acs := 
  HSM.hole_st (check SEGS HST2.IT2v ASAN 453 LIM (XNSc 453) XE XB (hs_get StartupHSAsan2t1.m_0) 0 HSM.BFUEL 2484 None st_515 (HSM.cutl HSM.HZ 1 q_515)) st_515.
Definition v_st_516 : bool := Eval vm_compute in HSM.warm_acs st_516.
Definition q_516 : plan := HSM.rest 1 q_515.
Definition F_516 : nat := 2483.
Definition st_517 : acs := 
  HSM.hole_st (check SEGS HST2.IT2v ASAN 453 LIM (XNSc 453) XE XB (hs_get StartupHSAsan2t1.m_0) 0 HSM.BFUEL 2483 None st_516 (HSM.cutl HSM.HZ 1 q_516)) st_516.
Definition v_st_517 : bool := Eval vm_compute in HSM.warm_acs st_517.
Definition q_517 : plan := HSM.rest 1 q_516.
Definition F_517 : nat := 2482.
Definition st_518 : acs := 
  HSM.hole_st (check SEGS HST2.IT2v ASAN 453 LIM (XNSc 453) XE XB (hs_get StartupHSAsan2t1.m_0) 0 HSM.BFUEL 2482 None st_517 (HSM.cutl HSM.HZ 1 q_517)) st_517.
Definition v_st_518 : bool := Eval vm_compute in HSM.warm_acs st_518.
Definition st_518_sh : acs := Eval vm_compute in HSM.kn_set_exact st_518 [].
Definition st_518_k0 : list kentry := Eval vm_compute in HSM.win (kn st_518) 0 12 (length (kn st_518)).
Definition st_518_k1 : list kentry := Eval vm_compute in HSM.win (kn st_518) 1 12 (length (kn st_518)).
Definition st_518_k2 : list kentry := Eval vm_compute in HSM.win (kn st_518) 2 12 (length (kn st_518)).
Definition st_518_k3 : list kentry := Eval vm_compute in HSM.win (kn st_518) 3 12 (length (kn st_518)).
Definition st_518_k4 : list kentry := Eval vm_compute in HSM.win (kn st_518) 4 12 (length (kn st_518)).
Definition st_518_k5 : list kentry := Eval vm_compute in HSM.win (kn st_518) 5 12 (length (kn st_518)).
Definition st_518_k6 : list kentry := Eval vm_compute in HSM.win (kn st_518) 6 12 (length (kn st_518)).
Definition st_518_k7 : list kentry := Eval vm_compute in HSM.win (kn st_518) 7 12 (length (kn st_518)).
Definition st_518_k8 : list kentry := Eval vm_compute in HSM.win (kn st_518) 8 12 (length (kn st_518)).
Definition st_518_k9 : list kentry := Eval vm_compute in HSM.win (kn st_518) 9 12 (length (kn st_518)).
Definition st_518_k10 : list kentry := Eval vm_compute in HSM.win (kn st_518) 10 12 (length (kn st_518)).
Definition st_518_k11 : list kentry := Eval vm_compute in HSM.win (kn st_518) 11 12 (length (kn st_518)).
Definition st_518_lit : acs := HSM.kn_set_exact st_518_sh (concat [st_518_k0; st_518_k1; st_518_k2; st_518_k3; st_518_k4; st_518_k5; st_518_k6; st_518_k7; st_518_k8; st_518_k9; st_518_k10; st_518_k11]).
Definition q_518 : plan := HSM.rest 1 q_517.
Definition F_518 : nat := 2481.
