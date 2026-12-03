(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import -(notations) DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA RTlsA ArmStmtSA SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS LibRepFullA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AFpZone AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA ArmKitM1SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A43_proof SA_A43_walk GzipGetsOperandsA.
Local Open Scope Z_scope.
Module Input := GzipGetsOperandsA.
Module Zone := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.
Module Op := SA_A43_proof.
Module W := SA_A43_walk.
Module Calc := ArmKitM1SA.
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation wz := (Z_to_bv 64).
 
Definition callsite {rc:runConstT} F FB p n fc m ms := exists t0 t1 t2 a3 a4 a5 a6 a7 s9 s10 t3 t4 t5 t6 fr,
  ms=MS (arm_regsSA F FB (wz 2) (wz W.SA43_RET_GETS) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2
    (wz p) (wz AddrAS.d_sc_io) (wz n) a3 a4 a5 a6 a7 (wz p) (wz (FB+208)) (wz n) s9 s10
    (wz ShadowA.SHB) t3 t4 t5 t6) fr (wz AddrAS.f_gzgets) fc None m (seg_rom psegsAS).

Definition exit {rc:runConstT} F FB R d s m sv ms :=
  let '(b,dx):=Input.length_arg d in let n:=Z.of_N b in
  exists c f mx, frm0 f /\ Op.room43 d 0 dx /\ Op.st43c lr hp AI F FB R dx s mx c sv /\
    presFA AI (arm_ctxA F FB) (winArmSA F FB) m mx /\ 0<=n<=32768 /\
    match fst (Calc.hgetDA K_GZ d) with
    | Some (i,e)=>exists p,Op.hslot43 dx c i e p /\ callsite F FB p n f mx ms
    | None=>exists a0 s6 s7 s8 s9 s10 s11,Op.ret43 F FB (wz 2) SA_DEPI a0 s6 s7 s8 s9 s10 s11 f mx ms
    end.

Theorem enter {rc:runConstT} resv F FB R d s m sv ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 fr fc :
  Op.ctx43 resv F FB sv -> Op.st43 lr hp AI F FB R d s m sv -> Op.room43 d 0 d -> frm0 fc ->
  evtF psegsAS R (exit F FB R d s m sv)
    (MS (arm_regsSA F FB (wz 2) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
      (wz FB) s7 s8 s9 s10 (wz ShadowA.SHB) t3 t4 t5 t6) fr (wz (SA_ARM_ENTRY 43)) fc None m (seg_rom psegsAS)).
Proof.
  intros ctx st room0 form. pose proof ctx as (ok & top & block & length & _).
  rewrite W.sa43_entry_arm. unfold arm_regsSA.
  eapply (W.sa43_s0 _ R (V_A F) m fr fc).
  pose proof (Input.handle resv F FB R d s m sv t0 t1 t2 a3 a4 a5 a6 a7 (wz FB) s7 s8 s9 s10 (wz ShadowA.SHB) t3 t4 t5 t6 fr fc ctx st room0 form) as pick.
  unfold implMDA,Op.mHG43 in pick. rewrite Calc.dsl_hget_runA in pick.
  eapply evtF_cut;[exact pick|]. intros ms (first & next).
  rewrite next in first.
  destruct first as (grow2 & p & fx & mx & cx & (rr & j0 & j1 & j2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & j3 & j4 & j5 & j6 & fr2 & ->) &
    form2 & state2 & keep2 & room2 & slot2).
  unfold arm_regsSA. eapply (W.sa43_s1 _ R (V_A F) (wz p) mx fr2 fx).
  pose proof (Input.bounded resv F FB R d (Input.next d) s mx cx sv (fst (Calc.hgetDA K_GZ d)) p j0 j1 j2 b1 b2 b3 b4 b5 b6 b7
    s7 s8 s9 s10 (wz ShadowA.SHB) j3 j4 j5 j6 fr2 fx ctx state2 room2 form2 slot2) as bound.
  unfold implMDA,Op.mBD43 in bound. rewrite Calc.dsl_bounded_runA in bound. fold (Input.length_arg d) in bound.
  unfold exit. destruct (Input.length_arg d) as [b dx].
  eapply evtF_cut;[exact bound|]. intros ms (second & _).
  destruct second as (grow3 & u & fy & my & cy & (rr3 & v0 & v1 & v2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & fr3 & ->) &
    form3 & state3 & keep3 & room3 & width & budget & slot3).
  change (Z.of_N b=u mod 32769) in budget. rewrite budget.
  assert (small:0<=u mod 32769<=32768) by (pose proof (Z.mod_pos_bound u 32769 ltac:(lia));lia).
  assert (range:0<=p<2^64) by (destruct (fst (Calc.hgetDA K_GZ d)) as [[i e]|];[destruct slot3 as (positive & _);lia|change (p=0) in slot3;lia]).
  destruct (Op.fb43_rng FB block) as (lower & upper).
  unfold arm_regsSA. eapply (W.sa43_s2 _ R FB p u my fr3 fy);[exact range|exact width|exact lower|exact upper| |].
  all: intro numeric;apply evtF_done;exists cy,fy,my;split;[exact form3|];split;[exact room3|];
    split;[exact state3|];split;[eapply Op.presFA_trans43;eassumption|];split;[exact small|].
  - destruct (fst (Calc.hgetDA K_GZ d)) as [[i e]|];[destruct slot3 as (positive & _);lia|].
    unfold Op.ret43,arm_regsSA;repeat eexists.
  - destruct (fst (Calc.hgetDA K_GZ d)) as [[i e]|];[|exact (False_rect _ (numeric slot3))].
    exists p. split;[exact slot3|]. unfold callsite,arm_regsSA;repeat eexists.
Qed.
