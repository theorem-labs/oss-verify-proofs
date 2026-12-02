(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2 ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA VmCells DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import -(notations) GzStateS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A37_proof SA_A43_proof SA_A29_proof SA_A28_proof SA_A05_proof_2
  GzipGetsOperandsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmKitM1SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require H_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU SAUSpFrame RTlsA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpPresSAU LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GetGzipAU BoundedInputAU RealOutFrameAU BufferContractAU
  GzipGetsOneContextAU.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation pc off := (wz (AddrAUS.f_dsl_step+off)).
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Module Op := SA_A43_proof.
Module Input := GzipGetsOperandsA.
Module Bound := ArmKitM1SA.

Local Notation AI := AInstanceFSAU.AI_SA.
Module W := GzipGetsOneContextAU.
Definition callsite {rc:runConstT} F FB p n fc m ms := exists t0 t1 t2 a3 a4 a5 a6 a7 s9 t3 t4 t5 t6 fr,
  ms=MS (arm_regsSAU F FB (wz 2) (pc 1140) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz p) (wz AddrAUS.d_sc_io)
    (wz n) a3 a4 a5 a6 a7 (wz n) (wz p) (wz (FB+208)) s9 (wz SHB) (wz (V_A F)) t3 t4 t5 t6)
    fr (wz AddrAUS.f_gzgets) fc None m (seg_rom psegsAUS).

Definition exit {rc:runConstT} F FB R d s m sv ms :=
  let '(b,dx):=Input.length_arg d in let n:=Z.of_N b in
  exists c f mx, frm0 f /\ Op.room43 d 0 dx /\ W.state F FB R dx s mx c sv /\
    presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx /\ 0<=n<=32768 /\
    match fst (Bound.hgetDA K_GZ d) with
    | Some (i,e)=>exists p,Op.hslot43 dx c i e p /\ callsite F FB p n f mx ms
    | None=>exists a0 s6 s7 s8 s9 s10 s11,BufferContractAU.ret37 F FB (wz 2) SAU_DEPI a0 s6 s7 s8 s9 s10 s11 f mx ms
    end.

 
Local Ltac by_library term :=
  let abstracted:=eval pattern OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA in term in
  lazymatch abstracted with ?body _=>exact body end.

Definition state_for {rc:runConstT} :=
  ltac:(let t:=eval unfold W.state in (@W.state rc) in by_library t).
Definition exit_for {rc:runConstT} :=
  ltac:(let t:=eval unfold exit,W.state in (@exit rc) in by_library t).
Local Definition get_post {rc:runConstT} :=
  ltac:(let t:=eval unfold GetGzipAU.post in (@GetGzipAU.post rc) in by_library t).
Definition get_law {rc:runConstT} :=
  ltac:(let t:=type of (@GetGzipAU.get rc) in let t:=eval unfold GetGzipAU.post in t in by_library t).
Definition length_law {rc:runConstT} := ltac:(let t:=type of (@BoundedInputAU.read rc) in by_library t).

Theorem enter_for {rc:runConstT} rep (get:@get_law rc rep) (read:@length_law rc rep) resv F FB R d s m c sv ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 t3 t4 t5 t6 fr fc :
  W.ctx resv F FB sv -> state_for rep F FB R d s m c sv -> Op.room43 d 0 d -> frm0 fc ->
  ExecF.evtF psegsAUS R (exit_for rep F FB R d s m sv)
    (MS (arm_regsSAU F FB (wz 2) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
      s6 s7 s8 s9 (wz SHB) (wz (V_A F)) t3 t4 t5 t6) fr (wz (SAU_ARM_ENTRY 43)) fc None m (seg_rom psegsAUS)).
Proof.
  intros (ok & stack & fb & len & _ ) (fp & mem & (lo & mid & frame) & fake) (room & gzip & _ & inv) form.
  pose proof (proj1 (proj1 room)) as cursor. pose proof (proj2 room) as live.
  change (SAU_ARM_ENTRY 43) with (AddrAUS.f_dsl_step+1072). unfold arm_regsSAU. do 4 zstep.
  pose proof (get F FB R d s m c sv (AddrAUS.f_dsl_step+1088) (wz 2) t0 t1 t2 a3 a4 a5 a6 a7
    s6 s7 s8 s9 (wz SHB) (wz (V_A F)) t3 t4 t5 t6 fr fc ltac:(apply bv_eq;vm_compute;reflexivity)
    ok stack fb len fp mem (ex_intro _ lo (ex_intro _ mid frame)) fake inv cursor live form) as pick.
  unfold implMDA,SA_A37_proof.mHG37 in pick. rewrite Bound.dsl_hget_runA in pick.
  eapply ExecF.evtF_cut;[exact pick|]. intros ms after.
  change (get_post rep F FB R d s m c sv (AddrAUS.f_dsl_step+1088) (wz 2)
    s6 s7 s8 s9 (wz SHB) (wz (V_A F)) (fst (Bound.hgetDA K_GZ d)) (snd (Bound.hgetDA K_GZ d)) s R ms) in after.

  destruct after as (grow & _ & -> & p & fx & first & at_hget & form2 & footprint & opened & frame2 & fake2 & pres2 & effect & inv2 & range & chosen).
  set (i:=if d_pc d <? d_fe d then d_pc d+1 else d_pc d) in *.
  set (dx:=sd_pc d i) in *. set (cx:=set_pc c i) in *.
  destruct at_hget as (ra2 & j0 & j1 & j2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & j3 & j4 & j5 & j6 & fr2 & ->).
  pose proof opened as (la & lib & errno & _ & rel & wf & _).
  set (bs:=to_bytes (d_prog dx)) in *. set (off:=H_u16.u16_pc cx bs). set (v:=H_u16.u16_val cx bs) in *.
  destruct (SA_A05_proof_2.cursor16_model05 hp _ _ dx cx rel wf) as (word & bounds & width).
  change (0<=v<2^16) in width. change (d_pc dx<=off<=d_fe dx) in bounds.
  change (Bound.u16DA dx=(v,sd_pc dx off)) in word.
  set (dy:=sd_pc dx off) in *. set (cy:=set_pc cx off) in *. set (n:=v mod 32769).
  assert (capacity:0<=n<=32768) by (unfold n;pose proof (Z.mod_pos_bound v 32769 ltac:(lia));lia).
  assert (draw:Input.length_arg d=(Z.to_N n,dy)).
  { change (Bound.boundedDA DslZlibS.SC_IO dx=(Z.to_N n,dy)). unfold Bound.boundedDA. rewrite word.
    cbn [fst snd]. unfold DslZlibS.SC_IO.
    unfold n;rewrite Z2N.inj_mod by lia;reflexivity. }
  unfold exit_for;rewrite draw,Z2N.id by lia.
  destruct (RealOutFrameAU.open_frame F FB sv first frame2) as (h & ll & middle & front & cell & back).
  unfold arm_regsSAU. do 4 zstep. eapply ExecF.evtF_cut.
  { eapply (read 32768 F FB R dx s first cx sv h);try eassumption;unfold dx;cbn;lia. }
  intros ms (rb & q1 & q2 & q3 & q4 & q5 & q6 & q7 & mm & -> & pos & wn & mc & real & fk & cell' & keep).
  fold bs off v. change (32768+1) with 32769. fold n. fold dy cy in mc.
  replace (ret_pc _) with (pc 1104) by (apply bv_eq;vm_compute;reflexivity).
  assert (inv3:dinv dy) by (apply SA_A28_proof.dinv_sd_pc28A;[exact inv2|pose proof (vw_cur _ (di_wf _ inv2));lia]).
  assert (mf:ArmKitPA.mfSA 0 d dy).
  { change 0 with (0+0). eapply ArmKitPA.mf_transA;[exact effect|apply SA_A29_proof.mf_sd_pc29;[lia|exact bounds]|lia|lia]. }
  destruct (fst (Bound.hgetDA K_GZ d)) as [[idx e]|].
  1: destruct chosen as (g & positive & index & serial & kind & payload & table & pointed).
    1: (zstep; brF_t present;clear present; do 7 zstep).
  2: (subst p; zstep; if_false; zstep).
  all: apply ExecF.evtF_done;exists cy,fx,mm;split;[exact form2|];split;[exact (conj room (conj gzip (conj mf inv3)))|];
    split;[exact (conj footprint (conj mc (conj real fk)))|];
    split;[eapply ASpPresSAU.presFA_trans;eassumption|];split;[exact capacity|].
  - exists p. split;[unfold Op.hslot43;repeat first [assumption|split|now exists g]|].
    unfold callsite,arm_regsSAU;repeat eexists.
  - unfold BufferContractAU.ret37,arm_regsSAU;repeat eexists.
Qed.

Theorem enter {rc:runConstT} resv F FB R d s m c sv ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 t3 t4 t5 t6 fr fc :
  W.ctx resv F FB sv -> W.state F FB R d s m c sv -> Op.room43 d 0 d -> frm0 fc ->
  ExecF.evtF psegsAUS R (exit F FB R d s m sv)
    (MS (arm_regsSAU F FB (wz 2) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
      s6 s7 s8 s9 (wz SHB) (wz (V_A F)) t3 t4 t5 t6) fr (wz (SAU_ARM_ENTRY 43)) fc None m (seg_rom psegsAUS)).
Proof. exact (enter_for _ GetGzipAU.get BoundedInputAU.read resv F FB R d s m c sv ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
  s6 s7 s8 s9 t3 t4 t5 t6 fr fc). Qed.
