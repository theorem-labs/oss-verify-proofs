(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ShadowGzipHandle.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS GzqS GzqM SysState SysAbsentOk.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Bytes Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation mfSA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA.

Local Notation librep := LibRepFullA.librepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA.
Local Notation hp := LibRepA.hpA.
Local Notation AI := AInstanceFSA.AI_SA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FrameAlignment.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZSerDI ZSerS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LocPin0InstSA LocPin0SA ZliftSRefileA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmLocalKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SeekCallA GzSlotUpdatesA ErrnoSlotA BufferSlotsA SA_A50_proof SA_A50_cl_gzerr SA_A50_lib SA_A50_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations.
Local Open Scope Z_scope.
Section Seek.
Context {rc:runConstT}.
Variable resv : list (Z*Z).
Definition filed (d:DS) i (hn:Z) (g:GzStateS.gzst) :=
  sd_h d (set_nthN i (d_h d) {|h_kind:=K_GZ;h_p:=Some (ZO_gz g);h_n:=hn|}).
Definition pending F FB RNG (d:DS) (s:PStateA) m sv i hn g (p:Z) : Prop :=
  let dx:=filed d i hn g in
  dinv dx /\ (i<16)%N /\ 0<p<2^64 /\ h_p (nthN i (d_h dx) h_empty)=Some (ZO_gz g) /\
  exists c, fpA F RNG /\ MemInvAc librep hp AI (arm_ctxA F FB) RNG dx s m c /\
    (exists lo mid,dframeA F FB lo mid sv m) /\ dfkA FB m /\ nthN i (pws c) 0=p.
Definition body := @SA_A50_proof.SA_A50_proof rc resv (ZArmsModelSA.ZSTEPSA resv AddrAS.d_sc_io)
  (ZArmsModelSA.ZKDA resv) (ZArmsModelSA.ZKIA resv) (ZArmsModelSA.ZKGA resv)
  ZSerDI.zser_defS ZSerDI.zser_infS ZSerS.ser_gzS ZSerS.ser_fdS librep hp AI LocPin0InstSA.exit_kitSA0
  pending (SA_A50_cl_gzerr.E50c librep hp AI) 0 1.

Lemma seek_call : ltac:(let T:=type of body in BufferSlotsA.premise 8%nat T).
Proof.
  intros F FB R d0 d s m c sv hw i e g p wh off t0 t1 t2 a3 a4 a5 a6 a7 s8 s9 s10 t3 t4 t5 t6 FR fc
    (OK & ESP & BK & LEN & RSV) (FP & MC & (DF & CW) & DK & MI & GS)
    (AR & GZR & MF & DI & CAP) (PV & HW & SL & HN & HK & HG & HE & PW) BND XK WH OFF OC LOC FC.
  pose proof (ArmKitPA.mf_stepsA _ _ _ MF) as STEPS.
  pose proof (di_wf _ DI) as WF. pose proof (vw_steps _ WF). pose proof (vw_budget _ WF). pose proof (vw_step_max _ WF). pose proof (proj1 GZR).
  assert (SRC:ShadowGzipHandle.source d c i e g p) by exact (conj PV (conj SL (conj HN (conj HK (conj HG (conj HE PW)))))).
  eapply ImplAKit.implMDA_mono.
  { unfold arm_regsSA. eapply (SeekCallA.call resv F FB R d s m c sv i e g p off wh); try eassumption.
    - vm_compute;reflexivity.
    - lia.
    - now rewrite STEPS.
    - exact (LocPin0SA.gz_locale_pin0A_pin _ _ _ _ (proj2 XK)). }
  intros [[v g'] d'] s' R' ms' (m' & FR' & fc' & u5 & u6 & u7 & u11 & u12 & u13 & u14 & u15 & u16 & u17 &
    u28 & u29 & u30 & u31 & -> & FC' & VR & DH & FK & FP' & MC' & DF' & DK' & PR & DI4 & DI3 & MF3 & MF4 & HG').
  cbn [fst snd]. split;[exact FK|]. exists fc',m'. split.
  - unfold SA_A50_proof.ret50. rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc_even SA_A50_walk.SA50_RET_SEEK ltac:(vm_compute;split;discriminate || reflexivity) ltac:(vm_compute;reflexivity)).
    unfold arm_regsSA. do 16 eexists. reflexivity.
  - split;[exact FC'|]. split;[exact VR|]. split;[exact PR|]. split.
    + exact (conj AR (conj GZR (conj (SA_A50_lib.mf_plus0A 0 d0 d d' MF MF3 ltac:(lia)) (conj DI3 CAP)))).
    + unfold pending. change (filed d' i (h_n e) g') with (sd_h d' (set_nthN i (d_h d') {|h_kind:=K_GZ;h_p:=Some (ZO_gz g');h_n:=h_n e|})).
      assert (HES:e=nthN i (d_h d') h_empty) by (rewrite DH;now symmetry).
      rewrite HES. fold (ZliftSRefileA.gz_refile_h d' i g'). fold (GzSlotUpdatesA.store d' i g').
      split;[exact DI4|]. split;[exact SL|]. split;[exact PV|]. split;[exact HG'|].
      exists c. exact (conj FP' (conj MC' (conj DF' (conj DK' PW)))).
Qed.

Lemma refile : ltac:(let T:=type of body in BufferSlotsA.premise 9%nat T).
Proof.
  intros F FB R d0 d s m sv i hn g p (OK & ESP & BK & LEN & RSV)
    (DI' & SL & PV & HG & c & FP & MC & DF & DK & PW) (AR & GZR & MF & DI & CAP).
  set (dx:=filed d i hn g) in *.
  assert (F64:FB mod 64=0) by exact (FrameAlignment.A.arm_frame_aligned _ _ _ _ _ _ _ _ _ MC).
  assert (SLOT:ArmLocalKitSA.slot_okA 96 4 (96/8) 1) by (unfold ArmLocalKitSA.slot_okA,SA_DS_LOC,SA_DS_FKN;cbn;lia).
  destruct (ErrnoSlotA.open_slot F FB R dx s c sv 96 SLOT m FP MC DF DK) as (sb & w & S0).
  destruct (ErrnoSlotA.cells F FB R dx s c sv 96 SLOT m sb w S0) as (MI & SH & LC & RS & RL).
  exists dx. split;[reflexivity|]. split.
  - assert (MF1:mfSA 0 d dx).
    { unfold dx,filed. pose proof (vw_cur _ (di_wf _ DI)) as QR.
      destruct d;constructor;cbn in *;try reflexivity;try lia;exists [];reflexivity. }
    exact (conj AR (conj GZR (conj (SA_A50_lib.mf_plus0A 0 d0 d dx MF MF1 ltac:(lia)) (conj DI' CAP)))).
  - split;[exact MI|]. split;[exact RS|]. split;[exact RL|]. exists sb. split;[exact SH|].
    intros m1 MU WM MI1 SH1. replace (shadow_of FB+13) with (shadow_of FB+96/8+1) in MU by lia.
    destruct (ErrnoSlotA.shadow F FB R dx s c sv 96 OK ESP BK F64 LEN SLOT m m1 sb (Z_to_bv 8 4) w S0 MU WM MI1 SH1) as (S1 & P1).
    destruct (ErrnoSlotA.cells F FB R dx s c sv 96 SLOT m1 _ w S1) as (_ & _ & C1 & _).
    exists w. split;[exact C1|]. intros m2 MU2 WM2 MI2 C2. replace (FB+100) with (FB+96+4) in MU2 by lia.
    destruct (ErrnoSlotA.store_preserves_frame F FB R dx s c sv 96 OK ESP BK F64 LEN SLOT m1 m2 (Z_to_bv 8 4) w (wz 0) S1 MU2 WM2 MI2 C2) as (S2 & P2).
    split.
    + split;[exact F64|]. split;[exact SL|]. split;[exact PV|]. exists c; exact (conj S2 (conj HG PW)).
    + exact (SA_A50_proof.presFA_trans50 AI _ _ _ _ _ P1 P2).
Qed.
End Seek.
