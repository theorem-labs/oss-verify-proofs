(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ShadowGzipHandle.
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA GzCallA GzCallInstSA GzCloseFullSA GzRepsCA ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AInstanceFSA AMalloc_iface AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA DriverRuntimeKitA DriverCloseDepthA DriverCloseEntryA
 LibRepA LibRepAP LblNoDupA GzRhinvCA LibLawsStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipRestoreA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations. Open Scope Z_scope.
Local Notation librep := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation depth := DriverCloseDepthA.depth.
Local Notation wz := (Z_to_bv 64).

Section Close.
 Context {rc:runConstT}.
 Lemma prepare resv F FB RNG d s m c LA LBL er i e g p ra fc :
  actx_okA F -> ac_sp F=ac_s1 F+SA_DS_FRAME -> fpA F RNG ->
  A_minvA.MemInvAo librep hp AI (arm_ctxA F FB) RNG d s m c LA LBL er ->
  dinv d -> ShadowGzipHandle.source d c i e g p -> AMalloc_iface.aresv_ok (ac_L F) resv ->
  bv_unsigned ra mod 2=0 -> frm0 fc -> DriverRuntimeKitA.kit m -> d_alloc_n d+GZCLOSE_TICKS_S<2^31 ->
  DriverCloseEntryA.close_pre resv (ac_L F) RNG m s d (ac_lb F++LA) LBL (ac_fk (arm_ctxA F FB)) p g
    ra (wz (ac_s1 F)) (wz ABase.ATP) fc (ac_lo F) (ac_ab F).
 Proof.
  intros OK ESP FP MO DI SRC RSV R2 FC RT TICKS.
  pose proof (DriverRuntimeKitA.original _ RT) as [[_ [_ LOC]] _].
  pose proof SRC as (PV & SL & HN & HK & HG & HE & PW). rewrite <-HE in HK,HG.
  pose proof MO as (_ & _ & WF & _ & _ & HH & LR & _).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LblNoDupA.lbl_ptr_nodupA (ac_lb (arm_ctxA F FB)) LA LBL (ac_fk (arm_ctxA F FB))
                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_hb_ids AI _ _ _ _ _ HH)) as NDP.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepAP.LR_GZ_REP_LAW_A_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.ZiRepA.srep_infA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.trepA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.tfpA
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzRepsCA.gz_defrepCA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzRepsCA.gz_infrepCA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.GzRhinvCA.gz_rhinvCA m d (pws c) LA LBL i g LR SL
      (proj2 (di_ids _ DI)) NDP HG) as (HI & IH).
    rewrite PW in HI.

  pose proof OK as (SP32 & LO & ROOM & SPT & AB47 & _).
  assert (RM:0<depth /\ ac_sp F-ARM_STACK_A+depth<=ac_s1 F) by
    (unfold DriverCloseDepthA.depth,SA_DS_FRAME,ARM_STACK_A in *;lia).
  assert (SP16:ac_s1 F mod 16=0) by (unfold SA_DS_FRAME in ESP;Z.div_mod_to_equations;lia).
  pose proof (GzipRestoreA.entry resv F FB RNG d s m c LA LBL er (ac_s1 F) depth GZCLOSE_TICKS_S ra fc OK ESP FP MO
    (fun mm dd ps la lb H => proj2 (LibLawsStateA.LR_BLKS_lawA_ok ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA
      GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA mm dd ps la lb H)) DI TICKS RSV
    (proj1 RM) (proj2 RM) ltac:(lia) SP16 R2 FC LOC) as [narrow entry].
  split;[|exact (conj HI IH)]. split;[|exact entry].
  unfold GzCallA.gz_dpreA in narrow |- *. cbv beta in narrow |- *.
  destruct narrow as (h1 & h2 & h3 & h4 & h5 & h6 & h7 & h8 & h9 & h10 & rt & rest).
  do 10 (split;[assumption|]). split;[|exact rest].
  exact (DriverRuntimeKitA.runtime _ _ _ _ _ (proj2 RT) HH rt).
 Qed.
End Close.
