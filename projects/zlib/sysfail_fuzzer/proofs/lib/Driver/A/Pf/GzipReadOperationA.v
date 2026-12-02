(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDS SysState SysAbsentOk ZSerDI ZSerS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA SASpFrame DispatchSA D_DISPATCH_proofSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA LibLawsGlueA AciRowsSA A_hsiteSA DriverOperationsA DriverRuntimeKitA DriverDispatchA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GlobalShadowA SA_A39_null SA_A39_row SA_A39_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A37_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require GzipModel.
Local Open Scope Z_scope.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Module Driver := DriverOperationsA.
Module Row := SA_A39_row.
Module Model := SA_A39_model.
Section DriverRead.
Context {rc:runConstT} (resv:list (Z*Z)).

Definition at_input (k:N) (d:DS) : Prop.
Proof.
  let s:=eval hnf in (Driver.operation resv k) in
  lazymatch s with
  | forall F FB R dx, @?rest F FB R dx => exact (forall F FB R, rest F FB R d)
  end.
Defined.

Definition on_input := at_input 39%N.

Definition live (d:DS) : Prop :=
  exists slot e o, Model.rd39_w d=Some (slot,e) /\ DslState.h_p e=Some o.

Lemma row : ZArmsModelSA.ZSTEPSA resv AddrAS.d_sc_io 39%N = Row.rd39_rowA resv.
Proof. cbv beta iota zeta delta [ZArmsModelSA.ZSTEPSA ZArmsModelSA.z_stepSA_all N.leb N.compare Pos.compare Pos.compare_cont Row.rd39_rowA]. reflexivity. Qed.

Lemma missing d : ~live d -> on_input d.
Proof.
  intros absent F FB R s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 fr fc m
    ok top block fp (c & mem) len frame fake inv room nb reserved ge te frm cap gz kit.
  eapply (SA_A37_proof.implMDA_ext37 R _ (ZArmsModelSA.ZSTEPSA resv AddrAS.d_sc_io 39%N d));
    [intros;apply GzipModel.capped_step;[lia|apply cap;lia]|].
  rewrite row,Row.rd39_row.
  eapply (SA_A39_null.sa39_entry_gen LibRepFullA.librepFullA LibRepA.hpA AInstanceFSA.AI_SA
      (LibLawsGlueA.LR_FRAME_lawA_of _ _ LibRepFullA.lib_lawsA_full)
      (LibLawsGlueA.LR_VM_lawA_of _ _ LibRepFullA.lib_lawsA_full)
      GlobalShadowA.gs_frame_AI_SA
      ltac:(rewrite AInstanceFSA.AI_SA_aci; apply AciRowsSA.covb_ok; vm_compute; reflexivity)
      ltac:(rewrite AInstanceFSA.AI_SA_aci; apply AciRowsSA.covb_ok; vm_compute; reflexivity)
      (LibRepA.ll_hp_nzA _ _ LibRepFullA.lib_lawsA_full)
      (Row.rd39_tail resv) F FB R d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
      s7 s8 s9 s10 t3 t4 t5 t6 fr fc m c);
    try solve [apply Row.rd39_tail_none|apply Row.rd39_tail_nop|exact (proj2 room)|eassumption].
  intros link reg b3 b4 b5 b6 b7 mx memory frame' fake' kept bound nz.
  exfalso. apply MemInvAc_iff in mem. destruct mem as (al & ll & err & _ & rel & wf & _).
  pose proof (SA_A39_null.sa39_hv LibRepA.hpA _ _ d c rel wf) as hv.
  destruct (Model.rd39_w d) as [[slot e]|] eqn:selected; [|contradiction].
  destruct hv as (pv & addr & hp & _).
  destruct (DslState.h_p e) as [o|] eqn:payload.
  - apply absent. exists slot,e,o;auto.
  - pose proof (proj1 (LibRepA.ll_hp_noneA _ _ LibRepFullA.lib_lawsA_full pv) hp);congruence.
Qed.

Theorem live_suffices : (forall d, live d -> on_input d) -> Driver.operation resv 39%N.
Proof.
  intros complete F FB R d.
  destruct (Model.rd39_w d) as [[slot e]|] eqn:selected.
  - destruct (DslState.h_p e) as [o|] eqn:payload.
    + exact (complete d ltac:(exists slot,e,o;auto) F FB R).
    + assert (absent : ~live d).
      { intros (i & h & o & found & some). rewrite selected in found. injection found as -> ->. congruence. }
      exact (missing d absent F FB R).
  - assert (absent : ~live d) by (intros (i & h & o & found & _);congruence).
    exact (missing d absent F FB R).
Qed.
Theorem dispatch_at k (op_range:(28<=k<59)%N) (covered : DS -> Prop) :
  (forall d, covered d -> at_input k d) ->
  DispatchSA.dsl_step_call_stmtSA_for resv (ZArmsModelSA.ZSTEPSA resv AddrAS.d_sc_io) (ZArmsModelSA.ZKDA resv)
    (ZArmsModelSA.ZKIA resv) (ZArmsModelSA.ZKGA resv) ZSerDI.zser_defS ZSerDI.zser_infS
    ZSerS.ser_gzS ZSerS.ser_fdS LibRepFullA.librepFullA LibRepA.hpA AInstanceFSA.AI_SA DriverRuntimeKitA.kit
    (fun _ _ _ d => SysAbsentOk.sys_absent_ok (zt_sys (d_t d)) /\ covered d) k.
Proof.
  intros checked F R d s gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc m
    pre [absent input].
  destruct (DriverDispatchA.head resv k ltac:(lia) F R d s gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc m pre)
    as [enter skip].
  pose proof pre as (_ & ctx & stack & fp & mem & inv & room & bits & reserved & ret & gp0 & tp0 & frm & runtime & gzip & top).
  apply implMDA_evtF_postSA.
  destruct (Z_le_gt_dec (SysState.sysm_file_size (zt_sys (d_t d))) SysState.FILE_MAX) as [capped|over].
  - eapply implMDA_evtFSA;[exact (enter (or_intror capped))|].
    intros ms (FB & ra' & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & s7' & s8' & s9' & s10'
      & t3' & t4' & t5' & t6' & fr' & fc' & m' & lo & mid & -> & frm' & block & mem' & tail & frame & fake & keep).
    pose proof (DriverDispatchA.exit_kit_keep F (fun _=>False) m m' runtime keep
      (minv_glob_shzSA LibRepFullA.librepFullA LibRepA.hpA AInstanceFSA.AI_SA _ _ _ _ _ mem')) as kit.
    set (saved:=dsl_savesA (Z_to_bv 64 SA_DRET) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) in *.
    eapply implMDA_monoSA.
    + eapply (checked d input F FB R s lo mid saved ra' gp tp t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s7' s8' s9' s10' t3' t4' t5' t6' fr' fc' m');
        try solve [eassumption|reflexivity]. intros _. exact (conj capped absent).
    + intros r s' R' ms' [range post].
      exact (epi_postSA LibRepFullA.librepFullA LibRepA.hpA AInstanceFSA.AI_SA DriverDispatchA.epilogue F FB k R R' d m m' s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 gp tp r s' ms'
        ctx stack block fp top range keep tail post).
  - eapply implMDA_monoSA;[exact (skip ltac:(lia) ltac:(lia))|].
    intros r s' R' ms' (range & FB & m' & block & keep & tail & post).
    exact (epi_postSA LibRepFullA.librepFullA LibRepA.hpA AInstanceFSA.AI_SA DriverDispatchA.epilogue F FB k R R' d m m' s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 gp tp r s' ms'
      ctx stack block fp top range keep tail post).
Qed.
Theorem dispatch_on (covered : DS -> Prop) :
  (forall d, covered d -> on_input d) ->
  DispatchSA.dsl_step_call_stmtSA_for resv (ZArmsModelSA.ZSTEPSA resv AddrAS.d_sc_io) (ZArmsModelSA.ZKDA resv)
    (ZArmsModelSA.ZKIA resv) (ZArmsModelSA.ZKGA resv) ZSerDI.zser_defS ZSerDI.zser_infS
    ZSerS.ser_gzS ZSerS.ser_fdS LibRepFullA.librepFullA LibRepA.hpA AInstanceFSA.AI_SA DriverRuntimeKitA.kit
    (fun _ _ _ d => SysAbsentOk.sys_absent_ok (zt_sys (d_t d)) /\ covered d) 39%N.
Proof. apply dispatch_at;lia. Qed.
End DriverRead.
