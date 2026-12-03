(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Walk Cells Frame ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ArmStmtSA SASpFrame RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS LibRepFullA GzCallInstSA GzEntryKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA LibRepA DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A43_walk SA_A43_proof GzipGetcCallerA GzipReadFileStartFrameA.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation lr := LibRepFullA.librepFullA.
Local Notation hp := LibRepA.hpA.
Local Notation ret := (wz SA_A43_walk.SA43_RET_GETS).
Module C := GzCallInstSA.

Theorem ready {rc:runConstT} resv F FB R d0 d s m c sv la lib er fc mx :
  let top:=ac_s1 F in let lo:=ac_lo F in
  SA_A43_proof.ctx43 resv F FB sv -> fpA F R -> SA_A43_proof.room43 d0 0 d ->
  A_minvA.MemInvAo lr hp AI (arm_ctxA F FB) R d s m c la lib er -> frm0 fc ->
  (exists m0,DriverRuntimeKitA.kit m0 /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 m) ->
  munch [(top-2384,top)] m mx -> wmono psegsAS m mx -> mem_inv psegsAS mx ->
  GzipReadFileStartFrameA.pre resv 4448 0 (ac_L F) R mx s d (ac_lb F++la) lib (ac_fk (arm_ctxA F FB))
    ret (wz top) (wz RATP_A) fc lo (ac_ab F) /\
  (exists old,rw_cells psegsAS mx AddrAS.d_sc_io [CB 32769 old]) /\
  bv_unsigned (wz top)=top /\ ATOP<=lo.
Proof.
  intros top lo (ok & upper & fb & slen & reserved) fp ((arm & _) & _ & effect & invi) opened form runtime
    written wm valid.
  assert (err:er=wz (DslZlibS.zt_errno (d_t d))) by (unfold A_minvA.MemInvAo in opened;tauto). subst er.
  destruct arm as (_ & budget & _). pose proof (ArmKitPA.mf_alloc_nA _ _ _ effect) as used.
  destruct (GzipGetcCallerA.ready resv F FB R d s m c la lib ret fc 4448 0 ok upper fp opened invi
    ltac:(unfold ARM_STACK_A,SA_DS_FRAME;lia) ltac:(unfold ARM_TICKS_MAX in budget;lia) form eq_refl reserved runtime) as (orig & _).
  pose proof ok as (_ & floor & room & ab & ceiling & _). unfold ARM_STACK_A,SA_DS_FRAME in room,upper.
  fold top in upper;fold lo in floor,room. pose proof (@ATOP_lo rc).
  assert (topw:bv_unsigned (wz top)=top) by (apply unsigned_lit;lia).
  pose proof (GzEntryKitA.gz_chg_of_munchA m mx lo top 2384 ltac:(lia) ltac:(lia) written wm) as edits.
  split.
  - eapply (C.gzc_pre_frameA AI atraces_okA (fun l=>AMalloc_iface.aresv_ok l resv) 4448 0
      (ac_L F) R m mx s d (ac_lb F++la) lib (ac_fk (arm_ctxA F FB)) ret (wz top) (wz RATP_A) fc lo (ac_ab F));
      [exact orig|rewrite topw;lia|exact valid|rewrite topw;exact edits].
  - split;[|split;[exact topw|lia]]. assert (buf:sbufs_cellsA m) by (unfold A_minvA.MemInvAo in opened;tauto).
    destruct buf as ((old & original) & _). exists old. eapply rw_cells_transport;[exact original|exact written|exact wm|].
    assert (AddrAS.d_sc_io+32769<=ATOP_MIN) by (apply Z.leb_le;reflexivity).
    change (disjoint_from [(top-2384,top)] AddrAS.d_sc_io 32769). cbn [disjoint_from];intuition lia.
Qed.
