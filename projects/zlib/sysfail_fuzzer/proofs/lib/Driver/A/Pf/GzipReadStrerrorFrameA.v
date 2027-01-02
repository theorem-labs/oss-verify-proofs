(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState Mem Step Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS ArmStmtSA GzDpostSeqA GzStrCntA GzCallA GzCallInstSA
  GzWriteSA GzRepsCA StrErrorStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA ABase AMalloc_iface AciLocaleSA StrCntCloseSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA GzipErrorDeniedA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipRuntimePinA CharNativeRepresentationA GzipReadStrerrorEffectsA.
Import ListNotations.
Local Open Scope Z_scope.
Module H := AMalloc_iface.
Module C := GzCallInstSA.
Local Notation wz := (Z_to_bv 64).
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation pin := (GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA).
Local Notation count := (StrErrorStmtSA.lsan_cnt (wz C.gzc_RATPA)).
Local Notation thread := (wz C.gzc_RATPA).
Section Frame.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation pre := (@GzCallA.gz_call_preA rc psegsAS AddrAS.img_lo AddrAS.img_hi (H.AHEAP AI) C.gzc_sched_repA
  C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA
  ArmStmtSA.atraces_okA (fun l=>H.aresv_ok l resv)).
Local Notation post := (@GzCallA.gz_call_postA rc psegsAS (H.AHEAP AI) (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
  C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).
Local Ltac num := first [apply Z.leb_le;reflexivity|apply Z.ltb_lt;reflexivity|reflexivity].

Lemma restore depth ticks L R m final st d lb lib fk ra sp fc lo B p g width :
  let top:=bv_unsigned sp in 0<depth -> width<=depth ->
  pre depth ticks L R m st d lb lib fk ra sp thread fc lo B -> pin m thread -> handle m d lib p g ->
  munch [(top-width,top);(count,count+4)] m final -> wmono psegsAS m final -> mem_inv psegsAS final ->
  stk psegsAS final lo top -> rw_cells psegsAS final count [C4 (wz 0)] ->
  pre depth ticks L R final st d lb lib fk ra sp thread fc lo B /\ pin final thread /\ handle final d lib p g /\
  post depth sp thread L R lb lib fk (fun _=>False) lo m st d final lib fc B R.
Proof.
  intros top positive fits before pinned hand writes wm mi stack final_count.
  destruct (GzipReadStrerrorEffectsA.restore resv depth ticks L R m final st d lb lib fk ra sp fc lo B width
      positive fits before pinned writes wm mi stack final_count) as (next & pin' & result & region).
  split;[exact next|]. split;[exact pin'|]. split;[|exact result].
  exact (CharNativeRepresentationA.handle_kept m final d lb lib fk p g hand wm region).
Qed.
End Frame.
