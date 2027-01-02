(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState Mem Step Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ArmStmtSAU GzDpostSeqAU GzStrCntAU GzCallAU GzCallInstSAU
  GzWriteSAU GzRepsCAU StrErrorStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU ABase AMalloc_iface AciLocaleSAU StrCntCloseSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU GzipErrorDeniedAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipRuntimePinAU CharNativeRepresentationAU GzipReadStrerrorEffectsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ACntKeepSAU.
Import ListNotations.
Local Open Scope Z_scope.
Module H := AMalloc_iface.
Module C := GzCallInstSAU.
Local Notation wz := (Z_to_bv 64).
Local Notation handle := (GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation pin := (GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU).
Local Notation count := (StrErrorStmtSAU.lsan_cnt (wz C.gzc_RATPA)).
Local Notation thread := (wz C.gzc_RATPA).
Section Frame.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation pre := (@GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi (H.AHEAP AI) C.gzc_sched_repA
  C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA
  ArmStmtSAU.atraces_okA (fun l=>H.aresv_ok l resv)).
Local Notation post := (@GzCallAU.gz_call_postA rc psegsAUS (H.AHEAP AI) (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
  C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).
Local Ltac num := first [apply Z.leb_le;reflexivity|apply Z.ltb_lt;reflexivity|reflexivity].

Lemma restore depth ticks L R m final st d lb lib fk ra sp fc lo B p g width :
  let top:=bv_unsigned sp in 0<depth -> width<=depth ->
  pre depth ticks L R m st d lb lib fk ra sp thread fc lo B -> pin m thread -> handle m d lib p g ->
  munch [(top-width,top);(count,count+4)] m final -> wmono psegsAUS m final -> mem_inv psegsAUS final ->
  stk psegsAUS final lo top -> rw_cells psegsAUS final count [C4 (wz 0)] ->
  pre depth ticks L R final st d lb lib fk ra sp thread fc lo B /\ pin final thread /\ handle final d lib p g /\
  post depth sp thread L R lb lib fk (fun _=>False) lo m st d final lib fc B R.
Proof.
  intros top positive fits before pinned hand writes wm mi stack final_count.
  destruct (GzipReadStrerrorEffectsAU.restore resv depth ticks L R m final st d lb lib fk ra sp fc lo B width
      positive fits before pinned writes wm mi stack final_count) as (next & pin' & result & region).
  split;[exact next|]. split;[exact pin'|]. split;[|exact result].
  exact (CharNativeRepresentationAU.handle_kept m final d lb lib fk p g hand wm region).
Qed.
End Frame.
