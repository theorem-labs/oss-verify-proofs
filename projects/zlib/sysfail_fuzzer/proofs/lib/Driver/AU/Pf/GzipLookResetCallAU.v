(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame MState Mem Step PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog InflateSync.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipLookResetModel GzReadM GzReadRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzRepsCAU GzLeafStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_irwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ZLiftSplitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLookResetPreAU GzipLookResetNativeAU GzipLookResetStatementAU.
Import ListNotations. Local Open Scope Z_scope.
Module C:=GzCallInstSAU.
Module Reset:=GzipLookResetStatementAU.
Local Notation AI:=AInstanceFSAU.AI_SA.
Local Notation heap:=(AMalloc_iface.AHEAP AI).
Local Notation image:=psegsAUS.
Local Notation wz:=(Z_to_bv 64).
Local Notation rep:=(GzLeafStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Section Callee.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation pre := (@GzCallAU.gz_call_preA rc image AddrAUS.img_lo AddrAUS.img_hi heap C.gzc_sched_repA C.gzc_rauxv_okA
  C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA atraces_okA (fun l=>AMalloc_iface.aresv_ok l resv)).
Theorem call D T L R m st d lb lib fk ra sp gp tp fc lo B p g
    t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr :
  A_irwStmt.IR_STACK_A<=D -> 1<=T -> pre D T L R m st d lb lib fk ra sp tp fc lo B ->
  rep m (bmapA (DState.d_blocks d) lib) p g -> GzReadM.gz_rhinv g -> GzReadRun.gz_wq g -> 0<gz_size g ->
  exists z ist HA twin S, gz_strm g=GzInf z ist /\
    evtF image R (Reset.irw_post_curA AI ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      L R d st lb lib fk HA lo (p+136) ist z m twin S (GzipLookResetModel.value ist z,d) st R)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (p+136)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
       fr (wz AddrAUS.f_inflateReset) fc None m (seg_rom image)).
Proof.
  intros width ticks pre0 physical rh wq alloc.
  pose proof pre0 as [(hp & _ & _ & _ & _ & _ & _ & _ & page & _) _]. change (ATOP+4096<=lo) in page. assert (floor:ATOP<=lo) by lia.
  destruct (GzipLookResetPreAU.stream L R m (ModelA.psa_m st) (DState.d_blocks d) lb lib fk lo sp p g
      floor alloc rh wq hp physical) as (z & ist & stream & (HA & twin & seq & S & W & hdr & repr) & bits & car & carq & carw & owner & apart & fp).
  assert (positive:0<A_irwStmt.IR_STACK_A) by (apply Z.ltb_lt;reflexivity).
  pose proof (GzipLookResetPreAU.hook resv D T L R m st d lb lib fk ra sp tp fc lo B A_irwStmt.IR_STACK_A
      (conj positive width) ticks pre0) as entry.
  pose proof (GzipLookResetNativeAU.call AI resv L R d st lb lib fk HA m ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc lo (p+136) z ist twin S W hdr entry bits seq repr carq carw owner apart fp) as native.
  set (result:=GzipLookResetModel.value ist z).
  set (state:=ZHooksD.mkG (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d) []).
  pose proof (GzipLookResetModel.pure (ZHooksD.hooksD ZHooksD.req_zc ZHooksD.G0) ist z state bits) as ran;fold result in ran.
  exists z,ist,HA,twin,S;split;[exact stream|]. fold result.
  apply (proj1 (ZLiftSplitA.zliftD_runA (ModelA.amallocD resv) ModelA.afreeD ZHooksD.req_zc ZHooksD.G0
      (fun hk=>InflateSync.inflateResetH_m hk ist z) d result state R st _ _ ran)) in native.
  lazymatch goal with |- evtF _ _ (?P (result,d) st R) ?ms =>
     change (evtF image R (P (result,DState.sd_alloc_n d (DState.d_alloc_n d)) st R) ms) in native end.
  replace (DState.sd_alloc_n d (DState.d_alloc_n d)) with d in native by (destruct d;reflexivity);exact native.
Qed.
End Callee.
