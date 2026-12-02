(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallA GzCallInstSA TrampSysStmt2SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipAvailFrameA GzipAvailTransferA GzipRuntimePinA GzAvailLoadWalkPfA.
Import ListNotations. Local Open Scope Z_scope.
Module C:=GzCallInstSA. Module W:=GzAvailLoadWalkPfA. Module F:=GzipAvailFrameA. Module S:=TrampSysStmt2SA.
Local Notation mem:=(word->option byte). Local Notation wz:=(Z_to_bv 64). Local Notation depth:=S.READ_DEPTH_A.
Local Notation weak:=(GzCallA.gz_locale_pinA psegsAS AciLocaleSA.LOCP_SA).
Local Notation strong:=(GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA).
Local Notation back:=(wz (AddrAS.f_gz_avail+552)).
Local Notation child top := (wz (top + -176)).
Section Turn.
Context {rc:runConstT} (resv:list (Z*Z)).
Theorem read (T:Z) L R m st d lb lib fk lo B (obj:AsanCtrl.aptr*Z*Z) (old:list byte) (ai got fd p E top:Z) 
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word) 
    (fr:bvmap 5 word) (fc:bv 32) r err bs sy :
  let base:=ab3_addr obj in let cap:=Z.of_nat (length old) in let size:=cap-ai in let dest:=base+ai in
  let req:=size-got in let X:=F.writes (bv_unsigned (child top)-depth) (bv_unsigned (child top)) tp (dest+got) req in
  F.pre resv depth T L R m st d lb lib fk back (child top) tp fc lo B -> weak m tp ->
  In obj lib -> AddrAS.img_hi<=base -> cap<=ab3_size obj -> base+ab3_size obj<=ATOP ->
  shz psegsAS m base cap /\ amem_rng base cap -> 0<=ai<=cap -> 0<cap<=65536 -> 0<=got<=size ->
  -2^31<=fd<2^31 -> rw_cells psegsAS m base [CB (length old) old] ->
  W.gav_loop_preA p fd cap ai got m R top ->
  SysState.sys_read (DslZlibS.zt_sys (DState.d_t d)) (bv_unsigned (wz (DslZlibS.zt_errno (DState.d_t d)))) fd req false=(r,err,bs,sy) ->
  evtF psegsAS R (fun ms=>exists i0 i1 i2 b1 b2 b3 b4 b5 b6 b7 i3 i4 i5 i6 mf,
    ms=W.gav_at_msA (AddrAS.f_gz_avail+552) p ai base cap E got back gp tp i0 i1 i2 (wz r) b1 b2 b3 b4 b5 b6 b7 i3 i4 i5 i6 fr fc mf top /\
    munch X m mf /\ wmono psegsAS m mf /\
    rw_cells psegsAS mf base [CB (length old) (GzipAvailTransferA.replace_bytes old (Z.to_nat (ai+got)) bs)] /\
    shz psegsAS mf base cap /\ F.pre resv depth T L R mf st (F.state d sy err) lb lib fk back (child top) tp fc lo B /\
    weak mf tp /\ (strong m tp -> strong mf tp))
    (W.gav_loop_msA p ai base cap E got ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m top).
Proof.
  intros base cap size dest req X entry pin member above fits below owned ai_bound width part fd32 contents caller model.
  eapply evtF_cut;[eapply W.gz_avail_read_call_walkA;exact caller|]. intros ms ->.
  pose proof (GzipAvailTransferA.call resv T L R m st d lb lib fk lo B obj old (ai+got) fd
    back (child top) gp tp t0 t1 t2 (wz p) (wz dest) a3 a4 a5 a6 a7 (wz (shadow_of E)) (wz got) (wz (p+88)) (wz (p+76)) (wz E) (wz (p+28)) (wz (shadow_of p+3)) (wz SHB) (wz size) (wz (shadow_of p+11)) t3 t4 t5 t6 fr fc r err bs sy) as run.
  cbv zeta in run. fold base cap in run.
  replace (cap-(ai+got)) with req in run by (unfold req,size;lia).
  replace (base+(ai+got)) with (dest+got) in run by (unfold dest;lia).
  specialize (run entry pin member above fits below owned ltac:(unfold size in part;lia) width fd32 contents model).
  assert (small:Z.min req (2^30)=req) by (apply Z.min_l;unfold req,size in *;lia).
  unfold W.gav_read_call_msA. fold dest size req. rewrite small.
  eapply evtF_mono;[exact run|].
  intros ms (i0 & i1 & i2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & i3 & i4 & i5 & i6 & mf & -> & effects).
  do 15 eexists. split;[|exact effects].
  replace (ret_pc back) with back by (apply bv_eq;vm_compute;reflexivity). reflexivity.
Qed.
End Turn.
