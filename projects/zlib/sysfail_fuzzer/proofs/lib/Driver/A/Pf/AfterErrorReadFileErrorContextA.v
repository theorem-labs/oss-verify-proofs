(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadAfterErrorBudgetA.
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Mem Cells Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipReadFileErrorModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS GzReadPW2 GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallA GzDpostSeqA GzCallInstSA GzRepsCA GzWriteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AciLocaleSA AInstanceFSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFileStartFrameA GzipReadFilePostA GzipReadFileFrameA
  GzipReadFrameA GzipReadFileFailureEntryA GzipReadFileFlagA GzipRuntimePinA AfterErrorReadRetryReportA.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module H := AMalloc_iface.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Local Notation thread := (wz C.gzc_RATPA).
Local Notation tc := GzipReadAfterErrorBudgetA.remaining.
Local Notation te := GzOpenS.GZERROR_TICKS.
Local Notation pre := GzipReadFileStartFrameA.pre.
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation pin := (GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA).
Local Notation state := GzipReadFileFrameA.state.
Local Notation X d lib p g n := (fun a=>gzfpA (bmapA (DState.d_blocks d) lib) p g a \/ GzReadP.in_buf io n a).
Section Context.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation post := (@GzCallA.gz_call_postA rc psegsAS (H.AHEAP AI) (C.gzc_apresA AI)
  C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).

Lemma prepare_budget T (enough:te<=T) D L R m mf st d lb lib fk ra sp tp fc lo B p g n sy err saved site :
  let top:=bv_unsigned sp in let q:=top-272 in let dx:=state d sy err in
  4416<=D -> 0<n<=32768 -> gz_mode g=GZ_READ -> gz_again g=0 -> cells_size saved=272%nat ->
  bv_unsigned site mod 2=0 -> pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> handle m d lib p g ->
  GzipReadFrameA.grd_st_preA p mf R top lo saved -> rw_cells psegsAS mf (p+76) [C4 (wz (if err=?11 then 1 else 0))] ->
  C.gzc_sys_cellsA mf sy -> rw_cells psegsAS mf (C.gzc_errno_addrA tp) [C4 (wz err)] ->
  munch (GzipReadFileFailureEntryA.writes top tp n p) m mf -> wmono psegsAS m mf ->
  post D sp tp L R lb lib fk (X d lib p g n) lo m st dx mf lib fc B R /\
  pre resv D te L R mf st dx lb lib fk site sp tp fc lo B /\
  pre resv (D-272) te L R mf st dx lb lib fk site (wz q) tp fc lo B /\ pin mf tp /\
  handle mf dx lib p (GzipReadFileErrorModel.flagged g err).
Proof.
  intros top q dx deep width mode again size even before runtime hand ready flag sys errno writes wm.
  pose proof before as [(heap & _ & _ & _ & _ & relation & _ & _ & floor & _) (thread_eq & _)].
  subst tp. destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ relation) as (_ & _ & room).
  change (ATOP+4096<=lo) in floor. fold top in room.
  destruct ready as (_ & (frame & short & valid & geo & _) & _).
  assert (full:stk psegsAS mf lo top).
  { pose proof (stk_release psegsAS mf lo (top + -272) _ short frame ltac:(lia)) as release.
    rewrite size in release. change (stk psegsAS mf lo (top + -272 + 272)) in release. replace (top + -272 + 272) with top in release by ring. exact release. }
  pose proof (GzipReadFilePostA.restore resv D T L R m mf st d lb lib fk ra sp thread fc lo B n p g 4416 [(p+76,p+80)] sy err
      ltac:(lia) ltac:(lia) before (proj1 runtime) hand ltac:(repeat constructor;cbn;lia) writes wm valid full sys errno) as after.
  split;[exact after|]. fold dx in after.
  pose proof before as [_ (_ & _ & _ & _ & _ & _ & _ & _ & ticks & _)].
  destruct (AfterErrorReadRetryReportA.next_budget resv D T te L R R m mf st st d dx lb lib lib fk ra sp fc fc lo B p g n site even
    ltac:(lia) ltac:(lia) before runtime hand after eq_refl eq_refl ltac:(unfold dx,state;cbn [DState.sd_t DState.d_alloc_n];lia)
      ltac:(change (DState.d_alloc_n d+te<2^31);lia))
    as (parent & runtime').
  split;[exact parent|]. split.
  - eapply (GzDpostSeqA.gz_call_pre_pushA psegsAS AddrAS.img_lo AddrAS.img_hi (H.AHEAP AI) C.gzc_sched_repA C.gzc_rauxv_okA
      C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA
      ArmStmtSA.atraces_okA (fun l=>H.aresv_ok l resv) (C.gzc_pre_frameA AI _ _) C.gzc_sys_pre_lawA C.gzc_sys_pushA C.gzc_errno_pushA
      D te (D-272) te L R mf mf st dx lb lib fk site site sp thread fc q lo B parent).
    all: first [exact even|exact valid|exact short|unfold q,top in *;lia|unfold q,top;replace (bv_unsigned sp-(bv_unsigned sp-272)) with 272 by ring;reflexivity|
      split;[apply wmono_refl|intros;reflexivity]].
  - split;[exact runtime'|]. eapply (GzipReadFileFlagA.result L R st d lb lib fk m mf p g top thread n sy err);first [eassumption|lia|reflexivity].
Qed.

Definition prepare := prepare_budget tc ltac:(unfold te,tc;lia).
End Context.
