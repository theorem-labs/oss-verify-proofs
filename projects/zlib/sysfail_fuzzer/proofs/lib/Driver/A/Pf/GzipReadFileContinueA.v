(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Mem Cells Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require RunDraw DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2 GzReadP TrampSysStmt SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallA GzCallInstSA GzRepsCA GzWriteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AciLocaleSA AInstanceFSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFileStartFrameA GzipReadFilePostA GzipReadFileFrameA
  GzipReadFrameA GzipReadFileFailureEntryA GzipRuntimePinA GzipReadRetryReportA.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module H := AMalloc_iface.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Local Notation thread := (wz C.gzc_RATPA).
Local Notation tc := GzReadPW2.GZREAD_TICKS_W.
Local Notation pre := GzipReadFileStartFrameA.pre.
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation pin := (GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA).
Local Notation state := GzipReadFileFrameA.state.
Local Notation X d lib p g n := (fun a=>gzfpA (bmapA (DState.d_blocks d) lib) p g a \/ GzReadP.in_buf io n a).
Section Context.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation post := (@GzCallA.gz_call_postA rc psegsAS (H.AHEAP AI) (C.gzc_apresA AI)
  C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).

 
Lemma reenter_budget D T L R m failed final st d lb lib fk ra sp tp fc lo B p g n sy err saved :
  let top:=bv_unsigned sp in let dx:=state d sy err in
  4416<=D -> 0<n<=32768 -> AddrAS.img_hi<=p -> cells_size saved=272%nat ->
  pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> handle m d lib p g ->
  munch (GzipReadFileFailureEntryA.writes top tp n p) m failed -> wmono psegsAS m failed ->
  C.gzc_sys_cellsA failed sy -> rw_cells psegsAS failed (C.gzc_errno_addrA tp) [C4 (wz err)] ->
  munch [(p+16,p+24)] failed final -> wmono psegsAS failed final ->
  GzipReadFrameA.grd_st_preA p final R top lo saved ->
  post D sp tp L R lb lib fk (X d lib p g n) lo m st dx final lib fc B R /\
  pre resv D T L R final st dx lb lib fk ra sp tp fc lo B /\ pin final tp.
Proof.
  intros top dx depth width above size before runtime hand first wm1 sys errno last wm2 ready.
  pose proof before as [(_ & _ & _ & _ & _ & system & _) (thread_eq & _ & even & _ & _ & _ & _ & _ & budget & _)].
  subst tp. destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ system) as (_ & _ & room). fold top in room.
  destruct ready as (_ & (frame & short & valid & geo & _) & _).
  assert (stack:stk psegsAS final lo top).
  { pose proof (stk_release psegsAS final lo (top + -272) _ short frame ltac:(lia)) as release.
    rewrite size in release. change (stk psegsAS final lo (top + -272 + 272)) in release.
    replace (top + -272 + 272) with top in release by ring. exact release. }
  assert (sys':C.gzc_sys_cellsA final sy).
  { eapply SysCellsP.sys_cells_magree;[apply (DrvAgree.magree_of_munch psegsAS _ _ _ last wm2)| |exact sys].
    assert (TrampSysStmt.SYS_END AddrAS.d_fabsent<=AddrAS.img_hi) by (apply Z.leb_le;reflexivity).
    intros a range. change (~(p+16<=a<p+24) /\ True). intuition lia. }
  assert (errno':rw_cells psegsAS final (C.gzc_errno_addrA thread) [C4 (wz err)]).
  { eapply rw_cells_transport;[exact errno|exact last|exact wm2|]. cbn [disjoint_from cells_size csize].
    assert (C.gzc_errno_addrA thread+4<=AddrAS.img_hi) by (apply Z.leb_le;reflexivity). intuition lia. }
  assert (writes:munch ((io,io+n)::(top-4416,top)::(TrampSysStmt.PLAN_TAB AddrAS.d_fabsent,TrampSysStmt.SYS_END AddrAS.d_fabsent)::
      TrampSysStmt.errno_ivl thread::[(p+76,p+80);(p+16,p+24)]) m final).
  { intros a off;transitivity (failed a);[apply last|apply first];unfold GzipReadFileFailureEntryA.writes,TrampSysStmt.errno_ivl in *;cbn [outside] in off |- *;clear -off;intuition lia. }
  pose proof (GzipReadFilePostA.restore resv D T L R m final st d lb lib fk ra sp thread fc lo B n p g 4416
    [(p+76,p+80);(p+16,p+24)] sy err ltac:(lia) ltac:(lia) before (proj1 runtime) hand
    ltac:(repeat constructor;cbn;lia) writes (wmono_trans _ _ _ _ wm1 wm2) valid stack sys' errno') as after.
  split;[exact after|]. eapply (GzipReadRetryReportA.next_budget resv D T T L R R m final st st d dx lb lib lib fk ra sp fc fc lo B p g n ra);
    first [exact even|exact before|exact runtime|exact hand|exact after|exact budget|reflexivity|lia].
Qed.

Lemma reenter D L R m failed final st d lb lib fk ra sp tp fc lo B p g n sy err saved :
  let top:=bv_unsigned sp in let dx:=state d sy err in
  4416<=D -> 0<n<=32768 -> AddrAS.img_hi<=p -> cells_size saved=272%nat ->
  pre resv D tc L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> handle m d lib p g ->
  munch (GzipReadFileFailureEntryA.writes top tp n p) m failed -> wmono psegsAS m failed ->
  C.gzc_sys_cellsA failed sy -> rw_cells psegsAS failed (C.gzc_errno_addrA tp) [C4 (wz err)] ->
  munch [(p+16,p+24)] failed final -> wmono psegsAS failed final ->
  GzipReadFrameA.grd_st_preA p final R top lo saved ->
  post D sp tp L R lb lib fk (X d lib p g n) lo m st dx final lib fc B R /\
  pre resv D tc L R final st dx lb lib fk ra sp tp fc lo B /\ pin final tp.
Proof. exact (reenter_budget D tc L R m failed final st d lb lib fk ra sp tp fc lo B p g n sy err saved). Qed.
End Context.
