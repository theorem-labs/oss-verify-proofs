(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Cells Walk Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA ArmStmtSA StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallA GzOpenSA GzCallInstSA TrampSysStmt2SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface AInstanceFSA AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require AciRowsSA GzipErrorDeniedA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipOpenSystemA GzipReadFileFrameA
  GzipRuntimePinA GzCloseRInstA GlobalShadowA.
Import ListNotations. Local Open Scope Z_scope.
Module Sys := TrampSysStmt2SA.
Module P := TrampSysStmt.
Module C := GzCallInstSA.
Module H := AMalloc_iface.
Local Notation wz := (Z_to_bv 64).
Local Notation depth := Sys.READ_DEPTH_A.
Local Notation low := (P.PLAN_TAB AddrAS.d_fabsent).
Local Notation high := (P.SYS_END AddrAS.d_fabsent).
Local Notation pin := (GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA).
Local Notation back := (wz (AddrAS.f_gz_fetch+808)).

Definition writes (sp tp:word) p out n := [(bv_unsigned sp-depth,bv_unsigned sp);(low,high);P.errno_ivl tp;(out,out+n);(p,p+4)].

 
Definition allocations lib self obj p n :=
  In self lib /\ LibBlkMapA.ab3_addr self=p /\ 248<=LibBlkMapA.ab3_size self /\
  In obj lib /\ n<=LibBlkMapA.ab3_size obj /\ AddrAS.img_hi<=p /\ AddrAS.img_hi<=LibBlkMapA.ab3_addr obj /\
  (p+248<=LibBlkMapA.ab3_addr obj \/ LibBlkMapA.ab3_addr obj+n<=p).

Section Frame.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation AI := AInstanceFSA.AI_SA.
Definition pre := @GzOpenSA.cpreA rc (H.AHEAP AI) C.gzc_sched_repA C.gzc_rauxv_okA
  C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA
  ArmStmtSA.atraces_okA (fun l=>H.aresv_ok l resv).
Local Notation post := (@GzOpenSA.cpostA rc (H.AHEAP AI) (C.gzc_apresA AI) C.gzc_sched_repA
  C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).

Lemma next T L R st d lb lib fk sp tp fc lo B p n self obj m final sy er :
  let out:=LibBlkMapA.ab3_addr obj in let X:=fun x=>p<=x<p+4 \/ out<=x<out+n in
  allocations lib self obj p n -> pre depth T L R m st d lb lib fk back sp tp fc lo B -> pin m tp ->
  munch (writes sp tp p out n) m final -> wmono psegsAS m final -> mem_inv psegsAS final -> stk psegsAS final lo (bv_unsigned sp) ->
  C.gzc_sys_cellsA final sy -> rw_cells psegsAS final (C.gzc_errno_addrA tp) [C4 (wz er)] ->
  pre depth T L R final st (GzipReadFileFrameA.state d sy er) lb lib fk back sp tp fc lo B /\ pin final tp.
Proof.
  intros out X (self_in & address & len & obj_in & cap & _) entry pinned changed wm valid stack sys errno.
  assert (listed:forall k, In k lib -> In (GzCallA.to_ablockS k) (GzCallA.gz_blocksA lb lib fk))
    by (intros k member;apply in_or_app;left;apply in_map,in_or_app;now right).
  assert (foreign:forall a,X a -> exists k,In k (lb++lib) /\ LibBlkMapA.ab3_addr k<=a<LibBlkMapA.ab3_addr k+LibBlkMapA.ab3_size k).
  { intros a [in_handle|in_out];[exists self|exists obj];split;[apply in_or_app;now right|lia|
      apply in_or_app;now right|unfold out in *;lia]. }
  pose proof entry as [(_ & _ & _ & _ & _ & sysp & _) _]. destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sysp) as (_ & _ & room).
  assert (after:post depth sp tp L R lb lib fk X lo m st (GzipReadFileFrameA.state d sy er) final lib fc B R).
  { eapply (GzCloseRInstA.gzc_sys_postA AI ArmStmtSA.atraces_okA (fun l=>H.aresv_ok l resv))
      with (ra:=back)(T:=T)(s':=sy)(e':=er).
    all: first [exact entry|exact changed|exact wm|assumption|reflexivity|exact GlobalShadowA.gs_frame_AI_SA
      |solve [rewrite AInstanceFSA.AI_SA_aci;apply AciRowsSA.covb_ok;vm_compute;reflexivity]
      |solve [rewrite AInstanceFSA.AI_SA_aci;split;apply AciRowsSA.covb_ok;vm_compute;reflexivity]|idtac].
    constructor;[left;cbn;lia|]. constructor;[right;right;left;split;[apply Z.ltb_lt;reflexivity|auto]|].
    constructor;[right;right;right;split;reflexivity|]. constructor.
    - right;left;split;[exists obj;split;[now apply listed|cbn [fst snd];unfold out;lia]|intros;right;assumption].
    - constructor;[right;left;split;[exists self;split;[now apply listed|cbn [fst snd];lia]|intros;left;assumption]|constructor]. }
  pose proof (GzipErrorDeniedA.heap_off_pin resv depth T L R m st d lb lib fk back sp tp fc lo B X entry foreign) as off.
  eapply (GzipErrorDeniedA.after_effect resv depth T L R R m final st st d (GzipReadFileFrameA.state d sy er)
    lb lib lib fk back sp tp fc fc lo B X);first [assumption|reflexivity|change (0<4144);lia].
Qed.
End Frame.
