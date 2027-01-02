(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzDpostSeqA AddrAS ArmStmtSA GzCallInstSA GzOpenSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface AInstanceFSA AciLocaleSA .
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzipErrorDeniedA AciRowsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzCloseRInstA GlobalShadowA GzVprintfTopLawsA GzipRuntimePinA.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz:=(Z_to_bv 64).
Local Notation pin:=(GzCallA.gz_locale_pinA psegsAS AciLocaleSA.LOCP_SA).
Local Notation strong:=(GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA).

Definition state {ptr obj:Type} (d:DState.dstate ptr DslZlibS.zt obj) sy err :=
  DState.sd_t d (DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (DState.d_t d) sy) err).
Definition writes (lo hi:Z) (tp:word) (a n:Z) :=
  [(lo,hi);(TrampSysStmt.PLAN_TAB AddrAS.d_fabsent,TrampSysStmt.SYS_END AddrAS.d_fabsent);(a,a+n);TrampSysStmt.errno_ivl tp].

Section Frame.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation AI:=AInstanceFSA.AI_SA.
Definition pre := (@GzOpenSA.cpreA rc (AMalloc_iface.AHEAP AI) GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA
  GzCallInstSA.gzc_errno_preA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA ArmStmtSA.atraces_okA (fun L=>AMalloc_iface.aresv_ok L resv)).
Definition post := (@GzOpenSA.cpostA rc (AMalloc_iface.AHEAP AI) (GzCallInstSA.gzc_apresA AI) GzCallInstSA.gzc_sched_repA
  GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA).
Local Ltac cover := rewrite AInstanceFSA.AI_SA_aci;apply AciRowsSA.covb_ok;vm_compute;reflexivity.
Lemma restore D T L R m m' st d lb lib fk ra sp tp fc lo B low high a n obj sy err :
  pre D T L R m st d lb lib fk ra sp tp fc lo B -> In obj lib ->
  lo<=low -> high<=bv_unsigned sp -> ab3_addr obj<=a -> a+n<=ab3_addr obj+ab3_size obj ->
  munch (writes low high tp a n) m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> stk psegsAS m' lo (bv_unsigned sp) ->
  GzCallInstSA.gzc_sys_cellsA m' sy -> rw_cells psegsAS m' (GzCallInstSA.gzc_errno_addrA tp) [C4 (wz err)] ->
  post D sp tp L R lb lib fk (fun x=>a<=x<a+n) lo m st (state d sy err) m' lib fc B R.
Proof.
  intros call member floor ceiling begin end_ actual mono valid stack sys errno.
  assert (listed:In (GzCallA.to_ablockS obj) (GzCallA.gz_blocksA lb lib fk))
    by (apply in_or_app;left;apply in_map,in_or_app;now right).
  eapply (GzCloseRInstA.gzc_sys_postA AI  ArmStmtSA.atraces_okA (fun L=>AMalloc_iface.aresv_ok L resv))
    with (ra:=ra)(T:=T)(W:=writes low high tp a n)(s':=sy)(e':=err).
  all: first [exact call|assumption|reflexivity|exact GlobalShadowA.gs_frame_AI_SA|solve [cover]|solve [split;cover]|idtac].
  constructor;[left;auto|]. constructor;[right;right;left;split;[apply Z.ltb_lt;reflexivity|auto]|]. constructor.
  - right;left;split;[exists obj;auto|auto].
  - constructor;[right;right;right;split;reflexivity|constructor].
Qed.

Lemma next D T L R m m' st d lb lib fk ra sp tp fc lo B a n obj sy err :
  0<D -> pre D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp ->
  In obj lib -> ab3_addr obj<=a -> a+n<=ab3_addr obj+ab3_size obj ->
  post D sp tp L R lb lib fk (fun x=>a<=x<a+n) lo m st (state d sy err) m' lib fc B R ->
  pre D T L R m' st (state d sy err) lb lib fk ra sp tp fc lo B /\ pin m' tp /\ (strong m tp -> strong m' tp).
Proof.
  intros deep call pinned member begin end_ completed.
  set (X:=fun x=>a<=x<a+n) in *.
  assert (known:forall x,X x -> exists k,In k (lb++lib) /\ ab3_addr k<=x<ab3_addr k+ab3_size k).
  { intros x hit. exists obj;split;[apply in_or_app;now right|unfold X in hit;lia]. }
  pose proof (GzipErrorDeniedA.heap_off_pin resv D T L R m st d lb lib fk ra sp tp fc lo B X call known) as off.
  assert (weak:forall x,GzCallA.gz_locale_fpA AciLocaleSA.LOCP_SA tp x -> ~X x)
    by (intros x where_;apply off;now left).
  pose proof call as [_ (_ & _ & even & _ & _ & _ & _ & _ & ticks & _)].
  assert (result:pre D T L R m' st (state d sy err) lb lib fk ra sp tp fc lo B /\ pin m' tp).
  { eapply (GzDpostSeqA.gz_call_pre_nextA psegsAS AddrAS.img_lo AddrAS.img_hi (AMalloc_iface.AHEAP AI) (GzCallInstSA.gzc_apresA AI)
      GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA GzCallInstSA.gzc_errno_preA GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA
      GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA ArmStmtSA.atraces_okA (fun L=>AMalloc_iface.aresv_ok L resv) AciLocaleSA.LOCP_SA)
      with (X:=X)(D:=D)(TICKS:=T).
    all: first [exact call|exact completed|exact weak|exact pinned|exact even|exact ticks|reflexivity|exact GzCallInstSA.gzc_sys_pre_lawA|exact GzCallInstSA.gzc_sys_nextA|
      exact GzCallInstSA.gzc_errno_nextA|exact GzVprintfTopLawsA.gzv_top_locpin_xsysA|exact GzCallInstSA.gzc_errno_zapartA|
      solve [apply Z.leb_le;reflexivity]|solve [change (DState.d_alloc_n d<=DState.d_alloc_n d);lia]|lia|idtac].
    apply GzCallInstSA.gzc_locpin_apresA;first [solve [split;apply Z.leb_le;reflexivity]|cover]. }
  split;[exact (proj1 result)|]. split;[exact (proj2 result)|]. intros initial.
  exact (proj2 (GzipErrorDeniedA.after_effect resv D T L R R m m' st st d (state d sy err) lb lib lib fk ra sp tp fc fc lo B X
    call initial completed off eq_refl eq_refl eq_refl deep)).
Qed.
End Frame.
