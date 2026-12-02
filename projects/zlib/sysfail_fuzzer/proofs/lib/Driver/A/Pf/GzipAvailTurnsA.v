(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Frame SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS SysState GzReadM GzReadFacts GzipAvailBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzReadCopyDP GzLoadKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzLdBytesU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallA GzCallInstSA GzLoadKitF TrampSysStmt2SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipAvailFrameA GzipAvailTurnA GzipRuntimePinA GzAvailLoadWalkPfA GzRdOpsNrLeafPfA.
Import ListNotations. Local Open Scope Z_scope.
Module C:=GzCallInstSA. Module W:=GzAvailLoadWalkPfA. Module F:=GzipAvailFrameA. Module S:=TrampSysStmt2SA.
Local Notation mem:=(word->option byte). Local Notation wz:=(Z_to_bv 64). Local Notation count b:=(Z.of_nat (length b)).
Local Notation back:=(wz (AddrAS.f_gz_avail+552)). Local Notation ablk3:=(AsanCtrl.aptr*Z*Z)%type.
Local Notation weak:=(GzCallA.gz_locale_pinA psegsAS AciLocaleSA.LOCP_SA).
Local Notation strong:=(GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA).
Section Loop.
Context {rc:runConstT} (resv:list (Z*Z)) (T:Z) (L:ABase.alayout) (R:footprint) (st:ModelA.PStateA)
    (d:DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) (lb lib:list ablk3) (fk:list ABase.ablock)
    (lo B p fd ai E top:Z) (obj:ablk3) (old:list byte) (gp tp:word) (fr:bvmap 5 word) (fc:bv 32) (original:mem).
Local Notation base:=(ab3_addr obj). Local Notation cap:=(count old). Local Notation size:=(cap-ai).
Local Notation child:=(wz (top + -176)). Local Notation q:=(bv_unsigned child).
Local Notation window:=(F.writes (q-S.READ_DEPTH_A) q tp (base+ai) size).
Local Notation buf acc:=(GzipAvailBytes.replace_bytes old (Z.to_nat ai) acc).

Record area:Prop := {
  member:In obj lib; starts:AddrAS.img_hi<=base; allocation:cap<=ab3_size obj; below:base+ab3_size obj<=ATOP;
  addressable:amem_rng base cap; width:0<cap<=65536; cursor:0<=ai<=cap;
  handle_start:AddrAS.img_hi<=p; handle_end:p+248<=ATOP; apart:p+248<=base \/ base+cap<=p;
  fd_range:-2^31<=fd<2^31; handle_fp:gz_fpA R p; frame_fp:GzRdOpsNrLeafPfA.nrl_fpA R 176 top
}.
Definition ready acc sy er m :=
  F.pre resv S.READ_DEPTH_A T L R m st (F.state d sy er) lb lib fk back child tp fc lo B /\
  weak m tp /\ (strong original tp -> strong m tp) /\
  rw_cells psegsAS m base [CB (length old) (buf acc)] /\ shz psegsAS m base cap /\
  gz_blkA m p /\ rw_cells psegsAS m (p+28) [C4 (wz fd)] /\
  count acc<=size /\ 0<=er<2^31 /\ munch window original m /\ wmono psegsAS original m.
Definition head acc sy er ms :=
  exists m ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
    ms=W.gav_loop_msA p ai base cap E (count acc) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m top /\
    ready acc sy er m.
Definition exit (r:Z) (acc:list Z) sy er ms :=
  exists m t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
    ms=W.gav_at_msA (AddrAS.f_gz_avail+(if r<=?0 then 552 else 608)) p ai base cap E (count acc)
      back gp tp t0 t1 t2 (wz r) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m top /\
    ready acc sy er m /\ -1<=r /\ (0<r->count acc=size).

Lemma turn : area -> forall acc sy er ms, head acc sy er ms -> SysState.sys_wf sy ->
  let '(r,er',bytes,sy'):=SysState.sys_read sy er fd (Z.min (size-count acc) GzReadM.GZ_LOAD_MAX) false in
  evtF psegsAS R (fun ms'=>if r<=?0 then exit r acc sy' er' ms'
    else if count acc+r<?size then head (acc++bytes) sy' er' ms' else exit r (acc++bytes) sy' er' ms') ms.
Proof.
  intros region acc sy er ms (m & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & ->
    & pre & pin & keep_pin & content & shadow & block & descriptor & sofar & errno & previous & oldwm) wf.
  destruct region as [listed above fits below app width cursor pbelow pend apart fd32 cover frame].
  assert (sz:length (buf acc)=length old) by (apply GzipAvailBytes.size;lia).
  pose proof pre as [(_ & _ & _ & _ & _ & sysp & _ & _ & floor & _) (thread & _)].
  pose proof (C.gzc_sys_pre_lawA _ _ _ _ _ _ sysp) as (_ & _ & space).
  change (ATOP+4096<=lo) in floor. change (lo<=q-S.READ_DEPTH_A) in space.
  assert (fixed:0<AddrAS.img_hi /\ TrampSysStmt.SYS_END AddrAS.d_fabsent<=AddrAS.img_hi /\
    errno_addr (wz C.gzc_RATPA)+4<=AddrAS.img_hi /\ AddrAS.img_hi<=SHB)
    by (repeat split;first [apply Z.leb_le;reflexivity|apply Z.ltb_lt;reflexivity]).
  set (n:=size-count acc). change GzReadM.GZ_LOAD_MAX with (2^30). rewrite Z.min_l by (unfold n;lia).
  pose proof (GzReadFacts.sys_read_ret_len sy er fd n false wf) as full.
  pose proof (GzReadFacts.sys_read_len sy er fd n false ltac:(unfold n;lia)) as limit.
  pose proof (GzLdBytesU.sys_read_nonpos_nil sy er fd n false ltac:(unfold n;lia)) as no_bytes.
  pose proof (GzReadCopyDP.sys_read_neg sy er fd n false ltac:(unfold n;lia)) as negative.
  pose proof (GzReadCopyDP.sys_read_erange sy er fd n false errno) as er_bound.
  destruct (SysState.sys_read sy er fd n false) as [[[r er'] bytes] sy'] eqn:system.
  cbn [fst snd] in limit,no_bytes,negative.
  pose proof (GzipAvailTurnA.read resv T L R m st (F.state d sy er) lb lib fk lo B obj (buf acc) ai (count acc) fd p E top
    ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc r er' bytes sy') as read.
  cbv zeta in read. rewrite sz in read. specialize (read pre pin listed above fits below (conj shadow app) cursor width
    ltac:(lia) fd32 content ltac:(unfold W.gav_loop_preA;repeat first [assumption|split;[lia|]|split;[assumption|]] )
    ltac:(change (SysState.sys_read sy (bv_unsigned (wz er)) fd n false=(r,er',bytes,sy'));rewrite unsigned_lit by lia;exact system)).
  eapply evtF_cut;[exact read|].
  intros ms (i0 & i1 & i2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & i3 & i4 & i5 & i6 & mf & -> &
    changed & mono & written & clean & fresh & pinned & keep).
  assert (widen:munch window m mf).
  { eapply munch_weaken;[|exact changed]. intros x out;unfold F.writes in *;cbn [outside] in *;intuition lia. }
  assert (next:ready (acc++bytes) sy' er' mf).
  { unfold ready. split;[exact fresh|]. split;[exact pinned|]. split;[intuition|].
    split.
    - unfold GzipAvailTransferA.replace_bytes in written. replace (Z.to_nat (ai+count acc)) with (Z.to_nat ai+length acc)%nat in written by lia.
      rewrite GzipAvailBytes.append in written by lia. exact written.
    - split;[exact clean|]. split.
      + eapply gz_blkA_munch;[intuition lia| |exact block|exact widen].
        intros y band. unfold F.writes,TrampSysStmt.errno_ivl. rewrite thread. cbn [outside].
        pose proof (@ATOP_lo rc);unfold amem_rng,HIGHMEM_LO,SHB in *;intuition lia.
      + split.
        * eapply rw_cells_transport;[exact descriptor|exact widen|exact mono|].
          unfold F.writes,TrampSysStmt.errno_ivl. rewrite thread. cbn [disjoint_from cells_size csize];intuition lia.
        * split;[rewrite length_app,Nat2Z.inj_add;unfold n in *;lia|]. split;[exact er_bound|].
          split;[eapply munch_trans|eapply wmono_trans];eassumption. }
  destruct (r<=?0) eqn:stopped.
  - specialize (no_bytes (proj1 (Z.leb_le _ _) stopped)). subst bytes;rewrite app_nil_r in next.
    apply evtF_done. exists mf,i0,i1,i2,b1,b2,b3,b4,b5,b6,b7,i3,i4,i5,i6;rewrite stopped.
    split;[reflexivity|]. split;[exact next|]. apply Z.leb_le in stopped. split;[destruct (Z_lt_ge_dec r 0);[specialize (negative ltac:(lia))|];lia|lia].
  - pose proof (proj1 (Z.leb_gt _ _) stopped) as pos. specialize (full pos).
    assert (total:count (acc++bytes)=count acc+r) by (rewrite length_app,Nat2Z.inj_add;lia).
    destruct (count acc+r<?size) eqn:more.
    + eapply evtF_mono;[eapply W.gz_avail_read_more_walkA;first [exact frame|apply (proj1 (Z.ltb_lt _ _) more)|lia]|].
      intros ms ->. exists mf,back,i0,i1,i2,(wz r),(wz r),b2,b3,b4,b5,b6,b7,i3,i4,i5,i6.
      rewrite total. split;[reflexivity|exact next].
    + eapply evtF_mono;[eapply W.gz_avail_read_enough_walkA;first [exact frame|apply (proj1 (Z.ltb_ge _ _) more)|unfold n in *;lia]|].
      intros ms ->. exists mf,i0,i1,i2,(wz r),b2,b3,b4,b5,b6,b7,i3,i4,i5,i6. rewrite stopped,total.
      split;[reflexivity|]. split;[exact next|]. apply Z.ltb_ge in more. unfold n in *;lia.
Qed.

Theorem run acc sy er ms : area -> head acc sy er ms -> SysState.sys_wf sy -> count acc<size ->
  evtF psegsAS R (fun final=>let '(r,bytes,sy',er'):=GzLoadKitP.load_run (S (Z.to_nat size)) fd size acc sy er in exit r bytes sy' er' final) ms.
Proof. intros region. apply GzLoadKitF.load_loop_evtF. intros a s e m ready_ wf _. exact (turn region a s e m ready_ wf). Qed.

Theorem from_empty sy er ms : area -> head [] sy er ms -> SysState.sys_wf sy ->
  evtF psegsAS R (fun final=>let '(r,bytes,sy',er'):=GzLoadKitP.load_run (S (Z.to_nat size)) fd size [] sy er in exit r bytes sy' er' final) ms.
Proof.
  intros region initial wf. destruct (Z.eq_dec size 0) as [empty|room];[|eapply run;[exact region|exact initial|exact wf|pose proof (cursor region);cbn;lia]].
  pose proof (turn region [] sy er ms initial wf) as step.
  rewrite empty in step |- *. cbn [Z.to_nat GzLoadKitP.load_run length Z.of_nat Z.sub Z.min] in step |- *.
  pose proof (GzReadFacts.sys_read_ret_len sy er fd 0 false wf) as poslen.
  pose proof (GzReadFacts.sys_read_len sy er fd 0 false (Z.le_refl _)) as size0.
  replace (Z.min (0-Z.of_nat 0) GzReadM.GZ_LOAD_MAX) with 0 in step |- * by reflexivity.
  destruct (SysState.sys_read sy er fd 0 false) as [[[r e] bytes] s] eqn:outcome.
  cbn [fst snd] in size0. assert (done_:(r<=?0)=true) by (apply Z.leb_le;destruct (Z_lt_ge_dec 0 r);[specialize (poslen ltac:(lia))|];lia).
  rewrite done_ in step |- *. exact step.
Qed.
End Loop.
