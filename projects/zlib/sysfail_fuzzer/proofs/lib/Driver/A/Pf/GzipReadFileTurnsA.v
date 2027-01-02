(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Walk Mem Cells Frame Arr Tac ZBridge SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS SysState GzReadM GzReadFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP GzReadCopyDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS ArmStmtSA GzCallA GzOpenSA GzCallInstSA GzLoadKitF
  TrampSysStmt2SA stage_siteSA_io_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface AInstanceFSA ABase AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA GzipReadFileLoopA GzipReadFileCallA
  GzipReadFileFrameA GzRdOpsNrPfA.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module H := AMalloc_iface.
Module F := GzipReadFrameA.
Module W := GzipReadFileLoopA.
Module Sys := TrampSysStmt2SA.
Module P := TrampSysStmt.
Module File := GzipReadFileFrameA.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Local Notation pc k := (AddrAS.f_gz_read+k).
Local Notation back := (wz (pc 1308)).
Local Notation depth := Sys.READ_DEPTH_A.
Local Notation low := (P.PLAN_TAB AddrAS.d_fabsent).
Local Notation high := (P.SYS_END AddrAS.d_fabsent).
Local Notation count bs := (Z.of_nat (length bs)).
Local Notation octets bs := (map (Z_to_bv 8) bs).
Local Ltac num := first [apply Z.leb_le;reflexivity|apply Z.ltb_lt;reflexivity|reflexivity].

Definition writes_at (sp tp:word) offset n := [(bv_unsigned sp-depth,bv_unsigned sp);(low,high);(io+offset,io+offset+n);P.errno_ivl tp].
Definition writes (sp tp:word) n := Eval cbv beta delta [writes_at] in (writes_at sp tp 0 n).
Section Loop.
Context {rc:runConstT} (resv:list (Z*Z)) (T:Z) (L:ABase.alayout) (R:footprint) (st:ModelA.PStateA)
  (base:DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj)
  (lb lib:list (AsanCtrl.aptr*Z*Z)) (fk:list ABase.ablock) (lo B p fd:Z).
Local Notation pin := (GzCallA.gz_locale_pinA psegsAS AciLocaleSA.LOCP_SA).
Local Notation AI := AInstanceFSA.AI_SA.
#[local] Abbreviation pre := (@GzOpenSA.cpreA rc (H.AHEAP AI) C.gzc_sched_repA C.gzc_rauxv_okA
  C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA
  ArmStmtSA.atraces_okA (fun l=>H.aresv_ok l resv)).

Section Offset.
Context (offset n SP:Z)
  (s5 s8 gp tp:word) (fr:bvmap 5 word) (fc:bv 32) (before:word->option byte).
Local Notation dst := (io+offset).
Local Notation sp := (wz (SP-272)).

Definition memory_at (acc:list Z) sy er m :=
  pre depth T L R m st (File.state base sy er) lb lib fk back sp tp fc lo B /\ pin m tp /\
  W.grd_loop_preA p fd n (count acc) m R SP /\ 0<=er<2^31 /\
  rw_cells psegsAS m dst [CB (length acc) (octets acc)] /\
  (exists junk,rw_cells psegsAS m (dst+count acc) [CB (Z.to_nat (n-count acc)) junk]) /\
  munch (writes_at sp tp offset n) before m /\ wmono psegsAS before m.

Definition head_at acc sy er ms :=
  exists m ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
    ms=F.grd_ms2A (pc 1256) p (wz n) (wz dst) (wz n) s5 s8 (wz (count acc)) ra gp tp
        t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m SP /\ memory_at acc sy er m.

Definition exit_at r acc sy er ms :=
  exists m t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
    ms=(if r<=?0 then F.grd_ms2A (pc 1308) p (wz n) (wz dst) (wz n) s5 s8 (wz (count acc)) back gp tp
      t0 t1 t2 (wz r) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m SP
    else F.grd_ms2A (pc 1000) p (wz n) (wz dst) (wz n) s5 s8 (wz (count acc)) back gp tp
      t0 t1 t2 (wz 0) (wz r) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m SP) /\
    memory_at acc sy er m /\ -1<=r /\ (0<r -> count acc=n).

Lemma turn_at : 0<=offset -> offset+n<=32768 -> AddrAS.img_hi<=p -> p+248<=ATOP ->
  forall acc sy er ms,head_at acc sy er ms -> SysState.sys_wf sy -> count acc<n ->
  let '(r,er',bs,sy'):=SysState.sys_read sy er fd (Z.min (n-count acc) GzReadM.GZ_LOAD_MAX) false in
  evtF psegsAS R (fun ms'=>if r<=?0 then exit_at r acc sy' er' ms' else
      if count acc+r<?n then head_at (acc++bs) sy' er' ms' else exit_at r (acc++bs) sy' er' ms') ms.
Proof.
  intros start width lower upper acc sy er ms (m & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & -> &
    ready & locale & loop & errno & prefix & (junk & suffix) & previous & oldwm) wf more.
  set (got:=count acc) in *. pose proof loop as (part & bound & signed & fdwidth & descriptor & block & frame & fp).
  rewrite Z.min_l by (unfold GzReadM.GZ_LOAD_MAX;lia).
  pose proof (GzReadFacts.sys_read_len sy er fd (n-got) false ltac:(lia)) as len.
  pose proof (GzReadFacts.sys_read_ret_len sy er fd (n-got) false wf) as size.
  pose proof (GzReadCopyDP.sys_read_erange sy er fd (n-got) false errno) as errno'.
  pose proof (GzReadCopyDP.sys_read_neg sy er fd (n-got) false ltac:(lia)) as negative.
  destruct (SysState.sys_read sy er fd (n-got) false) as [[[r er'] bs] sy'] eqn:read. cbn [fst snd] in len,negative.
  pose proof (GzipReadFileCallA.call_at resv T L R m st (File.state base sy er) lb lib fk lo B p fd offset n got SP
    s5 s8 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc junk r er' bs sy'
    start ltac:(lia) width loop ready suffix) as call.
  specialize (call ltac:(change (SysState.sys_read sy (bv_unsigned (wz er)) fd (n-got) false=(r,er',bs,sy'));
    rewrite unsigned_lit by lia;exact read)).
  eapply evtF_cut;[exact call|].
  intros ms (i0 & i1 & i2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & i3 & i4 & i5 & i6 & final & -> &
     raw & wm & valid & stack & syscells & errcell & out & clean).
  destruct (File.next_at resv T L R m final st (File.state base sy er) lb lib fk back sp tp fc lo B offset n got sy' er'
     start ltac:(lia) width ready locale raw wm valid stack clean syscells errcell) as (ready' & locale' & changed).
  change (pre depth T L R final st (File.state base sy' er') lb lib fk back sp tp fc lo B) in ready'.
  change (munch (writes_at sp tp offset n) m final) in changed.
  pose proof ready as [(_ & _ & _ & _ & _ & sys & _ & _ & floor & _) (thread & _)].
  pose proof (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room).
  change (ATOP+4096<=lo) in floor. pose proof (@GzRdOpsNrPfA.atop_geoA rc) as (above & _).
  assert (fixed:high<=AddrAS.img_hi /\ io+32768<=low /\ io+32768<=SHB /\ high<=SHB /\
    io+32768<=errno_addr (wz C.gzc_RATPA) /\ errno_addr (wz C.gzc_RATPA)+4<=AddrAS.img_hi /\ AddrAS.img_hi<=SHB)
    by (repeat split;num).
  assert (fd':rw_cells psegsAS final (p+28) [C4 (wz fd)]).
  { eapply rw_cells_transport;[exact descriptor|exact changed|exact wm|]. unfold writes_at,P.errno_ivl;rewrite thread;cbn [disjoint_from cells_size csize];intuition lia. }
  assert (block':gz_blkA final p).
  { eapply gz_blkA_munch;[lia| |exact block|exact changed].
    intros x band. unfold writes_at,P.errno_ivl;rewrite thread;cbn [outside];intuition lia. }
  assert (prefix':rw_cells psegsAS final dst [CB (length acc) (octets acc)]).
  { eapply rw_cells_transport;[exact prefix|exact raw|exact wm|].
    unfold Sys.stk_shadow_ivlA. assert (sh:SHB<=shadow_of (bv_unsigned sp-depth)).
    { unfold shadow_of;rewrite Z.shiftr_div_pow2 by lia. lia. }
    rewrite thread. cbn [disjoint_from cells_size csize]. rewrite Nat.add_0_r. fold got. intuition lia. }
  specialize (out ltac:(lia)). change (rw_cells psegsAS final (dst+got)
    ([CB (length bs) (octets bs)]++[CB (Z.to_nat (n-got)-length bs) (skipn (length bs) junk)])) in out.
  apply Stdio_pure.rw_cells_app in out as [chunk tail]. cbn [cells_size csize] in tail. rewrite Nat.add_0_r in tail.
  assert (fresh:forall acc', count acc'<=n -> rw_cells psegsAS final dst [CB (length acc') (octets acc')] ->
      (exists rest,rw_cells psegsAS final (dst+count acc') [CB (Z.to_nat (n-count acc')) rest]) -> memory_at acc' sy' er' final).
  { intros acc' upto data spare. unfold memory_at. split;[exact ready'|]. split;[exact locale'|]. split.
    - unfold W.grd_loop_preA;repeat first [assumption|solve [lia]|split].
    - split;[exact errno'|]. split;[exact data|]. split;[exact spare|]. split;[eapply munch_trans|eapply wmono_trans];eassumption. }
  assert (ret:ret_pc back=back) by (apply bv_eq;vm_compute;reflexivity). rewrite ret.
  destruct (r<=?0) eqn:end_.
  - apply evtF_done. exists final,i0,i1,i2,y1,y2,y3,y4,y5,y6,y7,i3,i4,i5,i6.
    rewrite end_. split;[reflexivity|]. split.
    + apply fresh;[exact bound|exact prefix'|]. fold got. exists (octets bs++skipn (length bs) junk).
      replace (Z.to_nat (n-got)) with (length bs+(Z.to_nat (n-got)-length bs))%nat at 1 by lia.
      eapply stage_siteSA_io_proof.rw_cells_CB_appA;eassumption.
    + apply Z.leb_le in end_. split;[destruct (Z_lt_ge_dec r 0);[specialize (negative ltac:(lia))|];lia|lia].
  - pose proof (proj1 (Z.leb_gt _ _) end_) as positive. pose proof (size positive) as bytes.
    assert (total:count (acc++bs)=got+r) by (rewrite length_app,Nat2Z.inj_add;unfold got;lia).
    assert (next:memory_at (acc++bs) sy' er' final).
    { apply fresh;[lia| |].
      - rewrite length_app,map_app. eapply stage_siteSA_io_proof.rw_cells_CB_appA;eassumption.
      - exists (skipn (length bs) junk). rewrite total. replace (dst+(got+r)) with (dst+got+count bs) by lia.
        replace (Z.to_nat (n-(got+r))) with (Z.to_nat (n-got)-length bs)%nat by lia. exact tail. }
    destruct (got+r<?n) eqn:short.
    + eapply evtF_mono;[eapply W.gz_read_read_more_walkA;first [eassumption|apply Z.ltb_lt;exact short]|].
      intros ms ->. exists final,back,i0,i1,i2,(wz r),(wz r),y2,y3,y4,y5,y6,y7,i3,i4,i5,i6. rewrite total;auto.
    + eapply evtF_mono;[eapply W.gz_read_read_enough_walkA;first [eassumption|apply Z.ltb_ge;exact short|lia]|].
      intros ms ->. exists final,i0,i1,i2,y1,y2,y3,y4,y5,y6,y7,i3,i4,i5,i6. rewrite total,end_.
      apply Z.ltb_ge in short. split;[reflexivity|]. split;[exact next|]. split;lia.
Qed.

Theorem run_at acc sy er ms : 0<=offset -> offset+n<=32768 -> AddrAS.img_hi<=p -> p+248<=ATOP ->
  head_at acc sy er ms -> SysState.sys_wf sy -> count acc<n ->
  evtF psegsAS R (fun final=>let '(r,bytes,sy',er'):=GzLoadKitP.load_run (S (Z.to_nat n)) fd n acc sy er
     in exit_at r bytes sy' er' final) ms.
Proof. intros start width low_p high_p. apply GzLoadKitF.load_loop_evtF. exact (turn_at start width low_p high_p). Qed.

Theorem run_empty_at sy er junk ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 :
  0<=offset -> 0<n /\ offset+n<=32768 -> AddrAS.img_hi<=p -> p+248<=ATOP -> SysState.sys_wf sy -> 0<=er<2^31 ->
  pre depth T L R before st (File.state base sy er) lb lib fk back sp tp fc lo B -> pin before tp ->
  W.grd_loop_preA p fd n 0 before R SP -> rw_cells psegsAS before dst [CB (Z.to_nat n) junk] ->
  evtF psegsAS R (fun final=>let '(r,bytes,sy',er'):=GzLoadKitP.load_run (S (Z.to_nat n)) fd n [] sy er
    in exit_at r bytes sy' er' final)
    (F.grd_ms2A (pc 1256) p (wz n) (wz dst) (wz n) s5 s8 (wz 0) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
      t3 t4 t5 t6 fr fc before SP).
Proof.
  intros start width lower upper wf errno ready locale loop data.
  eapply run_at;try solve [assumption|cbn;lia].
  exists before,ra,t0,t1,t2,a0,a1,a2,a3,a4,a5,a6,a7,t3,t4,t5,t6. split;[reflexivity|].
  unfold memory_at;cbn [length Z.of_nat map]. split;[exact ready|]. split;[exact locale|]. split;[exact loop|]. split;[exact errno|].
  split;[exact (stage_siteSA_io_proof.rw_cells_CB_prefixA before dst 0 (Z.to_nat n) junk data)|].
  rewrite Z.add_0_r,Z.sub_0_r. split;[now exists junk|]. split;[apply munch_refl|apply wmono_refl].
Qed.
End Offset.

Context (n SP:Z) (s5 s8 gp tp:word) (fr:bvmap 5 word) (fc:bv 32) (before:word->option byte).
Local Notation sp := (wz (SP-272)).

 
Definition memory acc sy er m := Eval cbv beta delta [memory_at writes_at] in
  (memory_at 0 n SP tp fc before acc sy er m).
Definition head acc sy er ms := Eval cbv beta delta [head_at memory_at writes_at] in
  (head_at 0 n SP s5 s8 gp tp fr fc before acc sy er ms).
Definition exit r acc sy er ms := Eval cbv beta delta [exit_at memory_at writes_at] in
  (exit_at 0 n SP s5 s8 gp tp fr fc before r acc sy er ms).

Lemma turn : n<=32768 -> AddrAS.img_hi<=p -> p+248<=ATOP ->
  forall acc sy er ms,head acc sy er ms -> SysState.sys_wf sy -> count acc<n ->
  let '(r,er',bs,sy'):=SysState.sys_read sy er fd (Z.min (n-count acc) GzReadM.GZ_LOAD_MAX) false in
  evtF psegsAS R (fun ms'=>if r<=?0 then exit r acc sy' er' ms' else
      if count acc+r<?n then head (acc++bs) sy' er' ms' else exit r (acc++bs) sy' er' ms') ms.
Proof. exact (turn_at 0 n SP s5 s8 gp tp fr fc before ltac:(lia)). Qed.

Theorem run acc sy er ms : n<=32768 -> AddrAS.img_hi<=p -> p+248<=ATOP ->
  head acc sy er ms -> SysState.sys_wf sy -> count acc<n ->
  evtF psegsAS R (fun final=>let '(r,bytes,sy',er'):=GzLoadKitP.load_run (S (Z.to_nat n)) fd n acc sy er
     in exit r bytes sy' er' final) ms.
Proof. exact (run_at 0 n SP s5 s8 gp tp fr fc before acc sy er ms ltac:(lia)). Qed.

Theorem run_empty sy er junk ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 :
  0<n<=32768 -> AddrAS.img_hi<=p -> p+248<=ATOP -> SysState.sys_wf sy -> 0<=er<2^31 ->
  pre depth T L R before st (File.state base sy er) lb lib fk back sp tp fc lo B -> pin before tp ->
  W.grd_loop_preA p fd n 0 before R SP -> rw_cells psegsAS before io [CB (Z.to_nat n) junk] ->
  evtF psegsAS R (fun final=>let '(r,bytes,sy',er'):=GzLoadKitP.load_run (S (Z.to_nat n)) fd n [] sy er
    in exit r bytes sy' er' final)
    (F.grd_ms2A (pc 1256) p (wz n) (wz io) (wz n) s5 s8 (wz 0) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
      t3 t4 t5 t6 fr fc before SP).
Proof.
  exact (run_empty_at 0 n SP s5 s8 gp tp fr fc before sy er junk ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 ltac:(lia)).
Qed.
End Loop.
