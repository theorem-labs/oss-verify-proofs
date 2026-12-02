(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Cells Walk Frame Arr ZBridge SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS SysState GzReadM GzReadFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzLdBytesU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP GzReadCopyDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA GzHandleSA StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzLoadKitF GzCallA GzCallInstSA GzStateA TrampSysStmt2SA stage_siteSA_io_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AciLocaleSA AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ASpKitSA ShzBandSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFetchFileA GzipFetchFileFrameA GzipFetchFileServiceA
  GzipOpenSystemA GzipReadFileFrameA GzipRuntimePinA WriterCommitA GzRdOpsNrPfA.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module F := GzipFetchFileFrameA.
Module W := GzipFetchFileA.
Module Sys := TrampSysStmt2SA.
Module P := TrampSysStmt.
Local Notation wz := (Z_to_bv 64).
Local Notation count bs := (Z.of_nat (length bs)).
Local Notation octets bs := (map (Z_to_bv 8) bs).
Local Notation pc k := (AddrAS.f_gz_fetch+k).
Local Notation back := (wz (pc 808)).
Local Notation depth := Sys.READ_DEPTH_A.
Local Notation low := (P.PLAN_TAB AddrAS.d_fabsent).
Local Notation high := (P.SYS_END AddrAS.d_fabsent).
Local Notation pin := (GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA).
Local Ltac num := first [apply Z.leb_le;reflexivity|apply Z.ltb_lt;reflexivity|reflexivity].
Local Notation ablk3 := (AsanCtrl.aptr*Z*Z)%type.
Section Turns.
Context {rc:runConstT} (resv:list (Z*Z)) (T:Z) (L:ABase.alayout) (R:footprint) (st:ModelA.PStateA)
  (base:DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj)
  (lb lib:list ablk3) (fk:list ABase.ablock) (lo B p fd:Z) (self obj:ablk3) (n:Z)
  (sp gp tp:word) (fr:bvmap 5 word) (fc:bv 32) (before:word->option byte).
Local Notation out := (LibBlkMapA.ab3_addr obj).
Local Notation E := (C.gzc_errno_addrA tp).
Local Notation X := (F.writes sp tp p out n).
Local Notation state := (GzipReadFileFrameA.state base).
Local Notation pre m sy er := (F.pre resv depth T L R m st (state sy er) lb lib fk back sp tp fc lo B).

Section Suffix.
Variable original : option (list byte).
Definition suffix (acc:list Z) m :=
  let cells spare:=rw_cells psegsAS m (out+count acc) [CB (Z.to_nat (n-count acc)) spare] in
  match original with Some bytes=>cells (skipn (length acc) bytes) | None=>exists spare,cells spare end.

Local Lemma suffix_get (acc:list Z) m : suffix acc m ->
  exists spare,rw_cells psegsAS m (out+count acc) [CB (Z.to_nat (n-count acc)) spare] /\
    forall bytes,original=Some bytes -> spare=skipn (length acc) bytes.
Proof.
  unfold suffix. destruct original as [bytes|].
  - intros data. exists (skipn (length acc) bytes);split;[exact data|intros b [= ->];reflexivity].
  - intros (spare & data). exists spare;split;[exact data|discriminate].
Qed.

Local Lemma suffix_put (acc:list Z) spare m :
  rw_cells psegsAS m (out+count acc) [CB (Z.to_nat (n-count acc)) spare] ->
  (forall bytes,original=Some bytes -> spare=skipn (length acc) bytes) -> suffix acc m.
Proof.
  unfold suffix. intros data right. destruct original as [bytes|];[rewrite <- (right bytes eq_refl);exact data|now exists spare].
Qed.

Definition memory_with (acc:list Z) sy er m :=
  pre m sy er /\ pin m tp /\ gz_blkA m p /\ GzStateA.blk_shA m out n /\
  rw_cells psegsAS m p [C4 (wz (count acc))] /\ rw_cells psegsAS m (p+28) [C4 (wz fd)] /\
  count acc<=n /\ 0<=er<2^31 /\ rw_cells psegsAS m out [CB (length acc) (octets acc)] /\
  suffix acc m /\
  munch X before m /\ wmono psegsAS before m.

Definition head_with acc sy er ms :=
  exists m ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
    ms=W.load_state (pc 760) p out n ra sp gp tp t0 t1 t2 E a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m /\
    memory_with acc sy er m.

Definition exit_with r acc sy er ms :=
  exists m t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
    ms=(if r<=?0
        then W.load_state (pc 808) p out n back sp gp tp t0 t1 t2 E (wz r) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m
        else W.load_state (pc 1004) p out n back sp gp tp t0 t1 t2 E (wz (count acc)) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m) /\
    memory_with acc sy er m /\ -1<=r /\ (0<r -> count acc=n).

Lemma turn_with : 0<n<=GzReadM.GZ_LOAD_MAX -> -2^31<=fd<2^31 -> gz_fpA R p -> F.allocations lib self obj p n ->
  forall acc sy er ms, head_with acc sy er ms -> SysState.sys_wf sy -> count acc<n ->
  let '(r,er',bs,sy'):=SysState.sys_read sy er fd (Z.min (n-count acc) GzReadM.GZ_LOAD_MAX) false in
  evtF psegsAS R (fun ms'=>if r<=?0 then exit_with r acc sy' er' ms' else
    if count acc+r<?n then head_with (acc++bs) sy' er' ms' else exit_with r (acc++bs) sy' er' ms') ms.
Proof.
  intros width fd32 fp objects acc sy er ms (m & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 &
    t3 & t4 & t5 & t6 & -> & ready & pinned & block & owned & have & descriptor & upto & errno & prefix &
    tail0 & previous & oldwm) wf more.
  destruct (suffix_get _ _ tail0) as (junk & writable_tail & tail_bytes).
  pose proof objects as (self_in & addr & hsize & obj_in & osize & habove & oabove & apart).
  set (got:=count acc) in *. assert (nonneg:0<=got) by (unfold got;lia).
  pose proof ready as [(heap & _ & _ & _ & ceiling & system & _ & _ & floor & _ & _ & _ & zero & _ & (_ & _ & image & _) & _)
      (thread & _ & _ & _ & B47 & _)].
  pose proof (C.gzc_sys_pre_lawA _ _ _ _ _ _ system) as (_ & _ & room).
  change (ATOP+4096<=lo) in floor. pose proof (@GzRdOpsNrPfA.atop_geoA rc) as (atophigh & _).
  pose proof (@ATOP_hi rc) as atopmax.
  assert (below:forall k,In k lib -> LibBlkMapA.ab3_addr k+LibBlkMapA.ab3_size k<=ATOP).
  { intros k member. assert (listed:In (GzCallA.to_ablockS k) (GzCallA.gz_blocksA lb lib fk))
       by (apply in_or_app;left;apply in_map,in_or_app;now right).
    exact (proj2 (proj2 (C.gzc_aheap_below_lawA AInstanceFSA.AI_SA _ _ _ _ _ _ heap listed))). }
  pose proof (below obj obj_in) as obelow. pose proof (below self self_in) as hbelow;rewrite addr in hbelow.
  assert (fixed:0<AddrAS.img_hi /\ 0<=low /\ high<=AddrAS.img_hi /\ AddrAS.img_hi<=SHB /\ errno_addr (wz C.gzc_RATPA)+4<=AddrAS.img_hi /\ 0<=errno_addr (wz C.gzc_RATPA))
    by (repeat split;num).
  change (0<n<=2^30) in width. change GzReadM.GZ_LOAD_MAX with (2^30). rewrite Z.min_l by lia.
  pose proof (GzReadFacts.sys_read_len sy er fd (n-got) false ltac:(lia)) as len.
  pose proof (GzReadFacts.sys_read_ret_len sy er fd (n-got) false wf) as size.
  pose proof (GzReadCopyDP.sys_read_erange sy er fd (n-got) false errno) as errno'.
  pose proof (GzReadCopyDP.sys_read_neg sy er fd (n-got) false ltac:(lia)) as negative.
  destruct (SysState.sys_read sy er fd (n-got) false) as [[[r er'] bs] sy'] eqn:read. cbn [fst snd] in len,negative.
  pose proof (GzipFetchFileServiceA.read resv T L R m st (state sy er) lb lib fk lo B p obj n got fd E ra sp gp tp
      t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc junk r er' bs sy') as call.
  cbv zeta in call. rewrite Z.min_l in call by lia.
  specialize (call ready block fp fd32 ltac:(lia) ltac:(lia) have descriptor obj_in oabove osize obelow owned writable_tail
    ltac:(change (SysState.sys_read sy (bv_unsigned (wz er)) fd (n-got) false=(r,er',bs,sy'));
      rewrite unsigned_lit by lia;exact read)).
  eapply evtF_cut;[exact call|].
  intros ms (i0 & i1 & i2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & i3 & i4 & i5 & i6 & final & -> &
    raw & wm & valid & stack & syscells & errcell & data & clean).
  set (W':=[(bv_unsigned sp-depth,bv_unsigned sp);(low,high);(out+got,out+got+(n-got));P.errno_ivl tp]).
  assert (actual:munch W' m final).
  { eapply (GzipOpenSystemA.strip_shadow_writes sp depth);[unfold depth in *;lia|change (0<4144);lia|lia|exact zero|exact clean|].
    intros x outside';apply raw. clear -outside'. unfold W',P.errno_ivl,Sys.stk_shadow_ivlA in *;cbn [outside] in outside' |- *;tauto. }
  assert (changed:munch X m final).
  { eapply munch_weaken;[|exact actual]. intros x outside';clear -nonneg more outside';unfold F.writes,W',P.errno_ivl in *;
      cbn [outside] in *;intuition lia. }
  pose proof owned as (osh & orange). pose proof block as (_ & _ & hrange).
  assert (legal:ASpKitSA.win_amem X).
  { unfold F.writes,P.errno_ivl. rewrite thread. clear -width floor room ceiling B47 atophigh fixed orange hrange.
    constructor;[cbn [fst snd];right;lia|]. constructor;[cbn [fst snd];left;lia|].
    constructor;[cbn [fst snd];left;lia|]. constructor;[cbn [fst snd];unfold amem_rng in *;intuition lia|].
    constructor;[cbn [fst snd];unfold amem_rng in *;intuition lia|constructor]. }
  assert (handle_block:forall mf,munch X m mf -> gz_blkA mf p).
  { intros mf ch. eapply gz_blkA_munch;[lia| |exact block|exact ch]. intros x band. unfold F.writes,P.errno_ivl;rewrite thread.
    clear -band floor room fixed atophigh orange hrange. cbn [outside];unfold amem_rng in *;intuition lia. }
  assert (have1:rw_cells psegsAS final p [C4 (wz got)]).
  { eapply rw_cells_transport;[exact have|exact actual|exact wm|]. unfold W',P.errno_ivl;rewrite thread.
    clear -fixed floor room hbelow habove hsize apart nonneg more;cbn [disjoint_from cells_size csize];intuition lia. }
  assert (prefix1:rw_cells psegsAS final out [CB (length acc) (octets acc)]).
  { eapply rw_cells_transport;[exact prefix|exact actual|exact wm|]. unfold W',P.errno_ivl;rewrite thread.
    cbn [disjoint_from cells_size csize];rewrite Nat.add_0_r;fold got. clear -fixed floor room obelow oabove osize more;intuition lia. }
  specialize (data ltac:(change (out+got<>0);lia)). change (rw_cells psegsAS final (out+got)
    ([CB (length bs) (octets bs)]++[CB (Z.to_nat (n-got)-length bs) (skipn (length bs) junk)])) in data.
  apply Stdio_pure.rw_cells_app in data as [chunk tail]. cbn [cells_size csize] in tail. rewrite Nat.add_0_r in tail.
  assert (fresh:forall mf acc', count acc'<=n -> rw_cells psegsAS mf p [C4 (wz (count acc'))] ->
      rw_cells psegsAS mf out [CB (length acc') (octets acc')] ->
      suffix acc' mf ->
      munch X m mf -> wmono psegsAS m mf -> mem_inv psegsAS mf -> stk psegsAS mf lo (bv_unsigned sp) ->
      C.gzc_sys_cellsA mf sy' -> rw_cells psegsAS mf E [C4 (wz er')] -> memory_with acc' sy' er' mf).
  { intros mf acc' count' field bytes spare ch mono inv full syc enc.
    destruct (F.next resv T L R st (state sy er) lb lib fk sp tp fc lo B p n self obj m mf sy' er'
      objects ready pinned ch mono inv full syc enc) as (fresh_ready & fresh_pin).
    unfold memory_with. split;[exact fresh_ready|]. split;[exact fresh_pin|]. split;[exact (handle_block _ ch)|]. split.
    - split;[eapply ShzBandSA.shz_munch_bandSA;[exact osh|exact ch|exact legal|lia|lia|lia]|exact orange].
    - split;[exact field|]. split;[eapply rw_cells_transport;[exact descriptor|exact ch|exact mono|
        unfold F.writes,P.errno_ivl;rewrite thread;clear -fixed floor room hbelow hsize habove apart;cbn [disjoint_from cells_size csize];intuition lia]|].
      split;[exact count'|]. split;[exact errno'|]. split;[exact bytes|]. split;[exact spare|].
      split;[eapply munch_trans|eapply wmono_trans];eassumption. }
  assert (ret:ret_pc back=back) by (apply bv_eq;vm_compute;reflexivity). rewrite ret.
  destruct (r<=?0) eqn:stopped.
  - apply evtF_done. exists final,i0,i1,i2,y1,y2,y3,y4,y5,y6,y7,i3,i4,i5,i6. rewrite stopped. split;[reflexivity|]. split.
    + eapply fresh;first [eassumption|idtac]. apply suffix_put with (spare:=junk);[|exact tail_bytes].
      pose proof (GzLdBytesU.sys_read_nonpos_nil sy er fd (n-got) false ltac:(lia)) as empty.
      rewrite read in empty. specialize (empty (proj1 (Z.leb_le _ _) stopped)). cbn [fst snd] in empty;subst bs.
      cbn [length skipn] in tail. rewrite Nat.sub_0_r,Z.add_0_r in tail;exact tail.
    + apply Z.leb_le in stopped. split;[destruct (Z_lt_ge_dec r 0);[specialize (negative ltac:(lia))|];lia|lia].
  - pose proof (proj1 (Z.leb_gt _ _) stopped) as positive. pose proof (size positive) as bytes.
    assert (total:count (acc++bs)=got+r) by (rewrite length_app,Nat2Z.inj_add;unfold got;lia).
    assert (filled:rw_cells psegsAS final out [CB (length (acc++bs)) (octets (acc++bs))]).
    { rewrite length_app,map_app. eapply stage_siteSA_io_proof.rw_cells_CB_appA;eassumption. }
    eapply evtF_mono;[eapply W.positive with (p:=p)(capacity:=n)(got:=got);
      first [exact (handle_block _ changed)|exact fp|exact image|eassumption|lia]|].
    intros ms (mf & -> & have2 & store & wm2 & inv2).
    assert (changes:munch X m mf).
    { eapply munch_trans;[exact changed|eapply munch_weaken;[|exact store]]. intros x off;clear -off;unfold F.writes,P.errno_ivl in *;cbn [outside] in *;tauto. }
    pose proof (wmono_trans _ _ _ _ wm wm2) as mono.
    assert (next:memory_with (acc++bs) sy' er' mf).
    { eapply fresh;[lia|rewrite total;exact have2| | |exact changes|exact mono|exact inv2| | |].
      - eapply rw_cells_transport;[exact filled|exact store|exact wm2|]. cbn [disjoint_from cells_size csize];rewrite Nat.add_0_r,total;clear -apart len bytes nonneg;intuition lia.
      - apply suffix_put with (spare:=skipn (length bs) junk).
        2:{ intros initial ident;rewrite (tail_bytes _ ident),skipn_skipn,length_app;f_equal;lia. }
        rewrite total. replace (out+(got+r)) with (out+got+count bs) by lia.
        replace (Z.to_nat (n-(got+r))) with (Z.to_nat (n-got)-length bs)%nat by lia.
        eapply rw_cells_transport;[exact tail|exact store|exact wm2|]. cbn [disjoint_from cells_size csize];rewrite Nat.add_0_r;clear -apart len bytes nonneg more;intuition lia.
      - eapply WriterCommitA.stack_up;[exact stack|exact wm2|]. pose proof (@ATOP_lo rc). unfold ATOP_MIN in *;lia.
      - eapply SysCellsP.sys_cells_magree;[exact (DrvAgree.magree_of_munch psegsAS _ _ _ store wm2)| |exact syscells].
        intros x range. change (low<=x<high) in range;cbn [outside];clear -range habove fixed;intuition lia.
      - eapply rw_cells_transport;[exact errcell|exact store|exact wm2|]. rewrite thread;cbn [disjoint_from cells_size csize];clear -fixed habove;intuition lia. }
    destruct (got+r<?n) eqn:more_read.
    + exists mf,back,i0,i1,i2,(wz (got+r)),(wz got),y2,y3,y4,y5,y6,y7,i3,i4,i5,i6.
      split;[reflexivity|exact next].
    + exists mf,i0,i1,i2,(wz got),y2,y3,y4,y5,y6,y7,i3,i4,i5,i6. rewrite stopped,total. split;[reflexivity|].
      apply Z.ltb_ge in more_read. split;[exact next|]. split;lia.
Qed.

Theorem run_with acc sy er ms : 0<n<=GzReadM.GZ_LOAD_MAX -> -2^31<=fd<2^31 -> gz_fpA R p -> F.allocations lib self obj p n ->
  head_with acc sy er ms -> SysState.sys_wf sy -> count acc<n ->
  evtF psegsAS R (fun final=>let '(r,bytes,sy',er'):=GzLoadKitP.load_run (S (Z.to_nat n)) fd n acc sy er in exit_with r bytes sy' er' final) ms.
Proof. intros limit fd32 fp allocation. apply GzLoadKitF.load_loop_evtF. exact (turn_with limit fd32 fp allocation). Qed.

Theorem run_empty_with sy er junk (unchanged:forall b,original=Some b -> junk=b) ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 :
  0<n<=GzReadM.GZ_LOAD_MAX -> -2^31<=fd<2^31 -> gz_fpA R p -> F.allocations lib self obj p n ->
  SysState.sys_wf sy -> 0<=er<2^31 -> pre before sy er -> pin before tp ->
  gz_blkA before p -> GzStateA.blk_shA before out n ->
  rw_cells psegsAS before p [C4 (wz 0)] -> rw_cells psegsAS before (p+28) [C4 (wz fd)] ->
  rw_cells psegsAS before out [CB (Z.to_nat n) junk] ->
  evtF psegsAS R (fun final=>let '(r,bytes,sy',er'):=GzLoadKitP.load_run (S (Z.to_nat n)) fd n [] sy er
     in exit_with r bytes sy' er' final)
    (W.load_state (pc 760) p out n ra sp gp tp t0 t1 t2 E a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc before).
Proof.
  intros width fd32 fp allocation wf errno ready pinned block output have field data.
  eapply run_with;[exact width|exact fd32|exact fp|exact allocation| |exact wf|cbn;lia].
  exists before,ra,t0,t1,t2,a0,a1,a2,a3,a4,a5,a6,a7,t3,t4,t5,t6. split;[reflexivity|].
  unfold memory_with;cbn [length Z.of_nat map]. split;[exact ready|]. split;[exact pinned|]. split;[exact block|].
  split;[exact output|]. split;[exact have|]. split;[exact field|]. split;[lia|]. split;[exact errno|].
  split;[exact (stage_siteSA_io_proof.rw_cells_CB_prefixA before out 0 (Z.to_nat n) junk data)|].
  split;[apply suffix_put with (spare:=junk);[cbn;rewrite Z.add_0_r,Z.sub_0_r;exact data|exact unchanged]|]. split;[apply munch_refl|apply wmono_refl].
Qed.
End Suffix.

Definition memory := memory_with None.
Definition head := head_with None.
Definition exit := exit_with None.
Definition turn := turn_with None.
Definition run := run_with None.
Definition run_empty sy er junk := run_empty_with None sy er junk ltac:(discriminate).
Definition run_exact sy er junk := run_empty_with (Some junk) sy er junk ltac:(congruence).
End Turns.
