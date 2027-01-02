(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState Mem Step Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS ArmStmtSA GzDpostSeqA GzStrCntA GzCallA GzCallInstSA
  StrErrorStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA ABase AMalloc_iface AciLocaleSA StrCntCloseSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzipErrorDeniedA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipRuntimePinA GzRdOpsNrPfA.
Import ListNotations.
Local Open Scope Z_scope.
Module H := AMalloc_iface.
Module C := GzCallInstSA.
Local Notation wz := (Z_to_bv 64).
Local Notation pin := (GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA).
Local Notation count := (StrErrorStmtSA.lsan_cnt (wz C.gzc_RATPA)).
Local Notation thread := (wz C.gzc_RATPA).
Section Frame.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation pre := (@GzCallA.gz_call_preA rc psegsAS AddrAS.img_lo AddrAS.img_hi (H.AHEAP AI) C.gzc_sched_repA
  C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA
  ArmStmtSA.atraces_okA (fun l=>H.aresv_ok l resv)).
Local Notation post := (@GzCallA.gz_call_postA rc psegsAS (H.AHEAP AI) (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
  C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).
Local Ltac num := first [apply Z.leb_le;reflexivity|apply Z.ltb_lt;reflexivity|reflexivity].


Lemma restore depth ticks L R m final st d lb lib fk ra sp fc lo B width :
  let top:=bv_unsigned sp in 0<depth -> width<=depth ->
  pre depth ticks L R m st d lb lib fk ra sp thread fc lo B -> pin m thread ->
  munch [(top-width,top);(count,count+4)] m final -> wmono psegsAS m final -> mem_inv psegsAS final ->
  stk psegsAS final lo top -> rw_cells psegsAS final count [C4 (wz 0)] ->
  pre depth ticks L R final st d lb lib fk ra sp thread fc lo B /\ pin final thread /\
  post depth sp thread L R lb lib fk (fun _=>False) lo m st d final lib fc B R /\
  (forall id b n,In (ABase.mkABlock (ABase.ABHeap id) b n) (GzCallA.gz_blocksA lb lib fk) ->
    0<n /\ (forall a,b<=a<b+n -> final (wz a)=m (wz a) /\ final (wz (shadow_of a))=m (wz (shadow_of a)))).
Proof.
  intros top positive fits before pinned writes wm mi stack final_count.
  pose proof before as [(heap & _ & _ & _ & _ & sys & _ & _ & above & valid & _) _].
  pose proof (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & floor). fold top in floor.
  change (ATOP+4096<=lo) in above. pose proof (@ATOP_lo rc) as atop.
  pose proof GzRdOpsNrPfA.atop_geoA as (highmem & img).
  assert (placement:0<=count /\ count+4<=AddrAS.img_hi /\ AddrAS.img_hi<=SHB /\ AddrAS.img_hi<=HIGHMEM_LO /\
    C.gzc_errno_addrA thread+4<=count) by (repeat split;num).
  assert (low:count+4<=lo) by lia.
  set (mid:=fun x:word=>if ((count<=?bv_unsigned x) && (bv_unsigned x<?count+4))%bool then m x else final x).
  assert (inside:forall x:word,count<=bv_unsigned x<count+4 -> mid x=m x).
  { intros x range;unfold mid. rewrite (proj2 (Z.leb_le count (bv_unsigned x)) (proj1 range)),(proj2 (Z.ltb_lt (bv_unsigned x) (count+4)) (proj2 range));reflexivity. }
  assert (outside:forall x:word,~(count<=bv_unsigned x<count+4) -> mid x=final x).
  { intros x away;unfold mid. destruct ((count<=?_) && (_<?_))%bool eqn:test;[|reflexivity].
    apply Bool.andb_true_iff in test;destruct test as [l h]. apply Z.leb_le in l;apply Z.ltb_lt in h;lia. }
  assert (wm1:wmono psegsAS m mid) by (intros x;unfold wview,mid;destruct ((count<=?_) && (_<?_))%bool;
    [tauto|apply wm]).
  assert (wm2:wmono psegsAS mid final) by (intros x;unfold wview,mid;destruct ((count<=?_) && (_<?_))%bool;
    [apply wm|tauto]).
  assert (mi1:mem_inv psegsAS mid).
  { intros x b;unfold mid;destruct ((count<=?_) && (_<?_))%bool;[apply valid|apply mi]. }
  assert (stack_writes:munch [(top-width,top)] m mid).
  { intros x [away _]. destruct (Z_le_dec count (bv_unsigned x)),(Z_lt_dec (bv_unsigned x) (count+4)).
    - apply inside;lia.
    - rewrite (outside x ltac:(lia)). apply writes; split;[exact away|];split;[change (~(count<=bv_unsigned x<count+4));lia|exact I].
    - rewrite (outside x ltac:(lia)). apply writes; split;[exact away|];split;[change (~(count<=bv_unsigned x<count+4));lia|exact I].
    - rewrite (outside x ltac:(lia)). apply writes; split;[exact away|];split;[change (~(count<=bv_unsigned x<count+4));lia|exact I]. }
  assert (counter_writes:munch [(count,count+4)] mid final).
  { intros x [away _];symmetry;apply outside;exact away. }
  assert (s1:stk psegsAS mid lo top).
  { destruct stack as (lo0 & hi & writable). split;[exact lo0|]. split;[exact hi|]. intros a band.
    assert (same:mid (wa a)=final (wa a)) by (apply outside;rewrite wa_unsigned by lia;lia).
    unfold wview,mrd;rewrite same. exact (writable a band). }
  assert (p1:post depth sp thread L R lb lib fk (fun _=>False) lo m st d mid lib fc B R).
  { eapply (GzDpostSeqA.gz_call_post_frameA psegsAS AddrAS.img_lo AddrAS.img_hi (H.AHEAP AI) (C.gzc_apresA AI)
      C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA
      C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSA.atraces_okA
      (fun l=>H.aresv_ok l resv) (C.gzc_pre_frameA AI _ _) C.gzc_sys_pre_lawA C.gzc_errno_cell_lawA
      (C.gzc_aheap_below_lawA AI) (C.gzc_apres_stk_lawA AI));
      [exact before| |exact mi1|exact s1].
    split;[exact wm1|]. intros x away;fold top in away;apply stack_writes;split;[change (~ (top-width<=bv_unsigned x<top));lia|exact I]. }
  assert (cnt1:rw_cells psegsAS mid count [C4 (wz 0)]).
  { eapply rw_cells_transport;[exact (AInstanceFSA.AI_SA_tp16 _ _ _ _ _ heap)|exact stack_writes|exact wm1|].
    change (disjoint_from [(top-width,top)] count 4);cbn [disjoint_from];intuition lia. }
  assert (result:post depth sp thread L R lb lib fk (fun _=>False) lo m st d final lib fc B R).
  { refine (GzStrCntA.gz_strcnt_postA psegsAS (H.AHEAP AI) (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
      C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA
      StrCntCloseSA.gzc_strcnt_keep_AI_SA (C.gzc_apres_transA AI) (C.gzc_aheap_above_imgA AI) depth sp thread L R R
      lb lib lib fk (fun _=>False) lo B m mid final st st d fc (wz 0) eq_refl low _ _ _ _ heap p1 counter_writes wm2 mi cnt1 final_count).
    all: fold top;first [left;lia|lia]. }
  destruct (GzipErrorDeniedA.after_effect resv depth ticks L R R m final st st d d lb lib lib fk ra sp thread fc fc lo B _
    before pinned result ltac:(tauto) eq_refl eq_refl eq_refl positive) as (next & pin').
  split;[exact next|]. split;[exact pin'|]. split;[exact result|].
  intros id b n member.
  pose proof (H.AI_block_bounds AI _ _ _ _ _ _ heap member) as (bl & _ & bh).
  pose proof (H.AI_block AI _ _ _ _ _ _ _ _ heap member) as (sz & _).
  change (ABase.AIMG_HI<=b) in bl. change (b+n<=ATOP) in bh. change ABase.AIMG_HI with AddrAS.img_hi in bl.
  split;[lia|]. intros a band. assert (bounded:0<=a<2^47) by lia.
  assert (sh:SHB<=shadow_of a<HIGHMEM_LO) by (unfold shadow_of,SHB,HIGHMEM_LO;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
  split;apply writes.
  - change (~(top-width<=bv_unsigned (wa a)<top) /\ ~(count<=bv_unsigned (wa a)<count+4) /\ True).
    rewrite wa_unsigned by lia;intuition lia.
  - change (~(top-width<=bv_unsigned (wa (shadow_of a))<top) /\ ~(count<=bv_unsigned (wa (shadow_of a))<count+4) /\ True).
    rewrite wa_unsigned by (unfold SHB,HIGHMEM_LO in *;lia);intuition lia.
Qed.
End Frame.
