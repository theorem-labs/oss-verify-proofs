(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadAfterErrorBudgetA.
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Mem Cells Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require RunDraw DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipReadFileReloadModel GzipReadFileRetryModel GzipReadFileModel GzipReadFileEofModel GzBoundS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2 GzReadP TrampSysStmt SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzDpostMonoA GzDpostSeqA GzReadSAW2 GzCallA GzCallInstSA GzRepsCA GzWriteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AciLocaleSA AInstanceFSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFileStartFrameA GzipReadFilePostA GzipReadFileFrameA
  GzipReadFileRetryExitA GzipReadFileHandleA GzipRuntimePinA GzWriteIdlePfA.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module H := AMalloc_iface.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Local Notation thread := (wz C.gzc_RATPA).
Local Notation tc := GzipReadAfterErrorBudgetA.remaining.
Local Notation pre := GzipReadFileStartFrameA.pre.
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation pin := (GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA).
Local Notation state := GzipReadFileFrameA.state.
Local Notation X d lib p g n := (fun a=>gzfpA (bmapA (DState.d_blocks d) lib) p g a \/ GzReadP.in_buf io n a).
Module Load := GzipReadFileReloadModel.
Module Retry := GzipReadFileRetryModel.
Module Exit := GzipReadFileRetryExitA.
Module File := GzipReadFileHandleA.
Local Notation count bs := (Z.of_nat (length bs)).
Local Notation lm d lib := (bmapA (DState.d_blocks d) lib).
Local Notation cleared := GzipReadFileStartFrameA.cleared.
Section Context.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation post := (@GzCallA.gz_call_postA rc psegsAS (H.AHEAP AI) (C.gzc_apresA AI)
  C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).


Local Lemma join_post D L R lb lib fk sp tp X lo fc B m0 m1 m2 st d1 d2 :
  post D sp tp L R lb lib fk X lo m0 st d1 m1 lib fc B R ->
  post D sp tp L R lb lib fk X lo m1 st d2 m2 lib fc B R ->
  post D sp tp L R lb lib fk X lo m0 st d2 m2 lib fc B R.
Proof.
  intros one two. eapply GzDpostMonoA.gz_call_post_monoA;[apply C.gzc_apres_monoA| |].
  - eapply GzDpostSeqA.gz_call_post_transA;[apply C.gzc_apres_transA|apply C.gzc_apres_monoA|apply C.gzc_apres_listA|exact one|exact two].
  - intros a [hit|hit];exact hit.
Qed.



Theorem finish_window_budget T D L R first mid final st d lb lib fk ra sp tp fc lo B p g n prior bytes r sy err :
  let off:=count prior in let len:=n-off in let dm:=cleared d in let d2:=state d sy err in
  let out:=Load.returned g r bytes in
  4416<=D -> off+count bytes<=n -> n<=32768 -> File.room g (count bytes) -> gz_mode g=GZ_READ ->
  post D sp tp L R lb lib fk (X d lib p g n) lo first st dm mid lib fc B R ->
  pre resv D T L R mid st dm lb lib fk ra sp tp fc lo B -> pin mid tp -> handle mid dm lib p (gz_set_again 0 g) ->
  munch (Exit.writes (bv_unsigned sp) tp off len p r) mid final -> wmono psegsAS mid final ->
  mem_inv psegsAS final -> stk psegsAS final lo (bv_unsigned sp) ->
  C.gzc_sys_cellsA final sy -> rw_cells psegsAS final (C.gzc_errno_addrA tp) [C4 (wz err)] ->
  rw_cells psegsAS final (p+16) [C8 (wz (gz_pos g+count bytes))] -> Exit.eof_fields final p r ->
  post D sp tp L R lb lib fk (X d lib p g n) lo first st d2 final lib fc B R /\
  GzCallA.gz_lkeepA d d2 lib lib /\ gz_in_heapA (lm d2 lib) out lib /\
  GzCallA.gz_bkeepA d d2 lib (gzfpA (lm d lib) p g) /\
  GzReadSAW2.rd_hpostW2A GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA snd p (prior++bytes,out) final (lm d2 lib) /\
  GzReadSAW2.blk_mkeepA g out (lm d lib) (lm d2 lib).
Proof.
  intros off len dm d2 out deep fit width room mode header parent pinned active writes wm valid stack sys errno position fields.
  pose proof parent as [(heap & _) (thread_eq & _)]. subst tp.
  assert (size:0<=off /\ 0<=count bytes) by (unfold off;lia).
  assert (wide:munch ((io,io+n)::(bv_unsigned sp-4416,bv_unsigned sp)::
      (TrampSysStmt.PLAN_TAB AddrAS.d_fabsent,TrampSysStmt.SYS_END AddrAS.d_fabsent)::TrampSysStmt.errno_ivl thread::Exit.stores p r) mid final).
  { intros a outside_all;apply writes. unfold Exit.writes,Exit.stores in *;destruct (r=?0);
    cbn [app outside] in outside_all |- *;unfold len;clear -outside_all size;intuition lia. }
  assert (stores:Forall (fun iv:Z*Z=>p<=fst iv /\ snd iv<=p+248) (Exit.stores p r)).
  { unfold Exit.stores;destruct (r=?0);repeat constructor;cbn;lia. }
  pose proof (GzipReadFilePostA.restore resv D T L R mid final st dm lb lib fk ra sp thread fc lo B n p (gz_set_again 0 g)
    4416 (Exit.stores p r) sy err ltac:(lia) ltac:(lia) parent (proj1 pinned) active stores wide wm valid stack sys errno) as last.
  replace (state dm sy err) with d2 in last by (destruct d;reflexivity).
  change (post D sp thread L R lb lib fk (X d lib p g n) lo mid st d2 final lib fc B R) in last.
  split;[exact (join_post D L R lb lib fk sp thread (X d lib p g n) lo fc B first mid final st dm d2 header last)|].
  destruct active as [[rep1 [reader _]] owned]. destruct (reader mode) as (rh & wq & ui & _ & copy).
  pose proof (GzWriteIdlePfA.gzwi_in_heap_app (lm dm lib) (gz_set_again 0 g) lb lib owned) as all_owned.
  assert (above:ATOP<=bv_unsigned sp-4416).
    { pose proof parent as [(_ & _ & _ & _ & _ & system & _ & _ & floor & _) _].
      destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ system) as (_ & _ & lower). change (ATOP+4096<=lo) in floor;lia. }
  unfold out,Load.returned,Load.advanced,Load.ready. unfold Exit.stores in wide.
  destruct (Z.eqb_spec r 0) as [->|positive].
  - destruct (fields eq_refl) as [at_eof past].
    destruct (File.eof_window L R st dm lb lib fk mid final p (gz_set_again 0 g) n (count bytes)
      (bv_unsigned sp-4416) (bv_unsigned sp) sy err (prior++bytes) heap rep1 all_owned rh wq ui copy room
      ltac:(lia) width above wide wm position at_eof past) as (hpost & live & mapped & kept & stable).
    split;[exact kept|]. split;[exact live|]. split;[exact stable|]. split;[exact hpost|exact mapped].
  - assert (edits:munch (File.writes (bv_unsigned sp-4416) (bv_unsigned sp) n p) mid final).
    { intros a outside_all;apply wide. unfold File.writes,TrampSysStmt.errno_ivl in *;cbn [outside] in *;tauto. }
    destruct (File.result_window L R st dm lb lib fk mid final p (gz_set_again 0 g) n (count bytes)
      (bv_unsigned sp-4416) (bv_unsigned sp) sy err (prior++bytes) heap rep1 all_owned rh wq ui copy room
      ltac:(lia) width above edits wm position) as (hpost & live & mapped & kept & stable).
    split;[exact kept|]. split;[exact live|]. split;[exact stable|]. split;[exact hpost|exact mapped].
Qed.

Definition finish_window := finish_window_budget tc.

End Context.
