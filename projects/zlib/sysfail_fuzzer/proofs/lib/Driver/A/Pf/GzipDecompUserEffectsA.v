(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipDecompStaticOutputA GzipUserRuntimeFrameA.


From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame Mem Step Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzDcV GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA StackA ShadowA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzCallInstSA SchedRepSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface AInstanceFSA AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_tmallocStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc Require GzInflCallSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipAvailFrameA GzipLookCopyDataA
   GzipDirectMemoryA GzMallocCalleePfA GlobalShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzDeflCvPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require AciRowsSA.
Module Conv:=GzDeflCvPfA.
Local Ltac cover:=rewrite AInstanceFSA.AI_SA_aci;apply AciRowsSA.covb_ok;vm_compute;reflexivity.
Import ListNotations. Local Open Scope Z_scope.
Module C:=GzCallInstSA. Module Call:=GzCallA.
Module M:=GzipUserRuntimeFrameA. Module F:=GzipAvailFrameA.
Module Tr:=A_tmallocStmt. Module Heap:=AMalloc_iface. Module GI:=GzInflCallSA.
Local Notation AI:=AInstanceFSA.AI_SA.
Local Notation segs:=psegsAS.
Local Notation wz:=(Z_to_bv 64).

Lemma covers bl g z ist p inp base dst had used a :
   stdpp.base.NoDup (gz_blks g) -> GzipLookCopyDataA.buffer_locations bl g inp base ->
   gz_strm g=GzInf z ist -> 0<=used<=had ->
   GI.gzi_xA bl (p+136) ist (dst+used) (had-used) a -> (gzfpA bl p g a \/ dst<=a<dst+had) \/ Tr.tm_XA a.
Proof.
  intros unique (bi & ii & bo & oo & ki & ko & off & input & output & ib & ob & cursor & src & internal & lower & ilen & olen)
    stream bound [pv|[(id & obj & contained & hit & inside)|[out|stat]]];[left;left;left;lia| | |now right].
  - left;left;right;exists id,obj;split.
    + right;apply GzStateP.in_owned_strm;rewrite stream;exact contained.
    + destruct (GzDcV.blks_parts g bi ii bo oo (proj1 (stdpp.base.NoDup_ListNoDup _) unique) input output) as [_ separate].
      rewrite stream in separate;exact (conj (proj2 (proj2 (separate _ contained))) (conj hit inside)).
  - left;right;lia.
Qed.

Section Effects.
Context {rc:runConstT}.
Local Lemma extend_client blocks sp a :
  C.gzc_aclientA AI [] sp a -> C.gzc_aclientA AI blocks sp a.
Proof.
  intros [st|[im|[(k & [] & _)|(x & [stack|[image|(k & addr & len & [] & _)]] & eq)]]].
  - now left.
  - right;now left.
  - right;right;right;exists x;split;[now left|exact eq].
  - right;right;right;exists x;split;[right;now left|exact eq].
Qed.

Theorem call_post resv D T L R Rx m mf s d ps ds lb lib fresh fk ra sp tp fc fc' lo B p g z ist inp base dst had used :
  let bl:=bmapA (DState.d_blocks d) lib in let blocks:=Call.gz_blocksA lb lib fk in
  0<=D -> F.pre resv D T L R m s d lb lib fk ra sp tp fc lo B ->
  blk_isA bl (gz_self g) p 248 -> gz_in_heapA bl g (lb++lib) ->
  GzipLookCopyDataA.buffer_locations bl g inp base -> gz_strm g=GzInf z ist -> 0<=used<=had -> GzipDecompStaticOutputA.inside dst had ->
  C.gzc_apresA AI blocks (bv_unsigned sp) (GI.gzi_xA bl (p+136) ist (dst+used) (had-used)) m mf ->
  ITreeAU2.fp_le R Rx -> mem_inv segs mf -> stk segs mf lo (bv_unsigned sp) ->
  Heap.AHEAP AI L Rx (ModelA.psa_m ps) (Call.gz_blocksA lb (fresh++lib) fk) mf ->
  lbl_relA (DState.d_blocks ds) (fresh++lib) -> Call.gz_ids_okA (DState.d_blocks ds) (DState.d_alloc_n ds) ->
  DslZlibS.zt_sys (DState.d_t ds)=DslZlibS.zt_sys (DState.d_t d) ->
  rw_cells segs mf Tr.tm_errno [C4 (wz (DslZlibS.zt_errno (DState.d_t ds)))] ->
  C.gzc_sched_repA mf ds -> RtCellsA.rt_cellsA mf -> GzCallA.gz_xpostA fc' ->
  F.post D sp tp L R lb lib fk (fun a=> gzfpA bl p g a \/ dst<=a<dst+had) lo m ps ds mf (fresh++lib) fc' B Rx.
Proof.
  intros bl blocks nonneg entry self owned locations stream used_ok fixed pres growth valid stack heap1 related ids sy errcell schedule rtc fmt.
  destruct entry as [(heap0 & _ & _ & aux & sp_hi & sy_pre & _ & _ & floor & _ & rt & glob & zero & writable & _)
                     (tls & _ & _ & _ & ceiling & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sy_pre) as (sys0 & _ & depth).
  change (ATOP+4096<=lo) in floor.
  assert (above:ATOP<=bv_unsigned sp) by lia.
  assert (extended:C.gzc_apresA AI blocks (bv_unsigned sp) (fun a=>(gzfpA bl p g a \/ dst<=a<dst+had) \/ Tr.tm_XA a) m mf).
  { intros a within client excluded. apply pres;[exact within|exact client|].
    intros touch;apply excluded,(covers bl g z ist p inp base dst had used a (proj1 owned) locations stream used_ok touch). }
  assert (static:C.gzc_apresA AI [] (bv_unsigned sp) M.writes m mf).
  { intros a within client off;apply extended;[exact within|now apply extend_client|]. intros [[handle|output]|stat];[|apply off;right;unfold GzipDecompStaticOutputA.inside in fixed;lia|apply off;now left].
    destruct (GzipDirectMemoryA.footprint_block bl (lb++lib) g p a self owned handle) as (k & hit & inblock).
    assert (member:In (Call.to_ablockS k) blocks) by (apply in_or_app;left;now apply in_map).
    exact (Conv.dcv_blk_outA AI L R _ blocks m (bv_unsigned sp) k a heap0 member above
      (Conv.dcv_client_nilA AI (bv_unsigned sp) a above client) inblock). }
  assert (sysx:forall a, Tr.tm_XA a -> Call.gz_xsysA C.gzc_sched_fpA C.gzc_errno_addrA C.gzc_sys_fpA tp a).
  { intros a written;unfold Tr.tm_XA,Tr.tm_errno in written. rewrite tls,C.gzc_RATPA_eq.
    destruct written as [tick|errno];[right;right;left;lia|right;left;exact errno]. }
  split;[|exact (conj fmt (conj (proj2 ids) ids))].
  split;[exact (AFpZone.fpk_of_le L R Rx growth)|]. split;[exact valid|]. split;[exact stack|].
  split;[eapply (M.gzm_rauxv_keep AI);first [exact aux|exact static|exact sp_hi|solve [cover]|lia]|].
  split;[exact heap1|]. split;[exact related|]. split.
  { intros a within client off;apply extended;[exact within|exact client|].
    intros [touch|xt];apply off;[now left|right;now apply sysx]. }
  split;[rewrite sy;eapply (M.gzm_sys_keep AI);first [exact sys0|exact static|solve [cover]]|].
  split;[rewrite tls,C.gzc_RATPA_eq;exact errcell|]. split;[exact schedule|].
  split;[intros k old;left;apply in_or_app;now right|]. split.
  { split;[exact rtc|]. destruct (proj2 rt) as (old & str).
    exists (wz 0). eapply (M.gzm_strerr_keep AI);first [exact heap0|exact heap1|exact static|exact str|exact AInstanceFSA.AI_SA_tp16|solve [cover]]. }
  split;[eapply (M.gzm_glob_keep AI);first [exact glob|exact static|exact GlobalShadowA.gs_frame_AI_SA]|].
  eapply (M.gzm_stksh_keep AI);first [exact zero|exact writable|exact static|lia].
Qed.
End Effects.
