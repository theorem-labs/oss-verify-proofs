(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Walk Arr Frame SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg GzHandleSA ShadowA LayoutA ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallInstSA GzOpenSA GzStateA
  TrampSysStmt2SA TrampSysStmt3SA F_tramp_sys_read.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require WriterAreasA GzipOpenSystemA GzipFetchFileA.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module P := TrampSysStmt.
Module S := TrampSysStmt2SA.
Module H := AMalloc_iface.
Local Notation wz := (Z_to_bv 64).
Local Notation back := (wz (AddrAS.f_gz_fetch+808)).
Local Notation depth := S.READ_DEPTH_A.

Lemma read_size k : 0<k<=2^30 -> P.read_dst_len k=k.
Proof.
  intros width. unfold P.read_dst_len,SysState.zmin,SysState.SSIZE_MAX,SysState.MAX_RW_COUNT.
  change (2^63-1) with 9223372036854775807.
  destruct (Z.gtb_spec k 9223372036854775807);[lia|]. destruct (Z.ltb_spec k 2147479552);lia.
Qed.

Section Service.
Context {rc:runConstT}.
Local Notation AI := AInstanceFSA.AI_SA.
#[local] Abbreviation pre := (@GzOpenSA.cpreA rc (H.AHEAP AI) C.gzc_sched_repA C.gzc_rauxv_okA
  C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA
  ArmStmtSA.atraces_okA).

Theorem read resv T L R m st d lb lib fk lo B p obj capacity got fd errno link sp gp tp t0 t1 t2
    a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc junk r err bytes sy :
  let out:=ab3_addr obj in let k:=Z.min (capacity-got) (2^30) in
  pre (fun layout=>H.aresv_ok layout resv) depth T L R m st d lb lib fk back sp tp fc lo B ->
  gz_blkA m p -> gz_fpA R p -> -2^31<=fd<2^31 -> 0<=got<capacity -> capacity<2^31 ->
  rw_cells psegsAS m p [C4 (wz got)] -> rw_cells psegsAS m (p+28) [C4 (wz fd)] ->
  In obj lib -> AddrAS.img_hi<=out -> capacity<=ab3_size obj -> out+ab3_size obj<=ATOP ->
  GzStateA.blk_shA m out capacity -> rw_cells psegsAS m (out+got) [CB (Z.to_nat k) junk] ->
  SysState.sys_read (DslZlibS.zt_sys (DState.d_t d))
    (bv_unsigned (wz (DslZlibS.zt_errno (DState.d_t d)))) fd k false=(r,err,bytes,sy) ->
  evtF psegsAS R (S.tramp_sys_read_postA back sp gp tp (wz p) (wz (shadow_of p+9))
    (wz errno) (wz (shadow_of p+3)) (wz (p+28)) (wz (shadow_of errno)) (wz (p+76))
    (wz out) (wz capacity) (wz 7) (wz (shadow_of p)) (wz (shadow_of p+9))
    fr fc lo (out+got) k junk m r err bytes sy)
    (GzipFetchFileA.load_state (AddrAS.f_gz_fetch+760) p out capacity link sp gp tp t0 t1 t2 errno
      a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m).
Proof.
  intros out k ready block fp fdrange count bound have field listed above size below owned data model.
  destruct (GzipOpenSystemA.interceptor resv depth T L R st d lb lib fk lo B back sp tp fc m
    ltac:(change (0<4144);lia) ready) as (ic & image & stkfp & errfp & errmem).
  destruct ready as [(heap & _ & _ & _ & _ & sys & savederr & _ & floor & _) (thread & _)].
  destruct sys as (cells & stack & room & valid & tab & tp_ok).
  destruct savederr as (errcell & errstk & errtab).
  assert (fits:0<k<=2^30 /\ got+k<=capacity) by (unfold k;lia).
  assert (base:0<=out) by lia. assert (positive:0<k) by lia.
  destruct (WriterAreasA.destination L R _ lb lib fk m obj got k capacity heap listed base
    (proj1 count) (Z.lt_le_incl _ _ positive) (proj2 fits) size below owned) as (_ & datafp & clean).
  destruct (clean positive) as (shade & win & winfp).
  assert (dest:S.buf_asanA m R (out+got) k) by (right;exact (conj shade (conj win (conj winfp datafp)))).
  change (ATOP+4096<=lo) in floor.
  assert (fixed:P.SYS_END AddrAS.d_fabsent<=AddrAS.img_hi /\ errno_addr (wz C.gzc_RATPA)+4<=AddrAS.img_hi)
    by (split;apply Z.leb_le;reflexivity).
  eapply evtF_cut;[eapply GzipFetchFileA.read_call;first [eassumption|exact image]|].
  intros ms ->. fold k.
  pose proof (F_tramp_sys_read.tramp_sys_readSA_spec rc R back sp gp tp t0 t1 t2 (wz p) (wz (shadow_of p+9))
    (wz fd) (wz (out+got)) (wz k) a3 a4 a5 a6 a7 (wz errno) (wz (shadow_of p+3)) (wz (p+28))
    (wz (shadow_of errno)) (wz (p+76)) (wz out) (wz capacity) (wz 7) (wz (shadow_of p)) (wz (shadow_of p+9))
    t3 t4 t5 t6 fr fc m _ _ fd k junk lo cells errcell stack room eq_refl fdrange eq_refl ltac:(lia)) as run.
  pose proof (@ATOP_hi rc) as max. rewrite (unsigned_lit (out+got)) in run by lia.
  rewrite read_size in run by lia. specialize (run (fun _=>data) valid errstk tab errtab).
  assert (ap:(out+got+k<=P.PLAN_TAB AddrAS.d_fabsent \/ P.SYS_END AddrAS.d_fabsent<=out+got) /\
    (out+got+k<=bv_unsigned sp-depth \/ bv_unsigned sp<=out+got) /\
    (out+got+k<=errno_addr tp \/ errno_addr tp+4<=out+got)) by (rewrite thread;split;[right;lia|split;[left;lia|right;lia]]).
  assert (runtime:TrampSysStmt3SA.buf_rt_apartA (out+got) k).
  { right;split;[intros x [page|[page|[page|[page|[page|page]]]]];left;lia|repeat split;left;lia]. }
  specialize (run (fun _=>ap) tp_ok ic errmem (fun _=>dest) (fun _=>runtime) image stkfp errfp).
  rewrite (proj2 (Z.eqb_neq (out+got) 0) ltac:(lia)),model in run. exact run.
Qed.
End Service.
