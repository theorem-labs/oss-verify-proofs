(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Walk Arr Frame SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzOpenSA GzCallInstSA TrampSysStmt2SA TrampSysStmt3SA
  F_tramp_sys_read F_tramp_sysm_file_set.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require BufferSourceA GzipOpenSystemA GzipReadFrameA GzipReadFileLoopA.
Import ListNotations. Local Open Scope Z_scope.
Module F := GzipReadFrameA.
Module C := GzCallInstSA.
Module P := TrampSysStmt.
Module S := TrampSysStmt2SA.
Module H := AMalloc_iface.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Local Notation back := (wz (AddrAS.f_gz_read+1308)).
Local Notation depth := S.READ_DEPTH_A.
Section Call.
Context {rc:runConstT}.
Local Notation AI := AInstanceFSA.AI_SA.
#[local] Abbreviation pre := (@GzOpenSA.cpreA rc (H.AHEAP AI) C.gzc_sched_repA C.gzc_rauxv_okA
  C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA
  ArmStmtSA.atraces_okA).
Lemma destination_at R m offset n got : 0<=offset -> 0<=got<n -> offset+n<=32768 ->
  rng R AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo) ->
  rng R (shadow_of AddrAS.img_lo) (shadow_of AddrAS.img_hi-shadow_of AddrAS.img_lo) ->
  glob_shzSA m -> S.buf_asanA m R (io+offset+got) (n-got).
Proof.
  intros start part length image shade globals.
  destruct (BufferSourceA.image_geometry false R m (offset+n) ltac:(change (0<offset+n<=32769);lia)
    image shade globals) as (clean & win & area & shad).
  change (BufferSourceA.ptr false) with io in *.
  right;split;[eapply A_dkitF.shz_sub;[exact clean|lia|lia|lia|lia]|]. split.
  - eapply F_tramp_sysm_file_set.fsk_asan_win_sub;[exact win|lia|lia|lia].
  - split;[eapply F_tramp_sysm_file_set.fsk_win_shad_rng_sub;[exact shad|lia|lia|lia|lia]|].
    eapply rng_sub';[exact area|lia].
Qed.

Lemma destination R m n got : 0<=got<n -> n<=32768 ->
  rng R AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo) ->
  rng R (shadow_of AddrAS.img_lo) (shadow_of AddrAS.img_hi-shadow_of AddrAS.img_lo) ->
  glob_shzSA m -> S.buf_asanA m R (io+got) (n-got).
Proof.
  intros part width. exact (destination_at R m 0 n got (Z.le_refl 0) part width).
Qed.

Lemma static_runtime_at offset n got : 0<=offset -> 0<=got<n -> offset+n<=32768 -> TrampSysStmt3SA.buf_rt_apartA (io+offset+got) (n-got).
Proof.
  intros start part length. right;split.
  - intros x [page|[page|[page|[page|[page|page]]]]];first [left;lia|right;lia].
  - repeat split;first [left;lia|right;lia].
Qed.

Lemma static_runtime n got : 0<=got<n -> n<=32768 -> TrampSysStmt3SA.buf_rt_apartA (io+got) (n-got).
Proof.
  intros part width. exact (static_runtime_at 0 n got (Z.le_refl 0) part width).
Qed.

Lemma read_size k : 0<k<=32768 -> P.read_dst_len k=k.
Proof.
  intros width. unfold P.read_dst_len,SysState.zmin,SysState.SSIZE_MAX,SysState.MAX_RW_COUNT.
  change (2^63-1) with 9223372036854775807.
  destruct (Z.gtb_spec k 9223372036854775807);[lia|]. destruct (Z.ltb_spec k 2147479552);lia.
Qed.

Theorem call_at resv T L R m st d lb lib fk lo B p fd offset n got SP
  s5 s8 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc junk r err bs sy :
  0<=offset -> 0<=got<n -> offset+n<=32768 -> GzipReadFileLoopA.grd_loop_preA p fd n got m R SP ->
  pre (fun layout=>H.aresv_ok layout resv) depth T L R m st d lb lib fk back (wz (SP-272)) tp fc lo B ->
  rw_cells psegsAS m (io+offset+got) [CB (Z.to_nat (n-got)) junk] ->
  SysState.sys_read (DslZlibS.zt_sys (DState.d_t d))
    (bv_unsigned (wz (DslZlibS.zt_errno (DState.d_t d)))) fd (n-got) false=(r,err,bs,sy) ->
  evtF psegsAS R (S.tramp_sys_read_postA back (wz (SP-272)) gp tp (wz p) (wz 4294967295)
    (wz n) (wz (io+offset)) (wz n) s5 (wz (shadow_of p)) (wz (p+16)) s8 (wz got) (wz SHB) (wz (p+28))
    fr fc lo (io+offset+got) (n-got) junk m r err bs sy)
    (F.grd_ms2A (AddrAS.f_gz_read+1256) p (wz n) (wz (io+offset)) (wz n) s5 s8 (wz got) ra gp tp t0 t1 t2
      a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m SP).
Proof.
  intros start part length loop ready data model.
  pose proof (GzipOpenSystemA.interceptor resv depth T L R st d lb lib fk lo B back (wz (SP-272)) tp fc m
    ltac:(change (0<4144);lia) ready) as (ic & image & stkfp & errfp & errmem).
  destruct ready as [(_ & _ & _ & _ & _ & sys & errno & _ & floor & _ & _ & glob & _ & _ & (_ & _ & _ & shade) & _)
                     (thread & _)].
  destruct sys as (cells & stack & room & valid & tab & tp_ok).
  destruct errno as (errcell & errstk & errtab).
  pose proof loop as (_ & _ & _ & fdb & _).
  pose proof (destination_at R m offset n got start part length image shade glob) as dest.
  pose proof (@ATOP_lo rc). change (ATOP+4096<=lo) in floor.
  assert (below : io+32768<=ATOP_MIN /\ io+32768<=P.PLAN_TAB AddrAS.d_fabsent /\
                  io+32768<=errno_addr (wz C.gzc_RATPA)) by (repeat split;apply Z.leb_le;reflexivity).
  eapply evtF_cut;[exact (GzipReadFileLoopA.gz_read_read_call_walkA s5 s8 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
     fr fc m p n (io+offset) fd got R SP loop)|]. intros ms ->. rewrite Z.min_l by lia.
  pose proof (F_tramp_sys_read.tramp_sys_readSA_spec rc R back (wz (SP-272)) gp tp t0 t1 t2 (wz p) (wz 4294967295)
    (wz fd) (wz (io+offset+got)) (wz (n-got)) a3 a4 a5 a6 a7 (wz n) (wz (io+offset)) (wz n) s5 (wz (shadow_of p)) (wz (p+16))
    s8 (wz got) (wz SHB) (wz (p+28)) t3 t4 t5 t6 fr fc m _ _ fd (n-got) junk lo
    cells errcell stack room eq_refl fdb eq_refl ltac:(lia)) as run.
  rewrite (unsigned_lit (io+offset+got)) in run by lia. rewrite read_size in run by lia.
  specialize (run (fun _=>data) valid errstk tab errtab).
  assert (ap : (io+offset+got+(n-got)<=P.PLAN_TAB AddrAS.d_fabsent \/ P.SYS_END AddrAS.d_fabsent<=io+offset+got) /\
    (io+offset+got+(n-got)<=bv_unsigned (wz (SP-272))-depth \/ bv_unsigned (wz (SP-272))<=io+offset+got) /\
    (io+offset+got+(n-got)<=errno_addr tp \/ errno_addr tp+4<=io+offset+got)) by (rewrite thread;repeat split;left;lia).
  specialize (run (fun _=>ap) tp_ok ic errmem (fun _=>dest) (fun _=>static_runtime_at offset n got start part length) image stkfp errfp).
  rewrite (proj2 (Z.eqb_neq (io+offset+got) 0) ltac:(lia)), model in run. exact run.
Qed.

Theorem call resv T L R m st d lb lib fk lo B p fd n got SP
  s5 s8 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc junk r err bs sy :
  0<=got<n -> n<=32768 -> GzipReadFileLoopA.grd_loop_preA p fd n got m R SP ->
  pre (fun layout=>H.aresv_ok layout resv) depth T L R m st d lb lib fk back (wz (SP-272)) tp fc lo B ->
  rw_cells psegsAS m (io+got) [CB (Z.to_nat (n-got)) junk] ->
  SysState.sys_read (DslZlibS.zt_sys (DState.d_t d))
    (bv_unsigned (wz (DslZlibS.zt_errno (DState.d_t d)))) fd (n-got) false=(r,err,bs,sy) ->
  evtF psegsAS R (S.tramp_sys_read_postA back (wz (SP-272)) gp tp (wz p) (wz 4294967295)
    (wz n) (wz io) (wz n) s5 (wz (shadow_of p)) (wz (p+16)) s8 (wz got) (wz SHB) (wz (p+28))
    fr fc lo (io+got) (n-got) junk m r err bs sy)
    (F.grd_ms2A (AddrAS.f_gz_read+1256) p (wz n) (wz io) (wz n) s5 s8 (wz got) ra gp tp t0 t1 t2
      a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m SP).
Proof.
  intros part width. exact (call_at resv T L R m st d lb lib fk lo B p fd 0 n got SP s5 s8 ra gp tp
    t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc junk r err bs sy (Z.le_refl 0) part width).
Qed.
End Call.
