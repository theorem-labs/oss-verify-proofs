(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Walk Arr Frame SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallInstSAU GzOpenSAU
  TrampSysStmt2SAU TrampSysStmt3SAU F_tramp_sys_read.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BufferSourceAU GzipOpenSystemAU.
Import ListNotations. Local Open Scope Z_scope.
Module C:=GzCallInstSAU. Module H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module P:=TrampSysStmt. Module S:=TrampSysStmt2SAU.
Local Notation wz:=(Z_to_bv 64). Local Notation depth:=S.READ_DEPTH_A.
Section Input.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation AI:=AInstanceFSAU.AI_SA.
#[local] Abbreviation pre:=(@GzOpenSAU.cpreA rc (H.AHEAP AI) C.gzc_sched_repA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA
 C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA (fun L=>H.aresv_ok L resv)).
Theorem call (T:Z) L R (m:mem) st d lb lib fk (lo B:Z) (offset n fd:Z) (junk:list byte)
  (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)(fr:bvmap 5 word)(fc:bv 32) r err bytes sy :
 let dst:=AddrAUS.d_sc_io+offset in
 pre depth T L R m st d lb lib fk ra sp tp fc lo B ->
 0<=offset -> 0<n -> offset+n<=32768 -> -2^31<=fd<2^31 ->
 rw_cells psegsAUS m dst [CB (Z.to_nat n) junk] ->
 SysState.sys_read (DslZlibS.zt_sys (DState.d_t d)) (bv_unsigned (wz (DslZlibS.zt_errno (DState.d_t d)))) fd n false=(r,err,bytes,sy) ->
 evtF psegsAUS R (S.tramp_sys_read_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc lo dst n junk m r err bytes sy)
  (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz fd) (wz dst) (wz n) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
    fr (wz AddrAUS.f_tramp_sys_read) fc None m (seg_rom psegsAUS)).
Proof.
 intros dst entry offset0 positive finish fdrange data model.
 destruct (GzipOpenSystemAU.interceptor resv depth T L R st d lb lib fk lo B ra sp tp fc m ltac:(change (0<4144);lia) entry)
  as (ic & img & stackfp & errfp & errmem).
 destruct entry as [(_ & _ & _ & _ & _ & sys & savederr & _ & floor & _ & _ & glob & _ & _ & (_ & _ & _ & shade) & _) (thread & _)].
 destruct sys as (cells & stack & room & valid & tab & tpok). destruct savederr as (errcell & errstk & errtab).
 destruct (BufferSourceAU.image_geometry_at false R m offset n offset0 positive ltac:(change (offset+n<=32769);lia) img shade glob)
   as (shadow & window & covered & shfp).
 assert (dest:S.buf_asanA m R dst n) by (right;exact (conj shadow (conj window (conj shfp covered)))).
 assert (fixed:AddrAUS.d_sc_io+32768<=ATOP_MIN /\ AddrAUS.d_sc_io+32768<=P.PLAN_TAB AddrAUS.d_fabsent /\
               AddrAUS.d_sc_io+32768<=errno_addr (wz C.gzc_RATPA)) by (repeat split;apply Z.leb_le;reflexivity).
 pose proof (@ATOP_lo rc).
 change (ATOP+4096<=lo) in floor.
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.F_tramp_sys_read.tramp_sys_readSAU_spec rc R ra sp gp tp t0 t1 t2 s0 s1
   (wz fd) (wz(dst)) (wz n) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc m _ _ fd n junk lo
   cells errcell stack room eq_refl fdrange eq_refl ltac:(lia)) as run.
 rewrite (unsigned_lit dst) in run by (unfold dst;lia). assert (len:P.read_dst_len n=n).
 { unfold P.read_dst_len,SysState.zmin,SysState.SSIZE_MAX,SysState.MAX_RW_COUNT. change (2^63-1) with 9223372036854775807.
   destruct (Z.gtb_spec n 9223372036854775807);[lia|]. destruct (Z.ltb_spec n 2147479552);lia. }
 rewrite len in run. specialize (run (fun _=>data) valid errstk tab errtab).
 assert (ap:(dst+n<=P.PLAN_TAB AddrAUS.d_fabsent \/ P.SYS_END AddrAUS.d_fabsent<=dst) /\
    (dst+n<=bv_unsigned sp-depth \/ bv_unsigned sp<=dst) /\
    (dst+n<=errno_addr tp \/ errno_addr tp+4<=dst)) by (rewrite thread;unfold dst;repeat split;left;lia).
 assert (runtime:TrampSysStmt3SAU.buf_rt_apartA dst n).
 { unfold dst;right;split.
   - intros x page;unfold TrampSysStmt3SAU.rt_pagesA in page;
       repeat match type of page with _ \/ _=>destruct page as [page|page] end;first [left;lia|right;lia].
   - repeat split;first [left;lia|right;lia]. }
 specialize (run (fun _=>ap) tpok ic errmem (fun _=>dest) (fun _=>runtime) img stackfp errfp).
 rewrite (proj2 (Z.eqb_neq dst 0) ltac:(unfold dst;lia)),model in run. exact run.
Qed.
End Input.
