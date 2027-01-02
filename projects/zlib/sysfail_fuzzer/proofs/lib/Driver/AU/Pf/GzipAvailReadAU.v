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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require WriterAreasAU GzipOpenSystemAU.
Import ListNotations. Local Open Scope Z_scope.
Module C:=GzCallInstSAU. Module H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module P:=TrampSysStmt. Module S:=TrampSysStmt2SAU.
Local Notation wz:=(Z_to_bv 64). Local Notation depth:=S.READ_DEPTH_A.
Section Input.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation AI:=AInstanceFSAU.AI_SA.
#[local] Abbreviation pre:=(@GzOpenSAU.cpreA rc (H.AHEAP AI) C.gzc_sched_repA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA
 C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA (fun L=>H.aresv_ok L resv)).
Theorem call (T:Z) L R (m:mem) st d lb lib fk (lo B:Z) (obj:AsanCtrl.aptr*Z*Z) (capacity already fd:Z) (junk:list byte)
  (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)(fr:bvmap 5 word)(fc:bv 32) r err bytes sy :
 let start:=ab3_addr obj in let dst:=start+already in let n:=Z.min (capacity-already) (2^30) in
 pre depth T L R m st d lb lib fk ra sp tp fc lo B ->
 In obj lib -> AddrAUS.img_hi<=start -> capacity<=ab3_size obj -> start+ab3_size obj<=ATOP ->
 shz psegsAUS m start capacity /\ amem_rng start capacity -> 0<=already<=capacity -> -2^31<=fd<2^31 ->
 rw_cells psegsAUS m dst [CB (Z.to_nat n) junk] ->
 SysState.sys_read (DslZlibS.zt_sys (DState.d_t d)) (bv_unsigned (wz (DslZlibS.zt_errno (DState.d_t d)))) fd n false=(r,err,bytes,sy) ->
 evtF psegsAUS R (S.tramp_sys_read_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc lo dst n junk m r err bytes sy)
  (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz fd) (wz dst) (wz n) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
    fr (wz AddrAUS.f_tramp_sys_read) fc None m (seg_rom psegsAUS)).
Proof.
 intros start dst n entry member above size below owned part fdrange data model.
 destruct (GzipOpenSystemAU.interceptor resv depth T L R st d lb lib fk lo B ra sp tp fc m ltac:(change (0<4144);lia) entry)
  as (ic & img & stackfp & errfp & errmem).
 destruct entry as [(heap & _ & _ & _ & _ & sys & savederr & _ & floor & _) (thread & _)].
 destruct sys as (cells & stack & room & valid & tab & tpok). destruct savederr as (errcell & errstk & errtab).
 assert (width:0<=n<=2^30 /\ already+n<=capacity) by (unfold n;lia).
 assert (start0:0<=start) by lia. pose proof (@ATOP_hi rc) as limit.
 destruct (WriterAreasAU.destination L R _ lb lib fk m obj already n capacity heap member start0 (proj1 part) ltac:(lia) ltac:(lia) size below owned)
   as (bounds & datafp & clean).
 assert (dest:S.buf_asanA m R dst n) by (destruct (Z.eq_dec n 0) as [z|z];[now left|right;destruct (clean ltac:(lia)) as (sh & win & f);exact (conj sh (conj win (conj f datafp)))]).
 assert (fixed:P.SYS_END AddrAUS.d_fabsent<=AddrAUS.img_hi /\ errno_addr (wz C.gzc_RATPA)+4<=AddrAUS.img_hi) by (split;apply Z.leb_le;reflexivity).
 change (ATOP+4096<=lo) in floor. unfold dst in *. fold start in bounds,datafp,dest |- *.
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.F_tramp_sys_read.tramp_sys_readSAU_spec rc R ra sp gp tp t0 t1 t2 s0 s1
   (wz fd) (wz(start+already)) (wz n) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc m _ _ fd n junk lo
   cells errcell stack room eq_refl fdrange eq_refl ltac:(lia)) as run.
 rewrite unsigned_lit in run by lia. assert (len:P.read_dst_len n=n).
 { unfold P.read_dst_len,SysState.zmin,SysState.SSIZE_MAX,SysState.MAX_RW_COUNT. change (2^63-1) with 9223372036854775807.
   destruct (Z.gtb_spec n 9223372036854775807);[lia|]. destruct (Z.ltb_spec n 2147479552);lia. }
 rewrite len in run. specialize (run (fun _=>data) valid errstk tab errtab).
 assert (ap:(start+already+n<=P.PLAN_TAB AddrAUS.d_fabsent \/ P.SYS_END AddrAUS.d_fabsent<=start+already) /\
   (start+already+n<=bv_unsigned sp-depth \/ bv_unsigned sp<=start+already) /\
   (start+already+n<=errno_addr tp \/ errno_addr tp+4<=start+already)) by (rewrite thread;split;[right;lia|split;[left;lia|right;lia]]).
 assert (runtime:TrampSysStmt3SAU.buf_rt_apartA (start+already) n).
 { right;split;[intros x page; unfold TrampSysStmt3SAU.rt_pagesA in page;repeat match type of page with _ \/ _ => destruct page as [page|page] end;left;lia|repeat split;left;lia]. }
 specialize (run (fun _=>ap) tpok ic errmem (fun _=>dest) (fun _=>runtime) img stackfp errfp).
 rewrite (proj2 (Z.eqb_neq (start+already) 0) ltac:(lia)),model in run. exact run.
Qed.
End Input.
