(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipLayoutBinder.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFetchLayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase.
Local Ltac with_layout statement := GzipLayoutBinder.after_layout statement
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout (list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock) GzipFetchLayoutA.required.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFetchIndexedA.
 
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallInstSA GzReadSAW2C GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AciLocaleSA AInstanceFSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetsNativeFetchA GzipSkipGlobalsA GzipSkipCallStateA WriterHandleA.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSA.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation gd := GzRepsCA.gz_defrepCA.
Local Notation gi := GzRepsCA.gz_infrepCA.

Theorem fetch {rc:runConstT} resv depth :
  GzipFetchIndexedA.specification resv depth ->
  ltac:(with_layout (@GzReadSAW2C.gz_fetch_stmtSAW2K rc (AMalloc_iface.AHEAP AI) (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
    C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_RATPA
    C.gzc_rt_cellsA GzipSkipGlobalsA.globals atraces_okA (fun L=>AMalloc_iface.aresv_ok L resv) (C.gzc_aclientA AI)
    AciLocaleSA.LOCP_SA resv gd gi depth)).
Proof.
  intros native p g a1 a2 fuel enough L R d st lb lib fk m layout ra sp gp tp t0 t1 t2 s0 s1 a0 y1 y2 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc lo B args pre rep owned shape usable locale no_schedule no_heap.
  destruct (GzipSkipCallStateA.input resv _ _ L R m st d lb lib fk ra sp tp fc lo B pre) as [before pinned].
  eapply ImplAKit.implMDA_mono.
  - apply (native p g a1 a2 fuel enough L R d st lb lib fk m layout ra sp gp tp t0 t1 t2 s0 s1 a0 y1 y2 a3 a4 a5 a6 a7
       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc lo B);eassumption.
  - intros [value dx] sx Rx ms (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & fx & fcx & mx & libx & physical & after & rest).
    exists u0,u1,u2,b1,b2,b3,b4,b5,b6,b7,u3,u4,u5,u6,fx,fcx,mx,libx.
    split;[exact physical|]. split;[|exact rest].
    eapply (GzipSkipCallStateA.output resv _ _ L R m st d lb lib fk ra sp tp fc lo B);[exact before|exact pinned| |exact after].
    intros a [touched|empty];[eapply (WriterHandleA.hnd_fp_blkA gd gi _ p g (lb++lib) m a rep owned touched)|contradiction].
Qed.
