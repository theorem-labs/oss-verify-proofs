(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipLayoutBinder.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFetchLayoutAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
Local Ltac with_layout statement := GzipLayoutBinder.after_layout statement
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout (list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock) GzipFetchLayoutAU.required.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFetchIndexedAU.
 
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallInstSAU GzReadSAUW2C GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetsNativeFetchAU GzipSkipGlobalsAU GzipSkipCallStateAU WriterHandleAU.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.

Theorem fetch {rc:runConstT} resv depth :
  GzipFetchIndexedAU.specification resv depth ->
  ltac:(with_layout (@GzReadSAUW2C.gz_fetch_stmtSAUW2K rc (AMalloc_iface.AHEAP AI) (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
    C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_RATPA
    C.gzc_rt_cellsA GzipSkipGlobalsAU.globals atraces_okA (fun L=>AMalloc_iface.aresv_ok L resv) (C.gzc_aclientA AI)
    AciLocaleSAU.LOCP_SAU resv gd gi depth)).
Proof.
  intros native p g a1 a2 fuel enough L R d st lb lib fk m layout ra sp gp tp t0 t1 t2 s0 s1 a0 y1 y2 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc lo B args pre rep owned shape usable locale no_schedule no_heap.
  destruct (GzipSkipCallStateAU.input resv _ _ L R m st d lb lib fk ra sp tp fc lo B pre) as [before pinned].
  eapply ImplAKit.implMDA_mono.
  - apply (native p g a1 a2 fuel enough L R d st lb lib fk m layout ra sp gp tp t0 t1 t2 s0 s1 a0 y1 y2 a3 a4 a5 a6 a7
       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc lo B);first [eassumption|exact (conj (proj1 locale) pinned)].
  - intros [value dx] sx Rx ms (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & fx & fcx & mx & libx & physical & after & rest).
    exists u0,u1,u2,b1,b2,b3,b4,b5,b6,b7,u3,u4,u5,u6,fx,fcx,mx,libx.
    split;[exact physical|]. split;[|exact rest].
    eapply (GzipSkipCallStateAU.output resv _ _ L R m st d lb lib fk ra sp tp fc lo B);[exact before|exact pinned| |exact after].
    intros a [touched|empty];[eapply (WriterHandleAU.hnd_fp_blkA gd gi _ p g (lb++lib) m a rep owned touched)|contradiction].
Qed.
