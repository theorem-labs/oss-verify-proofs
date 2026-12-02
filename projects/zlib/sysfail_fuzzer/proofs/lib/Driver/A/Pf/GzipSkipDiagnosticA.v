(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallInstSA GzOpenSA GzRepsCA GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AciLocaleSA AInstanceFSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzSkipEofPfA GzipUngetcDiagnosticA GzipSkipGlobalsA GzipSkipCallStateA PublicWriteFrameA GzipErrorResultA.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSA.
Local Notation gd := GzRepsCA.gz_defrepCA.
Local Notation gi := GzRepsCA.gz_infrepCA.
Local Notation AI := AInstanceFSA.AI_SA.

Theorem report {rc:runConstT} resv :
  @GzSkipEofPfA.diagnostic rc (AMalloc_iface.AHEAP AI) (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
    C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_RATPA
    C.gzc_rt_cellsA GzipSkipGlobalsA.globals atraces_okA (fun L=>AMalloc_iface.aresv_ok L resv) resv gd gi
    GzStackDepthsSA.GZERROR_STACK_SA AciLocaleSA.LOCP_SA.
Proof.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    fr fc L R m st d lb lib fk p g lo B arg positive code address literal above path rep owned locale pre.
  destruct (GzipSkipCallStateA.input resv _ _ L R m st d lb lib fk ra sp tp fc lo B pre) as [before pinned].
  pose proof (GzipUngetcDiagnosticA.diagnose_literal (bv_unsigned a2) ZIface.Z_BUF_ERROR GzReadM.msg_unexpected_eof
    resv R m L st d lb lib fk lo B p g ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc
    arg positive code eq_refl ltac:(unfold gz_s32,ZIface.Z_BUF_ERROR;lia) ltac:(discriminate)
    address literal path rep owned above pinned before) as native.
  eapply ImplAKit.implMDA_mono;[exact native|].
  intros [h dx] sx Rx ms (fx & fcx & floating & u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & mx & libx & physical & after & rest).
  exists fx,fcx. split;[exact floating|]. exists u0,u1,u2,b0,b1,b2,b3,b4,b5,b6,b7,u3,u4,u5,u6,mx,libx.
  split;[exact physical|]. split;[|exact rest].
  eapply (GzipSkipCallStateA.output resv _ _ L R m st d lb lib fk ra sp tp fc lo B);[exact before|exact pinned| |exact after].
  intros a change. destruct (PublicWriteFrameA.w0_errx_blkA gd gi _ p g lib m a rep owned change) as (k & member & band).
  exists k;split;[apply in_or_app;now right|exact band].
Qed.
