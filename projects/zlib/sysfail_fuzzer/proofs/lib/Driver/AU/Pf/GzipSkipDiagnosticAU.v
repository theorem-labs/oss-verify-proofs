(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
 
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallInstSAU GzOpenSAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzSkipEofPfAU GzipFreadErrorLiteralAU GzipSkipGlobalsAU GzipSkipCallStateAU PublicWriteFrameAU GzipErrorResultAU.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation AI := AInstanceFSAU.AI_SA.

Theorem report {rc:runConstT} resv :
  @GzSkipEofPfAU.diagnostic rc (AMalloc_iface.AHEAP AI) (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
    C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_RATPA
    C.gzc_rt_cellsA GzipSkipGlobalsAU.globals atraces_okA (fun L=>AMalloc_iface.aresv_ok L resv) resv gd gi
    GzStackDepthsSA.GZERROR_STACK_SA AciLocaleSAU.LOCP_SAU.
Proof.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    fr fc L R m st d lb lib fk p g lo B arg positive code address literal above path rep owned locale pre.
  destruct (GzipSkipCallStateAU.input resv _ _ L R m st d lb lib fk ra sp tp fc lo B pre) as [before pinned].
  pose proof (GzipFreadErrorLiteralAU.diagnose_literal (bv_unsigned a2) ZIface.Z_BUF_ERROR GzReadM.msg_unexpected_eof
    resv R m L st d lb lib fk lo B p g ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc
    arg positive code eq_refl ltac:(unfold gz_s32,ZIface.Z_BUF_ERROR;lia) ltac:(discriminate)
    address literal path rep owned above pinned before) as native.
  eapply ImplAKit.implMDA_mono;[exact native|].
  intros [h dx] sx Rx ms (fx & fcx & floating & u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & mx & libx & physical & after & rest).
  exists fx,fcx. split;[exact floating|]. exists u0,u1,u2,b0,b1,b2,b3,b4,b5,b6,b7,u3,u4,u5,u6,mx,libx.
  split;[exact physical|]. split;[|exact rest].
  eapply (GzipSkipCallStateAU.output resv _ _ L R m st d lb lib fk ra sp tp fc lo B);[exact before|exact pinned| |exact after].
  intros a change. destruct (PublicWriteFrameAU.w0_errx_blkA gd gi _ p g lib m a rep owned change) as (k & member & band).
  exists k;split;[apply in_or_app;now right|exact band].
Qed.
