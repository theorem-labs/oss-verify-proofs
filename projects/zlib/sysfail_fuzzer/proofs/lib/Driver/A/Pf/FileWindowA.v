(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Image Arr Mem Frame RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Walk Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS SysState.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS TrampSysStmtSA TrampSysStmt2SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA StackA StdioFilesA RTlsA LayoutA SASpFrame ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ShadowKitA MinvcSysSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA ASpPresSA ASpKitSA.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A28_proof SA_A28_probe SA_A54_cl SystemOperationsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Local Notation librep := LibRepFullA.librepFullA.
Local Notation hp := LibRepA.hpA.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation tab := (TrampSysStmt.PLAN_TAB AddrAS.d_fabsent).
Local Notation fin := (TrampSysStmt.SYS_END AddrAS.d_fabsent).
Local Notation ptr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation DS := (dstate ptr zt zobj).
Local Notation wz := (Z_to_bv 64).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SyscallPostA InterceptedWritesA Plan28CallEnvSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require F_tramp_sysm_file_set F_tramp_sysm_file_digest.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require FileEffectsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Local Notation dep := TrampSysStmt2SA.FSET_DEPTH_A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require GlobShzA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Local Notation buf := AddrAS.d_sc_file.
Local Ltac num := first [reflexivity|apply Z.leb_le;vm_compute;reflexivity|apply Z.ltb_lt;vm_compute;reflexivity].
Section StaticBuffer.
 Context {rc:runConstT}.
 Lemma window F FB R (d:DS) s m c n : actx_okA F -> ac_sp F=ac_s1 F+SA_DS_FRAME ->
  fpA F R -> MemInvAc librep hp AI (arm_ctxA F FB) R d s m c -> 0<=n<=65536 ->
  shz0 psegsAS m buf 65536 /\ TrampSysStmt2SA.buf_asanA m R buf n /\
  TrampSysStmt.buf_apart AddrAS.d_fabsent dep buf n (wz (ac_s1 F)) (wz RATP_A).
 Proof.
   intros OK ESP (_ & _ & FI & FS & _) (LA & LBL & er & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & G & _) NN.
   destruct G as (G & _). assert (ROW:In (buf,65536) GlobShzA.ASAN_GLOBALS_A) by GlobShzA.row_in.
   assert (DATA:~GlobShzA.relro_globA buf)
    by (unfold GlobShzA.relro_globA;intros [L H];vm_compute in H;discriminate).
   pose proof (GlobShzA.glob_shz0A m buf 65536 G ROW DATA eq_refl) as ZER.
   split;[exact ZER|]. destruct (Z.eq_dec n 0) as [->|NZ];[split;left;reflexivity|].
   pose proof OK as (AL & LO & DEP & SP & HI & _). pose proof (@ATOP_lo rc) as ATP.
   assert (HI2:HIGHMEM_LO<=ac_s1 F-dep /\ ac_s1 F<=2^47) by (change dep with 4128;unfold ARM_STACK_A,SA_DS_FRAME,HIGHMEM_LO in *;lia).
   assert (SPU:bv_unsigned (wz (ac_s1 F))=ac_s1 F) by (apply wa_unsigned;change dep with 4128 in HI2;unfold HIGHMEM_LO in HI2;lia).
   assert (GEO:0<=buf /\ buf+65536<=2^47 /\ AddrAS.img_lo<=buf /\ buf+65536<=AddrAS.img_hi /\ buf+65536<=HIGHMEM_LO) by (repeat split;num).
   split.
   - right. split.
     + apply shz0_shz;[lia|lia|]. eapply (ShadowKitA.shz0_sub psegsAS m buf 65536 buf n);[lia|lia|lia|lia|lia|exact ZER].
     + split.
       * destruct (proj2 (GlobShzA.glob_okA m buf 65536 G ROW DATA)) as (AB & CAP & l & h & AL1 & AL2 & SL & SR & WR).
         split;[unfold amem_rng in *;lia|]. split;[lia|]. exists l,h. split;[exact AL1|]. split;[exact AL2|]. split;[exact SL|]. split;[lia|exact WR].
       * split.
         -- unfold CalleeF6a.win_shad_rng. eapply rng_sub';[exact FS|].
            unfold AsanEmbed.shad, AsanEmbed.ASHOFF,shadow_of,SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8.
            assert (AddrAS.img_lo<=64*(buf/64) /\ 64*((buf+65536+63)/64)<=AddrAS.img_hi) by (split;num).
            Z.div_mod_to_equations;lia.
         -- eapply rng_sub';[exact FI|lia].
   - right. rewrite SPU. split.
     + assert (buf+65536<=tab \/ fin<=buf) by (first [left;num|right;num]). lia.
     + split;[left;lia|]. assert (buf+65536<=SysStep.errno_addr (wz RATP_A) \/ SysStep.errno_addr (wz RATP_A)+4<=buf)
                            by (first [left;num|right;num]). lia.
 Qed.
End StaticBuffer.
