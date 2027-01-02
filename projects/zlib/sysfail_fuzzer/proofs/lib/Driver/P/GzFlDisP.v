(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzWriteS GzCallConcP GzRepsC AddrPS RMalloc_iface GzFlushPS5K
  GzZrC0 GzZrC0b GzZrPremF GzFlC11.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.

Section GzFlDisP.
  Context {rc : runConstT}.

   
  Theorem gzflush_atK_c : forall (Df Dc Tc Di Ti DE : Z),
    GzZrC0b.zcomp_at5 Dc Tc -> GzZrC0b.zinit_at5 Di Ti ->
    0 <= Dc -> Dc + 80 <= Df -> 0 <= Tc -> Tc <= 8 -> 0 <= Di -> Di + 80 <= Df -> 0 <= Ti -> Ti <= 16 ->
    0 <= DE -> 48 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.RFREE_STACK <= DE -> DE + 32 <= Df ->
    @GzFlushPS5K.gzflush_spec_s5K_stmt rc GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B AddrPS.f_gzflush
      GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_bmap
      GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP
      GzCallConcP.gzc_prelro0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_defrepC
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_infrepC Df.
  Proof.
    intros Df Dc Tc Di Ti DE HC HI HDc0 HDc HTc0 HTc HDi0 HDi HTi0 HTi HDE0 HDE HDE2.
    exact (GzFlC11.gzflush_atK Df Dc Tc (Df - 32) 16 DE HC
             (GzZrPremF.gz_zero_at_c2 (Df - 32) 16 Dc Tc Di Ti HC HI ltac:(lia))
             ltac:(lia) HDc0 ltac:(lia) HTc0 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) HDE0 HDE HDE2).
  Qed.
End GzFlDisP.
