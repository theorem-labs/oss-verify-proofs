(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Mem Bytes InitMem RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS DPSImg RMalloc_iface GzCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PSpPres.
Open Scope Z_scope.

Section PSpPresStk.
  Context {rc : runConstT}.

  Lemma gz_rpres_stkP : @GzCallP.GZ_RPRES_STK rc DPSImg.psegsS PSpPres.rpres.
  Proof.
    unfold GzCallP.GZ_RPRES_STK, PSpPres.rpres.
    intros LB lo sp X m m' AL HB WM UN a Ha CL NX.
    pose proof (@ATOP_lo rc) as AT.
    split.
    - rewrite UN; [reflexivity|]. rewrite wa_unsigned by lia.
      destruct CL as [H|[(H12 & _)|(b & Hb & B12)]].
      + lia.
      + lia.
      + pose proof (HB b Hb). lia.
    - intros W. exact (WM (wa a) W).
  Qed.
End PSpPresStk.
