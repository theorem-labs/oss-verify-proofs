(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Mem Bytes InitMem RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzRclientLaws.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section PresNC.
  Context {rc : runConstT}.

  Lemma gz_rpres_nonclientU :
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRclientLaws.GZ_RPRES_NONCLIENT
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.USpPres.rpres
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rclient_addr.
  Proof.
    intros LB sp X X' m m' H HX a Ha HC NX'. apply H; [exact Ha| exact HC|].
    intros Xa. destruct (HX a Xa) as [X'a|NC]; [exact (NX' X'a)| exact (NC HC)].
  Qed.

  Lemma gz_rclient_heapU :
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRclientLaws.GZ_RCLIENT_HEAP
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rclient_addr.
  Proof.
    intros st LB LB' m sp a HR (k & Hk & Hka) HC.
    destruct HC as [HC|[[HC _]|HC]]; [left; exact HC| exfalso| right; exact HC].
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HR Hk) as RR.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rblock_range in RR.
    destruct RR as (_ & _ & _ & _ & RR). lia.
  Qed.
End PresNC.
