(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Malloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzRpresFreshP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS RMalloc_iface RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require USpPres.
Import ListNotations.
Open Scope Z_scope.

Section GzRpresFreshU.
  Context {rc : runConstT}.

  Lemma gz_rpres_restrictU : GzRpresFreshP.GZ_RPRES_RESTRICT USpPres.rpres RMalloc_iface.rclient_addr.
  Proof using.
    intros LB sp X X' m m' H HX a Ha Hc HnX'. apply H; [exact Ha| exact Hc|].
    intros Hx. exact (HnX' (HX a Hx Hc)).
  Qed.

  Lemma gz_rclient_freshU : GzRpresFreshP.GZ_RCLIENT_FRESH RMalloc_iface.RHEAP RMalloc_iface.rclient_addr.
  Proof using.
    intros st LB LB' m sp a HR (k & Ik & Hk) HnB Hsp [Hc|[((H1 & H2) & _)|(b & Hb & Hr)]].
    - lia.
    - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ k HR Ik) as RG. unfold RMalloc_iface.rblock_range in RG.
      destruct RG as (_ & _ & _ & _ & [RG|RG]); lia.
    - apply HnB. exists b. split; [exact Hb| exact Hr].
  Qed.
End GzRpresFreshU.
