(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS RMalloc_iface RMalloc_ifaceP GzCallConcU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRheapApart.
Import ListNotations.
Open Scope Z_scope.

Section GzRheapApartU.
  Context {rc : runConstT}.

  Lemma gz_rheap_imgU : GzRheapApart.GZ_RHEAP_IMG AddrUS.img_lo AddrUS.img_hi GzCallConcU.gzc_RHEAPU.
  Proof using.
    intros st LB m k HR Ik.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ k HR Ik) as RG.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rblock_range in RG.
    destruct RG as (_ & _ & _ & _ & [RG|RG]); lia.
  Qed.
End GzRheapApartU.
