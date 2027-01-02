(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzZrC0b RMalloc_iface RMallocTree RMallocRep ArmStmtS GzRepsC SchedRepS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require G_zero_call.
Open Scope Z_scope.

Section ZeroInst.
  Context {rc : runConstT}.

  Lemma gz_zero_at_conc : forall Dz Tz, GzZrC0b.zzero_at5 Dz Tz ->
    @G_zero_call.gz_zero_at rc RMalloc_iface.RHEAP PSpPres.rpres LibBlkMap.lbl_rel
      (@SchedRepS.sched_repS DslZlibS.zt DslZlibS.zobj) SchedRepS.sched_fpS RMallocTree.rauxv_ok RMallocRep.RATP
      ArmStmtS.prelro_cells0 LibBlkMap.bmap GzRepsC.gz_defrepC GzRepsC.gz_infrepC Dz Tz.
  Proof. intros Dz Tz H. exact H. Qed.
End ZeroInst.
