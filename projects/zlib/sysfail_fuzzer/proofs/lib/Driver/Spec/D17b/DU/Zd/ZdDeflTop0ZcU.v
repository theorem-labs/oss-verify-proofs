(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk Arr RunConst Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require DSLayout RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU Require ZtKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateHdrpDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiDefU ZdRdiStmtU ZdRdiDeflStmtU.
Import ListNotations.

Open Scope Z_scope.

Lemma gzhead_deflate_gm : forall gzh ds zc flush, ds_gzhead (fst (deflate_gm gzh ds zc flush)) = ds_gzhead ds.
Proof.
  intros gzh ds zc flush.
  pose proof (ZtKeepD.gzk_deflate_core_g gzh (set_strm ds (cstrm_of_call zc)) flush) as GK. unfold ZtKeepD.gzk in GK.
  unfold deflate_gm. cbv zeta.
  destruct (deflate_core_g gzh (set_strm ds (cstrm_of_call zc)) flush) as [X r]. cbn [fst] in *.
  rewrite GK. destruct ds; reflexivity.
Qed.

Section DeflTop0Zc.

Context {rc : runConstT}.

End DeflTop0Zc.
