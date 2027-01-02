(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzWrite_m GzPutcAddr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipPutc Require Import Spec.

Theorem scratch_independent q hooks env addr addr' x :
  (GzStateS.gz_mode (handle q) = GzStateS.GZ_WRITE -> GzWrite_m.gz_wok (handle q)) ->
  (model q addr hooks env = Prog.MRet x <-> model q addr' hooks env = Prog.MRet x).
Proof.
  intros OK. unfold model. split; intro H; eapply GzPutcAddr.gzputc_addr; eassumption.
Qed.
