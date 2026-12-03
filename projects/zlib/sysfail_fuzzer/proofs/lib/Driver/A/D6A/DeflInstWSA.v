(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require FrameShA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require DeflApiF6a DeflTopWA DeflInstA DeflInstWA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdLiftKit2A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc Require ZcDeflStmtA.
Local Open Scope Z_scope.

Section DrgSA. Context {rc : runConstT}.

Lemma frame_geo_AI_SA :
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.FrameShA.frame_geo_a OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AInstanceFSA.AI_SA.
Proof.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.FrameShA.frame_geo_a.
  intros L RNG st LB m H.
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AInstanceFSA.AI_SA_E in H.
  exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AInstanceFSA.AHI_fake_geo L RNG st LB m H).
Qed.

Lemma deflate_run6agF_AIw_SA : forall fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState,
  DeflApiF6a.deflate_run6agF (fx := fx) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AInstanceFSA.AI_SA) ZdLiftKit2A.ROMA ZcDeflStmtA.DEFL_STACK_A (DeflTopWA.SAFEW DeflInstA.CSAFEA).
Proof.
  intros fx.
  apply (@DeflInstWA.deflate_run6agF_AIw fx rc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AInstanceFSA.AI_SA
           frame_geo_AI_SA).
  vm_compute. congruence.
Qed.

End DrgSA.
