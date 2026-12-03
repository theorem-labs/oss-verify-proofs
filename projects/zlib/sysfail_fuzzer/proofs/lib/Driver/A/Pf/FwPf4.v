(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzErrorS StrError GzRunFacts GzRunS
  GzWriteRun GzWriteRunPf GzCompRunPf GzErrorRun GzFlushM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzFlushMFacts.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation HK := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.hooksS ZHooksD.G0).

 
Lemma flush_m_goA : forall {G} (hk : ZHooksS.gzhooks G) g flush,
  (negb (gz_mode g =? GZ_WRITE) || (negb (gz_err g =? Z_OK) && (gz_again g =? 0))) = false ->
  GzFlushM.gzflush_m hk g flush = ZIface.sbind (GzErrorS.gz_error_h hk g Z_OK None) (fun g1 => GzFlushMFacts.K1 g1 flush hk).
Proof. intros G hk g flush B. unfold GzFlushM.gzflush_m. rewrite B. reflexivity. Qed.
