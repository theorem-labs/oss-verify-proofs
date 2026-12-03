(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateArms InfcArms5.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require InflA_Cl3.
Local Open Scope Z_scope.

Lemma cb_c_u : InflA_Cl3.InflA_Codelens10.cb_c_stmt.
Proof.
  intros NI NO WN TOT0 NI32 NO32 w PI Hm Hh. pose proof (InfcArms5.CB NI NO WN TOT0 NI32 NO32 w PI Hm Hh) as X.
  destruct (InflateArms.codelens_body w) as [c w'|w'|rc w']; [exact X| | exact X].
  destruct X as (A1 & A2 & A3 & A4 & A5 & A6 & _). exact (conj A1 (conj A2 (conj A3 (conj A4 (conj A5 A6))))).
Qed.
