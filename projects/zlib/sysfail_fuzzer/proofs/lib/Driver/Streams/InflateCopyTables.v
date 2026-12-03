(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateCarTabs InflateTabSame.

Lemma filed {ptr} (d:DState.dstate ptr DslZlibS.zt DslZlibS.zobj) e z st :
  ZtInvU.ztinv d -> In e (DState.d_h d) ->
  DslState.h_p e = Some (DslZlibS.ZO_inf z st) -> InflateTabSame.TABS st.
Proof.
  intros inv listed object. destruct inv as (_ & _ & _ & _ & _ & _ & _ & _ & carriers & _).
  exact (InflateCarTabs.carw_tabs st (proj2 (proj2 (carriers e z st listed object)))).
Qed.
