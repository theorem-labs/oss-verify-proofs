(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZLogCompress.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Compress Require Import Spec Model Hooks.
Import -(notations) DslState ZIface Deflate DslZlibS ZHooksS.
Import ListNotations.
Open Scope Z_scope.

Section Denial.
Context {St ptr : Type}.
Variable alloc : Z -> Monad.M St (option ptr).
Variable free : ptr -> Monad.M St unit.
Variable d : dstate ptr zt zobj.

Definition after_denial :=
  sd_t (sd_alloc_n d (ZLiftFacts.ticks 1 (d_alloc_n d)))
    (zt_set_errno (d_t d) ENOMEM).

(* A scheduled denial consumes one tick without calling the allocator.
   There is no remaining external effect or unreachable continuation. *)
Theorem denied_execution src cap lvl :
  di_bad lvl Z_DEFLATED MAX_WBITS DEF_MEM_LEVEL Z_DEFAULT_STRATEGY = false ->
  ZLogCompress.den (d_alloc_n d) (d_sched32 d) (d_cfg d) 0 = true ->
  forall segs st Q ms,
  implM segs (zliftZC alloc free req_zc G0
    (fun hk => compress2_m hk cap src lvl) d) st Q ms ->
  Exec.evt segs (Q ((Z_MEM_ERROR, [], 0), after_denial) st) ms.
Proof.
  intros Good Denied segs st Q ms H.
  pose proof (first_denial (request_at d src cap lvl) Good Denied) as R.
  apply (proj1 (interpret alloc free d src cap lvl _ R segs st Q ms)) in H.
  exact H.
Qed.
End Denial.
