(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS ZHooksSFacts.
Import -(notations) DslZlibS ZHooksS ZHooksSFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZLogCompress.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Compress Require Import Spec.

Section Hooks.
Context {St ptr : Type}.
Variable alloc : Z -> Monad.M St (option ptr).
Variable free : ptr -> Monad.M St unit.
Variable d : dstate ptr zt zobj.

Definition request_at src cap lvl :=
  Build_request src cap lvl (d_alloc_n d) (d_sched32 d) (d_cfg d).

(* This equivalence keeps the actual allocator computation. Interpreting
   the log can itself have effects and requires a separate execution proof. *)
Theorem interpret src cap lvl r :
  run (request_at src cap lvl) r ->
  forall segs st Q ms,
  implM segs (zliftZC alloc free req_zc G0
    (fun hk => Deflate.compress2_m hk cap src lvl) d) st Q ms <->
  implM segs
    (bindD (replayD alloc free (rev (zg_log (final r))))
      (fun _ => bindD (modifyD (fun d0 => sd_alloc_n d0 (zg_tick (final r))))
        (fun _ => bindD (if has_deny (zg_log (final r))
                         then modifyD (fun d0 => sd_t d0 (zt_set_errno (d_t d0) ENOMEM))
                         else retD tt)
          (fun _ => retD (output r)))) d) st Q ms.
Proof.
  unfold run. rewrite ZLogCompress.compress2_14_G0.
  intros Run segs st Q ms.
  exact (zliftZC_unfold alloc free segs _ req_zc G0
    (fun hk => Deflate.compress2_m hk cap src lvl) d
    (output r) (final r) st Q ms Run).
Qed.
End Hooks.
