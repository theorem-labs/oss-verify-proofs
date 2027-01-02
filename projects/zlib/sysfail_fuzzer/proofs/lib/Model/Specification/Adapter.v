(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate Adapter to the zlib scripted driver library from projects/zlib/zlib_uncompress_fuzzer/proofs/lib/asan_halts_any_exit/Spec/Adapter.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Open Scope mspec_scope.

Section Adapter.
Context {St ptr : Type}.
Variable drv_malloc : Z -> M St (option ptr).
Variable drv_free : ptr -> M St unit.
Variable fuzz_one : list Z -> M St Z.             
Variable emit : Z -> M St unit.                   

 
Fixpoint run_calls (n : nat) (payload : list Z) (rc : Z) : M St Z :=
  match n with
  | O => mret rc
  | S n' => rc' <- fuzz_one payload ;; emit rc' ;;; run_calls n' payload rc'
  end.

 
Definition target_run (cfg : Z) (payload : list Z) : M St Z :=
  let calls := 1 + Z.land cfg 3 in
  let payload_len := zlength payload in
   
  a <- (if payload_len =? 0 then mret (Some None)                         
        else r <- drv_malloc payload_len ;;
             mret (match r with None => None | Some p => Some (Some p) end)) ;;
  match a with
  | None => mret 2                                                         
  | Some owned =>
      rc <- run_calls (Z.to_nat calls) payload 0 ;;
      (match owned with Some p => drv_free p | None => mret tt end) ;;;    
      mret (if rc =? 0 then 0 else 1)
  end.

Definition target_alloc_init (bitmap : Z) : M St unit := mret tt.
Definition target_alloc_count : M St Z := mret 0.

End Adapter.
