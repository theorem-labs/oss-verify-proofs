(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate MallocBlocks to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/Malloc/MallocBlocks.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import STree Malloc MallocCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocRep MallocTree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Section CANSEC1. Context {rc : runConstT}.
Definition block : Type := (bptr * Z * Z)%type.
Definition blk_id (b : block) : bptr := fst (fst b).
Definition blk_slot (b : block) : cptr := fst (fst (fst b)).
Definition blk_addr (b : block) : Z := snd (fst b).
Definition blk_size (b : block) : Z := snd b.

 
Definition brk_link (st : mstate) (pbrk : Z) : Prop :=
  match c_brk (ctx st) with
  | BrkLive rid off => pbrk = conc st (rid, off)
  | _ => True
  end.

 
Inductive AREACH_from (resv : list (Z * Z)) : mstate -> list block -> Prop :=
| areach_init : AREACH_from resv (minit 0 resv ATOP) []    
| areach_malloc_some : forall st LB n (o o' : mem) ans st' (pf : aptr) cst (c : cptr),
    AREACH_from resv st LB -> 0 <= n ->
    follow (mrun o (malloc st n)) ans = Some (o', (st', Some pf)) ->
    follow (cmalloc (strip st) n) ans = Some (cst, Some c) ->
    AREACH_from resv st' (((c, fresh_off cst c n), conc st' pf, n) :: LB)
| areach_malloc_none : forall st LB n (o o' : mem) ans st',
    AREACH_from resv st LB -> 0 <= n ->
    follow (mrun o (malloc st n)) ans = Some (o', (st', None)) ->
    AREACH_from resv st' LB
| areach_free : forall st LB (b : block) (pf : aptr) (o o' : mem) ans st',
    AREACH_from resv st LB -> In b LB ->
    fst pf = fst (blk_slot b) -> conc st pf = blk_addr b ->
    follow (mrun o (free st (Some pf))) ans = Some (o', st') ->
    AREACH_from resv st' (filter (fun b' => negb (aptr_eqb (blk_slot b') (blk_slot b))) LB).
End CANSEC1.
Arguments areach_init {rc} {resv}.
Arguments areach_malloc_some {rc} {resv}.
Arguments areach_malloc_none {rc} {resv}.
Arguments areach_free {rc} {resv}.

Notation AREACH := (AREACH_from agent_reserved).
