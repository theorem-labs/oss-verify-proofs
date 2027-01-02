(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From stdpp Require Import gmap.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree Malloc MallocCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section CANSEC1. Context {rc : runConstT}.
(* [comment removed for export] *)
Definition single_use (mr : meta) : Prop := 48 <= m_sizeclass mr \/ get_stride mr < UNIT * size_class (m_sizeclass mr).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition single_use_blk (st : mstate) (c : cptr) : Prop :=
  exists g i, (s_slots st) !! c = Some (g, i) /\ single_use (get_meta_rec st g).
End CANSEC1.
