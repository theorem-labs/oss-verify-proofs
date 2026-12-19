(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
From Stdlib Require Import ZArith List Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Nodes Decode.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import STree.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Stdio.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import AsanCtrl.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import AsanEmbed Harness Adapter Driver ProgA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

Record APS := mkAPS {
  aps_m  : astate;
  aps_so : stdout_st;
  aps_resv : list (Z * Z);
  aps_atop : Z
}.
Definition aset_m (v : astate) (s : APS) : APS := mkAPS v (aps_so s) (aps_resv s) (aps_atop s).
Definition aset_so (v : stdout_st) (s : APS) : APS := mkAPS (aps_m s) v (aps_resv s) (aps_atop s).

Definition aps_init (space_beg ptr_array : Z) (resv : list (Z * Z)) (atop : Z) : APS :=
  mkAPS (ainit space_beg ptr_array) stdout_init resv atop.

Local Notation MA := (Monad.M APS) (only parsing).

Definition alift {R} (t : AM R) : MA R :=
  fun s => ebind (aembed (aps_atop s) t) (fun r => Ret (Ok (r, s))).

Definition amalloc_M (n : Z) : MA (option AsanCtrl.aptr) :=
  s <- mget ;;
  x <- alift (AsanCtrl.amalloc (aps_atop s) (aps_resv s) (aps_m s) n) ;;
  mupd (aset_m (fst x)) ;;;
  mret (snd x).

Definition afree_M (p : AsanCtrl.aptr) : MA unit :=
  s <- mget ;;
  st' <- alift (AsanCtrl.afree (aps_m s) (Some p)) ;;
  mupd (aset_m st').

Definition aannot_M (p : AsanCtrl.aptr) (cap old new : Z) : MA unit :=
  s <- mget ;;
  st' <- alift (aannotate (aps_m s) p cap old new) ;;
  mupd (aset_m st').

Definition aptr_addr_M (s : APS) (p : AsanCtrl.aptr) : Z := AsanCtrl.aptr_addr (aps_m s) p.

Definition AAllocAsan : AAlloc :=
  mkAAlloc APS AsanCtrl.aptr amalloc_M afree_M aannot_M aptr_addr_M aps_so aset_so.

Lemma aps_get_set : forall v s, aps_so (aset_so v s) = v. Proof. reflexivity. Qed.
Lemma aps_set_set : forall v w s, aset_so v (aset_so w s) = aset_so v s. Proof. reflexivity. Qed.
Lemma aps_set_get : forall s, aset_so (aps_so s) s = s. Proof. intros [m so rv tp]; reflexivity. Qed.
Lemma aps_addr_so : forall v s p, aptr_addr_M (aset_so v s) p = aptr_addr_M s p. Proof. reflexivity. Qed.

Lemma alift_ret : forall {R} (r : R) (s : APS), alift (SRet r) s = Ret (Ok (r, s)).
Proof. reflexivity. Qed.

Definition progAsan_tree (s0 : APS) (rs : Z) (argv : list (list Z)) : itree node (exc unit) := progA_tree AAllocAsan s0 rs argv.
