(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-12. Factor the four Callee6i table interfaces. *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState Inftrees InftreesCoverage.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Footprint.
Import ListNotations.
Local Open Scope Z_scope.

Definition call segs M S pb ty lens lo codes tbl nx bits work (run : Z * arr * Z * Z * arr -> Prop) :=
  arr_len lens = 320 -> arr_len tbl = 1444 -> arr_len work = 288 ->
  cells segs M (S + 168) 2 2 320 (arr_get lens) ->
  cells segs M (S + 1384) 4 4 1444 (arr_get tbl) ->
  cells segs M (S + 808) 2 2 288 (arr_get work) ->
  cell segs M (S + 160) 8 (S + 1384 + 4 * nx) -> cell segs M pb 4 bits ->
  (forall i, 0 <= i < 320 -> 0 <= arr_get lens i < 65536) ->
  (forall i, 0 <= i < 1444 -> 0 <= arr_get tbl i < 2 ^ 32) ->
  (forall i, 0 <= i < 288 -> 0 <= arr_get work i < 65536) ->
  0 <= lo -> lo + codes <= 320 -> 0 <= codes <= 288 ->
  (forall s, 0 <= s < codes -> arr_get lens (lo + s) <= 15) ->
  (ty = CODES -> codes <= 19 /\ bits = 7 /\ (forall s, 0 <= s < codes -> arr_get lens (lo + s) <= 7)) ->
  (ty = DISTS -> codes <= 32) ->
  1 <= bits <= 15 -> 0 <= nx -> nx + it_room ty <= 1444 ->
  run (inflate_table ty lens lo codes tbl nx bits work).

Definition fields (S pb : Z) : franges := [(S + 808, 7160 - 808); (S + 160, 8); (pb, 4)].
Definition framed (F : franges) := Footprint.preserves (fun x => in_franges F (bv_unsigned x)).

(* The ASan layouts additionally return the allocator and shadow invariants. *)
Definition post segs S pb ty nx lens ret tbl cursor bits work M M' (writes : franges) (extra : option Prop) :=
  cells segs M' (S + 168) 2 2 320 (arr_get lens)
  /\ cells segs M' (S + 1384) 4 4 1444 (arr_get tbl)
  /\ cells segs M' (S + 808) 2 2 288 (arr_get work)
  /\ cell segs M' (S + 160) 8 (S + 1384 + 4 * cursor) /\ cell segs M' pb 4 bits
  /\ arr_len tbl = 1444 /\ arr_len work = 288
  /\ (forall i, 0 <= i < 1444 -> 0 <= arr_get tbl i < 2 ^ 32)
  /\ (forall i, 0 <= i < 288 -> 0 <= arr_get work i < 65536)
  /\ (ret = 0 -> 1 <= bits <= 15 /\ nx + 2 <= cursor <= nx + it_room ty)
  /\ Footprint.grows M M'
  /\ match extra with
     | None => framed writes M M'
     | Some runtime => framed writes M M' /\ runtime
     end.

Lemma from_ranges {F m n} : agree_out F m n -> framed F m n.
Proof. apply Footprint.lift. Qed.

Lemma outside {F m n} : framed F m n -> agree_out F m n.
Proof. apply Footprint.outside. Qed.

Section Direct.
Context {usp size S pb : Z} {m n : heap}.
Local Abbreviation stack := ((usp - size, size) :: fields S pb).
Local Abbreviation same :=
  (forall x : word,
    ~ (usp - size <= bv_unsigned x < usp) -> ~ (S + 808 <= bv_unsigned x < S + 7160) ->
    ~ (S + 160 <= bv_unsigned x < S + 168) -> ~ (pb <= bv_unsigned x < pb + 4) ->
    n x = m x).

Lemma direct : same -> framed stack m n.
Proof.
  intro E. apply from_ranges. intros x H. apply E; unfold fields in H; cbn [in_franges] in H; lia.
Qed.

Lemma read : framed stack m n -> same.
Proof.
  intros Ret x W C N P. apply (outside Ret). unfold fields. cbn [in_franges]. lia.
Qed.
End Direct.
