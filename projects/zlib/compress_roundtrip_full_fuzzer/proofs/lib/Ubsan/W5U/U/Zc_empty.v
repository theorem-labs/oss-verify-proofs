(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5U.U.Zc_empty - G380 route (E) (          s1): the model's compress2 of the EMPTY input is one of
    ZL2W/RtM2UDefs.rt_empty_streams, at every level the RT may pass (-1 .. 9).  A closed computation on the model
    (c2_pure over the_zapiC;       ZzA1C2Empty, gw10zzm, printed the five streams).                       NEW. *)

From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.ZApiC
  ubsan_halts.Spec.ZHarnessC ubsan_halts.Spec.ZInstC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2W.RtM2UDefs.
Import ListNotations.
Open Scope Z_scope.

Lemma c2_empty_in : forall lv, -1 <= lv <= 9 -> forall (out : list Z) (tout e : Z),
  c2_pure the_zapiC (zc_bound the_zapiC 0) [] lv = Some (out, tout, e) -> In out RtM2UDefs.rt_empty_streams.
Proof.
  intros lv HL out tout e E.
  assert (HC : lv = -1 \/ lv = 0 \/ lv = 1 \/ lv = 2 \/ lv = 3 \/ lv = 4 \/ lv = 5 \/ lv = 6 \/ lv = 7 \/ lv = 8
               \/ lv = 9) by lia.
  repeat (destruct HC as [->|HC]);
    try (subst lv);
    vm_compute in E; injection E as <- _ _; vm_compute; tauto.
Qed.

(** the model's uncompress2 loop at a 1-byte destination (destLen = 0) stops after its first inflate call on each
    of the five streams (      gw10zzn) *)
Definition u2_stops0 (s0 : list Z) : bool :=
  match u2_stepP the_zapiC true (u2_x0 the_zapiC 1 s0) with inl _ => false | inr _ => true end.

(* only the boolean is computed: normalizing the step's result itself (the whole inflate state) ran out of memory *)
Lemma rt_empty_streams_stop : forall s0, In s0 RtM2UDefs.rt_empty_streams ->
  forall x1, u2_stepP the_zapiC true (u2_x0 the_zapiC 1 s0) <> inl x1.
Proof.
  intros s0 HS x1 E.
  assert (B : u2_stops0 s0 = true).
  { unfold RtM2UDefs.rt_empty_streams in HS. cbn [In] in HS.
    repeat (destruct HS as [<-|HS]; [vm_compute; reflexivity|]).
    destruct HS. }
  unfold u2_stops0 in B. rewrite E in B. cbv beta iota in B. discriminate B.
Qed.
