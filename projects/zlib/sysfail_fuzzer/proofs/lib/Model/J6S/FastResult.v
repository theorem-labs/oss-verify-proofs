(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-12. Factor IfSpec, IfwSpec and the shadow layouts. *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState.
Import ListNotations.
Local Open Scope Z_scope.

Local Abbreviation memory := (word -> option byte).

Definition stores (sp size P0 ON ZP S : Z) : franges :=
  [(sp, size); (P0, ON); (ZP, 12); (ZP + 24, 12); (ZP + 48, 8); (S + 8, 4); (S + 96, 12)].

(* The gzip readers also carry bytewise provenance for the output. *)
Definition with_output (extra : option Prop) (bits : Prop) :=
  match extra with None => bits | Some P => bits /\ P end.

Definition post (extra : option Prop) (keep : franges -> memory -> memory -> Prop)
    (segs : list Segment) (scalar : inflate_state -> Prop) (message : icall -> Prop)
    (writes : franges) (mem : memory) (c : icall) (r : iregs) (ZP I0 P0 : Z)
    (m' : memory) (w' : iw) : Prop :=
  let ON := arr_len (ic_outbuf c) in
  let c' := w_c w' in let s' := w_s w' in
  w_r w' = r /\ ic_input c' = ic_input c
  /\ (ic_total_in c' = ic_total_in c /\ ic_total_out c' = ic_total_out c
      /\ ic_adler c' = ic_adler c /\ ic_data_type c' = ic_data_type c)
  /\ arr_len (ic_outbuf c') = ON /\ (forall i, 0 <= i < ON -> 0 <= arr_get (ic_outbuf c') i < 256)
  /\ cells segs m' P0 1 1 ON (arr_get (ic_outbuf c'))
  /\ cell segs m' (ZP + 0) 8 (I0 + ic_next_in c') /\ cell segs m' (ZP + 8) 4 (ic_avail_in c')
  /\ cell segs m' (ZP + 24) 8 (P0 + ic_next_out c') /\ cell segs m' (ZP + 32) 4 (ic_avail_out c')
  /\ scalar s' /\ message c'
  /\ keep writes mem m' /\ (forall x, mem x <> None -> m' x <> None)
  /\ 0 <= ic_next_in c' <= arr_len (ic_input c) /\ 0 <= ic_next_out c' <= ON
  /\ 0 <= is_hold s' < 2 ^ is_bits s' /\ with_output extra (0 <= is_bits s' < 8).

Definition diagnostic (accept : Z -> Z -> Prop) segs (mem m' : memory) ZP c c' :=
  (ic_msg c' = ic_msg c /\ (forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> m' x = mem x))
  \/ (exists p, cell segs m' (ZP + 48) 8 p /\ accept (ic_msg c') p).
