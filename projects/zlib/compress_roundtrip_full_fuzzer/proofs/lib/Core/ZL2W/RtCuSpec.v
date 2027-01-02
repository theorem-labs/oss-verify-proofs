(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtCuSpec —                           (          s5, road (A)). NEW.
    [14]                    (          s3: RtCuSpec at 1.4 is        's): zlib 1.4's uncompress2.

    The round-trip instance's uncompress2 answer [cu_spec] and window grant [u2win_spec], defined from the Spec model's
    uncompress2 loop (Spec.ZHarnessC [u2_loop] / [u2_x0] / [u2_stepP] at [the_zapiC], the Z model the W5P walks prove
    the binary against).  Spec only: no W5P or RT file is read, so IH6 can be stated over [cu_spec] without the c2fam
    cone.  unit-d's RtU2Arm equalities at 1.4 (u2win_eq, cu_eq, for every 0 <= n) hold by these definitions
    (ZL2W.RtCuSpecEq); cu_eq also needs the one output-bytes fact [U2_BYTES], stated here.

    [14] What 1.4 changes (unit-d's c2fam at 1.4, pkg-c2fam14-ud-r1         ; its        /        notes):
    - zlib 1.4's uncompress2 has no destLen = 0 buffer, so destLen = 0 is the ordinary loop at dlen 0: the 1.3.1
      destLen = 0 copies (s_u2_loop0, s_u2_rc0) are gone and [cu_spec] / [u2win_spec] have one arm;
    - the code is 1.4's own test [s_u2_rcm] (Zc_iface.u2_rcm, verbatim: a Z_BUF_ERROR is a Z_DATA_ERROR exactly when
      len + the 32-bit avail_in is 0), where 1.3.1 read ZHarnessC.u2_rc;
    - [U2_BYTES] holds for every 0 <= n and without its code premise (its proof, ZL2W.RtU2Bytes, never read it).

    Copies (bodies verbatim, names prefixed s_): [s_u2_asks] = RtU2Arm.u2_asks, [s_u2_slen_out] = W5P
    Zc_iface.u2_slen_out, [s_u2_rcm] = W5P Zc_iface.u2_rcm.  Each is equal to its original by conversion (RtCuSpecEq
    checks it). *)

From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.ZApi
  ubsan_halts.Spec.ZApiC ubsan_halts.Spec.ZHarnessC ubsan_halts.Spec.ZInstC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.ZHarnessL
  ubsan_halts.Spec.Prelim.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop.
Import ListNotations.
Local Open Scope Z_scope.

(** whether the Spec uncompress2 run at destination size [dlen] asks for the window: at its first inflate call, or at
    its second *)
Definition s_u2_asks (dlen : Z) (src : list Z) : bool :=
  let x0 := u2_x0 the_zapiC dlen src in
  u2_wants the_zapiC x0 || match u2_stepP the_zapiC true x0 with inl x1 => u2_wants the_zapiC x1 | inr _ => false end.

(** the source length written back: slen0 - avail_in, as the machine stores it *)
Definition s_u2_slen_out (slen0 : Z) (x : u2L the_zapiC) : Z := (slen0 - (u2_ain the_zapiC x mod 2 ^ 32)) mod 2 ^ 64.

(** [14] 1.4's code: a Z_BUF_ERROR with nothing left (len + the 32-bit avail_in, as the machine adds them) is a data
    error *)
Definition s_u2_rcm (x : u2L the_zapiC) (err : Z) : Z :=
  if err =? Z_STREAM_END then Z_OK
  else if err =? Z_NEED_DICT then Z_DATA_ERROR
  else if (err =? Z_BUF_ERROR) && ((u2_len the_zapiC x + u2_ain the_zapiC x mod 2 ^ 32) mod 2 ^ 64 =? 0) then Z_DATA_ERROR
  else err.

(** the window grant: the Spec run's ask, at every destination size (1.4: no destLen = 0 arm) *)
Definition u2win_spec (cb : list Z) (n : Z) : bool := s_u2_asks n cb.

(** the answer (code, bytes, source length written back).  The [None] arm lies outside every bound under which the loop
    is total (Z.ZApiOkC.u2_total); there the answer is Z_DATA_ERROR with no bytes and the source length unchanged. *)
Definition cu_spec (cb : list Z) (n : Z) : Z * list Z * Z :=
  match u2_loop the_zapiC n cb with
  | Some (x, err) => (s_u2_rcm x err, rev_append (u2_orev the_zapiC x) [], s_u2_slen_out (rlen cb) x)
  | None => (Z_DATA_ERROR, [], rlen cb)
  end.

(** the one fact cu_eq needs beyond the definitions: a Spec run's output is bytes *)
Definition U2_BYTES : Prop :=
  forall cb n x err, 0 <= n <= 268435456 -> rlen cb <= 1073741824 -> Forall (fun b => 0 <= b < 256) cb ->
    u2_loop the_zapiC n cb = Some (x, err) ->
    Forall (fun b => 0 <= b < 256) (rev_append (u2_orev the_zapiC x) []).
