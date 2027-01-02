(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Leaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Stream Require Backend.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Update Require Import Spec.
Open Scope Z_scope.

Record entry (S : Type) := invoke {
  base : S;
  op : command;
  header_ptr : Z
}.
Arguments invoke {_} _ _ _.
Arguments base {_} _.
Arguments op {_} _.
Arguments header_ptr {_} _.

Record symbols := addresses {
  set_header : Z;
  prime : Z;
  tune : Z
}.

Section Inputs.
Context {S : Type} (b : Backend.backend_for deflate_state S).
Definition logical (i : entry S) := (Backend.state_at b (base i), op i).

Definition arguments (handles : Z -> option Z) (i : entry S) :=
  let ds := Backend.state_at b (base i) in
  match op i with
  | SetHeader id => 0 < id /\ handles id = Some (header_ptr i) /\ 0 < header_ptr i < 2^64
  | Prime bits value =>
    -2^31 <= bits < 2^31 /\ -2^31 <= value < 2^31 /\
    (Deflate.deflateStateCheck ds = false -> ds_pending ds = 0) /\
    (Deflate.deflateStateCheck ds = false ->
      ds_status ds = INIT_STATE \/ ds_status ds = GZIP_STATE)
  | Tune good lazy nice chain =>
    -2^31 <= good < 2^31 /\ -2^31 <= lazy < 2^31 /\
    -2^31 <= nice < 2^31 /\ -2^31 <= chain < 2^31 /\
    (0 <= good <= 258 /\ 0 <= lazy <= 258 /\ 0 <= nice <= 258 /\ 0 <= chain <= 4096 /\
     (ds_level ds <> 0 -> 1 <= chain))
  end.

(* Tune has a fifth argument. Load a4 from the logical command just as
   the other three arguments are loaded into a1 through a3. *)
Definition with_chain (r : registers) chain :=
  regs (mem r) (fr r) (fc r) (x1 r) (x2 r) (x3 r) (x4 r) (x5 r) (x6 r) (x7 r)
    (x8 r) (x9 r) (x10 r) (x11 r) (x12 r) (x13 r) (Z_to_bv 64 chain)
    (x15 r) (x16 r) (x17 r) (x18 r) (x19 r) (x20 r) (x21 r) (x22 r) (x23 r)
    (x24 r) (x25 r) (x26 r) (x27 r) (x28 r) (x29 r) (x30 r) (x31 r).

Definition start (pc : symbols) (i : entry S) :=
  let s := base i in
  match op i with
  | SetHeader _ => Backend.start1 b (set_header pc) s (header_ptr i)
  | Prime bits value => Backend.start2 b (prime pc) s bits value
  | Tune good lazy nice chain =>
    at_args (Backend.rom b) (with_chain (Backend.registers_at b s) chain)
      (Z_to_bv 64 (tune pc)) (Z_to_bv 64 (Backend.stream_at b s))
      (Z_to_bv 64 good) (Z_to_bv 64 lazy) (Z_to_bv 64 nice)
  end.
End Inputs.
