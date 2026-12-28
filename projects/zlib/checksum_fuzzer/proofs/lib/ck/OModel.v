(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/Driver.v at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67: its definition MAX_INPUT (line 15), word for word; the rest of this file
   is new; lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); Proof
   using lines that clear unused section variables on 3 section lemmas. *)
(** * ck/OModel: the one program model of checksum_fuzzer

    WHAT IT IS.  For a process input (its argv and its starting file
    system), the set of finite traces every build of the harness must have:
    the bytes it writes to each descriptor and its exit status.  Each
    build's machine run is compared with this one set ([OGen.side_ok]);
    two builds agree because both equal it ([Equivalence.trace_equiv],
    by transitivity).  There is no model of any build's allocator here and
    no relation between two builds' models.

    ALLOCATIONS FROM THE ORACLE.  The driver allocates at three places: the
    input buffer (65536 bytes), its regrowth (twice the capacity, each time
    the content fills it) and the payload copy.  Each request either gives
    a block or fails; which of the two the environment may choose is the
    [oracle]'s answer for the request's size ([refusable]).  A failure is
    visible only as its message and exit status, never through a block's
    address: no trace here depends on a pointer value.  Two oracles serve
    the statements:
    - [o_forced]: no request is refused.  This is [Env.alloc_forced_only]
      and [Env.forced_only] (a request fails only when the budget is spent
      or no address range is free) for this driver, whose requests sum to
      less than 2 GiB on every input it accepts;
    - [o_any]: every request may be refused ([Env.may_fail]).

    PER FUNCTION.  [t_main] is the driver's [main] with its argument check,
    [t_read_all] the reading of the input file (open, the buffer and its
    regrowth, the reads), [t_target_run] the call of the harness one to
    four times with the payload, and [harness_rc] the value
    LLVMFuzzerTestOneInput returns (0: its six checks hold, which the walks
    of the CRC-32 and Adler-32 code prove against the cks models; a failed
    check aborts, which no trace here contains).  [line_of_rc] is
    printf("%d\n", rc).

    Image-free and entry-free: no segment, no entry, no address numeral.
    The numbers in it are the driver's sizes (65536, 67108864 = 64 MiB, the
    header of 6 bytes) and the path limit 4096 of lps's file system.
    No axiom, no parameter, no unfinished proof. *)
From Stdlib Require Import ZArith NArith List Lia Bool String Ascii.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require Import OTraces.
Import ListNotations.
Open Scope bv_scope.

(** ** The oracle *)

From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).
Record oracle := mkOracle { refusable : Z -> bool }.

Definition o_forced : oracle := mkOracle (fun _ => false).
Definition o_any : oracle := mkOracle (fun _ => true).

(** One request of [n] bytes: the block, then [K]; or, when the oracle lets
    the environment refuse it, the failure, then [F]. *)
Definition t_alloc (o : oracle) (n : Z) (F K : TSet) : TSet :=
  if refusable o n then t_alt2 F K else K.

(** A run of requests whose failures all end the same way, [F]. *)
Definition t_allocs (o : oracle) (ns : list Z) (F K : TSet) : TSet :=
  if existsb (refusable o) ns then t_alt2 F K else K.

(** ** Bytes and messages *)

Definition s2b (s : string) : list byte :=
  map (fun a => Z_to_bv 8 (Z.of_nat (nat_of_ascii a))) (list_ascii_of_string s).

Definition W (ch : Z) (s : list byte) : list event := map (WriteEv (Z_to_bv 64 ch)) s.

Definition exit_code (z : Z) : word := Z_to_bv 64 z.

(** Write [msg] to standard error, exit 2. *)
Definition t_die (msg : list byte) (fs : Fs.Fs) : TSet :=
  t_emit (W 2 msg) (t_exit (exit_code 2) fs).

Definition msg_usage (argv0 : list byte) : list byte :=
  s2b "usage: " ++ argv0 ++ s2b " INPUT" ++ [Z_to_bv 8 10].
Definition msg_cannot_open (path : list byte) : list byte :=
  s2b "cli: cannot open " ++ path ++ [Z_to_bv 8 10].
Definition msg_read_error (path : list byte) : list byte :=
  s2b "cli: read error on " ++ path ++ [Z_to_bv 8 10].
Definition msg_oom : list byte := s2b "cli: out of memory" ++ [Z_to_bv 8 10].
Definition msg_refused : list byte :=
  s2b "cli: input >= 67108864 bytes, refused" ++ [Z_to_bv 8 10].
Definition msg_short : list byte :=
  s2b "cli: input shorter than header" ++ [Z_to_bv 8 10].
Definition msg_overrun : list byte :=
  s2b "cli: config_len overruns input" ++ [Z_to_bv 8 10].

(** ** The harness and printf *)

(** LLVMFuzzerTestOneInput's return value on every input it returns on. *)
Definition harness_rc : Z := 0.

(** printf("%d\n", rc) for rc = 0, the only value [harness_rc] takes. *)
Definition line_of_rc (rc : Z) : list byte :=
  if Z.eqb rc 0 then [Z_to_bv 8 48; Z_to_bv 8 10] else [].

Fixpoint rc_lines (calls : nat) : list byte :=
  match calls with
  | O => []
  | S k => line_of_rc harness_rc ++ rc_lines k
  end.

(** ** The driver *)

Definition MAX_INPUT : Z := 67108864%Z.
Definition BUF0 : Z := 65536%Z.

(** The sizes the read loop asks for on a file of [len] bytes: the first
    buffer, then twice the capacity each time the content fills it, while
    the capacity is below [MAX_INPUT]. *)
Definition read_reqs (len : nat) : list Z :=
  BUF0 :: map (fun k => BUF0 * 2 ^ (Z.of_nat k + 1))%Z
              (filter (fun k => (BUF0 * 2 ^ Z.of_nat k <=? Z.of_nat len)%Z) (seq 0 10)).

(** After the header: copy the payload (a request of its length, when it
    is not empty), call the harness [calls] times, print each value, exit.
    A refused copy ends the run with status 2, or 0 in counting mode. *)
Definition t_target_run (o : oracle) (payload_len calls : nat) (counting : bool) (fs : Fs.Fs) : TSet :=
  let succ := t_emit (W 1 (rc_lines calls)) (t_exit (exit_code 0) fs) in
  match payload_len with
  | O => succ
  | _ => t_alloc o (Z.of_nat payload_len) (t_exit (exit_code (if counting then 0 else 2)) fs) succ
  end.

(** The file's bytes are read: the header and the run. *)
Definition t_body (o : oracle) (data : list byte) (fs : Fs.Fs) : TSet :=
  let len := length data in
  if (MAX_INPUT <=? Z.of_nat len)%Z then t_die msg_refused fs
  else if (len <? 6)%nat then t_die msg_short fs
  else
    let b0 := bv_unsigned (nth 0 data (Z_to_bv 8 0)) in
    let b1 := bv_unsigned (nth 1 data (Z_to_bv 8 0)) in
    let b2 := bv_unsigned (nth 2 data (Z_to_bv 8 0)) in
    let cfg := (b0 + 256 * b1)%Z in
    let config_len := Z.to_nat (cfg mod 32768) in
    let counting := (32768 <=? cfg)%Z in
    if (len <? 6 + config_len)%nat then t_die msg_overrun fs
    else
      let payload_len := (len - 6 - config_len)%nat in
      let calls := match config_len with O => 1%nat | _ => S (Z.to_nat (b2 mod 4)) end in
      t_target_run o payload_len calls counting fs.

(** A regular file opened: its buffer and regrowth requests, then the body. *)
Definition t_read_all (o : oracle) (data : list byte) (fs : Fs.Fs) : TSet :=
  t_allocs o (read_reqs (length data)) (t_die msg_oom fs) (t_body o data fs).

(** The directory "." opened: its buffer request, then the read fails. *)
Definition t_read_dir (o : oracle) (path : list byte) (fs : Fs.Fs) : TSet :=
  t_alloc o BUF0 (t_die msg_oom fs) (t_die (msg_read_error path) fs).

Definition dot_path : list byte := [Z_to_bv 8 46].

Fixpoint list_byte_eqb (p q : list byte) : bool :=
  match p, q with
  | [], [] => true
  | a :: p', b :: q' => bv_eqb a b && list_byte_eqb p' q'
  | _, _ => false
  end.

(** [main]: the argument check, the open (which the environment may refuse
    for any path, [Env.alloc_forced_only] and [Env.may_fail] alike), then
    the file. *)
Definition t_main (o : oracle) (argv : list (list byte)) (fs0 : Fs.Fs) : TSet :=
  match argv with
  | [_; path] =>
      if (4096 <=? length path)%nat then t_die (msg_cannot_open path) fs0
      else if list_byte_eqb path [] then t_die (msg_cannot_open path) fs0
      else if list_byte_eqb path dot_path then
        t_alt2 (t_die (msg_cannot_open path) fs0) (t_read_dir o path fs0)
      else match fs_lookup fs0 path with
           | None => t_die (msg_cannot_open path) fs0
           | Some data => t_alt2 (t_die (msg_cannot_open path) fs0) (t_read_all o data fs0)
           end
  | _ => t_die (msg_usage (hd [] argv)) fs0
  end.

(** The one model: the traces of every build on input [argv], [fs0]. *)
Definition model (o : oracle) (argv : list (list byte)) (fs0 : Fs.Fs) : TSet := t_main o argv fs0.

(** ** The model's exits: 0 or 2, for every oracle

    The model's termination fact: every trace that ends, ends with exit
    status 0 or 2, and never with a kill.  With an inductive realization of
    the model by a build ([OGen.side_ok]) this is what gives the halting
    statements. *)

Lemma quiet_W : forall ch s, quiet (W ch s).
Proof.
  intros ch s e Hin. unfold W in Hin. apply in_map_iff in Hin as (b & <- & _). exact I.
Qed.

Lemma ends_in_die : forall S msg fs, In (exit_code 2) S -> ends_in S (t_die msg fs).
Proof. intros S msg fs H. apply ends_in_emit_quiet; [apply quiet_W | apply ends_in_exit; exact H]. Qed.

Lemma ends_in_alloc : forall S o n F K, ends_in S F -> ends_in S K -> ends_in S (t_alloc o n F K).
Proof. intros S o n F K HF HK. unfold t_alloc. destruct (refusable o n); [apply ends_in_alt2|]; assumption. Qed.

Lemma ends_in_allocs : forall S o ns F K, ends_in S F -> ends_in S K -> ends_in S (t_allocs o ns F K).
Proof. intros S o ns F K HF HK. unfold t_allocs. destruct (existsb _ ns); [apply ends_in_alt2|]; assumption. Qed.

Section Exits02.
Variable S : list word.
Hypothesis H0 : In (exit_code 0) S.
Hypothesis H2 : In (exit_code 2) S.

Lemma ends_in_target_run : forall o pl calls counting fs, ends_in S (t_target_run o pl calls counting fs).
Proof using S H0 H2. ltac2:(PinC.pin_clear [@S; @H0; @H2]).
  intros o pl calls counting fs. unfold t_target_run.
  assert (Hs : ends_in S (t_emit (W 1 (rc_lines calls)) (t_exit (exit_code 0) fs)))
    by (apply ends_in_emit_quiet; [apply quiet_W | apply ends_in_exit; exact H0]).
  destruct pl as [|pl]; [exact Hs|].
  apply ends_in_alloc; [| exact Hs]. apply ends_in_exit. destruct counting; assumption.
Qed.

Lemma ends_in_body : forall o data fs, ends_in S (t_body o data fs).
Proof using S H0 H2. ltac2:(PinC.pin_clear [@S; @H0; @H2]).
  intros o data fs. unfold t_body.
  repeat match goal with |- context [if ?b then _ else _] => destruct b end;
    first [apply ends_in_die; exact H2 | apply ends_in_target_run].
Qed.

Lemma ends_in_model : forall o argv fs, ends_in S (model o argv fs).
Proof using S H0 H2. ltac2:(PinC.pin_clear [@S; @H0; @H2]).
  intros o argv fs. unfold model, t_main.
  destruct argv as [|a [|path [|b rest]]]; try (apply ends_in_die; exact H2).
  repeat match goal with |- context [if ?b then _ else _] => destruct b end;
    try (apply ends_in_die; exact H2).
  - apply ends_in_alt2; [apply ends_in_die; exact H2|].
    unfold t_read_dir. apply ends_in_alloc; apply ends_in_die; exact H2.
  - destruct (fs_lookup fs path) as [data|]; [| apply ends_in_die; exact H2].
    apply ends_in_alt2; [apply ends_in_die; exact H2|].
    unfold t_read_all. apply ends_in_allocs; [apply ends_in_die; exact H2 | apply ends_in_body].
Qed.
End Exits02.

Lemma model_ends_in_02 : forall o argv fs, ends_in [exit_code 0; exit_code 2] (model o argv fs).
Proof. intros. apply ends_in_model; [left | right; left]; reflexivity. Qed.
