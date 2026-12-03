(* SPDX-License-Identifier: MIT *)
(* gzio_fuzzer's driver: the stdout state after its lines, for printf("%d\n", v) at v = 0 and v = -1.
   The first printf flushes its line at the "\n" piece (writefn's ioctl answers not-a-tty, so so_lbf_nl becomes
   false); every later line is buffered.  The driver prints at most 4 lines of at most 3 bytes, so the 1024-byte
   buffer never fills before the exit flush. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Canon Stdio.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import RT_iface D_libiface.
Import ListNotations.
Open Scope Z_scope.

(** After the first line: active, fully buffered, not first; [L] the lines since. *)
Definition so_lines_l (L : list Z) : stdout_st := mkStdout true L false false.

(** The shapes a printf of the driver's line starts in: room for one more line of at most 24 bytes. *)
Definition so_shape_l (so : stdout_st) : Prop := so = stdout_init \/ exists L, zlength L <= 1000 /\ so = so_lines_l L.

(** What printf("%d\n", v) emits and leaves, [line] its text. *)
Definition emit_out (so : stdout_st) (line : list Z) : list Z := if so_first so then line else [].
Definition emit_next (so : stdout_st) (line : list Z) : stdout_st :=
  if so_first so then so_lines_l [] else so_lines_l (so_buf so ++ line).

(** The two lines the driver prints. *)
Definition line_ok (v : Z) (line : list Z) : Prop := (v = 0 /\ line = [48; 10]) \/ (v = -1 /\ line = [45; 49; 10]).

(* ---- bridges to compress's form ---- *)




Lemma zlength_zeros_out : forall k, zlength (zeros_out k) = 2 * Z.of_nat k.
Proof.
  induction k as [|k IH]; [reflexivity|]. unfold zeros_out in *. cbn [repeat concat]. unfold zlength in *.
  rewrite length_app. cbn [length]. lia.
Qed.

