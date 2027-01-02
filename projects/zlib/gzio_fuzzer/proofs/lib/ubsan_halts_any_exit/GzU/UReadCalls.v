(* SPDX-License-Identifier: MIT *)
(** * GzU.UReadCalls — on the UBSan image ([usegs]), ported from GzR.GzReadCalls — the callees the read side (c4) assumes beyond [Gz.GzCallees]

    In [GzContracts.call_contract]'s shape over the same abstract [env] / [frame]:
    - [read_eof_spec]: read(fd, buf, n) on a file at its end (the empty temp file under forced_only,
      [rd_eof]): 0, nothing written, the file still at its end;
    - [iinit2_spec]: inflateInit2_(strm, 31, "1.3.1", 112), zalloc / zfree / opaque NULL, as gz_look
      calls it (the inflate counterpart of [GzDeflCalls.dinit2_spec]);
    - [iend_spec]: inflateEnd(strm) (as [GzDeflCalls.dend_spec]);
    - [close_rd_spec]: close(fd) of the read handle's fd, as gzclose_r calls it.
    The instance discharges them: read wrapper, and [GzI.IBridge.iinit2_spec_ok] /
    [iend_spec_ok] through the gz layer's malloc / free contracts (the light inflate representation
    [GzI.GiEnd.gi_rep]).  As in [GzDeflCalls.dend_spec], the stream lies in an owned allocation and every
    kept interval is owned or above sp ([kx_off]); the version is gz_look's literal in .rodata (an arbitrary
    [cstr] could sit in the free stack, where inflateInit2_'s frame overwrites it before the check). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzDeflCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import UImage GzPcU UTrap.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(** gzio's link: read, inflateInit2_, inflateEnd. *)
Definition GZC_READ : Z := 0x2fb94.
Definition GZC_INFLATEINIT2_ : Z := 0x19e14.
Definition GZC_INFLATEEND : Z := 0x1c950.
Definition GZC_CLOSE : Z := 0x2fb34.
(** ZLIB_VERSION "1.3.1", the literal gz_look passes ([GzI.GiInit2.A_ZVERSION_GZ]). *)
Definition GZC_ZVERSION : Z := 0x10427.

Section ReadCalls.
Variable segs : list Segment.
Context {St ptr DS IS Cl : Type}.
Variable gops : gz_ops (@M St) ptr DS IS.
Variables (read_stack init2_stack end_stack close_stack : Z).
Variable addr : ptr -> Z.
Variable zri : mem -> Z -> IS -> Prop.
Variables (i_tin i_tout : IS -> Z).
Variable iblocks : IS -> list (ptr * Z).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Hypothesis Halign : law_owned_align addr env.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable rd_eof : St -> Z -> Prop.

Local Notation call := (call_contract segs env frame).

(** read(fd, buf, n) on a file at its end: returns 0, writes nothing, keeps what the gz layer owns.  The buffer
    is writable (the read node's [at_node] asks it of the kernel's destination). *)
Definition read_eof_spec : Prop :=
  forall (O : list (ptr * Z)) (fd Bf n : Z),
  0 <= fd < 2 ^ 31 -> 0 <= n < 2 ^ 31 ->
  call GZC_READ read_stack O (gsys_read gops fd n) [] (fp_of addr O) (fun _ => O)
    (fun _ s m _ a0 a1 a2 _ _ _ _ _ => rd_eof s fd /\ wr_at segs m Bf n /\ a0 = wz fd /\ a1 = wz Bf /\ a2 = wz n)
    (fun r s' _ a0' => r = (0, []) /\ a0' = wz 0 /\ rd_eof s' fd).

(** inflateInit2_(strm, 31, "1.3.1", 112), zalloc/zfree/opaque NULL, the stream non-NULL.  Success: the
    stream holds [i] (its allocations now owned), totals 0, the pointer fields untouched.  Failure
    (Z_MEM_ERROR): nothing owned, the public part untouched.  One premise beyond plain's text (U5): the stream is
    8-aligned, which UBSan's inflateInit2_ and inflateEnd check (a trap otherwise), as projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzIA/IA_Calls.v states it. *)
Definition iinit2_spec : Prop :=
  forall (O : list (ptr * Z)) (S ni ai ti no ao to : Z) (p1 p2 : list byte)
         (jmsg jstate : word) (jrest : list byte) (Kx : list (Z * Z)),
  disj_all [(S, S + ZSTREAM_SIZE)] Kx -> owned_in addr O [(S, S + ZSTREAM_SIZE)] -> 0 < S -> S mod 8 = 0 ->
  call GZC_INFLATEINIT2_ init2_stack O (gi_init2 gops) [] Kx
    (fun r => match r with inl i => O ++ iblocks i | inr _ => O end)
    (fun _ _ m sp a0 a1 a2 a3 _ _ _ _ =>
       rw_cells segs m S (zs_head ni ai ti no ao to p1 p2
                          ++ [C8 jmsg; C8 jstate; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 jrest])
       /\ a0 = wz S /\ a1 = wz 31 /\ a2 = wz GZC_ZVERSION /\ a3 = wz ZSTREAM_SIZE /\ kx_off addr O sp Kx)
    (fun r _ m' a0' =>
       match r with
       | inl i =>
           a0' = gzw Z_OK /\ i_tin i = 0 /\ i_tout i = 0
           /\ (exists p1' p2', rw_cells segs m' S (zs_head ni ai 0 no ao 0 p1' p2'))
           /\ zri m' S i
           /\ ivs_disjoint (fp_of addr (iblocks i))
           /\ Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (fp_of addr (iblocks i))
           /\ Forall (fun iv => Forall (fun jv => snd iv <= fst jv \/ snd jv <= fst iv) (fp_of addr O))
                     (fp_of addr (iblocks i))
       | inr rc =>
           a0' = gzw rc /\ rc = Z_MEM_ERROR
           /\ rw_cells segs m' S (zs_head ni ai ti no ao to p1 p2)
           /\ (exists j, rw_cells segs m' (S + ZSTREAM_PUB) [CB 64 j])
       end).

(** inflateEnd(strm): the stream's allocations freed (they come last in what a handle owns); they lie
    apart from the stream, and neither the stream nor they are NULL (inflateStateCheck tests both; owned
    blocks may lie below the image, so this no longer follows from the env). *)
Definition iend_spec : Prop :=
  forall (O : list (ptr * Z)) (S ni ai ti no ao to : Z) (i : IS) (p1 p2 : list byte) (Kx : list (Z * Z)),
  disj_all ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (iblocks i)) Kx ->
  owned_in addr O [(S, S + ZSTREAM_SIZE)] ->
  Forall (fun iv => S + ZSTREAM_SIZE <= fst iv \/ snd iv <= S) (fp_of addr (iblocks i)) ->
  0 < S -> S mod 8 = 0 -> Forall (fun iv => 0 < fst iv) (fp_of addr (iblocks i)) ->
  call GZC_INFLATEEND end_stack (O ++ iblocks i) (gi_end gops i) [] Kx (fun _ => O)
    (fun _ _ m sp a0 _ _ _ _ _ _ _ =>
       rw_cells segs m S (zs_head ni ai ti no ao to p1 p2) /\ zri m S i /\ a0 = wz S
       /\ kx_off addr (O ++ iblocks i) sp Kx)
    (fun rc _ m' a0' =>
       a0' = gzw rc /\ rw_cells segs m' S (zs_head ni ai ti no ao to p1 p2)
       /\ (exists j, rw_cells segs m' (S + ZSTREAM_PUB) [CB 64 j])).

(** close(fd) of the read handle's fd (gzclose_r): 0, or -1 when close failed (the code returns Z_ERRNO
    for any nonzero result, the model for [inr] only); nothing the gz layer owns changes. *)
Definition close_rd_spec : Prop :=
  forall (O : list (ptr * Z)) (fd : Z),
  0 <= fd < 2 ^ 31 ->
  call GZC_CLOSE close_stack O (c_close gops fd) [] (fp_of addr O) (fun _ => O)
    (fun _ s _ _ a0 _ _ _ _ _ _ _ => rd_eof s fd /\ a0 = wz fd)
    (fun r _ _ a0' => match r with inl v => v = 0 /\ a0' = wz 0 | inr _ => a0' = gzw (-1) end).

Definition read_calls_ok : Prop := read_eof_spec /\ iinit2_spec /\ iend_spec /\ close_rd_spec.

End ReadCalls.
