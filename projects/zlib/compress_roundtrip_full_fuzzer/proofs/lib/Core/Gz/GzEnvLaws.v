(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Gz.GzEnvLaws — what the gz-layer proofs need of the abstract [env] / [frame] / [client]

    [GzContracts] leaves the caller's world abstract: [env c s m O sp tp lo] (the world while the gz
    layer owns the allocations [O], the stack free from [lo] to [sp]), [frame c s s' m m' sp X] (what a
    call leaves of its caller's memory, but for the intervals [X]), and [client c s sp a n] (memory
    the caller owns and lets a call write).  Composing calls needs a handful of laws about them; each is
    a lemma for submission 5's [lx_env] / [lx_post_env] shape (RHEAP over the owned blocks and the
    client's, the statics, [stk] for the stack, [lx_pres] for the frame).  The instance proves
    [env_laws] once; every gz-layer proof assumes it. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr
  ubsan_halts.Lib.FP ubsan_halts.Lib.Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Section Laws.
Variable segs : list Segment.
Context {St ptr Cl : Type}.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.

(** The memory invariant holds in every [env]. *)
Definition law_mem_inv : Prop := forall c s m O sp tp lo, env c s m O sp tp lo -> mem_inv segs m.

(** The stack from [lo] to [sp] is free, writable stack. *)
Definition law_stk : Prop :=
  forall c s m O sp tp lo, env c s m O sp tp lo -> stk segs m lo (bv_unsigned sp).

(** The owned allocations lie outside the free stack. *)
Definition law_stack_sep : Prop :=
  forall c s m O sp tp lo, env c s m O sp tp lo ->
  Forall (fun iv => snd iv <= lo \/ bv_unsigned sp <= fst iv) (fp_of addr O).

(** [env] does not care about the order of the owned allocations (RHEAP is up to permutation). *)
Definition law_perm : Prop :=
  forall c s m O O' sp tp lo, Permutation O O' -> env c s m O sp tp lo -> env c s m O' sp tp lo.

(** A write inside the owned allocations or the free stack keeps [env] and the caller's memory. *)
Definition law_own_write : Prop :=
  forall c s m m' O sp tp lo,
  env c s m O sp tp lo -> munch ((lo, bv_unsigned sp) :: fp_of addr O) m m' -> wmono segs m m' -> mem_inv segs m' ->
  env c s m' O sp tp lo /\ frame c s s m m' sp [].

(** Pushing a frame: after writes inside the owned allocations or the free stack, [env] holds at a
    lower stack pointer [sp'] (the frame [sp', sp) is the caller's now). *)
Definition law_push : Prop :=
  forall c s m m' O sp sp' tp lo,
  env c s m O sp tp lo -> lo <= bv_unsigned sp' <= bv_unsigned sp ->
  munch ((lo, bv_unsigned sp) :: fp_of addr O) m m' -> wmono segs m m' -> mem_inv segs m' ->
  env c s m' O sp' tp lo.

(** Popping a frame: [env] at [sp'], with [sp, sp') still stack and [sp] a stack pointer [env] once
    held at (the function's entry), gives [env] at [sp]. *)
Definition law_pop : Prop :=
  forall c s m O sp sp' tp lo s0 m0 O0,
  env c s m O sp' tp lo -> env c s0 m0 O0 sp tp lo ->
  bv_unsigned sp' <= bv_unsigned sp -> stk segs m (bv_unsigned sp') (bv_unsigned sp) ->
  env c s m O sp tp lo.

(** Writes in the free stack (from [lo'], at or above an [env]'s stack bound, up to [sp]) are the callee's own
    business. *)
Definition law_frame_local : Prop :=
  forall c s m m' sp X lo', munch [(lo', bv_unsigned sp)] m m' -> wmono segs m m' ->
  (exists O tp lo, env c s m O sp tp lo /\ lo <= lo') -> frame c s s m m' sp X.

Definition law_frame_refl : Prop := forall c s m sp X, frame c s s m m sp X.

Definition law_frame_trans : Prop :=
  forall c s1 s2 s3 m1 m2 m3 sp X,
  frame c s1 s2 m1 m2 sp X -> frame c s2 s3 m2 m3 sp X -> frame c s1 s3 m1 m3 sp X.

(** A callee's frame (at its lower stack pointer, with fewer client writes) is its caller's. *)
Definition law_frame_mono : Prop :=
  forall c s s' m m' sp sp' X X',
  frame c s s' m m' sp' X -> bv_unsigned sp' <= bv_unsigned sp ->
  (forall x, outside X' x -> outside X x) -> frame c s s' m m' sp X'.

(** Above the stack pointer, a call changes only its client footprint. *)
Definition law_frame_above : Prop :=
  forall c s s' m m' sp X (x : word),
  frame c s s' m m' sp X -> bv_unsigned sp <= bv_unsigned x -> outside X (bv_unsigned x) -> m' x = m x.

(** The caller's own memory lies outside everything the gz layer owns. *)
Definition law_client_sep : Prop :=
  forall c s m O sp tp lo E n,
  env c s m O sp tp lo -> client c s sp E n ->
  Forall (fun iv => E + n <= fst iv \/ snd iv <= E) (fp_of addr O).

(** A write of the caller's own memory keeps [env] and is the call's whole client footprint. *)
Definition law_client_write : Prop :=
  forall c s m m' O sp tp lo E n,
  env c s m O sp tp lo -> client c s sp E n -> munch [(E, E + n)] m m' -> wmono segs m m' -> mem_inv segs m' ->
  env c s m' O sp tp lo /\ frame c s s m m' sp [(E, E + n)].

Definition env_laws : Prop :=
  law_mem_inv /\ law_stk /\ law_stack_sep /\ law_perm /\ law_own_write /\ law_push /\ law_pop /\ law_frame_local /\ law_frame_refl
  /\ law_frame_trans /\ law_frame_mono /\ law_frame_above /\ law_client_sep /\ law_client_write.

(** The caller's own memory across calls (gz_read copies into the caller's buffer before and after
    gz_fetch): a separate set, so [env_laws]' users are unaffected. *)

(** A call leaves the caller's own memory the caller's ... *)
Definition law_client_frame : Prop :=
  forall c s s' m m' sp X E n, frame c s s' m m' sp X -> client c s sp E n -> client c s' sp E n.

(** ... and writes none of it outside the call's client footprint [X]. *)
Definition law_client_keep : Prop :=
  forall c s s' m m' sp X E n (x : word), frame c s s' m m' sp X -> client c s sp E n ->
  E <= bv_unsigned x < E + n -> outside X (bv_unsigned x) -> m' x = m x.

(** The caller's own memory is not free stack. *)
Definition law_client_stack : Prop :=
  forall c s m O sp tp lo E n, env c s m O sp tp lo -> client c s sp E n ->
  E + n <= lo \/ bv_unsigned sp <= E.

Definition client_laws : Prop := law_client_frame /\ law_client_keep /\ law_client_stack.

(** A frame pushed below [sp] leaves the caller's own memory the caller's (pc-inflate: gzread and gzfread hand
    their caller's buffer to gz_read below their own frame).  Separate, so that [client_laws]' users are
    unaffected. *)
Definition law_client_sp : Prop :=
  forall c s sp sp' E n, client c s sp E n -> bv_unsigned sp' <= bv_unsigned sp -> client c s sp' E n.

(** Everything the gz layer owns lies below the stack (port-small: submission 5's mallocng blocks end at
    or below alloc_ceiling, and alloc_ceiling <= lo).  It implies [law_stack_sep]; kept separate so that
    [env_laws]' users are unaffected. *)
Definition law_heap_below : Prop :=
  forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => snd iv <= lo) (fp_of addr O).

(** What the kit's deflate theorems also ask of the world (t1-uncompress's bridge): the image's RELRO
    [lo_r, hi_r) holds no writable byte (deflate reads its configuration table there), everything owned
    lies outside the image [img_lo, img_hi) (mallocng may place a block below it: port-small), and the stack
    pointer is far below 2^63. *)
Definition law_relro (lo_r hi_r : Z) : Prop :=
  forall c s m O sp tp lo, env c s m O sp tp lo -> forall a : word, lo_r <= bv_unsigned a < hi_r -> m a = None.

Definition law_heap_img (img_lo img_hi : Z) : Prop :=
  forall c s m O sp tp lo, env c s m O sp tp lo ->
  Forall (fun iv => snd iv <= img_lo \/ img_hi <= fst iv) (fp_of addr O).

(** Every owned block is 16-aligned (they all come from mallocng): deflateInit2_'s stream and blocks (the kit's
    [dlay_ok]). *)
Definition law_owned_align : Prop :=
  forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => fst iv mod 16 = 0) (fp_of addr O).

(** Every owned block is followed by readable bytes up to the next 8-aligned address (mallocng's slots are
    16-byte multiples): musl's strlen reads the aligned word holding a string's NUL, as in gz_error's
    strlen(state->path) (lps-gzio-model's D1). *)
Definition law_owned_slack : Prop :=
  forall c s m O sp tp lo, env c s m O sp tp lo ->
  Forall (fun iv => exists sl : list byte, bytes_at segs m (snd iv) sl /\ (- snd iv) mod 8 <= Z.of_nat (length sl))
         (fp_of addr O).

(** The stack's low bound lies above the image (pc-inflate: the inflate entries' frame stores against the image's
    cells; the instance: alloc_ceiling <= lo). *)
Definition law_lo_img (img_hi : Z) : Prop :=
  forall c s m O sp tp lo, env c s m O sp tp lo -> img_hi <= lo.

Definition law_sp_bound : Prop :=
  forall c s m O sp tp lo, env c s m O sp tp lo -> bv_unsigned sp < 2 ^ 62.

(** A read handle's file stays at its end across any call (pc-inflate: no gz call writes the file a read
    handle reads, and an lseek on the empty file leaves it at its end). *)
Definition law_rd_frame (rd_eof : St -> Z -> Prop) : Prop :=
  forall c s s' m m' sp X fd, frame c s s' m m' sp X -> rd_eof s fd -> rd_eof s' fd.

(** A write handle's fd stays open for writing across any call (the temp file's ghost in the state: no gz call
    closes the write handle's fd but gzclose, which ends the handle). *)
Definition law_wr_frame (wr_ok : St -> Z -> Prop) : Prop :=
  forall c s s' m m' sp X fd, frame c s s' m m' sp X -> wr_ok s fd -> wr_ok s' fd.

End Laws.
