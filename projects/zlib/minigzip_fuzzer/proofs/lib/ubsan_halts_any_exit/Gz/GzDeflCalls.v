(** * Gz.GzDeflCalls — the deflate calls the write path (c2) assumes, as gzwrite.c makes them
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-85kb) *)

    One [GzContracts.call_contract] statement per zlib entry point gz_init / gz_comp / gzsetparams /
    gzclose_w call, over the gz model's deflate functions ([gd_init2], [gd_deflate], [gd_reset],
    [gd_params], [gd_end] of [gops]) and the instance's stream relation ([zrd], [d_tin] / [d_tout],
    [dblocks]).  The stream [S] is the z_stream inside a gz_state (heap), its input either the gz
    layer's [in] buffer or a caller's buffer (gz_write's direct branch), its output inside [out].
    Each callee keeps any caller intervals [Kx] that miss what it writes ([disj_all]).  The
    instance (submission 5's machine deflate plus t1-uncompress's gzip-wrapper pieces, port/gzio/
    overlay/GzW) discharges them once. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(** "1.3.1", the ZLIB_VERSION gz_init passes (deflateInit2_ reads its first byte). *)
Definition zlib_version : list Z := [49; 46; 51; 46; 49].

(** 1.4 (        draft for pc-deflate, 2026-11-07): "1.4", the ZLIB_VERSION 1.4's gz_init passes (deflateInit2_
    reads only its first byte).  [zlib_version] above stays "1.3.1": the 1.3.1 class images (ClsA3 / ClsB) read it. *)
Definition zlib_version14 : list Z := [49; 46; 52].

(** Its address in gzio_fuzzer's .rodata, the literal gz_init passes ([GzP.GzInit.version_bytes]): deflateInit2_
    reads version[0] after pushing its frame, so the string must not be free stack.  1.4: 0x104c4 (the plain image's
    gz_init 0x1727c / 0x1728c; 1.3.1's was 0x102f1). *)
Definition GZD_ZVERSION : Z := (symaddr (Symbols.Plain.Sec.s_rodata + 0x260)%Z).

Section DeflCalls.
Variable segs : list Segment.
Context {St ptr DS IS Cl : Type}.
Variable gops : gz_ops (@M St) ptr DS IS.
Variable cpc_of : gz_callee -> Z.
Variable cstack_of : gz_callee -> Z.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variables (d_tin d_tout : DS -> Z).
Variable dblocks : DS -> list (ptr * Z).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.

Local Notation call := (call_contract segs env frame).
Local Notation ret := (gret gops).

(** The stream's private 64 bytes and its state's allocations: what deflate itself may write. *)
Definition dstate_fp (S : Z) (d : DS) : list (Z * Z) :=
  (S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (dblocks d).

(** Each interval of [W] lies inside one allocation of [O] (what the gz layer owns): a callee's writes
    there are its caller's own writes, so [env] comes back ([GzEnvLaws.law_own_write]). *)
Definition owned_in (O : list (ptr * Z)) (W : list (Z * Z)) : Prop :=
  Forall (fun iv => exists lo' hi', In (lo', hi') (fp_of addr O) /\ lo' <= fst iv /\ snd iv <= hi') W.

(** Every interval a callee must keep is owned (so off the stack below [sp]), or above [sp]: the
    callee's own frame, pushed into the free stack, misses it. *)
Definition kx_off (O : list (ptr * Z)) (sp : word) (Kx : list (Z * Z)) : Prop :=
  Forall (fun iv => owned_in O [iv] \/ bv_unsigned sp <= fst iv) Kx.

(** deflate's input: none, or in an owned allocation apart from the stream and its blocks (the gz layer's
    [in]), or above [sp] (a caller's buffer). *)
Definition in_place (O : list (ptr * Z)) (sp : word) (S ni : Z) (d : DS) (inb : list Z) : Prop :=
  inb = []
  \/ (owned_in O [(ni, ni + zlen inb)]
      /\ disjoint_from ((S, S + ZSTREAM_SIZE) :: fp_of addr (dblocks d)) ni (zlen inb))
  \/ (bv_unsigned sp <= ni /\ ni + zlen inb < 2 ^ 63).

(** deflateInit2_(strm, level, Z_DEFLATED, 31, 8, strategy, "1.3.1", 112), zalloc/zfree/opaque NULL.
    Success: the stream holds [d] (its allocations now owned), totals 0, the pointer fields untouched.
    Failure (Z_STREAM_ERROR for an invalid level/strategy, Z_MEM_ERROR): nothing owned, the public part
    untouched. *)
Definition dinit2_spec : Prop :=
  forall (O : list (ptr * Z)) (S ni ai ti no ao to level strategy : Z) (p1 p2 : list byte)
         (jmsg jstate : word) (jrest : list byte) (Kx : list (Z * Z)),
  (* 1.4: the z_stream sits at gz_state + 136 (GZ_OFF_STRM), 8-aligned only (1.3.1: + 128, 16-aligned) *)
  in_int level -> in_int strategy -> 0 < S -> S mod 8 = 0 -> disj_all [(S, S + ZSTREAM_SIZE)] Kx ->
  owned_in O [(S, S + ZSTREAM_SIZE)] ->
  call (cpc_of CDeflateInit2_) (cstack_of CDeflateInit2_) O (gd_init2 gops level strategy) [] Kx
    (fun r => match r with inl d => O ++ dblocks d | inr _ => O end)
    (fun _ _ m sp a0 a1 a2 a3 a4 a5 a6 a7 =>
       rw_cells segs m S (zs_head ni ai ti no ao to p1 p2
                          ++ [C8 jmsg; C8 jstate; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 jrest])
       /\ a0 = wz S /\ a1 = gzw level /\ a2 = wz 8 /\ a3 = wz 31 /\ a4 = wz 8 /\ a5 = gzw strategy
       /\ a6 = wz GZD_ZVERSION /\ a7 = wz ZSTREAM_SIZE /\ kx_off O sp Kx)
    (fun r _ m' a0' =>
       match r with
       | inl d =>
           a0' = gzw Z_OK /\ d_tin d = 0 /\ d_tout d = 0
           /\ (exists p1' p2', rw_cells segs m' S (zs_head ni ai 0 no ao 0 p1' p2'))
           /\ zrd true m' S d
           (* the new allocations: fresh, pairwise disjoint, outside everything owned before *)
           /\ ivs_disjoint (fp_of addr (dblocks d))
           /\ Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (fp_of addr (dblocks d))
           /\ Forall (fun iv => Forall (fun jv => snd iv <= fst jv \/ snd jv <= fst iv) (fp_of addr O))
                     (fp_of addr (dblocks d))
       | inr rc =>
           a0' = gzw rc /\ rc <> Z_OK /\ in_int rc
           /\ rw_cells segs m' S (zs_head ni ai ti no ao to p1 p2)
           /\ (exists j, rw_cells segs m' (S + ZSTREAM_PUB) [CB 64 j])
       end).

(** deflate(strm, flush) with [inb] (avail_in bytes) readable at next_in [ni], and the [zlen w] >= 1
    bytes [w] of the output window at next_out [no] writable.  deflate writes its output [outb] at the
    front of the window and leaves the rest as it was (the kit's [dout]).  The gz layer does not track
    that its buffers hold bytes, so [gd_deflate] reads each input value mod 256, as the machine does.
    With no input, next_in is whatever the stream holds (NULL after gz_init, or a dead pointer past a
    caller's buffer after a direct write); deflate does not read it then.  [zrd]'s flag [b]: the stream is not
    finished.  A finished stream is called only with Z_FINISH; then deflate never returns Z_STREAM_ERROR, a
    stream finishes only at Z_FINISH and only with all its input used, and a call that left room in the output
    used all its input (Z_OK, Z_STREAM_END), or got none (Z_BUF_ERROR on a live stream). *)
Definition deflate_spec : Prop :=
  forall (O : list (ptr * Z)) (S ni no flush : Z) (d : DS) (b : bool) (inb w : list Z) (p1 p2 : list byte)
         (Kx : list (Z * Z)),
  0 <= flush <= Z_BLOCK -> (b = true \/ flush = Z_FINISH) -> 0 < zlen w < 2 ^ 31 -> zlen inb < 2 ^ 31 ->
  (inb = [] \/ ni + zlen inb <= no \/ no + zlen w <= ni) ->
  disj_all ((S, S + ZSTREAM_PUB) :: (no, no + zlen w) :: dstate_fp S d) Kx ->
  owned_in O ((S, S + ZSTREAM_SIZE) :: (no, no + zlen w) :: fp_of addr (dblocks d)) ->
  disjoint_from ((S, S + ZSTREAM_SIZE) :: fp_of addr (dblocks d)) no (zlen w) ->
  call (cpc_of CDeflate) (cstack_of CDeflate) O (ret (gd_deflate gops d inb (zlen w) flush)) [] Kx (fun _ => O)
    (fun _ _ m sp a0 a1 _ _ _ _ _ _ =>
       rw_cells segs m S (zs_head ni (zlen inb) (d_tin d) no (zlen w) (d_tout d) p1 p2)
       /\ zrd b m S d /\ bytes_at segs m ni (gz_bytes inb) /\ u8arr segs m no (gz_bytes w)
       /\ a0 = wz S /\ a1 = gzw flush /\ in_place O sp S ni d inb /\ kx_off O sp Kx)
    (fun r _ m' a0' =>
       let '(d', used, outb, rc) := r in
       a0' = gzw rc /\ in_int rc /\ 0 <= used <= zlen inb /\ zlen outb <= zlen w /\ dblocks d' = dblocks d
       /\ (exists p1' p2', rw_cells segs m' S (zs_head (ni + used) (zlen inb - used) (d_tin d')
                                                       (no + zlen outb) (zlen w - zlen outb) (d_tout d') p1' p2'))
       /\ u8arr segs m' no (gz_bytes (lput w 0 outb))
       /\ exists b', zrd b' m' S d'
                     /\ (flush <> Z_FINISH -> b = true -> b' = true)
                     /\ (b' = false -> (b = true \/ inb = []) -> used = zlen inb)
                     /\ (rc = Z_OK \/ rc = Z_STREAM_END \/ rc = Z_BUF_ERROR)
                     /\ ((rc = Z_OK \/ rc = Z_STREAM_END) -> zlen outb < zlen w -> used = zlen inb)
                     /\ (rc = Z_BUF_ERROR -> b = true -> inb = [])).

(** deflateReset(strm): a new gzip member (a live stream, finished or not before). *)
Definition dreset_spec : Prop :=
  forall (O : list (ptr * Z)) (S ni ai ti no ao to : Z) (d : DS) (b : bool) (p1 p2 : list byte) (Kx : list (Z * Z)),
  disj_all ((S, S + ZSTREAM_PUB) :: dstate_fp S d) Kx ->
  owned_in O ((S, S + ZSTREAM_SIZE) :: fp_of addr (dblocks d)) ->
  call (cpc_of CDeflateReset) (cstack_of CDeflateReset) O (ret (gd_reset gops d)) [] Kx (fun _ => O)
    (fun _ _ m sp a0 _ _ _ _ _ _ _ =>
       rw_cells segs m S (zs_head ni ai ti no ao to p1 p2) /\ ti = d_tin d /\ to = d_tout d
       /\ zrd b m S d /\ a0 = wz S /\ kx_off O sp Kx)
    (fun d' _ m' a0' =>
       a0' = gzw Z_OK /\ dblocks d' = dblocks d /\ d_tin d' = 0 /\ d_tout d' = 0
       /\ (exists p1' p2', rw_cells segs m' S (zs_head ni ai 0 no ao 0 p1' p2'))
       /\ zrd true m' S d').

(** deflateParams(strm, level, strategy), avail_in = 0, [ao] >= 1 writable bytes at next_out [no]
    (its own deflate(Z_BLOCK) may write there).  A live stream stays live. *)
Definition dparams_spec : Prop :=
  forall (O : list (ptr * Z)) (S ni no level strategy : Z) (d : DS) (b : bool) (w : list Z) (p1 p2 : list byte)
         (Kx : list (Z * Z)),
  in_int level -> in_int strategy -> 0 <= zlen w < 2 ^ 31 ->
  disj_all ((S, S + ZSTREAM_PUB) :: (no, no + zlen w) :: dstate_fp S d) Kx ->
  owned_in O ((S, S + ZSTREAM_SIZE) :: (no, no + zlen w) :: fp_of addr (dblocks d)) ->
  disjoint_from ((S, S + ZSTREAM_SIZE) :: fp_of addr (dblocks d)) no (zlen w) ->
  call (cpc_of CDeflateParams) (cstack_of CDeflateParams) O (ret (gd_params gops d (zlen w) level strategy)) [] Kx
    (fun _ => O)
    (fun _ _ m sp a0 a1 a2 _ _ _ _ _ =>
       rw_cells segs m S (zs_head ni 0 (d_tin d) no (zlen w) (d_tout d) p1 p2)
       /\ zrd b m S d /\ u8arr segs m no (gz_bytes w)
       /\ a0 = wz S /\ a1 = gzw level /\ a2 = gzw strategy /\ kx_off O sp Kx)
    (fun r _ m' a0' =>
       let '(d', outb, rc) := r in
       a0' = gzw rc /\ in_int rc /\ zlen outb <= zlen w /\ dblocks d' = dblocks d
       /\ (exists p1' p2', rw_cells segs m' S (zs_head ni 0 (d_tin d') (no + zlen outb) (zlen w - zlen outb)
                                                       (d_tout d') p1' p2'))
       /\ u8arr segs m' no (gz_bytes (lput w 0 outb)) /\ exists b', zrd b' m' S d' /\ (b = true -> b' = true)).

(** deflateEnd(strm): the stream's allocations freed (they come last in what a handle owns). *)
Definition dend_spec : Prop :=
  forall (O : list (ptr * Z)) (S ni ai ti no ao to : Z) (d : DS) (b : bool) (p1 p2 : list byte) (Kx : list (Z * Z)),
  disj_all (dstate_fp S d) Kx -> owned_in O [(S, S + ZSTREAM_SIZE)] ->
  call (cpc_of CDeflateEnd) (cstack_of CDeflateEnd) (O ++ dblocks d) (gd_end gops d) [] Kx (fun _ => O)
    (fun _ _ m sp a0 _ _ _ _ _ _ _ =>
       rw_cells segs m S (zs_head ni ai ti no ao to p1 p2) /\ zrd b m S d /\ a0 = wz S
       /\ kx_off O sp Kx)
    (fun rc _ m' a0' =>
       a0' = gzw rc /\ rw_cells segs m' S (zs_head ni ai ti no ao to p1 p2)
       /\ (exists j, rw_cells segs m' (S + ZSTREAM_PUB) [CB 64 j])).

Definition defl_calls_ok : Prop :=
  dinit2_spec /\ deflate_spec /\ dreset_spec /\ dparams_spec /\ dend_spec.

End DeflCalls.
