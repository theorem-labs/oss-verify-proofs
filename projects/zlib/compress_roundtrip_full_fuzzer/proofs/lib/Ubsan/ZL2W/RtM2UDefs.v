(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                    REPLACE draft of live ZL2W/RtM2UDefs.v md5                                  (G380 route (E),           s1): + rt_empty_streams; compress2 post + the empty-input conjunct; uncompress2 pre + the k = 0 conjunct (both appended at the end). *)
(* reloc_lits: moved to the unpatched link (v14-ubsan-dry) *)
(** * ZL2W.RtM2UDefs — the UBSan twin of           's RtM2Defs r3 (        ),                    (          s5):
      the same text over the UBSan image (RtImageU.rtu_psegs) with that image's six callee entries (malloc        ,
      free         from RtImageU; compressBound        , compress2        , uncompress2        , memcmp         from
      the UU_rt_entry_* walks), and ONE stronger clause: malloc's block is 16-byte aligned ([addr p mod 16 = 0]; musl's
      malloc returns UNIT-aligned chunks), because the UBSan walks of the harness exclude their misalignment traps by
      premises such as [R mod 8 = 0] on the run record.  Every spec here is a callee contract: a named hypothesis of
      the composition until the callee's walk on this image exists, never a premise of a top.

    Plain text follows.
    ZL2W.RtM2Defs — definitions only: the frame for zlib-98kb's harness (plain 1.3.1 image), and the contracts
      of the callees that the model's whole-file pass ([RtMProg.moneshot]) calls through.

    The frame is gzio's, reused as it stands: [GzContracts.call_contract] over an abstract [env] / [frame] /
    [client] with the laws of [GzEnvLaws.env_laws], and [env]'s list of owned allocations.  The model's effect
    record [e] and zlib-call record [z] are at the Spec monad ([Monad.M St]).  Each callee below is one statement,
    proved once about the callee's code (malloc, free and memcmp from the C library; compress2, uncompress2 and
    compressBound from zlib), that the harness's proofs assume.

    What each spec promises is what RtMProg's [moneshot] needs: malloc's NULL or fresh block, free's return,
    compressBound's value [zc_bound], compress2 / uncompress2's code and bytes as [zc_compress2] /
    [zc_uncompress2] answer them (zlib's own allocator inside: the owned list is unchanged after), and memcmp's
    zero exactly when the bytes agree.

    r3 (          ,           , unit-d's ask for the compress2 bridge): compress2's pre also says that the
    destination block is writable and holds bytes, as malloc's post leaves it (the harness writes only destLen's
    cell between the two calls).  The data clause stays r2's: with no data the harness may pass its static empty
    array as [Src] (data NULL), which is no caller memory.  Nothing else changes.

    r4 (          ,           ,           s3        (a), every file size): malloc's size is any n below 2^62, not
    only below 2^32.  File mode mallocs the path's N + 1 bytes, N the input's rest, which nothing in the harness caps
    (compress_roundtrip_full_fuzzer.c l.311); the input lies below the stack, so N + 1 < 2^62.  The post is r3's
    (NULL, or a fresh owned block with [addr p + n < 2 ^ 63]).  Nothing else changes.

    r5 (          ,           , unit-d's        ask for the uncompress2 bridge): uncompress2's pre ends with four
    facts its walk reads: the two length cells are apart, the source size is at most 2^30, and both blocks (the
    destination q, the source p) are writable and hold bytes.  Their producers, one appended post line each:
    compressBound's value is at most 2^30 (the input is at most 2^28), and compress2 leaves its destination block
    writable and holding bytes, on every return (zlib writes that block; it does not unmap it).  The harness writes
    only its length cells between the calls, and malloc keeps every owned block.
    Also r5 (unit-d's        ask for the compress2 bridge): the source clause is one form for every size: [Src] is
    caller memory ([client], which at the round-trip instance includes RtEnvLX r3's empty range in the image's static
    data) below the callee's stack ([Src + len <= sp - cstk]), as deflate's input is.  With no data the walk still
    hands [Src] to deflate as next_in, whose spec asks it positive and below the stack floor: at the instance both
    follow from rt_client's cases (the stack case is excluded; a caller block and the static range are positive and
    below lo). *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr
  ubsan_halts.Lib.FP ubsan_halts.Lib.Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImageU.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageU.rtu_psegs.

(** the callees of LLVMFuzzerTestOneInput's whole-file pass, and their entries in the plain image *)
Inductive rt_callee : Type := RCMalloc | RCFree | RCBound | RCCompress2 | RCUncompress2 | RCMemcmp.

Definition rt_callee_pc (c : rt_callee) : Z :=
  match c with
  | RCMalloc => (symaddr Symbols.Ubsan.s_default_malloc)
  | RCFree => (symaddr Symbols.Ubsan.s_free)
  | RCBound => (symaddr Symbols.Ubsan.s_compressBound)
  | RCCompress2 => (symaddr Symbols.Ubsan.s_compress2)
  | RCUncompress2 => (symaddr Symbols.Ubsan.s_uncompress2)
  | RCMemcmp => (symaddr Symbols.Ubsan.s_bcmp)
  end.

(** the bytes of a list of byte values *)
Definition zbytes (l : list Z) : list byte := map (fun x => Z_to_bv 8 x) l.

(** the five zlib streams compress2 makes from the EMPTY input (windowBits 15, memLevel 8, the default strategy):
    level 0 (a stored empty final block), 1, 2-5, -1 / 6, 7-9 (FLEVEL in the header byte); each decodes to no byte.
                      , G380 route (E) (         ): the k = 0 uncompress2 call of the harness gets one of them. *)
Definition rt_empty_streams : list (list Z) :=
  [[0x78; 0x01; 0x01; 0x00; 0x00; 0xff; 0xff; 0x00; 0x00; 0x00; 0x01];
   [0x78; 0x01; 0x03; 0x00; 0x00; 0x00; 0x00; 0x01];
   [0x78; 0x5e; 0x03; 0x00; 0x00; 0x00; 0x00; 0x01];
   [0x78; 0x9c; 0x03; 0x00; 0x00; 0x00; 0x00; 0x01];
   [0x78; 0xda; 0x03; 0x00; 0x00; 0x00; 0x00; 0x01]].

Section Callees.
Context {St ptr Cl : Type}.
Variable e : rt_eff (@M St) ptr.
Variable z : rt_zc (@M St) ptr.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
(** each callee's stack budget below the caller's sp (from its walk) *)
Variable cstk : rt_callee -> Z.

Local Notation call := (call_contract psegs env frame).

(** malloc(n), n >= 1 (the harness's rt_xmalloc asks n ? n : 1), any n below 2^62 (r4): NULL, or a fresh block of
    [n] writable bytes outside everything owned, which is then owned. *)
Definition rt_malloc_spec : Prop :=
  forall (O : list (ptr * Z)) (n : Z), 0 < n < 2 ^ 62 ->
  call (rt_callee_pc RCMalloc) (cstk RCMalloc) O (e_malloc e n) [] (fp_of addr O)
    (fun r => match r with Some p => (p, n) :: O | None => O end)
    (fun _ _ _ _ a0 _ _ _ _ _ _ _ => a0 = wz n)
    (fun r _ m' a0' =>
       match r with
       | None => a0' = wz 0
       | Some p =>
           a0' = wz (addr p) /\ 0 < addr p /\ addr p mod 16 = 0 /\ addr p + n < 2 ^ 63 /\ wr_at psegs m' (addr p) n
           /\ (exists bs : list byte, Z.of_nat (length bs) = n /\ bytes_at psegs m' (addr p) bs)
           /\ Forall (fun iv => addr p + n <= fst iv \/ snd iv <= addr p) (fp_of addr O)
       end).

(** free(p) of an owned block; the rest stay owned. *)
Definition rt_free_spec : Prop :=
  forall (O1 O2 : list (ptr * Z)) (p : ptr) (n : Z),
  call (rt_callee_pc RCFree) (cstk RCFree) (O1 ++ (p, n) :: O2) (e_free e p) [] (fp_of addr (O1 ++ O2))
    (fun _ => O1 ++ O2)
    (fun _ _ _ _ a0 _ _ _ _ _ _ _ => a0 = wz (addr p))
    (fun _ _ _ _ => True).

(** compressBound(len): a leaf; the model's value, no effect. *)
Definition rt_bound_spec : Prop :=
  forall (O : list (ptr * Z)) (len : Z), 0 <= len <= 2 ^ 28 ->
  call (rt_callee_pc RCBound) (cstk RCBound) O (mret tt) [] (fp_of addr O) (fun _ => O)
    (fun _ _ _ _ a0 _ _ _ _ _ _ _ => a0 = wz len)
    (fun _ _ _ a0' => a0' = wz (zc_bound z len) /\ 0 < zc_bound z len < 2 ^ 32 /\ zc_bound z len <= 2 ^ 30).

(** compress2(dest, &destLen, source, sourceLen, level), the harness's call: [dest] is the owned block
    [(p, bound)], destLen's cell [L] (8 bytes, aligned, holding bound) and the [data] at [Src] are the caller's:
    the cell in its frame above sp, the data below sp (a caller block); with no data, [Src] is any address; the
    block is writable and holds bytes, as malloc left it (r3).  zlib's own allocator mallocs and frees inside: the
    owned list is the same after.  On Z_OK the block holds the model's bytes and destLen their count. *)
Definition rt_compress2_spec : Prop :=
  forall (O1 O2 : list (ptr * Z)) (p : ptr) (bound L Src level : Z) (data : list Z),
  call (rt_callee_pc RCCompress2) (cstk RCCompress2) (O1 ++ (p, bound) :: O2)
    (zc_compress2 z data bound level) [(L, L + 8)] (fp_of addr (O1 ++ O2))
    (fun _ => O1 ++ (p, bound) :: O2)
    (fun c s m sp a0 a1 a2 a3 a4 _ _ _ =>
       a0 = wz (addr p) /\ a1 = wz L /\ a2 = wz Src /\ a3 = wz (Z.of_nat (length data)) /\ a4 = wz level
       /\ rw_cells psegs m L [C8 (wz bound)] /\ bv_unsigned sp <= L /\ L mod 8 = 0 /\ client c s sp L 8
       /\ bytes_at psegs m Src (zbytes data) /\ Forall (fun x => 0 <= x < 256) data
       /\ (client c s sp Src (Z.of_nat (length data)) /\ Src + Z.of_nat (length data) <= bv_unsigned sp - cstk RCCompress2)
       /\ -1 <= level <= 9
       /\ 0 < bound < 2 ^ 32 /\ Z.of_nat (length data) <= 2 ^ 28 /\ bound = zc_bound z (Z.of_nat (length data))
       /\ wr_at psegs m (addr p) bound
       /\ (exists bs : list byte, Z.of_nat (length bs) = bound /\ bytes_at psegs m (addr p) bs))
    (fun r _ m' a0' =>
       let '(cret, cb) := r in
       a0' = wz cret
       /\ (cret = 0 ->
           bytes_at psegs m' (addr p) (zbytes cb) /\ Forall (fun x => 0 <= x < 256) cb
           /\ Z.of_nat (length cb) <= bound /\ rw_cells psegs m' L [C8 (wz (Z.of_nat (length cb)))])
       /\ wr_at psegs m' (addr p) bound
       /\ (exists bs : list byte, Z.of_nat (length bs) = bound /\ bytes_at psegs m' (addr p) bs)
       /\ (cret = 0 -> data = [] -> In cb rt_empty_streams)).

(** uncompress2(dest, &destLen, source, &sourceLen), the harness's call: [dest] the owned block [(q, k)] (k =
    n ? n : 1), [source] the owned block [(p, bound)] holding [cb], both length cells the caller's (aligned, in its
    frame above sp).  On Z_OK the
    block holds the model's bytes, destLen their count and sourceLen the bytes used. *)
Definition rt_uncompress2_spec : Prop :=
  forall (O1 O2 O3 : list (ptr * Z)) (q p : ptr) (k bound n L1 L2 : Z) (cb : list Z),
  call (rt_callee_pc RCUncompress2) (cstk RCUncompress2) (O1 ++ (q, k) :: O2 ++ (p, bound) :: O3)
    (zc_uncompress2 z cb n) [(L1, L1 + 8); (L2, L2 + 8)] (fp_of addr (O1 ++ O2 ++ (p, bound) :: O3))
    (fun _ => O1 ++ (q, k) :: O2 ++ (p, bound) :: O3)
    (fun c s m sp a0 a1 a2 a3 _ _ _ _ =>
       a0 = wz (addr q) /\ a1 = wz L1 /\ a2 = wz (addr p) /\ a3 = wz L2
       /\ rw_cells psegs m L1 [C8 (wz n)] /\ rw_cells psegs m L2 [C8 (wz (Z.of_nat (length cb)))]
       /\ bv_unsigned sp <= L1 /\ bv_unsigned sp <= L2
       /\ L1 mod 8 = 0 /\ L2 mod 8 = 0 /\ client c s sp L1 8 /\ client c s sp L2 8
       /\ bytes_at psegs m (addr p) (zbytes cb) /\ Forall (fun x => 0 <= x < 256) cb
       /\ Z.of_nat (length cb) <= bound /\ 0 <= n <= 2 ^ 28 /\ k = (if n =? 0 then 1 else n)
       /\ (L1 + 8 <= L2 \/ L2 + 8 <= L1) /\ bound <= 2 ^ 30
       /\ (wr_at psegs m (addr q) k /\ (exists bs : list byte, Z.of_nat (length bs) = k /\ bytes_at psegs m (addr q) bs))
       /\ (wr_at psegs m (addr p) bound
           /\ (exists bs : list byte, Z.of_nat (length bs) = bound /\ bytes_at psegs m (addr p) bs))
       /\ (n = 0 -> In cb rt_empty_streams))
    (fun r _ m' a0' =>
       let '(uret, outb, slen) := r in
       a0' = wz uret
       /\ (uret = 0 ->
           bytes_at psegs m' (addr q) (zbytes outb) /\ Forall (fun x => 0 <= x < 256) outb
           /\ Z.of_nat (length outb) <= n
           /\ rw_cells psegs m' L1 [C8 (wz (Z.of_nat (length outb)))] /\ rw_cells psegs m' L2 [C8 (wz slen)])).

(** memcmp(a, b, n): a leaf; zero exactly when the [n] bytes agree.  It writes nothing it is not given. *)
Definition rt_memcmp_spec : Prop :=
  forall (O : list (ptr * Z)) (A B : Z) (xs ys : list Z),
  length xs = length ys ->
  call (rt_callee_pc RCMemcmp) (cstk RCMemcmp) O (mret tt) [] (fp_of addr O) (fun _ => O)
    (fun _ _ m _ a0 a1 a2 _ _ _ _ _ =>
       a0 = wz A /\ a1 = wz B /\ a2 = wz (Z.of_nat (length xs))
       /\ bytes_at psegs m A (zbytes xs) /\ bytes_at psegs m B (zbytes ys)
       /\ Forall (fun x => 0 <= x < 256) xs /\ Forall (fun x => 0 <= x < 256) ys)
    (fun _ _ _ a0' => (bv_unsigned a0' = 0 <-> xs = ys)).

(** the monad the model runs in at this instance *)
Definition rt_eff_spec_monad : Prop :=
  (forall A B (m : @M St A) (f : A -> @M St B), e_bind e m f = mbind m f)
  /\ (forall A (a : A), e_ret e a = mret a)
  /\ (forall A, e_unr e (A := A) = munr)
  /\ (forall A, e_abort e (A := A) = munr).

End Callees.
