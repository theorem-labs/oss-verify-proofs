(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtM2DefsA — DRAFT r0 (g-residue,           ;       's ASan composition), for           's freeze.
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
      RtM2Defs r3's callee contracts on the round-trip ASan image (RtImageA): malloc, free, compressBound,
      compress2, uncompress2, memcmp.

    What changes from RtM2Defs, and nothing else:
    - [psegs := RtImageA.rta_psegs], and the entries are this image's (malloc        , free        : the
      interceptor stubs; compressBound        , compress2        , uncompress2        : instrumented zlib;
      memcmp        : the interceptor);
    - each pre names the bytes the callee reads or writes as addressable ([acc]): ASan's checks in instrumented
      zlib and in the interceptors report (and the harness halts) otherwise.  Owned blocks are addressable by
      RtM2ShA's law_sha_owned; the harness's own cells (destLen, sourceLen) by its frame's shadow.
    The callee type [rt_callee], [zbytes] and [rt_eff_spec_monad] are RtM2Defs' own (image-free).
    r3 (           YES       ): no pre puts the length cells above sp (on the fake-stack arm they lie in a fake
    frame below lo): [bv_unsigned sp <= L / L1 / L2] become [0 <= L / L1 / L2]; compress2's pre states the data
    apart from destLen's cell (sp <= L gave it).
    r7 (g-residue       ,           's RtM2Defs r5          mirrored): compressBound's value is at most 2^30;
    compress2's source is client memory below the callee's stack for every size, and its post keeps the destination
    block writable and holding bytes; uncompress2's pre ends with the four facts its walk reads (the length cells
    apart, the source size at most 2^30, both blocks writable and holding bytes). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr
  ubsan_halts.Lib.FP ubsan_halts.Lib.Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.ZL2W.RtImageA Asan.ZL2W.RtKitA
  Core.ZL2W.RtM2Defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageA.rta_psegs.

(** the callees' entries in the ASan image *)
Definition rta_callee_pc (c : rt_callee) : Z :=
  match c with
  | RCMalloc => (symaddr Symbols.Asan.s___interceptor_trampoline_malloc)
  | RCFree => (symaddr Symbols.Asan.s___interceptor_trampoline_free)
  | RCBound => (symaddr Symbols.Asan.s_compressBound)
  | RCCompress2 => (symaddr Symbols.Asan.s_compress2)
  | RCUncompress2 => (symaddr Symbols.Asan.s_uncompress2)
  | RCMemcmp => 0x466ac
  end.

Section CalleesA.
Context {St ptr Cl : Type}.
Variable e : rt_eff (@M St) ptr.
Variable z : rt_zc (@M St) ptr.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable cstk : rt_callee -> Z.

Local Notation call := (call_contract psegs env frame).

(* r4 (                 (a): the malloc chain widened to every size the stack allows): 0 < n < 2^62 *)
(* r10 (g-residue malloc-form-0145,             ): only the sizes the harness requests.  Above ASan's size limit
   (1 << 40 on 64 bits) the binary reports and exits, a step the model (malloc returns NULL) does not have; under the
   round trip's own input cap every request is at most 2^30 (compressBound's own bound, rta_bound_spec), so the
   contract claims no more *)
Definition RT_MALLOC_MAX : Z := 2 ^ 30.
Definition rta_malloc_spec : Prop :=
  forall (O : list (ptr * Z)) (n : Z), 0 < n <= RT_MALLOC_MAX ->
  call (rta_callee_pc RCMalloc) (cstk RCMalloc) O (e_malloc e n) [] (fp_of addr O)
    (fun r => match r with Some p => (p, n) :: O | None => O end)
    (fun _ _ _ _ a0 _ _ _ _ _ _ _ => a0 = wz n)
    (fun r _ m' a0' =>
       match r with
       | None => a0' = wz 0
       | Some p =>
           a0' = wz (addr p) /\ 0 < addr p /\ addr p + n < 2 ^ 63 /\ wr_at psegs m' (addr p) n
           /\ (exists bs : list byte, Z.of_nat (length bs) = n /\ bytes_at psegs m' (addr p) bs)
           /\ Forall (fun iv => addr p + n <= fst iv \/ snd iv <= addr p) (fp_of addr O)
       end).

Definition rta_free_spec : Prop :=
  forall (O1 O2 : list (ptr * Z)) (p : ptr) (n : Z),
  call (rta_callee_pc RCFree) (cstk RCFree) (O1 ++ (p, n) :: O2) (e_free e p) [] (fp_of addr (O1 ++ O2))
    (fun _ => O1 ++ O2)
    (fun _ _ _ _ a0 _ _ _ _ _ _ _ => a0 = wz (addr p))
    (fun _ _ _ _ => True).

Definition rta_bound_spec : Prop :=
  forall (O : list (ptr * Z)) (len : Z), 0 <= len <= 2 ^ 28 ->
  call (rta_callee_pc RCBound) (cstk RCBound) O (mret tt) [] (fp_of addr O) (fun _ => O)
    (fun _ _ _ _ a0 _ _ _ _ _ _ _ => a0 = wz len)
    (fun _ _ _ a0' => a0' = wz (zc_bound z len) /\ 0 < zc_bound z len < 2 ^ 32 /\ zc_bound z len <= 2 ^ 30).

(** compress2: as RtM2Defs', and destLen's cell, the data and the destination block are addressable *)
Definition rta_compress2_spec : Prop :=
  forall (O1 O2 : list (ptr * Z)) (p : ptr) (bound L Src level : Z) (data : list Z),
  call (rta_callee_pc RCCompress2) (cstk RCCompress2) (O1 ++ (p, bound) :: O2)
    (zc_compress2 z data bound level) [(L, L + 8)] (fp_of addr (O1 ++ O2))
    (fun _ => O1 ++ (p, bound) :: O2)
    (fun c s m sp a0 a1 a2 a3 a4 _ _ _ =>
       a0 = wz (addr p) /\ a1 = wz L /\ a2 = wz Src /\ a3 = wz (Z.of_nat (length data)) /\ a4 = wz level
       /\ rw_cells psegs m L [C8 (wz bound)]
       /\ (0 <= L /\ (Z.of_nat (length data) = 0 \/ Src + Z.of_nat (length data) <= L \/ L + 8 <= Src))
       /\ L mod 8 = 0 /\ client c s sp L 8
       /\ bytes_at psegs m Src (zbytes data) /\ Forall (fun x => 0 <= x < 256) data
       /\ (client c s sp Src (Z.of_nat (length data))
           /\ Src + Z.of_nat (length data) <= bv_unsigned sp - cstk RCCompress2)
       /\ -1 <= level <= 9
       /\ 0 < bound < 2 ^ 32 /\ Z.of_nat (length data) <= 2 ^ 28 /\ bound = zc_bound z (Z.of_nat (length data))
       /\ wr_at psegs m (addr p) bound
       /\ (exists bs : list byte, Z.of_nat (length bs) = bound /\ bytes_at psegs m (addr p) bs)
       /\ acc psegs m L 8 /\ acc psegs m Src (Z.of_nat (length data)) /\ acc psegs m (addr p) bound)
    (fun r _ m' a0' =>
       let '(cret, cb) := r in
       a0' = wz cret
       /\ (cret = 0 ->
           bytes_at psegs m' (addr p) (zbytes cb) /\ Forall (fun x => 0 <= x < 256) cb
           /\ Z.of_nat (length cb) <= bound /\ rw_cells psegs m' L [C8 (wz (Z.of_nat (length cb)))])
       /\ wr_at psegs m' (addr p) bound
       /\ (exists bs : list byte, Z.of_nat (length bs) = bound /\ bytes_at psegs m' (addr p) bs)).

(** uncompress2: as RtM2Defs', and both length cells and both blocks are addressable *)
Definition rta_uncompress2_spec : Prop :=
  forall (O1 O2 O3 : list (ptr * Z)) (q p : ptr) (k bound n L1 L2 : Z) (cb : list Z),
  call (rta_callee_pc RCUncompress2) (cstk RCUncompress2) (O1 ++ (q, k) :: O2 ++ (p, bound) :: O3)
    (zc_uncompress2 z cb n) [(L1, L1 + 8); (L2, L2 + 8)] (fp_of addr (O1 ++ O2 ++ (p, bound) :: O3))
    (fun _ => O1 ++ (q, k) :: O2 ++ (p, bound) :: O3)
    (fun c s m sp a0 a1 a2 a3 _ _ _ _ =>
       a0 = wz (addr q) /\ a1 = wz L1 /\ a2 = wz (addr p) /\ a3 = wz L2
       /\ rw_cells psegs m L1 [C8 (wz n)] /\ rw_cells psegs m L2 [C8 (wz (Z.of_nat (length cb)))]
       /\ 0 <= L1 /\ 0 <= L2
       /\ L1 mod 8 = 0 /\ L2 mod 8 = 0 /\ client c s sp L1 8 /\ client c s sp L2 8
       /\ bytes_at psegs m (addr p) (zbytes cb) /\ Forall (fun x => 0 <= x < 256) cb
       /\ Z.of_nat (length cb) <= bound /\ 0 <= n <= 2 ^ 28 /\ k = (if n =? 0 then 1 else n)
       /\ acc psegs m L1 8 /\ acc psegs m L2 8 /\ acc psegs m (addr q) k /\ acc psegs m (addr p) bound
       (* r7 (          's RtM2Defs r5, mirrored): the four facts uncompress2's walk reads *)
       /\ (L1 + 8 <= L2 \/ L2 + 8 <= L1) /\ bound <= 2 ^ 30
       /\ (wr_at psegs m (addr q) k /\ (exists bs : list byte, Z.of_nat (length bs) = k /\ bytes_at psegs m (addr q) bs))
       /\ (wr_at psegs m (addr p) bound
           /\ (exists bs : list byte, Z.of_nat (length bs) = bound /\ bytes_at psegs m (addr p) bs)))
    (fun r _ m' a0' =>
       let '(uret, outb, slen) := r in
       a0' = wz uret
       /\ (uret = 0 ->
           bytes_at psegs m' (addr q) (zbytes outb) /\ Forall (fun x => 0 <= x < 256) outb
           /\ Z.of_nat (length outb) <= n
           /\ rw_cells psegs m' L1 [C8 (wz (Z.of_nat (length outb)))] /\ rw_cells psegs m' L2 [C8 (wz slen)])).

(** memcmp's interceptor: as RtM2Defs', and both ranges are addressable *)
Definition rta_memcmp_spec : Prop :=
  forall (O : list (ptr * Z)) (A B : Z) (xs ys : list Z),
  length xs = length ys ->
  call (rta_callee_pc RCMemcmp) (cstk RCMemcmp) O (mret tt) [] (fp_of addr O) (fun _ => O)
    (fun _ _ m _ a0 a1 a2 _ _ _ _ _ =>
       a0 = wz A /\ a1 = wz B /\ a2 = wz (Z.of_nat (length xs))
       /\ bytes_at psegs m A (zbytes xs) /\ bytes_at psegs m B (zbytes ys)
       /\ Forall (fun x => 0 <= x < 256) xs /\ Forall (fun x => 0 <= x < 256) ys
       /\ acc psegs m A (Z.of_nat (length xs)) /\ acc psegs m B (Z.of_nat (length ys)))
    (fun _ _ _ a0' => (bv_unsigned a0' = 0 <-> xs = ys)).

End CalleesA.
