(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): ZL2W/RtM2FileDefsB.v from ZL2W/RtM2FileDefsA.v, stage md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(** * ZL2W.RtM2FileDefsB — DRAFT r0 (g-residue,           ;       's ASan composition), my RtM2FileDefs r3 on the
      round-trip ASan image (RtImageB): the streaming-file callees (open, read, close, memchr, memcpy: here ASan's
      interceptors, which relocate from gzio's ASan image, g-residue       ) and M2-file's comparison invariant.

    What changes from RtM2FileDefs r3, and nothing else:
    - [psegs := RtImageB.rtb_psegs]; this image's entries (open, read, close, memchr, memcpy: the symbols named in
      [rta_fcallee_pc], [RTA_MEMCHR] and [RTA_MEMCPY]);
    - each pre names the bytes the interceptor checks as addressable ([acc]): open's path and its NUL, read's
      buffer, memchr's range, memcpy's source and destination.
    [rt_fcallee], [RT_O_RDONLY] and [memchr_res] are reused. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr
  ubsan_halts.Lib.FP ubsan_halts.Lib.Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad
  ubsan_halts.Spec.StrFun.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzP.GzCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB Asan.ZL2W.RtKitA
  Core.ZL2W.RtM2Defs Core.ZL2W.RtM2FileDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtSymsB.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageB.rtb_psegs.

(*         (        G3,           ): the v6 harness also calls fstat, getcwd and __errno_location (the plain
   port's RFFstat / RFGetcwd / RFErrno); every entry is written as symbol + offset of the v6 asan-ubsan build
   (ZL2W/RtSymsB, generated from the unstripped ELF); [symaddr] elaborates to the same number as before. *)
Local Notation symaddr x := ltac:(let v := eval vm_compute in (x)%Z in exact v) (only parsing).

Definition rta_fcallee_pc (c : rt_fcallee) : Z :=
  match c with
  | RFOpen => symaddr (RtSymsB.s_open + 0x0)
  | RFRead => symaddr (RtSymsB.s___wrap_read + 0x0)
  | RFClose => symaddr (RtSymsB.s_close + 0x0)
  | RFFstat => symaddr (RtSymsB.s_fstat + 0x0)
  | RFGetcwd => symaddr (RtSymsB.s___wrap_getcwd + 0x0)
  | RFErrno => symaddr (RtSymsB.s___errno_location + 0x0)
  end.

Definition RTA_MEMCHR : Z := symaddr (RtSymsB.s___wrap_memchr + 0x0).
Definition RTA_MEMCPY : Z := symaddr (RtSymsB.s___asan_memcpy + 0x0).

Section FCalleesA.
Context {St ptr Cl : Type}.
Variable e : rt_eff (@M St) ptr.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable fstk : rt_fcallee -> Z.

Local Notation call := (call_contract psegs env frame).

Definition rta_open_spec : Prop :=
  forall (O : list (ptr * Z)) (p : ptr) (k : Z) (name : list Z),
  In (p, k) O -> rlen name + 1 <= k ->
  call (rta_fcallee_pc RFOpen) (fstk RFOpen) O (e_open e name) [] (fp_of addr O) (fun _ => O)
    (fun _ _ m _ a0 a1 _ _ _ _ _ _ =>
       a0 = wz (addr p) /\ a1 = wz RT_O_FLAGS /\ cstr psegs m (addr p) name /\ 0 < addr p
       /\ addr p + k < 2 ^ 63 /\ acc psegs m (addr p) (rlen name + 1))
    (* r7 (            's RtM2FileDefs r2         , the           fd cure, mirrored) *)
    (fun fd _ _ a0' => a0' = wz fd /\ (3 <= fd <= 4096 \/ fd = -1)).

Definition rta_read_spec : Prop :=
  forall (O1 O2 : list (ptr * Z)) (b : ptr) (k fd want : Z),
  0 < want <= k ->
  call (rta_fcallee_pc RFRead) (fstk RFRead) (O1 ++ (b, k) :: O2) (e_read e fd b want) [] (fp_of addr (O1 ++ O2))
    (fun _ => O1 ++ (b, k) :: O2)
    (fun _ _ m _ a0 a1 a2 _ _ _ _ _ =>
       a0 = wz fd /\ a1 = wz (addr b) /\ a2 = wz want /\ (3 <= fd < 2 ^ 31 /\ want <= 0x7ffff000)
       /\ 0 < addr b /\ addr b + k < 2 ^ 63 /\ wr_at psegs m (addr b) k /\ acc psegs m (addr b) k)
    (fun r _ m' a0' =>
       wr_at psegs m' (addr b) k
       /\ match r with
          | None => a0' = wz (-1)
          | Some bs => a0' = wz (rlen bs) /\ rlen bs <= want /\ bytes_at psegs m' (addr b) (zbytes bs)
                       /\ Forall (fun x => 0 <= x < 256) bs
          end).

Definition rta_close_spec : Prop :=
  forall (O : list (ptr * Z)) (fd : Z),
  call (rta_fcallee_pc RFClose) (fstk RFClose) O (e_close e fd) [] (fp_of addr O) (fun _ => O)
    (fun _ _ _ _ a0 _ _ _ _ _ _ _ => a0 = wz fd /\ 3 <= fd < 2 ^ 31)
    (fun _ _ _ _ => True).

(**         (G8 of                , N-11-25): the v6 file pass's three new callees at this image, each RtM2FileDefs'
    v6 plain spec (rt_fstat_spec / rt_getcwd_spec / rt_errno_spec) with this image's pc, and (fstat, getcwd) the
    buffer the callee writes named addressable ([acc]), as the other pres of this file name the bytes an interceptor
    checks: the harness unpoisons st's 16 shadow bytes before fstat (UB_rt_entry_file F8c) and sets the getcwd
    buffer's shadow byte to 2 before getcwd (F3g).  [client] is the caller's memory a callee may write for it.
              no [bv_unsigned sp <= buffer] premise (the plain specs' frame-above-sp form): on B's fake-stack arm the
    frame, and so struct stat and getcwd's buffer, may lie below lo; [client] places the buffer, as for run_init. *)
Variable client : Cl -> St -> word -> Z -> Z -> Prop.

Definition rta_fstat_spec : Prop :=
  forall (O : list (ptr * Z)) (fd ST : Z),
  call (rta_fcallee_pc RFFstat) (fstk RFFstat) O (e_fstat e fd) [(ST, ST + 128)] (fp_of addr O) (fun _ => O)
    (fun c s m sp a0 a1 _ _ _ _ _ _ =>
       a0 = wz fd /\ a1 = wz ST /\ 3 <= fd < 2 ^ 31 /\ ST mod 8 = 0
       /\ (exists jk, rw_cells psegs m ST [CB 128 jk]) /\ client c s sp ST 128 /\ acc psegs m ST 128)
    (fun r _ m' a0' => exists (j1 j2 : list byte) (MODE : Z),
       rw_cells psegs m' ST [CB 16 j1; C4 (wz MODE); CB 108 j2] /\ 0 <= MODE < 2 ^ 32
       /\ (a0' = wz 0 \/ a0' = wz (-1))
       /\ (r = true <-> (a0' = wz 0 /\ (Z.land MODE 61440 =? 32768) = true))).

Definition rta_getcwd_spec (EA : Z) : Prop :=
  forall (O : list (ptr * Z)) (B : Z),
  call (rta_fcallee_pc RFGetcwd) (fstk RFGetcwd) O (e_getcwd e) [(B, B + 2)] (fp_of addr O) (fun _ => O)
    (fun c s m sp a0 a1 _ _ _ _ _ _ =>
       a0 = wz B /\ a1 = wz 2 /\ (exists jk, rw_cells psegs m B [CB 2 jk])
       /\ client c s sp B 2 /\ acc psegs m B 2)
    (fun r _ m' a0' => exists x : word,
       rw_cells psegs m' EA [C4 x] /\ (exists jk, rw_cells psegs m' B [CB 2 jk])
       /\ (a0' = wz 0 -> bv_unsigned x < 2 ^ 31)
       /\ (r = true <-> (a0' = wz 0 /\ x = wz 34))).

Definition rta_errno_spec (EA : Z) : Prop :=
  forall (O : list (ptr * Z)) (x : word),
  call (rta_fcallee_pc RFErrno) (fstk RFErrno) O (mret tt) [] (fp_of addr O) (fun _ => O)
    (fun _ _ m _ _ _ _ _ _ _ _ _ => rw_cells psegs m EA [C4 x])
    (fun _ _ m' a0' => a0' = wz EA /\ rw_cells psegs m' EA [C4 x]).

End FCalleesA.

Section MemchrA.
Context {St ptr Cl : Type}.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable stk : Z.

Definition rta_memchr_cspec : Prop :=
  forall (O : list (ptr * Z)) (A c : Z) (xs : list Z),
  call_contract psegs env frame RTA_MEMCHR stk O (mret tt) [] (fp_of addr O) (fun _ => O)
    (fun _ _ m _ a0 a1 a2 _ _ _ _ _ =>
       a0 = wz A /\ a1 = wz c /\ a2 = wz (Z.of_nat (length xs)) /\ bytes_at psegs m A (zbytes xs)
       /\ Forall (fun x => 0 <= x < 256) xs /\ 0 <= c < 256 /\ 0 < A /\ acc psegs m A (Z.of_nat (length xs)))
    (fun _ _ _ a0' => a0' = wz (memchr_res A c (Z.of_nat (length xs)) (zbytes xs))
                      /\ (bv_unsigned a0' = 0 <-> ~ In c xs)).

End MemchrA.

Section MemcpyA.
Context {St ptr Cl : Type}.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable stk : Z.

Definition rta_memcpy_cspec : Prop :=
  forall (O1 O2 : list (ptr * Z)) (p : ptr) (k off S : Z) (bs : list Z),
  call_contract psegs env frame RTA_MEMCPY stk (O1 ++ (p, k) :: O2) (mret tt) []
    ((addr p + off + Z.of_nat (length bs), addr p + k) :: fp_of addr (O1 ++ O2))
    (fun _ => O1 ++ (p, k) :: O2)
    (fun _ _ m _ a0 a1 a2 _ _ _ _ _ =>
       a0 = wz (addr p + off) /\ a1 = wz S /\ a2 = wz (Z.of_nat (length bs))
       /\ 0 <= off /\ off + Z.of_nat (length bs) <= k
       /\ (exists junk : list byte, rw_cells psegs m (addr p + off) [CB (length bs) junk])
       /\ bytes_at psegs m S (zbytes bs)
       /\ (S + Z.of_nat (length bs) <= addr p + off \/ addr p + off + Z.of_nat (length bs) <= S)
       /\ Forall (fun iv => snd iv <= addr p + off \/ addr p + off + Z.of_nat (length bs) <= fst iv)
            (fp_of addr (O1 ++ O2))
       /\ acc psegs m (addr p + off) (Z.of_nat (length bs)) /\ acc psegs m S (Z.of_nat (length bs)))
    (fun _ _ m' a0' => a0' = wz (addr p + off) /\ bytes_at psegs m' (addr p + off) (zbytes bs)).

End MemcpyA.

(** ** M2-file's comparison invariant on this image *)
Section FCmpA.
Context {St ptr : Type}.
Variable z : rt_zc (@M St) ptr.
Variable addr : ptr -> Z.

Definition fcmpA (fd2 : Z) (eb : ptr) (r : mrun z) (s : St) (m : mem) (R : Z) : Prop :=
  (exists buf, m_es z r = MFile fd2 eb buf)
  /\ 0 < addr eb /\ addr eb + RT_PIECE_MAX < 2 ^ 63 /\ wr_at psegs m (addr eb) RT_PIECE_MAX.

End FCmpA.
