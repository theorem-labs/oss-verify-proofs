(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtM2FileDefsA — DRAFT r0 (g-residue,           ;       's ASan composition), my RtM2FileDefs r3 on the
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
      round-trip ASan image (RtImageA): the streaming-file callees (open, read, close, memchr, memcpy: here ASan's
      interceptors, which relocate from gzio's ASan image, g-residue       ) and M2-file's comparison invariant.

    What changes from RtM2FileDefs r3, and nothing else:
    - [psegs := RtImageA.rta_psegs]; this image's entries (open        , read        , close        , memchr
             , memcpy        );
    - each pre names the bytes the interceptor checks as addressable ([acc]): open's path and its NUL, read's
      buffer, memchr's range, memcpy's source and destination.
    [rt_fcallee], [RT_O_FLAGS] and [memchr_res] are reused.
              (group A8 of               , v6): open's flags are the v6 harness's (RT_O_FLAGS = O_RDONLY |
    O_NOFOLLOW | O_NONBLOCK, the plain spec's; the walk's lffa_oflags); NEW section FCalleesA6: fstat, getcwd and
    __errno_location on this image, the plain texts with the ASan facts. *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.ZL2W.RtImageA Asan.ZL2W.RtKitA
  Core.ZL2W.RtM2Defs Core.ZL2W.RtM2FileDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtSymsA.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageA.rta_psegs.

(*         (#-11-25, the A twin of         G3 RtM2FileDefsB): the v6 harness also calls fstat, getcwd and
   __errno_location; every entry is symbol + offset of the v6 asan build (ZL2W/RtSymsA, generated from the
   unstripped ELF by                       ); [symaddr] elaborates to the same number. *)
Local Notation symaddr x := ltac:(let v := eval vm_compute in (x)%Z in exact v) (only parsing).

Definition rta_fcallee_pc (c : rt_fcallee) : Z :=
  match c with
  | RFOpen => symaddr (RtSymsA.s_open + 0x0)
  | RFRead => symaddr (RtSymsA.s___wrap_read + 0x0)
  | RFClose => symaddr (RtSymsA.s_close + 0x0)
  | RFFstat => symaddr (RtSymsA.s_fstat + 0x0)
  | RFGetcwd => symaddr (RtSymsA.s___wrap_getcwd + 0x0)
  | RFErrno => symaddr (RtSymsA.s___errno_location + 0x0)
  end.

Definition RTA_MEMCHR : Z := symaddr (RtSymsA.s___wrap_memchr + 0x0).
Definition RTA_MEMCPY : Z := symaddr (RtSymsA.s___asan_memcpy + 0x0).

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

End FCalleesA.

(** **           (v6): the file pass's fstat, getcwd and __errno_location on this image (the plain
    RtM2FileDefs texts, with the ASan facts) *)
Section FCalleesA6.
Context {St ptr Cl : Type}.
Variable e : rt_eff (@M St) ptr.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable fstk : rt_fcallee -> Z.

Local Notation call := (call_contract psegs env frame).

(** fstat(fd, &st) and the harness's test of it (RtMProg's [e_fstat]): [ST] is the caller's struct stat (128
    bytes in its frame above sp, the client's); fstat writes it and answers 0 or -1 (an int, sign-extended); the act
    answers true exactly when the answer is 0 and st_mode (ST + 16) names a regular file (S_IFMT bits S_IFREG). *)
Definition rta_fstat_spec : Prop :=
  forall (O : list (ptr * Z)) (fd ST : Z),
  call (rta_fcallee_pc RFFstat) (fstk RFFstat) O (e_fstat e fd) [(ST, ST + 128)] (fp_of addr O) (fun _ => O)
    (fun c s m sp a0 a1 _ _ _ _ _ _ =>
       (*             [0 <= ST], not [bv_unsigned sp <= ST]: on the fake-stack arm the struct lies in the fake
          frame below lo (the RtM2MemDefsA r3 convention; the composition takes law_client_stack) *)
       a0 = wz fd /\ a1 = wz ST /\ 3 <= fd < 2 ^ 31 /\ 0 <= ST /\ ST mod 8 = 0
       /\ (exists jk, rw_cells psegs m ST [CB 128 jk]) /\ client c s sp ST 128
       (*            the struct is addressable (the walk zeroes its 16 shadow bytes before the call) *)
       /\ acc psegs m ST 128)
    (fun r _ m' a0' => exists (j1 j2 : list byte) (MODE : Z),
       rw_cells psegs m' ST [CB 16 j1; C4 (wz MODE); CB 108 j2] /\ 0 <= MODE < 2 ^ 32
       /\ (a0' = wz 0 \/ a0' = wz (-1))
       /\ (r = true <-> (a0' = wz 0 /\ (Z.land MODE 61440 =? 32768) = true))).

(** getcwd(buf, 2) and the harness's errno test (RtMProg's [e_getcwd]): [B] the caller's two-byte buffer, [EA] the
    thread's errno cell (the address __errno_location answers); getcwd answers NULL or [B]; after a NULL answer the
    errno cell holds a positive int (an errno value); the act answers true exactly when it answers NULL with errno
    ERANGE. *)
Definition rta_getcwd_spec (EA : Z) : Prop :=
  forall (O : list (ptr * Z)) (B : Z),
  call (rta_fcallee_pc RFGetcwd) (fstk RFGetcwd) O (e_getcwd e) [(B, B + 2)] (fp_of addr O) (fun _ => O)
    (fun c s m sp a0 a1 _ _ _ _ _ _ =>
       (*             [0 <= B] (was [bv_unsigned sp <= B]), as fstat's [0 <= ST] *)
       a0 = wz B /\ a1 = wz 2 /\ 0 <= B /\ (exists jk, rw_cells psegs m B [CB 2 jk])
       /\ client c s sp B 2
       (*            the 2-byte buffer is addressable (the walk's shadow byte 2) *)
       /\ acc psegs m B 2)
    (fun r _ m' a0' => exists x : word,
       rw_cells psegs m' EA [C4 x] /\ (exists jk, rw_cells psegs m' B [CB 2 jk])
       /\ (a0' = wz 0 -> bv_unsigned x < 2 ^ 31)
       /\ (r = true <-> (a0' = wz 0 /\ x = wz 34))
       (*            after a NULL answer the errno cell is addressable (the harness loads it, ASan checks it) *)
       /\ (a0' = wz 0 -> acc psegs m' EA 4)).

(** __errno_location(): the thread's errno cell [EA]; no effect: the cell keeps its value [x] *)
Definition rta_errno_spec (EA : Z) : Prop :=
  forall (O : list (ptr * Z)) (x : word),
  call (rta_fcallee_pc RFErrno) (fstk RFErrno) O (mret tt) [] (fp_of addr O) (fun _ => O)
    (fun _ _ m _ _ _ _ _ _ _ _ _ => rw_cells psegs m EA [C4 x] /\ acc psegs m EA 4)
    (fun _ _ m' a0' => a0' = wz EA /\ rw_cells psegs m' EA [C4 x] /\ acc psegs m' EA 4).

End FCalleesA6.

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
