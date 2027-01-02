(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* rb14-reloc kc3r1 (                     ): 1.3.1 -> 1.4 round-trip image addresses; source md5                                  *)
(** * ZL2W.RtM2ZDefs — DRAFT r0, definitions only: the contracts of the zlib stream calls (and memset) that the
      harness's run functions make in the plain 1.3.1 round-trip image, in RtM2Defs's [call_contract] form, over a
      stream's PRIVATE part [dsr] / [isr] (its bytes from offset 48 on and the blocks zlib owns, as RtM2Run) and its
      public 48-byte prefix (RtM2Run.zpub: next_in, avail_in, total_in, next_out, avail_out, total_out).

    What each call promises is what RtMProg's model of it answers ([zc_dinit], [zc_dcall], [zc_dend], [zc_iinit],
    [zc_icall], [zc_iend]): the code in a0, the new private part, the counters as the model has them, the bytes taken
    and the bytes written.  The z_stream (112 bytes) is the caller's; the input is read only (the caller's data, or
    cbuf for inflate, kept); the output room is a block the caller owns; zlib's own blocks come and go with the
    stream ([dsown] / [isown]).

    r10 (          ,           ,           s2 and        s3, form (A)): rt_deflate_spec, rt_deflate_spec_file and
    rt_inflate_spec each end their pre AND their post with [wr_at psegs m (addr pq) kq]: the block that holds the
    output room is writable, whole, before the call and after it.  zlib writes that block; it does not unmap it.
    The harness re-arms every call at the block's start with a fresh room (1 .. 65536, chosen by the fuzzer), so the
    room of one call says nothing about the next: the M2 loops need the whole block (cure (R), with cbuf / obuf's
    writability carried in rcore). *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr
  ubsan_halts.Lib.FP ubsan_halts.Lib.Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImage
  Core.ZL2W.RtM2Defs Core.ZL2W.RtM2MemDefs Core.ZL2W.RtM2Run.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).
Local Notation psegs := RtImage.rt_psegs.

(** the zlib calls and memset, and their entries in the plain image *)
Inductive rt_zcallee : Type := ZDInit | ZDeflate | ZDEnd | ZIInit | ZInflate | ZIEnd | ZMemset.

Definition rt_zcallee_pc (f : rt_zcallee) : Z :=
  match f with
  | ZDInit => (symaddr Symbols.Plain.s_deflateInit2_) | ZDeflate => (symaddr Symbols.Plain.s_deflate) | ZDEnd => (symaddr Symbols.Plain.s_deflateEnd)
  | ZIInit => (symaddr Symbols.Plain.s_inflateInit2_) | ZInflate => (symaddr Symbols.Plain.s_inflate) | ZIEnd => (symaddr Symbols.Plain.s_inflateEnd)
  | ZMemset => (symaddr Symbols.Plain.s_memset)
  end.

(** run_init's stream setup: zalloc = rt_zalloc (       ), zfree = rt_zfree (       ), opaque = NULL; the version
    string at         *)
Definition RZ_ZALLOC : Z := (symaddr Symbols.Plain.s_rt_zalloc).
Definition RZ_ZFREE : Z := (symaddr Symbols.Plain.s_rt_zfree).
Definition RZ_VERSION : Z := (symaddr (Symbols.Plain.Sec.s_rodata + 0x125)%Z).

(** a C int in a register, as the walks read it *)
Definition rwint (x : Z) : word := wz (x mod 2 ^ 64).

Section Z.
Context {St ptr Cl : Type}.
Variable z : rt_zc (@M St) ptr.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable zstk : rt_zcallee -> Z.
Variable dsr : zDS z -> mem -> Z -> Prop.
Variable isr : zIS z -> mem -> Z -> Prop.
Variable dsown : zDS z -> list (ptr * Z).
Variable isown : zIS z -> list (ptr * Z).

Local Notation call := (call_contract psegs env frame).

(** the stream as run_init hands it to an init: zeros but zalloc / zfree / opaque.  r6 (unit-d       ): next_in
    and avail_in are named, as zeros (run_init's memset): deflateInit2_ / inflateInit2_ never write them, and the
    posts claim avail_in = 0 (both) and next_in = NULL (inflate's).  r8 (              ): adler (offset 96) is named 0
    as well: a raw inflateInit2 (windowBits -15 .. -9) does not write it, and inflate's stream relation wants 0. *)
Definition zinit_cells (j52 jdt jrs : list byte) : list cell :=
  [C8 (wz 0); C4 (wz 0); CB 52 j52; C8 (wz RZ_ZALLOC); C8 (wz RZ_ZFREE); C8 (wz 0); CB 8 jdt; C8 (wz 0); CB 8 jrs].

(** an owned block holds [A, A + n) *)
Definition in_owned (O : list (ptr * Z)) (A n : Z) : Prop :=
  exists p k, In (p, k) O /\ addr p <= A /\ A + n <= addr p + k.

(** deflateInit2_(strm, level, 8, windowBits, memLevel, strategy, version, 112) *)
Definition rt_dinit_spec : Prop :=
  forall (O : list (ptr * Z)) (S lv wb ml stg : Z),
  call (rt_zcallee_pc ZDInit) (zstk ZDInit) O (zc_dinit z lv wb ml stg) [(S, S + 112)] (fp_of addr O)
    (fun r => if fst r =? 0 then O ++ dsown (snd r) else O)
    (fun c s m sp a0 a1 a2 a3 a4 a5 a6 a7 =>
       a0 = wz S /\ a1 = wz lv /\ a2 = wz 8 /\ a3 = wz wb /\ a4 = wz ml /\ a5 = wz stg /\ a6 = wz RZ_VERSION
       /\ a7 = wz 112 /\ (exists j52 jdt jrs, rw_cells psegs m S (zinit_cells j52 jdt jrs))
       /\ bv_unsigned sp <= S /\ S + 112 <= 2 ^ 64
       /\ - 2 ^ 31 <= lv < 2 ^ 31 /\ - 2 ^ 31 <= wb < 2 ^ 31 /\ - 2 ^ 31 <= ml < 2 ^ 31 /\ - 2 ^ 31 <= stg < 2 ^ 31
       /\ dset_ok lv wb ml stg /\ (client c s sp S 112 /\ S mod 8 = 0))
    (fun r s' m' a0' =>
       a0' = rwint (fst r) /\ - 2 ^ 31 <= fst r < 2 ^ 31
       /\ (fst r = 0 -> dsr (snd r) m' S /\ zc_dtin z (snd r) = 0 /\ zc_dtout z (snd r) = 0
                       /\ exists (nin nout aout : Z) (p1 p2 : list byte),
                            rw_cells psegs m' S (zpub nin 0 (zc_dtin z (snd r)) nout aout (zc_dtout z (snd r)) p1 p2))
       /\ (exists j : list byte, rw_cells psegs m' S [CB 112 j])).

(** deflate(strm, flush) as the whole-file and in-memory modes call it: [din] at [P] (the caller's, read only), the
    room [Q, Q + room) in a block the caller owns; the room is never empty and below 2^31 (at most 65536).
    r8 (          /       , every file size): the totals are uLong, kept mod 2^64 as in the file-mode contract below;
    no input-total or output-total bound is asked (a stream of any size may wrap its output total; the model compares
    the wrapped totals,                      ).
    r9 (          ,           ,           s2): the stream's input total with this call's input stays below 2^64
    ([zc_dtin z ds + rlen din < 2 ^ 64], the last conjunct of the pre): the model's call step needs it (DM0Call64),
    and only the harness's walk knows the total at a call, so the contract asks it.  The harness gives it:
    in memory mode the total is at most the data's length, in streaming-file mode at most the file's (below 2^63).
    The output total stays unbounded (mod 2^64).
    r7 (unit-d       ,           s3): the flush is one of the plan's (0 .. 5), the input is a piece (below 2^31), and
    the input lies below every byte the call may use as stack (so it is in a caller block, not on the stack).
    r7 for the file-mode contract (unit-d       ,       ): the off-stack fact in its client-input case (an input in a
    kept owned block needs nothing more), and the flush and size bounds in memory mode's form. *)
Definition rt_deflate_spec : Prop :=
  forall (O1 O2 : list (ptr * Z)) (pq : ptr) (kq : Z) (ds : zDS z) (S P Q room fl : Z) (din : list Z)
         (p1 p2 : list byte),
  call (rt_zcallee_pc ZDeflate) (zstk ZDeflate) ((O1 ++ (pq, kq) :: O2) ++ dsown ds) (zc_dcall z ds din room fl)
    [(S, S + 112)] (fp_of addr (O1 ++ O2))
    (fun r => (O1 ++ (pq, kq) :: O2) ++ dsown (snd (fst (fst r))))
    (fun c s m sp a0 a1 _ _ _ _ _ _ =>
       a0 = wz S /\ a1 = wz fl /\ dsr ds m S
       /\ rw_cells psegs m S (zpub P (rlen din) (zc_dtin z ds) Q room (zc_dtout z ds) p1 p2)
       /\ bytes_at psegs m P (zbytes din) /\ Forall (fun x => 0 <= x < 256) din /\ client c s sp P (rlen din)
       /\ addr pq <= Q /\ Q + room <= addr pq + kq /\ wr_at psegs m Q room
       /\ bv_unsigned sp <= S /\ 0 <= rlen din < 2 ^ 31 /\ 0 <= room < 2 ^ 32 /\ 0 <= fl <= 5
       /\ 0 <= P /\ P + rlen din < 2 ^ 64 /\ 0 <= Q /\ Q + room < 2 ^ 64
       /\ 0 < room < 2 ^ 31
       /\ (client c s sp S 112 /\ S mod 8 = 0) /\ P + rlen din <= bv_unsigned sp - zstk ZDeflate
       /\ zc_dtin z ds + rlen din < 2 ^ 64 /\ wr_at psegs m (addr pq) kq)
    (fun r s' m' a0' =>
       let '(rc, ds1, used, made) := r in
       a0' = rwint rc /\ - 2 ^ 31 <= rc < 2 ^ 31 /\ dsr ds1 m' S
       /\ zc_dtin z ds1 = (zc_dtin z ds + used) mod 2 ^ 64 /\ zc_dtout z ds1 = (zc_dtout z ds + rlen made) mod 2 ^ 64
       /\ (exists p1' p2' : list byte,
             rw_cells psegs m' S (zpub (P + used) (rlen din - used) (zc_dtin z ds1) (Q + rlen made) (room - rlen made)
                                       (zc_dtout z ds1) p1' p2'))
       /\ bytes_at psegs m' Q (zbytes made) /\ Forall (fun x => 0 <= x < 256) made
       /\ 0 <= used <= rlen din /\ rlen made <= room /\ (exists j : list byte, rw_cells psegs m' S [CB 112 j])
       /\ wr_at psegs m' (addr pq) kq).

(** deflate(strm, flush) as streaming-file mode calls it (          s1; FINAL form,           s1): [din] in caller
    memory OR inside a block of the keep list (the harness's read buffer, which deflate does not write), and NEITHER
    the input-total nor the output-total conjunct: a file may be of any size, so the totals are uLong and wrap mod
    2^64, as the C keeps them (the post's two equations are mod 2^64).  M0 proves this contract under a named premise
    of its own lemma while its every-size work is owed.  Otherwise rt_deflate_spec.
    r9 (          ,           ,           s2): the pre now ends with the input-total conjunct, as rt_deflate_spec's
    does: [zc_dtin z ds + rlen din < 2 ^ 64].  So of the two conjuncts above, only the output total stays out.  The
    harness's file loop gives it: the total is at most the bytes read, and a file holds fewer than 2^63 bytes (FS_LEN).
    It replaces the G arm's named input-total tail. *)
Definition rt_deflate_spec_file : Prop :=
  forall (O1 O2 : list (ptr * Z)) (pq : ptr) (kq : Z) (ds : zDS z) (S P Q room fl : Z) (din : list Z)
         (p1 p2 : list byte),
  call (rt_zcallee_pc ZDeflate) (zstk ZDeflate) ((O1 ++ (pq, kq) :: O2) ++ dsown ds) (zc_dcall z ds din room fl)
    [(S, S + 112)] (fp_of addr (O1 ++ O2))
    (fun r => (O1 ++ (pq, kq) :: O2) ++ dsown (snd (fst (fst r))))
    (fun c s m sp a0 a1 _ _ _ _ _ _ =>
       a0 = wz S /\ a1 = wz fl /\ dsr ds m S
       /\ rw_cells psegs m S (zpub P (rlen din) (zc_dtin z ds) Q room (zc_dtout z ds) p1 p2)
       /\ bytes_at psegs m P (zbytes din) /\ Forall (fun x => 0 <= x < 256) din
       /\ ((client c s sp P (rlen din) /\ P + rlen din <= bv_unsigned sp - zstk ZDeflate)
           \/ exists (q : ptr) (k : Z), In (q, k) (O1 ++ O2) /\ addr q <= P /\ P + rlen din <= addr q + k)
       /\ addr pq <= Q /\ Q + room <= addr pq + kq /\ wr_at psegs m Q room
       /\ bv_unsigned sp <= S /\ 0 <= rlen din < 2 ^ 31 /\ 0 <= room < 2 ^ 32 /\ 0 <= fl <= 5
       /\ 0 <= P /\ P + rlen din < 2 ^ 64 /\ 0 <= Q /\ Q + room < 2 ^ 64
       /\ 0 < room < 2 ^ 31 /\ (client c s sp S 112 /\ S mod 8 = 0)
       /\ zc_dtin z ds + rlen din < 2 ^ 64 /\ wr_at psegs m (addr pq) kq)
    (fun r s' m' a0' =>
       let '(rc, ds1, used, made) := r in
       a0' = rwint rc /\ - 2 ^ 31 <= rc < 2 ^ 31 /\ dsr ds1 m' S
       /\ zc_dtin z ds1 = (zc_dtin z ds + used) mod 2 ^ 64 /\ zc_dtout z ds1 = (zc_dtout z ds + rlen made) mod 2 ^ 64
       /\ (exists p1' p2' : list byte,
             rw_cells psegs m' S (zpub (P + used) (rlen din - used) (zc_dtin z ds1) (Q + rlen made) (room - rlen made)
                                       (zc_dtout z ds1) p1' p2'))
       /\ bytes_at psegs m' Q (zbytes made) /\ Forall (fun x => 0 <= x < 256) made
       /\ 0 <= used <= rlen din /\ rlen made <= room /\ (exists j : list byte, rw_cells psegs m' S [CB 112 j])
       /\ wr_at psegs m' (addr pq) kq).

(** deflateEnd(strm): the stream's blocks are freed *)
Definition rt_dend_spec : Prop :=
  forall (Ob : list (ptr * Z)) (ds : zDS z) (S : Z),
  call (rt_zcallee_pc ZDEnd) (zstk ZDEnd) (Ob ++ dsown ds) (zc_dend z ds) [(S, S + 112)] (fp_of addr Ob) (fun _ => Ob)
    (fun c s m sp a0 _ _ _ _ _ _ _ =>
       a0 = wz S /\ dsr ds m S
       /\ (exists (nin ain tin nout aout tout : Z) (p1 p2 : list byte),
             rw_cells psegs m S (zpub nin ain tin nout aout tout p1 p2))
       /\ bv_unsigned sp <= S /\ (client c s sp S 112 /\ S mod 8 = 0))
    (fun dret _ m' a0' =>
       a0' = rwint dret /\ - 2 ^ 31 <= dret < 2 ^ 31 /\ (exists j : list byte, rw_cells psegs m' S [CB 112 j])).

(** inflateInit2_(strm, windowBits, version, 112) *)
Definition rt_iinit_spec : Prop :=
  forall (O : list (ptr * Z)) (S iwb : Z),
  call (rt_zcallee_pc ZIInit) (zstk ZIInit) O (zc_iinit z iwb) [(S, S + 112)] (fp_of addr O)
    (fun r => if fst r =? 0 then O ++ isown (snd r) else O)
    (fun c s m sp a0 a1 a2 a3 _ _ _ _ =>
       a0 = wz S /\ a1 = wz iwb /\ a2 = wz RZ_VERSION /\ a3 = wz 112
       /\ (exists j52 jdt jrs, rw_cells psegs m S (zinit_cells j52 jdt jrs))
       /\ bv_unsigned sp <= S /\ S + 112 <= 2 ^ 64 /\ - 2 ^ 31 <= iwb < 2 ^ 31 /\ iset_ok iwb
       /\ (client c s sp S 112 /\ S mod 8 = 0))
    (fun r s' m' a0' =>
       a0' = rwint (fst r) /\ - 2 ^ 31 <= fst r < 2 ^ 31
       /\ (fst r = 0 -> isr (snd r) m' S /\ zc_itin z (snd r) = 0 /\ zc_itout z (snd r) = 0
                       /\ exists (nout aout : Z) (p1 p2 : list byte),
                            rw_cells psegs m' S (zpub 0 0 (zc_itin z (snd r)) nout aout (zc_itout z (snd r)) p1 p2))
       /\ (exists j : list byte, rw_cells psegs m' S [CB 112 j])).

(** inflate(strm, flush): [iin] at [P] (kept: inflate does not write its input), the room in a block the caller
    owns; inflate may allocate its window, so the stream's blocks may grow.  [next_in] may be NULL with no input
    (          s2).  r4: the totals are uLong, so the post's two equations are mod 2^64 (          s1), and the
    input total's is not claimed on a Z_NEED_DICT return (2), where zlib restores next_in but not total_in.
    r5 (          s1,        s2): with no input, next_in is NULL or still inside (or at the end of) a block the caller
    owns, apart from the room (the harness's next_in is cbuf + off from its first feed on); the input and the room are
    below 2^31 and the flush is one of the harness's (0 .. 6).
    r6 (unit-d       ): neither total is claimed on Z_NEED_DICT (2), Z_STREAM_ERROR (-2) or Z_MEM_ERROR (-4), the
    returns on which the spec model's own call post is silent; the harness aborts on every code but Z_OK,
    Z_BUF_ERROR and Z_STREAM_END, so no caller reads them there. *)
Definition rt_inflate_spec : Prop :=
  forall (O1 O2 : list (ptr * Z)) (pq : ptr) (kq : Z) (is : zIS z) (S P Q room fl : Z) (iin : list Z)
         (p1 p2 : list byte),
  call (rt_zcallee_pc ZInflate) (zstk ZInflate) ((O1 ++ (pq, kq) :: O2) ++ isown is) (zc_icall z is iin room fl)
    [(S, S + 112)] ((P, P + rlen iin) :: fp_of addr (O1 ++ O2))
    (fun r => (O1 ++ (pq, kq) :: O2) ++ isown (snd (fst (fst r))))
    (fun c s m sp a0 a1 _ _ _ _ _ _ =>
       a0 = wz S /\ a1 = wz fl /\ isr is m S
       /\ rw_cells psegs m S (zpub P (rlen iin) (zc_itin z is) Q room (zc_itout z is) p1 p2)
       /\ bytes_at psegs m P (zbytes iin) /\ Forall (fun x => 0 <= x < 256) iin
       /\ (iin = [] \/ (in_owned (O1 ++ O2) P (rlen iin) /\ (P + rlen iin <= Q \/ Q + room <= P)))
       /\ addr pq <= Q /\ Q + room <= addr pq + kq /\ wr_at psegs m Q room
       /\ bv_unsigned sp <= S /\ 0 <= rlen iin < 2 ^ 31 /\ 0 <= room < 2 ^ 31 /\ 0 <= fl <= 6
       /\ 0 <= P /\ P + rlen iin < 2 ^ 64 /\ 0 <= Q /\ Q + room < 2 ^ 64
       /\ (iin = [] -> P = 0 \/ (in_owned (O1 ++ O2) P 0 /\ (P <= Q \/ Q + room <= P)))
       /\ (client c s sp S 112 /\ S mod 8 = 0) /\ wr_at psegs m (addr pq) kq)
    (fun r s' m' a0' =>
       let '(rc, is1, used, outb) := r in
       a0' = rwint rc /\ - 2 ^ 31 <= rc < 2 ^ 31 /\ isr is1 m' S
       /\ (rc <> 2 -> rc <> -4 -> rc <> -2 -> zc_itin z is1 = (zc_itin z is + used) mod 2 ^ 64)
       /\ (rc <> 2 -> rc <> -4 -> rc <> -2 -> zc_itout z is1 = (zc_itout z is + rlen outb) mod 2 ^ 64)
       /\ (exists p1' p2' : list byte,
             rw_cells psegs m' S (zpub (P + used) (rlen iin - used) (zc_itin z is1) (Q + rlen outb) (room - rlen outb)
                                       (zc_itout z is1) p1' p2'))
       /\ bytes_at psegs m' Q (zbytes outb) /\ Forall (fun x => 0 <= x < 256) outb
       /\ 0 <= used <= rlen iin /\ rlen outb <= room /\ (exists j : list byte, rw_cells psegs m' S [CB 112 j])
       /\ wr_at psegs m' (addr pq) kq).

(** inflateEnd(strm) *)
Definition rt_iend_spec : Prop :=
  forall (Ob : list (ptr * Z)) (is : zIS z) (S : Z),
  call (rt_zcallee_pc ZIEnd) (zstk ZIEnd) (Ob ++ isown is) (zc_iend z is) [(S, S + 112)] (fp_of addr Ob) (fun _ => Ob)
    (fun c s m sp a0 _ _ _ _ _ _ _ =>
       a0 = wz S /\ isr is m S
       /\ (exists (nin ain tin nout aout tout : Z) (p1 p2 : list byte),
             rw_cells psegs m S (zpub nin ain tin nout aout tout p1 p2))
       /\ bv_unsigned sp <= S /\ (client c s sp S 112 /\ S mod 8 = 0))
    (fun iret _ m' a0' =>
       a0' = rwint iret /\ - 2 ^ 31 <= iret < 2 ^ 31 /\ (exists j : list byte, rw_cells psegs m' S [CB 112 j])).

(** memset(A, 0, n) of the caller's memory above sp (run_init clears the run) *)
Definition rt_memset_spec : Prop :=
  forall (O : list (ptr * Z)) (A n : Z),
  call (rt_zcallee_pc ZMemset) (zstk ZMemset) O (mret tt) [(A, A + n)] [] (fun _ => O)
    (fun c s m sp a0 a1 a2 _ _ _ _ _ =>
       a0 = wz A /\ a1 = wz 0 /\ a2 = wz n /\ (exists j : list byte, rw_cells psegs m A [CB (Z.to_nat n) j])
       /\ bv_unsigned sp <= A /\ 0 <= n /\ A + n <= 2 ^ 64 /\ client c s sp A n)
    (fun _ _ m' a0' => a0' = wz A /\ rw_cells psegs m' A [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))]).

End Z.
