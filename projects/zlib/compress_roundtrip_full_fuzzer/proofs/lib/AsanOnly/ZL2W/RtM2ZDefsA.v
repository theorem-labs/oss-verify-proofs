(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtM2ZDefsA — DRAFT r0 (g-residue,           ;       's ASan composition), for           's freeze.
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
      RtM2ZDefs' zlib-call and memset contracts (at its gw text         , r6 +        's fix) on the round-trip
      ASan image (RtImageA).

    What changes from RtM2ZDefs, and nothing else:
    - [psegs := RtImageA.rta_psegs]; this image's entries (instrumented zlib: deflateInit2_        , deflate
             , deflateEnd        , inflateInit2_        , inflate        , inflateEnd        ; memset        );
      run_init's stream setup is this image's (zalloc = rt_zalloc        , zfree = rt_zfree        , the version
      string at        );
    - each pre names what the call reads or writes as addressable ([acc]): the z_stream's 112 bytes, the input,
      the output room, memset's range.  zlib's own blocks are owned, hence addressable (RtM2ShA.law_sha_owned).
    The callee type [rt_zcallee], [rwint], [in_owned] and RtM2Run's [zpub] are image-free and reused.
    r3 (           YES       ): no pre puts the z_stream (or memset's range) above sp: on the fake-stack arm the
    entry's frame, which holds the run and so the streams, is a fake frame below lo.  [bv_unsigned sp <= S / A]
    become [0 <= S / A]; deflate's two pres state the input apart from the stream (sp <= S gave it).
    r3 + r7 (          's RtM2ZDefs r7         ): the file-mode deflate pre takes r7's bounds (rlen din < 2 ^ 31,
    flush in 0..5, the client input below deflate's stack).
    r4 (mirrors           's              ,           /        every file size, and       's adler split): memory
    mode's deflate pre asks only 0 < room < 2^31 and its post keeps the totals mod 2^64; the stream cells name adler
    (offset 96) 0. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr
  ubsan_halts.Lib.FP ubsan_halts.Lib.Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.ZL2W.RtImageA Asan.ZL2W.RtKitA
  Core.ZL2W.RtM2Defs Core.ZL2W.RtM2MemDefs Core.ZL2W.RtM2Run Core.ZL2W.RtM2ZDefs. From
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtSymsA. Local Notation symaddr x :=
    ltac:(symaddr_of constr:((x)%Z)) (only parsing).
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageA.rta_psegs.

Definition rta_zcallee_pc (f : rt_zcallee) : Z :=
  match f with
  | ZDInit => (symaddr Symbols.Asan.s_deflateInit2_) | ZDeflate => (symaddr Symbols.Asan.s_deflate) | ZDEnd => 0x88b08
  | ZIInit => (symaddr Symbols.Asan.s_inflateInit2_) | ZInflate => 0x9f190 | ZIEnd => 0xa5198
  | ZMemset => (symaddr Symbols.Asan.s___asan_memset)
  end.

Definition RZA_ZALLOC : Z := rta_zalloc_entry.
Definition RZA_ZFREE : Z := rta_zfree_entry.
Definition RZA_VERSION : Z := (symaddr (RtSymsA.sec_rodata + 0x10e20)).

Section ZA.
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

(* r4 (       /      mirror): adler (offset 96) named 0, as RtM2ZDefs r8's zinit_cells *)
Definition zinit_cellsA (j52 jdt jrs : list byte) : list cell :=
  [C8 (wz 0); C4 (wz 0); CB 52 j52; C8 (wz RZA_ZALLOC); C8 (wz RZA_ZFREE); C8 (wz 0); CB 8 jdt; C8 (wz 0); CB 8 jrs].

Definition rta_dinit_spec : Prop :=
  forall (O : list (ptr * Z)) (S lv wb ml stg : Z),
  call (rta_zcallee_pc ZDInit) (zstk ZDInit) O (zc_dinit z lv wb ml stg) [(S, S + 112)] (fp_of addr O)
    (fun r => if fst r =? 0 then O ++ dsown (snd r) else O)
    (fun c s m sp a0 a1 a2 a3 a4 a5 a6 a7 =>
       a0 = wz S /\ a1 = wz lv /\ a2 = wz 8 /\ a3 = wz wb /\ a4 = wz ml /\ a5 = wz stg /\ a6 = wz RZA_VERSION
       /\ a7 = wz 112 /\ (exists j52 jdt jrs, rw_cells psegs m S (zinit_cellsA j52 jdt jrs))
       /\ 0 <= S /\ S + 112 <= 2 ^ 64
       /\ - 2 ^ 31 <= lv < 2 ^ 31 /\ - 2 ^ 31 <= wb < 2 ^ 31 /\ - 2 ^ 31 <= ml < 2 ^ 31 /\ - 2 ^ 31 <= stg < 2 ^ 31
       /\ dset_ok lv wb ml stg /\ (client c s sp S 112 /\ S mod 8 = 0) /\ acc psegs m S 112)
    (fun r s' m' a0' =>
       a0' = rwint (fst r) /\ - 2 ^ 31 <= fst r < 2 ^ 31
       /\ (fst r = 0 -> dsr (snd r) m' S /\ zc_dtin z (snd r) = 0 /\ zc_dtout z (snd r) = 0
                       /\ exists (nin nout aout : Z) (p1 p2 : list byte),
                            rw_cells psegs m' S (zpub nin 0 (zc_dtin z (snd r)) nout aout (zc_dtout z (snd r)) p1 p2))
       /\ (exists j : list byte, rw_cells psegs m' S [CB 112 j])).

Definition rta_deflate_spec : Prop :=
  forall (O1 O2 : list (ptr * Z)) (pq : ptr) (kq : Z) (ds : zDS z) (S P Q room fl : Z) (din : list Z)
         (p1 p2 : list byte),
  call (rta_zcallee_pc ZDeflate) (zstk ZDeflate) ((O1 ++ (pq, kq) :: O2) ++ dsown ds) (zc_dcall z ds din room fl)
    [(S, S + 112)] (fp_of addr (O1 ++ O2))
    (fun r => (O1 ++ (pq, kq) :: O2) ++ dsown (snd (fst (fst r))))
    (fun c s m sp a0 a1 _ _ _ _ _ _ =>
       a0 = wz S /\ a1 = wz fl /\ dsr ds m S
       /\ rw_cells psegs m S (zpub P (rlen din) (zc_dtin z ds) Q room (zc_dtout z ds) p1 p2)
       /\ bytes_at psegs m P (zbytes din) /\ Forall (fun x => 0 <= x < 256) din /\ client c s sp P (rlen din)
       /\ addr pq <= Q /\ Q + room <= addr pq + kq /\ wr_at psegs m Q room
       /\ (0 <= S /\ (P + rlen din <= S \/ S + 112 <= P)) /\ 0 <= rlen din < 2 ^ 31 /\ 0 <= room < 2 ^ 32
       /\ 0 <= fl <= 5
       /\ 0 <= P /\ P + rlen din < 2 ^ 64 /\ 0 <= Q /\ Q + room < 2 ^ 64
       /\ 0 < room < 2 ^ 31
       /\ (client c s sp S 112 /\ S mod 8 = 0) /\ P + rlen din <= bv_unsigned sp - zstk ZDeflate
       /\ acc psegs m S 112 /\ acc psegs m P (rlen din) /\ acc psegs m Q room
       (* r6 (          s2):           's RtM2ZDefs r9 (        ) input-total conjunct, mirrored *)
       /\ zc_dtin z ds + rlen din < 2 ^ 64
       (* r7 (          's RtM2ZDefs r10         , (R') form (A), mirrored): the output block, whole *)
       /\ wr_at psegs m (addr pq) kq)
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

Definition rta_deflate_spec_file : Prop :=
  forall (O1 O2 : list (ptr * Z)) (pq : ptr) (kq : Z) (ds : zDS z) (S P Q room fl : Z) (din : list Z)
         (p1 p2 : list byte),
  call (rta_zcallee_pc ZDeflate) (zstk ZDeflate) ((O1 ++ (pq, kq) :: O2) ++ dsown ds) (zc_dcall z ds din room fl)
    [(S, S + 112)] (fp_of addr (O1 ++ O2))
    (fun r => (O1 ++ (pq, kq) :: O2) ++ dsown (snd (fst (fst r))))
    (fun c s m sp a0 a1 _ _ _ _ _ _ =>
       a0 = wz S /\ a1 = wz fl /\ dsr ds m S
       /\ rw_cells psegs m S (zpub P (rlen din) (zc_dtin z ds) Q room (zc_dtout z ds) p1 p2)
       /\ bytes_at psegs m P (zbytes din) /\ Forall (fun x => 0 <= x < 256) din
       /\ ((client c s sp P (rlen din) /\ P + rlen din <= bv_unsigned sp - zstk ZDeflate)
           \/ exists (q : ptr) (k : Z), In (q, k) (O1 ++ O2) /\ addr q <= P /\ P + rlen din <= addr q + k)
       /\ addr pq <= Q /\ Q + room <= addr pq + kq /\ wr_at psegs m Q room
       /\ (0 <= S /\ (P + rlen din <= S \/ S + 112 <= P)) /\ 0 <= rlen din < 2 ^ 31 /\ 0 <= room < 2 ^ 32
       /\ 0 <= fl <= 5
       /\ 0 <= P /\ P + rlen din < 2 ^ 64 /\ 0 <= Q /\ Q + room < 2 ^ 64
       /\ 0 < room < 2 ^ 31 /\ (client c s sp S 112 /\ S mod 8 = 0)
       /\ acc psegs m S 112 /\ acc psegs m P (rlen din) /\ acc psegs m Q room
       (* r6 (          s2):           's RtM2ZDefs r9 (        ) input-total conjunct, mirrored *)
       /\ zc_dtin z ds + rlen din < 2 ^ 64
       (* r7 (          's RtM2ZDefs r10         , (R') form (A), mirrored): the output block, whole *)
       /\ wr_at psegs m (addr pq) kq)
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

Definition rta_dend_spec : Prop :=
  forall (Ob : list (ptr * Z)) (ds : zDS z) (S : Z),
  call (rta_zcallee_pc ZDEnd) (zstk ZDEnd) (Ob ++ dsown ds) (zc_dend z ds) [(S, S + 112)] (fp_of addr Ob) (fun _ => Ob)
    (fun c s m sp a0 _ _ _ _ _ _ _ =>
       a0 = wz S /\ dsr ds m S
       /\ (exists (nin ain tin nout aout tout : Z) (p1 p2 : list byte),
             rw_cells psegs m S (zpub nin ain tin nout aout tout p1 p2))
       /\ 0 <= S /\ (client c s sp S 112 /\ S mod 8 = 0) /\ acc psegs m S 112)
    (fun dret _ m' a0' =>
       a0' = rwint dret /\ - 2 ^ 31 <= dret < 2 ^ 31 /\ (exists j : list byte, rw_cells psegs m' S [CB 112 j])).

Definition rta_iinit_spec : Prop :=
  forall (O : list (ptr * Z)) (S iwb : Z),
  call (rta_zcallee_pc ZIInit) (zstk ZIInit) O (zc_iinit z iwb) [(S, S + 112)] (fp_of addr O)
    (fun r => if fst r =? 0 then O ++ isown (snd r) else O)
    (fun c s m sp a0 a1 a2 a3 _ _ _ _ =>
       a0 = wz S /\ a1 = wz iwb /\ a2 = wz RZA_VERSION /\ a3 = wz 112
       /\ (exists j52 jdt jrs, rw_cells psegs m S (zinit_cellsA j52 jdt jrs))
       /\ 0 <= S /\ S + 112 <= 2 ^ 64 /\ - 2 ^ 31 <= iwb < 2 ^ 31 /\ iset_ok iwb
       /\ (client c s sp S 112 /\ S mod 8 = 0) /\ acc psegs m S 112)
    (fun r s' m' a0' =>
       a0' = rwint (fst r) /\ - 2 ^ 31 <= fst r < 2 ^ 31
       /\ (fst r = 0 -> isr (snd r) m' S /\ zc_itin z (snd r) = 0 /\ zc_itout z (snd r) = 0
                       /\ exists (nout aout : Z) (p1 p2 : list byte),
                            rw_cells psegs m' S (zpub 0 0 (zc_itin z (snd r)) nout aout (zc_itout z (snd r)) p1 p2))
       /\ (exists j : list byte, rw_cells psegs m' S [CB 112 j])).

Definition rta_inflate_spec : Prop :=
  forall (O1 O2 : list (ptr * Z)) (pq : ptr) (kq : Z) (is : zIS z) (S P Q room fl : Z) (iin : list Z)
         (p1 p2 : list byte),
  call (rta_zcallee_pc ZInflate) (zstk ZInflate) ((O1 ++ (pq, kq) :: O2) ++ isown is) (zc_icall z is iin room fl)
    [(S, S + 112)] ((P, P + rlen iin) :: fp_of addr (O1 ++ O2))
    (fun r => (O1 ++ (pq, kq) :: O2) ++ isown (snd (fst (fst r))))
    (fun c s m sp a0 a1 _ _ _ _ _ _ =>
       a0 = wz S /\ a1 = wz fl /\ isr is m S
       /\ rw_cells psegs m S (zpub P (rlen iin) (zc_itin z is) Q room (zc_itout z is) p1 p2)
       /\ bytes_at psegs m P (zbytes iin) /\ Forall (fun x => 0 <= x < 256) iin
       /\ (iin = [] \/ (in_owned addr (O1 ++ O2) P (rlen iin) /\ (P + rlen iin <= Q \/ Q + room <= P)))
       /\ addr pq <= Q /\ Q + room <= addr pq + kq /\ wr_at psegs m Q room
       /\ 0 <= S /\ 0 <= rlen iin < 2 ^ 31 /\ 0 <= room < 2 ^ 31 /\ 0 <= fl <= 6
       /\ 0 <= P /\ P + rlen iin < 2 ^ 64 /\ 0 <= Q /\ Q + room < 2 ^ 64
       /\ (iin = [] -> P = 0 \/ (in_owned addr (O1 ++ O2) P 0 /\ (P <= Q \/ Q + room <= P)))
       /\ (client c s sp S 112 /\ S mod 8 = 0)
       /\ acc psegs m S 112 /\ acc psegs m P (rlen iin) /\ acc psegs m Q room
       (* r7 ((R') form (A), mirrored) *)
       /\ wr_at psegs m (addr pq) kq)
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

Definition rta_iend_spec : Prop :=
  forall (Ob : list (ptr * Z)) (is : zIS z) (S : Z),
  call (rta_zcallee_pc ZIEnd) (zstk ZIEnd) (Ob ++ isown is) (zc_iend z is) [(S, S + 112)] (fp_of addr Ob) (fun _ => Ob)
    (fun c s m sp a0 _ _ _ _ _ _ _ =>
       a0 = wz S /\ isr is m S
       /\ (exists (nin ain tin nout aout tout : Z) (p1 p2 : list byte),
             rw_cells psegs m S (zpub nin ain tin nout aout tout p1 p2))
       /\ 0 <= S /\ (client c s sp S 112 /\ S mod 8 = 0) /\ acc psegs m S 112)
    (fun iret _ m' a0' =>
       a0' = rwint iret /\ - 2 ^ 31 <= iret < 2 ^ 31 /\ (exists j : list byte, rw_cells psegs m' S [CB 112 j])).

(** memset(A, 0, n) of the caller's memory above sp: ASan's interceptor checks the range *)
Definition rta_memset_spec : Prop :=
  forall (O : list (ptr * Z)) (A n : Z),
  call (rta_zcallee_pc ZMemset) (zstk ZMemset) O (mret tt) [(A, A + n)] [] (fun _ => O)
    (fun c s m sp a0 a1 a2 _ _ _ _ _ =>
       a0 = wz A /\ a1 = wz 0 /\ a2 = wz n /\ (exists j : list byte, rw_cells psegs m A [CB (Z.to_nat n) j])
       /\ 0 <= A /\ 0 <= n /\ A + n <= 2 ^ 64 /\ client c s sp A n /\ acc psegs m A n)
    (fun _ _ m' a0' => a0' = wz A /\ rw_cells psegs m' A [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))]).

End ZA.
