(* SPDX-License-Identifier: MIT *)
(** * GzIB.IA_Init14S — inflateInit2_(strm, 31, "1.4", 112) and its reset on gzio_fuzzer's 1.4 ASan+UBSan (both)
      image: the walk STATEMENTS, one per segment.

    Statements only: each walk is a [Definition ... : Prop] here, proved in IA14_W1 / IA14_W2 / IA14_W3 / IR14_W1 /
    IR14_W2 / IA14_Ret (one segment each).

    The both image's code is not the asan image's.  inflateInit2_ (0x8e670, 176 instructions, an 80-byte frame of
    10 saves) checks the version and stream size, sets msg NULL, zalloc := zcalloc / opaque := NULL / zfree :=
    zcfree, calls zalloc(opaque, 1, 7176) (zcalloc multiplies and jumps to malloc's trampoline), calls
    __asan_memset(state, 0, 7176) (the whole block: asan's code clears state + 8 on), stores strm->state,
    state->strm, mode HEAD, and calls inflateReset2(strm, 31) (0x8e344, NOT inlined: an 80-byte frame of 9 saves).
    inflateReset2 checks the state, computes wrap = (31 >> 4) + 5 = 6 and windowBits 15, finds no window, stores wrap,
    reqwrap, wbits, reqbits, pops its frame and TAIL-JUMPS to inflateReset (0x8dc1c, a 144-byte frame of 13 saves),
    which returns to inflateInit2_ (ra 0x8e820).  inflateReset calls no memset (asan's does, for total_out / msg): it
    stores state->total, total_out, total_in, msg, data_type, adler := wrap & 1 = 0, mode HEAD, last, havedict 0,
    flags -1, dmax 32768, head, hold, bits 0, next / distcode / lencode := the codes array (state + 1384), sane 1,
    back -1, and returns Z_OK.  The memset leaves every other scalar 0, so every cell below is concrete.

    The segments (the bridge, IA_Bridge's [iinit2_specA_ok14], joins them with malloc's and memset's contracts):
    - [ii14_w1S]: entry to malloc's entry (through zcalloc's jump), the return address [IA14_RA_ZALLOC];
    - [ii14_w2S]: malloc's return with the block [A] to __asan_memset(A, 0, 7176)'s entry, [IA14_RA_MEMSET];
    - [ii14_w3S]: memset's return to inflateReset2's entry: strm->state, state->strm, mode; the return address
      [IA14_RA_IRESET];
    - [ir14_w1S]: inflateReset2's entry to inflateReset's entry (its tail jump; the caller's ra and sp);
    - [ir14_w2S]: inflateReset's entry to its return (Z_OK);
    - [ii14_retS]: inflateReset's return (Z_OK) to inflateInit2_'s return (Z_OK).
    ASan's malloc never returns NULL (IA_Calls' [iinit2_specA] is success only), and inflateReset returns Z_OK on
    this state, so the NULL path (0x8e860) and the failed-reset path (0x8e824) are not walked.

    The state's light cells as GzI/GiEnd states them ([gi_stateG]) are a recast of [ia14_scal] at the reset's values
    and of [ia_tail14]: [ia14_post_recastS] / [ia14_tail_recastS] (proved here, image-free, as in the ASan proof). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout RT_iface D_defs Zlib_iface Z_dimgA ZA_kit Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzI Require Import GiReset2 GiEnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzIB Require Import IA_Kit.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(* ------------------------------------------------------------------------- *)
(* ------------------------------------------------------------------------- *)

Definition IA14_INFLATE_INIT2 : Z := 0x8e630.
(** zalloc's return (zcalloc jumps to malloc's trampoline, so malloc returns here) *)
Definition IA14_RA_ZALLOC : Z := 0x8e76c.
(** __asan_memset(state, 0, 7176)'s return *)
Definition IA14_RA_MEMSET : Z := 0x8e780.
(** inflateReset2 *)
Definition IA14_IRESET2 : Z := 0x8e304.
(** inflateReset2's return address (inflateReset returns there, through inflateReset2's tail jump) *)
Definition IA14_RA_IRESET : Z := 0x8e7e0.
(** inflateReset *)
Definition IA14_IRESET : Z := 0x8dbdc.
(** gz_look's version literal, "1.4" (.rodata 0x22e00: 31 2e 34 00) *)
Definition IA14_ZVERSION : Z := 0x22e00.

(* ------------------------------------------------------------------------- *)
(* Cells                                                                     *)
(* ------------------------------------------------------------------------- *)

(** The stream's 112 bytes as gz_look hands them over (zalloc / zfree / opaque NULL); after inflateInit2_'s first
    stores (msg NULL, zalloc / zfree := zcalloc / zcfree, opaque NULL); after strm->state := A. *)
Definition ia14_strm0 (ni ai ti no ao to : Z) (p1 p2 : list byte) (jmsg jstate : word) (jrest : list byte) : list cell :=
  zs_pub ni ai ti no ao to p1 p2 ++ [C8 jmsg; C8 jstate; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 jrest].
Definition ia14_strm1 (ni ai ti no ao to : Z) (p1 p2 : list byte) (jstate : word) (jrest : list byte) : list cell :=
  zs_pub ni ai ti no ao to p1 p2 ++ [C8 (wz 0); C8 jstate; C8 (wz ZA_ZCALLOC); C8 (wz ZA_ZCFREE); C8 (wz 0); CB 24 jrest].
Definition ia14_strm2 (ni ai ti no ao to : Z) (p1 p2 : list byte) (A : Z) (jrest : list byte) : list cell :=
  zs_pub ni ai ti no ao to p1 p2 ++ [C8 (wz 0); C8 (wz A); C8 (wz ZA_ZCALLOC); C8 (wz ZA_ZCFREE); C8 (wz 0); CB 24 jrest].

(** inflateInit2_'s 80-byte frame: the 10 registers it saves (s8 at 0 .. ra at 72), no padding word *)
Definition ia14_saved (s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(** 1.4's inflate state's 168 bytes of scalars, every field its own cell (the ASan code checks and stores each
    alone): strm at 0, then mode / last, wrap, reqwrap, havedict, flags, dmax, pad; check, total, head; reqbits,
    wbits, wsize, whave, wnext, pad; window, hold; bits, length, offset, extra; lencode, distcode; lenbits,
    distbits, ncode, nlen, ndist, have; next.  The fields inflateInit2_ / inflateReset2 / inflateReset write are
    parameters, every other one is 0 (the memset). *)
Definition ia14_scal (strm : word) (mode wrap reqwrap flags dmax reqbits wbits codes : Z) : list cell :=
  [C8 strm; C4 (wz mode); C4 (wz 0); C4 (wz wrap); C4 (wz reqwrap); C4 (wz 0); C4 (wz flags); C4 (wz dmax); C4 (wz 0);
   C8 (wz 0); C8 (wz 0); C8 (wz 0);
   C4 (wz reqbits); C4 (wz wbits); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0);
   C8 (wz 0); C8 (wz 0);
   C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0);
   C8 (wz codes); C8 (wz codes);
   C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0);
   C8 (wz codes)].

(** the state's last 16 bytes (sane, back, was, pad) *)
Definition ia_tail14 (vsane vback vwas : word) (padT : list byte) : list cell := [C4 vsane; C4 vback; C4 vwas; CB 4 padT].

(** The shadow address of [E] (a notation, so the walks' shadow-load tactics see their own pattern) *)
Local Notation shz E := (Z_to_bv 64 (Z.shiftr E 3 + SHB)).

Lemma ia14_scal_size : forall v mo w rw fl dm rb wb cd, Z.of_nat (cells_size (ia14_scal v mo w rw fl dm rb wb cd)) = 168.
Proof. intros. reflexivity. Qed.

(* ------------------------------------------------------------------------- *)
(* The walk statements                                                       *)
(* ------------------------------------------------------------------------- *)

Section Stmts.
Variable RT : rt_sig.

(** The frame of every segment: inflateInit2_ is called at [sp] (16-aligned), the stream [S] lies inside the live
    chunk [(Sg, ng)] (gzio's gz_state), and the stack's low end [lo] leaves room for the frames (inflateInit2_'s 80,
    then inflateReset2's 80 or inflateReset's 144). *)
Definition ia14_ctx (sp lo S Sg ng : Z) : Prop :=
  lo + 256 <= sp /\ 0x7fff7f800000 <= lo /\ sp + 16 <= 2^47
  /\ 0 < S /\ S mod 8 = 0 /\ (S + 112 <= 0x10000 \/ ZA_SEGTOP <= S) /\ S + 112 <= lo
  /\ Sg <= S /\ S + 112 <= Sg + ng.

(** The state block [A]: a live 7176-byte chunk apart from the stream. *)
Definition ia14_blk (lo S A : Z) : Prop :=
  0 < A /\ A mod 8 = 0 /\ A + 7176 <= lo /\ (S + 112 <= A \/ A + 7176 <= S).

(** (1) entry to malloc's entry: the version / stream_size / strm checks, msg := NULL, zalloc := zcalloc,
    opaque := NULL, zfree := zcfree; zalloc(opaque, 1, 7176) = zcalloc's jump to malloc with 7176. *)
Definition ii14_w1S : Prop :=
  forall (sp lo S Sg ng : Z) (gp tp : word) (ni ai ti no ao to : Z) (p1 p2 : list byte)
    (Σ : rts RT) (ra t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (jmsg jstate : word) (jrest : list byte) (vb : byte) F fc (m : mem),
  ia14_ctx sp lo S Sg ng ->
  stk bsegs m lo sp -> client_consts m -> mem_inv bsegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  In (Sg, ng) (rt_live RT Σ) ->
  ro_cells bsegs m (shad IA14_ZVERSION) [C1 vb] -> (bv_unsigned vb = 0 \/ 0 < bv_unsigned vb < 8) ->
  ro_cells bsegs m IA14_ZVERSION [C1 (Z_to_bv 8 49)] ->
  rw_cells bsegs m S (ia14_strm0 ni ai ti no ao to p1 p2 jmsg jstate jrest) ->
  evt bsegs (fun ms => exists (m1 : mem) (x4 x5 x6 x7 : word),
      ms = MS (mkR (wz IA14_RA_ZALLOC) (wz (sp - 80)) gp tp t0 t1 t2 (wz (S + 80)) (wz (S + 72))
                   (wz 7176) (wz 1) (wz 7176) (wz ZA_ZCALLOC) x4 x5 x6 x7
                   (wz 7176) s3 (wz 31) (wz SHB) (shz (S + 72)) (shz (S + 80)) (wz S) s9 s10 s11
                   t3 t4 t5 t6)
              F (wz e_malloc) fc None m1 (seg_rom bsegs)
      /\ munch [(sp - 80, sp); (S + 48, S + 88)] m m1 /\ wmono bsegs m m1 /\ mem_inv bsegs m1
      /\ stk bsegs m1 lo (sp - 80)
      /\ rw_cells bsegs m1 (sp - 80) (ia14_saved s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)
      /\ rw_cells bsegs m1 S (ia14_strm1 ni ai ti no ao to p1 p2 jstate jrest))
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz S) (wz 31) (wz IA14_ZVERSION) (wz 112) a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz IA14_INFLATE_INIT2) fc None m (seg_rom bsegs)).

(** (2) malloc's return with the block [A] (non-NULL) to __asan_memset(A, 0, 7176)'s entry: no store. *)
Definition ii14_w2S : Prop :=
  forall (sp lo S : Z) (gp tp : word) (A : Z)
    (x1 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  0 < A -> A + 7176 <= lo -> lo + 256 <= sp -> sp + 16 <= 2^47 -> 0 < S -> S + 112 <= lo ->
  evt bsegs (fun ms =>
      ms = MS (mkR (wz IA14_RA_MEMSET) (wz (sp - 80)) gp tp t0 t1 t2 (wz (S + 80)) (wz (S + 72))
                   (wz A) (wz 0) (wz 7176) a3 a4 a5 a6 a7
                   (wz 7176) (wz A) (wz 31) (wz SHB) (shz (S + 72)) (shz (S + 80)) (wz S) s9 s10 s11 t3 t4 t5 t6)
              F (wz e_asan_memset) fc None m (seg_rom bsegs))
    (MS (mkR x1 (wz (sp - 80)) gp tp t0 t1 t2 (wz (S + 80)) (wz (S + 72)) (wz A) a1 a2 a3 a4 a5 a6 a7
             (wz 7176) s3 (wz 31) (wz SHB) (shz (S + 72)) (shz (S + 80)) (wz S) s9 s10 s11 t3 t4 t5 t6)
        F (wz IA14_RA_ZALLOC) fc None m (seg_rom bsegs)).

(** (3) memset's return to inflateReset2's entry: strm->state := A, state->strm := strm, mode := HEAD; the call of
    inflateReset2(strm, 31). *)
Definition ii14_w3S : Prop :=
  forall (sp lo S Sg ng A : Z) (gp tp : word) (ni ai ti no ao to : Z) (p1 p2 : list byte)
    (Σ : rts RT) (x1 t0 t1 t2 x11 x12 x13 x14 x15 x16 x17 s9 s10 s11 t3 t4 t5 t6 : word)
    (jstate v0 : word) (jrest : list byte) F fc (m : mem),
  ia14_ctx sp lo S Sg ng -> ia14_blk lo S A ->
  mem_inv bsegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  In (Sg, ng) (rt_live RT Σ) -> In (A, 7176) (rt_live RT Σ) ->
  rw_cells bsegs m S (ia14_strm1 ni ai ti no ao to p1 p2 jstate jrest) ->
  rw_cells bsegs m A (ia14_scal v0 0 0 0 0 0 0 0 0) ->
  evt bsegs (fun ms => exists (m1 : mem) (y14 y15 y16 y17 : word),
      ms = MS (mkR (wz IA14_RA_IRESET) (wz (sp - 80)) gp tp t0 t1 t2 (wz (S + 80)) (wz (S + 72))
                   (wz S) (wz 31) (wz (A + 8)) (wz 16180) y14 y15 y16 y17
                   (wz (S + 56)) (wz A) (wz 31) (wz SHB) (shz (S + 72)) (shz (S + 80)) (shz (S + 56)) s9 s10 s11
                   t3 t4 t5 t6)
              F (wz IA14_IRESET2) fc None m1 (seg_rom bsegs)
      /\ munch [(S + 56, S + 64); (A, A + 168)] m m1 /\ wmono bsegs m m1 /\ mem_inv bsegs m1
      /\ rw_cells bsegs m1 S (ia14_strm2 ni ai ti no ao to p1 p2 A jrest)
      /\ rw_cells bsegs m1 A (ia14_scal (wz S) 16180 0 0 0 0 0 0 0))
    (MS (mkR x1 (wz (sp - 80)) gp tp t0 t1 t2 (wz (S + 80)) (wz (S + 72)) (wz A) x11 x12 x13 x14 x15 x16 x17
             (wz 7176) (wz A) (wz 31) (wz SHB) (shz (S + 72)) (shz (S + 80)) (wz S) s9 s10 s11 t3 t4 t5 t6)
        F (wz IA14_RA_MEMSET) fc None m (seg_rom bsegs)).

(** (4) inflateReset2's entry ([spr] its sp) to inflateReset's entry, its tail jump: the state checks, windowBits 31
    (wrap 6, windowBits 15), no window (NULL), wrap := reqwrap := 6, wbits := reqbits := 15; the frame popped, the
    caller's ra / sp / saved registers back, a1 = 15. *)
Definition ir14_w1S : Prop :=
  forall (spr lo S Sg ng A : Z) (gp tp : word) (ni ai ti no ao to : Z) (p1 p2 : list byte) (jrest : list byte)
    (Σ : rts RT) (ra t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem),
  lo + 80 <= spr -> 0x7fff7f800000 <= lo -> spr + 16 <= 2^47 ->
  0 < S -> S mod 8 = 0 -> (S + 112 <= 0x10000 \/ ZA_SEGTOP <= S) -> S + 112 <= lo -> Sg <= S -> S + 112 <= Sg + ng ->
  ia14_blk lo S A ->
  stk bsegs m lo spr -> client_consts m -> mem_inv bsegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  In (Sg, ng) (rt_live RT Σ) -> In (A, 7176) (rt_live RT Σ) ->
  rw_cells bsegs m S (ia14_strm2 ni ai ti no ao to p1 p2 A jrest) ->
  rw_cells bsegs m A (ia14_scal (wz S) 16180 0 0 0 0 0 0 0) ->
  evt bsegs (fun ms => exists (m1 : mem) (y12 y13 y14 y15 y16 y17 : word),
      ms = MS (mkR ra (wz spr) gp tp t0 t1 t2 s0 s1 (wz S) (wz 15) y12 y13 y14 y15 y16 y17
                   s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (wz IA14_IRESET) fc None m1 (seg_rom bsegs)
      /\ munch [(spr - 80, spr); (A + 16, A + 24); (A + 64, A + 72)] m m1 /\ wmono bsegs m m1 /\ mem_inv bsegs m1
      /\ stk bsegs m1 lo spr
      /\ rw_cells bsegs m1 S (ia14_strm2 ni ai ti no ao to p1 p2 A jrest)
      /\ rw_cells bsegs m1 A (ia14_scal (wz S) 16180 6 6 0 0 15 15 0))
    (MS (mkR ra (wz spr) gp tp t0 t1 t2 s0 s1 (wz S) (wz 31) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz IA14_IRESET2) fc None m (seg_rom bsegs)).

(** (5) inflateReset's entry ([spr] its sp) to its return: the state checks twice, no window free (wbits =
    reqbits), wrap := reqwrap, wsize / whave / wnext := 0, total := 0, total_out := 0, total_in := 0, msg := NULL,
    data_type := 0, adler := wrap & 1 = 0, mode HEAD, last 0, havedict 0, flags -1, dmax 32768, head NULL, hold 0,
    bits 0, next / distcode / lencode := A + 1384, sane 1, back -1; Z_OK, the caller's registers restored.  The
    stream's private part after it is GiEnd's [gi_privG] (data_type's 8-byte word and the 8 reserved bytes some
    bytes [jdt] / [jrs]). *)
Definition ir14_w2S : Prop :=
  forall (spr lo S Sg ng A : Z) (gp tp : word) (ni ai ti no ao to : Z) (p1 p2 jrest : list byte)
    (Σ : rts RT) (ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (vsane vback vwas : word) (padT : list byte) F fc (m : mem),
  lo + 144 <= spr -> 0x7fff7f800000 <= lo -> spr + 16 <= 2^47 ->
  0 < S -> S mod 8 = 0 -> (S + 112 <= 0x10000 \/ ZA_SEGTOP <= S) -> S + 112 <= lo -> Sg <= S -> S + 112 <= Sg + ng ->
  ia14_blk lo S A ->
  stk bsegs m lo spr -> client_consts m -> mem_inv bsegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  In (Sg, ng) (rt_live RT Σ) -> In (A, 7176) (rt_live RT Σ) ->
  rw_cells bsegs m S (ia14_strm2 ni ai ti no ao to p1 p2 A jrest) ->
  rw_cells bsegs m A (ia14_scal (wz S) 16180 6 6 0 0 15 15 0) ->
  rw_cells bsegs m (A + 7160) (ia_tail14 vsane vback vwas padT) ->
  evt bsegs (fun ms => exists m' : mem,
      ia_ret_fc ra (wz spr) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz 0) fc m' ms
      /\ munch [(spr - 144, spr); (S, S + 112); (A, A + 168); (A + 7160, A + 7168)] m m' /\ wmono bsegs m m'
      /\ mem_inv bsegs m' /\ stk bsegs m' lo spr
      /\ (exists jdt jrs : list byte,
            rw_cells bsegs m' S (zs_pub ni ai 0 no ao 0 p1 p2 ++ gi_privG ZA_ZCALLOC ZA_ZCFREE A jdt jrs))
      /\ rw_cells bsegs m' A (ia14_scal (wz S) 16180 6 6 (-1) 32768 15 15 (A + 1384))
      /\ rw_cells bsegs m' (A + 7160) (ia_tail14 (wz 1) (wz (-1)) vwas padT))
    (MS (mkR ra (wz spr) gp tp t0 t1 t2 s0 s1 (wz S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz IA14_IRESET) fc None m (seg_rom bsegs)).

(** (6) inflateReset's return (Z_OK) to inflateInit2_'s return: Z_OK, the caller's registers restored (s9 .. s11
    were never saved: every callee kept them). *)
Definition ii14_retS : Prop :=
  forall (sp lo : Z) (gp tp : word)
    (x1 t0 t1 t2 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6 : word)
    (c8 c7 c6 c5 c4 c3 c2 c1 c0 cra : word) F fc (m : mem),
  lo + 80 <= sp -> 0x7fff7f800000 <= lo -> sp + 16 <= 2^47 ->
  mem_inv bsegs m -> stk bsegs m lo (sp - 80) ->
  rw_cells bsegs m (sp - 80) (ia14_saved c8 c7 c6 c5 c4 c3 c2 c1 c0 cra) ->
  evt bsegs (fun ms => ia_ret_fc cra (wz sp) gp tp c0 c1 c2 c3 c4 c5 c6 c7 c8 x25 x26 x27 (wz 0) fc m ms
                       /\ stk bsegs m lo sp)
    (MS (mkR x1 (wz (sp - 80)) gp tp t0 t1 t2 x8 x9 (wz 0) x11 x12 x13 x14 x15 x16 x17
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
        F (ret_pc (wz IA14_RA_IRESET)) fc None m (seg_rom bsegs)).

End Stmts.

(** The recasts to GiEnd's light cells: the scalars after the reset are GiReset2's [ireset_post31] with every
    unknown 0, and the tail is [gi_stateG]'s (image-free: the ASan text). *)
Definition ia14_post_recastS : Prop :=
  forall segs (m : mem) S A, rw_cells segs m A (ia14_scal (wz S) 16180 6 6 (-1) 32768 15 15 (A + 1384)) ->
  rw_cells segs m A (ireset_post31 S A (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0)).
Definition ia14_tail_recastS : Prop :=
  forall segs (m : mem) A vwas padT, rw_cells segs m (A + 7160) (ia_tail14 (wz 1) (wz (-1)) vwas padT) ->
  rw_cells segs m (A + 7160) [C8 (wz 18446744069414584321); C4 vwas; CB 4 padT].

Lemma ia14_cells_recast : forall segs (m : mem) A cs cs', rw_cells segs m A cs -> cells_wf cs' ->
  cells_bytes cs' = cells_bytes cs -> rw_cells segs m A cs'.
Proof.
  intros segs m A cs cs' [[W B] R] W' E. split; [split; [exact W'| rewrite E; exact B]|].
  rewrite <- (cells_bytes_length cs' W'), E, (cells_bytes_length cs W). exact R.
Qed.

Local Ltac ia14_bytes_eq := vm_compute; repeat (first [ reflexivity | apply (f_equal2 (@cons _)) ]); apply bv_eq; reflexivity.
Lemma ia14_le8_mode : le8 (wz 16180) = le4 (wz 16180) ++ le4 (wz 0). Proof. ia14_bytes_eq. Qed.
Lemma ia14_le8_flags : le8 (wz 18446744069414584320) = le4 (wz 0) ++ le4 (wz (-1)). Proof. ia14_bytes_eq. Qed.
Lemma ia14_le8_zero : le8 (wz 0) = le4 (wz 0) ++ le4 (wz 0). Proof. ia14_bytes_eq. Qed.
Lemma ia14_le8_sane : le8 (wz 18446744069414584321) = le4 (wz 1) ++ le4 (wz (-1)). Proof. ia14_bytes_eq. Qed.

Lemma ia14_post_recast : ia14_post_recastS.
Proof.
  intros segs m S A H. eapply ia14_cells_recast; [exact H| |].
  - unfold ireset_post31. cbn [cells_wf cell_wf]. repeat split.
  - unfold ireset_post31, ia14_scal. cbn [cells_bytes cbytes].
    rewrite ia14_le8_mode, ia14_le8_flags, ia14_le8_zero. rewrite <- !app_assoc. reflexivity.
Qed.

Lemma ia14_tail_recast : ia14_tail_recastS.
Proof.
  intros segs m A vwas padT H. pose proof H as [[W _] _]. unfold ia_tail14 in W. cbn [cells_wf cell_wf] in W.
  eapply ia14_cells_recast; [exact H| cbn [cells_wf cell_wf]; tauto|].
  unfold ia_tail14. cbn [cells_bytes cbytes]. rewrite ia14_le8_sane. rewrite <- !app_assoc. reflexivity.
Qed.
