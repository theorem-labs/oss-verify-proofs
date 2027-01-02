(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_defs Zlib_iface Z_dimgA ZA_kit Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzI Require Import GiReset2 GiEnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzIA Require Import IA_Kit.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(* ------------------------------------------------------------------------- *)
(* Addresses (1.4 ASan image)                                                *)
(* ------------------------------------------------------------------------- *)

Definition IA14_INFLATE_INIT2 : Z := 0xa67a4.
(** zalloc's return (zcalloc jumps to malloc's trampoline, so malloc returns here) *)
Definition IA14_RA_ZALLOC : Z := 0xa68e0.
(** __asan_memset(state + 8, 0, 7168)'s return *)
Definition IA14_RA_MEMSET : Z := 0xa6900.
(** inflateReset's return *)
Definition IA14_RA_IRESET : Z := 0xa6a24.
Definition IA14_IRESET : Z := 0xa60d0.
(** inflateReset's __asan_memset(strm + 40, 0, 16)'s return *)
Definition IA14_IRESET_RA_MEMSET : Z := 0xa63c4.
(** gz_look's version literal, "1.4" (.rodata 0x23f40: 31 2e 34 00) *)
Definition IA14_ZVERSION : Z := 0x23f40.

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
(** inflateReset's stream at its memset call: total_in 0, data_type 0 (4 bytes at 88); the 20 bytes after it (pad,
    adler, reserved) as they were *)
Definition ir14_strm3 (ni ai no ao to : Z) (p1 p2 : list byte) (A : Z) (j20 : list byte) : list cell :=
  zs_pub ni ai 0 no ao to p1 p2 ++ [C8 (wz 0); C8 (wz A); C8 (wz ZA_ZCALLOC); C8 (wz ZA_ZCFREE); C8 (wz 0);
                                    C4 (wz 0); CB 20 j20].
(** ... and at its return: total_out 0, msg NULL, adler 0; from offset 48 on, GiEnd's [gi_privG] (data_type's
    8-byte word is [le4 0] and the 4 pad bytes) *)
Definition ir14_strm4 (ni ai no ao : Z) (p1 p2 : list byte) (A : Z) (j20 : list byte) : list cell :=
  zs_pub ni ai 0 no ao 0 p1 p2 ++ gi_privG ZA_ZCALLOC ZA_ZCFREE A (le4 (wz 0) ++ firstn 4 j20) (skipn 12 j20).

(** inflateInit2_'s 112-byte frame: 8 bytes it does not write, then the 13 registers it saves (s11 at 8 .. ra at
    104) *)
Definition ia14_saved (j : list byte) (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  [CB 8 j; C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].
(** inflateReset's 144-byte frame: 40 bytes it does not write on this path (the window path spills there), then
    the 13 registers it saves (s11 at 40 .. ra at 136) *)
Definition ir14_saved (j : list byte) (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  [CB 40 j; C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(** 1.4's inflate state's 168 bytes of scalars, every field its own cell (the ASan code checks and stores each
    alone): strm at 0, then mode / last, wrap, reqwrap, havedict, flags, dmax, pad; check, total, head; reqbits,
    wbits, wsize, whave, wnext, pad; window, hold; bits, length, offset, extra; lencode, distcode; lenbits,
    distbits, ncode, nlen, ndist, have; next.  The fields inflateInit2_ / inflateReset write are parameters, every
    other one is 0 (the memset). *)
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
    chunk [(Sg, ng)] (gzio's gz_state), and the stack's low end [lo] leaves room for both frames. *)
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
  stk asegs m lo sp -> client_consts m -> mem_inv asegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  In (Sg, ng) (rt_live RT Σ) ->
  ro_cells asegs m (shad IA14_ZVERSION) [C1 vb] -> (bv_unsigned vb = 0 \/ 0 < bv_unsigned vb < 8) ->
  ro_cells asegs m IA14_ZVERSION [C1 (Z_to_bv 8 49)] ->
  rw_cells asegs m S (ia14_strm0 ni ai ti no ao to p1 p2 jmsg jstate jrest) ->
  evt asegs (fun ms => exists (m1 : mem) (j : list byte) (x4 x5 x6 x7 : word),
      ms = MS (mkR (wz IA14_RA_ZALLOC) (wz (sp - 112)) gp tp t0 t1 t2 (wz (S + 80)) (wz (S + 72))
                   (wz 7176) (wz 1) (wz 7176) (wz ZA_ZCALLOC) x4 x5 x6 x7
                   s2 (wz S) (wz (S + 64)) s5 (wz SHB) (shz (S + 72)) (shz (S + 80)) s9 (shz (S + 64)) (wz 31)
                   t3 t4 t5 t6)
              F (wz e_malloc) fc None m1 (seg_rom asegs)
      /\ munch [(sp - 112, sp); (S + 48, S + 88)] m m1 /\ wmono asegs m m1 /\ mem_inv asegs m1
      /\ stk asegs m1 lo (sp - 112)
      /\ rw_cells asegs m1 (sp - 112) (ia14_saved j s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)
      /\ rw_cells asegs m1 S (ia14_strm1 ni ai ti no ao to p1 p2 jstate jrest))
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz S) (wz 31) (wz IA14_ZVERSION) (wz 112) a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz IA14_INFLATE_INIT2) fc None m (seg_rom asegs)).

(** (2) malloc's return with the block [A] (non-NULL) to __asan_memset(A + 8, 0, 7168)'s entry: no store. *)
Definition ii14_w2S : Prop :=
  forall (sp lo S : Z) (gp tp : word) (A : Z)
    (x1 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s5 s9 t3 t4 t5 t6 : word) F fc (m : mem),
  0 < A -> A + 7176 <= lo -> lo + 256 <= sp -> sp + 16 <= 2^47 -> 0 < S -> S + 112 <= lo ->
  evt asegs (fun ms => exists x3 x4 x5 x6 x7 : word,
      ms = MS (mkR (wz IA14_RA_MEMSET) (wz (sp - 112)) gp tp t0 t1 t2 (wz (S + 80)) (wz (S + 72))
                   (wz (A + 8)) (wz 0) (wz 7168) x3 x4 x5 x6 x7
                   (wz A) (wz S) (wz (S + 64)) (wz (A + 8)) (wz SHB) (shz (S + 72)) (shz (S + 80)) s9 (shz (S + 64))
                   (wz 31) t3 t4 t5 t6)
              F (wz e_asan_memset) fc None m (seg_rom asegs))
    (MS (mkR x1 (wz (sp - 112)) gp tp t0 t1 t2 (wz (S + 80)) (wz (S + 72)) (wz A) a1 a2 a3 a4 a5 a6 a7
             s2 (wz S) (wz (S + 64)) s5 (wz SHB) (shz (S + 72)) (shz (S + 80)) s9 (shz (S + 64)) (wz 31)
             t3 t4 t5 t6)
        F (wz IA14_RA_ZALLOC) fc None m (seg_rom asegs)).

(** (3) memset's return to inflateReset's entry: strm->state := A, state->strm := strm, mode := HEAD, the
    windowBits arms (31: wrap = reqwrap = 6, wbits = reqbits = 15), the call of inflateReset(strm). *)
Definition ii14_w3S : Prop :=
  forall (sp lo S Sg ng A : Z) (gp tp : word) (ni ai ti no ao to : Z) (p1 p2 : list byte)
    (Σ : rts RT) (x1 t0 t1 t2 x10 x11 x12 x13 x14 x15 x16 s9 t3 t4 t5 t6 : word)
    (jstate v0 : word) (jrest : list byte) F fc (m : mem),
  ia14_ctx sp lo S Sg ng -> ia14_blk lo S A ->
  mem_inv asegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  In (Sg, ng) (rt_live RT Σ) -> In (A, 7176) (rt_live RT Σ) ->
  rw_cells asegs m S (ia14_strm1 ni ai ti no ao to p1 p2 jstate jrest) ->
  rw_cells asegs m A (ia14_scal v0 0 0 0 0 0 0 0 0) ->
  evt asegs (fun ms => exists (m1 : mem) (y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 : word),
      ms = MS (mkR (wz IA14_RA_IRESET) (wz (sp - 112)) gp tp y1 y2 y3 (wz (S + 80)) (wz (S + 72))
                   (wz S) y4 y5 y6 y7 y8 y9 y10
                   (wz A) (wz (S + 56)) (wz (-2)) (wz (A + 8)) (wz SHB) (shz (S + 72)) (shz (S + 80)) (shz (S + 56))
                   (shz (S + 64)) (wz 31) y11 y12 y13 y14)
              F (wz IA14_IRESET) fc None m1 (seg_rom asegs)
      /\ munch [(S + 56, S + 64); (A, A + 168)] m m1 /\ wmono asegs m m1 /\ mem_inv asegs m1
      /\ rw_cells asegs m1 S (ia14_strm2 ni ai ti no ao to p1 p2 A jrest)
      /\ rw_cells asegs m1 A (ia14_scal (wz S) 16180 6 6 0 0 15 15 0))
    (MS (mkR x1 (wz (sp - 112)) gp tp t0 t1 t2 (wz (S + 80)) (wz (S + 72)) (wz (A + 8)) x10 x11 x12 x13 x14 x15 x16
             (wz A) (wz S) (wz (S + 64)) (wz (A + 8)) (wz SHB) (shz (S + 72)) (shz (S + 80)) s9 (shz (S + 64))
             (wz 31) t3 t4 t5 t6)
        F (wz IA14_RA_MEMSET) fc None m (seg_rom asegs)).

(** (4) inflateReset's entry ([spr] its sp) to its __asan_memset(strm + 40, 0, 16)'s entry: the state checks
    twice, no window free (wbits = reqbits), wrap := reqwrap, wsize / whave / wnext := 0, total := 0,
    total_in := 0, data_type := 0. *)
Definition ir14_w1S : Prop :=
  forall (spr lo S Sg ng A : Z) (gp tp : word) (ni ai ti no ao to : Z) (p1 p2 : list byte) (jrest : list byte)
    (Σ : rts RT) (ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem),
  lo + 144 <= spr -> 0x7fff7f800000 <= lo -> spr + 16 <= 2^47 ->
  0 < S -> S mod 8 = 0 -> (S + 112 <= 0x10000 \/ ZA_SEGTOP <= S) -> S + 112 <= lo -> Sg <= S -> S + 112 <= Sg + ng ->
  ia14_blk lo S A ->
  stk asegs m lo spr -> client_consts m -> mem_inv asegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  In (Sg, ng) (rt_live RT Σ) -> In (A, 7176) (rt_live RT Σ) ->
  rw_cells asegs m S (ia14_strm2 ni ai ti no ao to p1 p2 A jrest) ->
  rw_cells asegs m A (ia14_scal (wz S) 16180 6 6 0 0 15 15 0) ->
  evt asegs (fun ms => exists (m1 : mem) (j : list byte) (j20 : list byte) (y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 : word),
      ms = MS (mkR (wz IA14_IRESET_RA_MEMSET) (wz (spr - 144)) gp tp y1 y2 y3 (wz A) (wz (A + 8))
                   (wz (S + 40)) (wz 0) (wz 16) y4 y5 y6 y7 y8
                   (wz (A + 16)) (shz (A + 8)) (wz S) s5 (wz SHB) (shz (S + 64)) (shz (S + 72)) (shz (S + 56))
                   (shz (A + 68)) (wz A) y9 y10 y11 y12)
              F (wz e_asan_memset) fc None m1 (seg_rom asegs)
      /\ munch [(spr - 144, spr); (S, S + 112); (A, A + 168)] m m1 /\ wmono asegs m m1 /\ mem_inv asegs m1
      /\ stk asegs m1 lo (spr - 144)
      /\ rw_cells asegs m1 (spr - 144) (ir14_saved j s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)
      /\ rw_cells asegs m1 S (ir14_strm3 ni ai no ao to p1 p2 A j20)
      /\ rw_cells asegs m1 A (ia14_scal (wz S) 16180 6 6 0 0 15 15 0))
    (MS (mkR ra (wz spr) gp tp t0 t1 t2 s0 s1 (wz S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz IA14_IRESET) fc None m (seg_rom asegs)).

(** (5) that memset's return to inflateReset's return: adler := wrap & 1 = 0, mode HEAD, last 0, havedict 0,
    flags -1, dmax 32768, head NULL, hold 0, bits 0, next / distcode / lencode := A + 1384, sane 1, back -1;
    Z_OK, the caller's registers restored. *)
Definition ir14_w2S : Prop :=
  forall (spr lo S Sg ng A : Z) (gp tp : word) (ni ai no ao : Z) (p1 p2 j20 : list byte)
    (Σ : rts RT) (x1 t0 t1 t2 x10 x11 x12 x13 x14 x15 x16 x17 s5 t3 t4 t5 t6 : word)
    (j : list byte) (c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra : word) (vsane vback vwas : word) (padT : list byte)
    F fc (m : mem),
  lo + 144 <= spr -> 0x7fff7f800000 <= lo -> spr + 16 <= 2^47 ->
  0 < S -> S mod 8 = 0 -> (S + 112 <= 0x10000 \/ ZA_SEGTOP <= S) -> S + 112 <= lo -> Sg <= S -> S + 112 <= Sg + ng ->
  ia14_blk lo S A ->
  mem_inv asegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  In (Sg, ng) (rt_live RT Σ) -> In (A, 7176) (rt_live RT Σ) ->
  stk asegs m lo (spr - 144) -> rw_cells asegs m (spr - 144) (ir14_saved j c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra) ->
  rw_cells asegs m S (ir14_strm3 ni ai no ao 0 p1 p2 A j20) ->
  rw_cells asegs m A (ia14_scal (wz S) 16180 6 6 0 0 15 15 0) ->
  rw_cells asegs m (A + 7160) (ia_tail14 vsane vback vwas padT) ->
  evt asegs (fun ms => exists m' : mem,
      ia_ret_fc cra (wz spr) gp tp c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 (wz 0) fc m' ms
      /\ munch [(spr - 144, spr); (S, S + 112); (A, A + 168); (A + 7160, A + 7168)] m m' /\ wmono asegs m m'
      /\ mem_inv asegs m' /\ stk asegs m' lo spr
      /\ rw_cells asegs m' S (ir14_strm4 ni ai no ao p1 p2 A j20)
      /\ rw_cells asegs m' A (ia14_scal (wz S) 16180 6 6 (-1) 32768 15 15 (A + 1384))
      /\ rw_cells asegs m' (A + 7160) (ia_tail14 (wz 1) (wz (-1)) vwas padT))
    (MS (mkR x1 (wz (spr - 144)) gp tp t0 t1 t2 (wz A) (wz (A + 8)) x10 x11 x12 x13 x14 x15 x16 x17
             (wz (A + 16)) (shz (A + 8)) (wz S) s5 (wz SHB) (shz (S + 64)) (shz (S + 72)) (shz (S + 56))
             (shz (A + 68)) (wz A) t3 t4 t5 t6)
        F (wz IA14_IRESET_RA_MEMSET) fc None m (seg_rom asegs)).

(** (6) inflateReset's return (Z_OK) to inflateInit2_'s return: Z_OK, the caller's registers restored. *)
Definition ii14_retS : Prop :=
  forall (sp lo : Z) (gp tp : word)
    (x1 t0 t1 t2 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6 : word)
    (j : list byte) (c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra : word) F fc (m : mem),
  lo + 112 <= sp -> 0x7fff7f800000 <= lo -> sp + 16 <= 2^47 ->
  mem_inv asegs m -> stk asegs m lo (sp - 112) ->
  rw_cells asegs m (sp - 112) (ia14_saved j c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra) ->
  evt asegs (fun ms => ia_ret_fc cra (wz sp) gp tp c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 (wz 0) fc m ms
                       /\ stk asegs m lo sp)
    (MS (mkR x1 (wz (sp - 112)) gp tp t0 t1 t2 x8 x9 (wz 0) x11 x12 x13 x14 x15 x16 x17
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
        F (ret_pc (wz IA14_RA_IRESET)) fc None m (seg_rom asegs)).

End Stmts.

(** The recasts to GiEnd's light cells: the scalars after the reset are GiReset2's [ireset_post31] with every
    unknown 0, and the tail is [gi_stateG]'s.  Proved here at 1.4's
    cells. *)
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
