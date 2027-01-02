(*                          (            ,        row 33): r2 port of         D17b/DUA/Zi/A_icStmt.v. Relabelled by symbol + offset
   (          's               over r2 AddrA;                    ,               ;     decimal image bounds by
                    ; dsl.c strings by           's              where used), the five unlinked inflate entry points
   dropped as       's ZiStmtDP (marked in place), and repathed (                 ). Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_icStmt. *)
(*        (                ),            (G2, the ASan ORIGINAL image;             's order of       , item 3):
   Orig/DUA/Zi/A_icStmt.v: THE STATEMENT PIECES OF zlib 1.4's inflateCopy AS THE ORIGINAL IMAGE COMPILES IT, WITHOUT
   PATCH 02 (inflateCopy = AddrA.f_inflateCopy = [a1115], 1176 bytes, 294 instructions;                         
   l.122882-      ; my listing copy with offsets:                                              ).
   RESTATED WHOLE from that listing after the patched DUA/Zi/A_icStmt.v (pc-inflate /             's 1.4 edition, the
   patched inflateCopy = [a1115]): the same ten pieces, cut at the same calls (the two zallocs and the zfree through the
   hooks, the memset and the three memcpy calls through mmap-port's __asan_memset / __asan_memcpy), the same names, the
   same geometry / footprint / block definitions. WHAT DIFFERS FROM THE PATCHED TEXT, ALL OF IT:
   (1) THE REGISTERS. The original keeps DEST in s7 (the patched image kept it in the frame's slot 0(sp)) and the
       RESULT CODE in a2 (the patched: s1). Across the calls: s0 = copy, s1 = S (the source's state), s2 = 7176 then
       S + 88, s3 = pv + 72, s4 = pv + 64 then the new window (0: none), s5 = pv + 80, s6 = SHB, s7 = dest, s8 = pv,
       s9 = the shadow of pv + 72, s10 = the shadow of pv + 64 then of S + 88, s11 = the shadow of pv + 80.
   (2) THE FRAME's SLOT 0(sp) IS NEVER WRITTEN: the frame is carried as aicA_frame sp m (CB 8 j0) .. for whatever
       eight bytes j0 the stack held (the patched: C8 (wz pd)); the pieces that do not return (zaC, ms, zw0, zwW,
       mc1) do not take the frame at all.
   (3) Z_OK IS NOT A CONSTANT IN THE CODE: on both success paths the epilogue's `mv a0,a2` returns the SHADOW BYTE
       of copy + 88 that the last check has just read as zero (+0x3a8 .. +0x3ac); the statement says 0.
   (4) NO PATCH 02: THE ORIGINAL TESTS lencode ONLY (+0x2b8 .. +0x2d4: S + 1384 <= lencode <= S + 7156) AND UNDER
       THAT ONE TEST REBASES BOTH lencode (+0x2ec .. +0x2f4) AND distcode (+0x320 .. +0x32c); the patched image tests
       each of the two for itself. So aicA_mc2's second cell is [rebase_dcA S C lc dc] here (distcode moved iff
       LENCODE lies in the source's codes[]), not the patched [rebaseA S C dc]. The two agree exactly when lencode
       and distcode are both inside the source's codes[] or both outside (the walk text's rebase_dcA_same); that
       both-or-neither fact is the model's to carry for the original (zlib 1.4 sets both at once: inflateReset,
       fixedtables, inflate.c l.820) and is NOT stated here.
   (5) THE OFFSETS: the seven return addresses below.
   Every load and store is shadow-checked; the frame is 112 bytes. Addresses through AddrA only. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA.
Local Notation AM_STK := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK.
Local Notation wz z := (Z_to_bv 64 z).

Definition A_IC : Z := AddrA.f_inflateCopy.
Definition A_IC_RA_ZA : Z := AddrA.f_inflateCopy + 0x134.            (** the ra of zalloc(opaque, 1, 7176); l.122958 *)
Definition A_IC_RA_MS : Z := AddrA.f_inflateCopy + 0x14c.            (** the ra of memset(copy, 0, 7176); l.122964 *)
Definition A_IC_RA_ZW : Z := AddrA.f_inflateCopy + 0x1b0.            (** the ra of zalloc(opaque, 1 << wbits, 1); l.122989 *)
Definition A_IC_RA_ZF : Z := AddrA.f_inflateCopy + 0x1e0.            (** the ra of zfree(opaque, copy); l.123001 *)
Definition A_IC_RA_M1 : Z := AddrA.f_inflateCopy + 0x278.            (** the ra of memcpy(dest, source, 112); l.123039 *)
Definition A_IC_RA_M2 : Z := AddrA.f_inflateCopy + 0x28c.            (** the ra of memcpy(copy, state, 7176); l.123044 *)
Definition A_IC_RA_M3 : Z := AddrA.f_inflateCopy + 0x398.            (** the ra of memcpy(window', window, whave); l.123111 *)
Definition A_MEMCPY : Z := AddrA.f___asan_memcpy.
Definition A_MEMSET : Z := AddrA.f___asan_memset.

(** a code pointer of the source state S, moved into the copy C when it lies in S's codes[] (1384 .. 1384 + 4 * 1443),
    kept otherwise: what the ORIGINAL does with lencode (l.123056-      ) *)
Definition rebaseA (S C p : Z) : Z := if (S + 1384 <=? p) && (p <=? S + 7156) then C + 1384 + (p - (S + 1384)) else p.

(** what the ORIGINAL does with distcode [dc]: moved by the same distance when LENCODE [lc] lies in S's codes[]
    (the one test, l.123059 / l.123063; the store l.123082-      ), kept otherwise. NO TEST OF dc ITSELF. *)
Definition rebase_dcA (S C lc dc : Z) : Z :=
  if (S + 1384 <=? lc) && (lc <=? S + 7156) then C + 1384 + (dc - (S + 1384)) else dc.

(** the frame at sp - 112: the slot (never written by the original), then s11 .. s0 and ra *)
Definition aicA_frame (sp : Z) (m : mem) (c0 : cell) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : Prop :=
  rw_cells psegs m (sp - 112)
    [c0; C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].

(** where things lie: the frame and __asan_memcpy's stack window below it, on the thread stack in HighMem; the source
    and destination z_streams (application memory) apart from them and from each other *)
Definition aicA_geo (sp lo pv pd : Z) : Prop :=
  lo + 112 + AM_STK <= sp /\ sp mod 16 = 0 /\ sp <= 2 ^ 47 /\ HIGHMEM_LO <= sp - 112 - AM_STK
  /\ 0 < pv /\ pv mod 8 = 0 /\ amem_rng pv 112 /\ (pv + 112 <= lo \/ sp <= pv) /\ AddrA.img_hi <= pv
  /\ 0 < pd /\ pd mod 8 = 0 /\ amem_rng pd 112 /\ (pd + 112 <= lo \/ sp <= pd) /\ AddrA.img_hi <= pd
  /\ (pd + 112 <= pv \/ pv + 112 <= pd) /\ AddrA.img_hi <= lo.

(** the footprint every piece runs in: the image, the frame with memcpy's stack window, both z_streams and their
    shadow *)
Definition aicA_fp (RNG : footprint) (sp pv pd : Z) : Prop :=
  rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) /\ rng RNG (sp - 112 - AM_STK) (112 + AM_STK)
  /\ rng RNG pv 112 /\ rng RNG (shadow_of pv) 14 /\ rng RNG pd 112 /\ rng RNG (shadow_of pd) 14.

(** a 7176-byte state block B (the source's state, or the copy): placement, apart from the z_streams, footprint *)
Definition aicA_blk (RNG : footprint) (lo pv pd B : Z) : Prop :=
  0 < B /\ B mod 8 = 0 /\ amem_rng B 7176 /\ AddrA.img_hi <= B /\ B + 7176 <= lo
  /\ (pv + 112 <= B \/ B + 7176 <= pv) /\ (pd + 112 <= B \/ B + 7176 <= pd)
  /\ rng RNG B 7176 /\ rng RNG (shadow_of B) 897.

Section Stmts.
Context {rc : runConstT}.

(** [aicA_enter]: the prologue, dest <> NULL, inflateStateCheck(source): at zalloc's entry with a0 = opaque, a1 = 1,
    a2 = 7176, a4 = zalloc, ra = A_IC_RA_ZA; s1 = S, s2 = 7176, s3 / s4 / s5 = pv + 72 / 64 / 80, s6 = SHB,
    s7 = dest, s8 = pv, s9 / s10 / s11 the shadow of pv + 72 / 64 / 80 (l.122882-      ). The frame's slot keeps
    the stack's old eight bytes j0. *)
Definition aicA_enter : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd S : Z) (Q : machine_state -> Prop) (m : mem)
         (zah zfh opq mode : Z)
         (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    aicA_geo sp lo pv pd -> aicA_fp RNG sp pv pd -> aicA_blk RNG lo pv pd S ->
    stk psegs m lo sp -> mem_inv psegs m -> rt_cellsA m ->
    rw_cells psegs m (pv + 56) [C8 (wz S); C8 (wz zah); C8 (wz zfh); C8 (wz opq)] -> shz0 psegs m pv 112 ->
    rw_cells psegs m S [C8 (wz pv); C4 (wz mode)] -> shz0 psegs m S 7176 ->
    0 < zah < 2 ^ 64 -> zah mod 2 = 0 -> 0 < zfh < 2 ^ 64 -> 0 <= opq < 2 ^ 64 -> 16180 <= mode <= 16211 ->
    (forall (m' : mem) (j0 : list byte) (a3 a5 a6 : word),
       munch [(sp - 112, sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rt_cellsA m' ->
       stk psegs m' lo (sp - 112) ->
       aicA_frame sp m' (CB 8 j0) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       rw_cells psegs m' (pv + 56) [C8 (wz S); C8 (wz zah); C8 (wz zfh); C8 (wz opq)] -> shz0 psegs m' pv 112 ->
       rw_cells psegs m' S [C8 (wz pv); C4 (wz mode)] -> shz0 psegs m' S 7176 ->
       evtF psegs RNG Q
         (MS (mkR (wz A_IC_RA_ZA) (wz (sp - 112)) x3 x4 x5 x6 x7 x8 (wz S) (wz opq) (wz 1) (wz 7176) a3 (wz zah) a5 a6 x17
                  (wz 7176) (wz (pv + 72)) (wz (pv + 64)) (wz (pv + 80)) (wz SHB) (wz pd) (wz pv)
                  (wz (shadow_of (pv + 72))) (wz (shadow_of (pv + 64))) (wz (shadow_of (pv + 80))) x28 x29 x30 x31)
             F (wz zah) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz pd) (wz pv) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (wz A_IC) fc None m (seg_rom psegs)).

(** the epilogue's return, a0 = rc, at the caller's sp with every callee-saved register back, gp and tp untouched *)
Definition aicA_ret (Q : machine_state -> Prop) (F : bvmap 5 word) (fc : bv 32) (sp : Z) (m : mem) (rcv : Z)
    (x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : Prop :=
  forall (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    Q (MS (mkR x1 (wz sp) x3 x4 y5 y6 y7 x8 x9 (wz rcv) y11 y12 y13 y14 y15 y16 y17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31) F (ret_pc x1) fc None m (seg_rom psegs)).

(** what a failure leaves (zlib 1.4): dest->state := NULL, then the epilogue with the result code *)
Definition aicA_fail_post (Q : machine_state -> Prop) (F : bvmap 5 word) (fc : bv 32) (sp lo pd : Z) (m : mem)
    (rcv : Z) (x1 y3 y4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : Prop :=
  forall (m' : mem),
    munch [(pd + 56, pd + 64)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo sp ->
    rw_cells psegs m' (pd + 56) [C8 (wz 0)] ->
    aicA_ret Q F fc sp m' rcv x1 y3 y4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27.

(** [aicA_za0]: back from zalloc with NULL: a2 := -4, + 0x254 (s0 := 0, a0 := dest), the failure tail (+ 0x1f4):
    dest->state := NULL, Z_MEM_ERROR (l.122959-      , l.123031-      , l.123007-      , the epilogue) *)
Definition aicA_za0 : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd : Z) (Q : machine_state -> Prop) (m : mem)
         (j0 j56 : list byte) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    aicA_geo sp lo pv pd -> aicA_fp RNG sp pv pd ->
    stk psegs m lo (sp - 112) -> mem_inv psegs m ->
    aicA_frame sp m (CB 8 j0) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    rw_cells psegs m (pd + 56) [CB 8 j56] -> shz0 psegs m pd 112 ->
    aicA_fail_post Q F fc sp lo pd m (-4) x1 y3 y4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    evtF psegs RNG Q
      (MS (mkR y1 (wz (sp - 112)) y3 y4 y5 y6 y7 y8 y9 (wz 0) y11 y12 y13 y14 y15 y16 y17
               y18 y19 y20 y21 (wz SHB) (wz pd) y24 y25 y26 y27 y28 y29 y30 y31)
          F (wz A_IC_RA_ZA) fc None m (seg_rom psegs)).

(** [aicA_zaC]: back from zalloc with the copy C: a2 := -4, s0 := C: at memset(C, 0, 7176)'s entry, ra = A_IC_RA_MS
    (l.122959-      ) *)
Definition aicA_zaC : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp C : Z) (Q : machine_state -> Prop) (m : mem)
         (y1 y3 y4 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    0 < C < 2 ^ 64 ->
    evtF psegs RNG Q
      (MS (mkR (wz A_IC_RA_MS) (wz (sp - 112)) y3 y4 y5 y6 y7 (wz C) y9 (wz C) (wz 0) (wz 7176) y13 y14 y15 y16 y17
               (wz 7176) y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (wz A_MEMSET) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q
      (MS (mkR y1 (wz (sp - 112)) y3 y4 y5 y6 y7 y8 y9 (wz C) y11 y12 y13 y14 y15 y16 y17
               (wz 7176) y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (wz A_IC_RA_ZA) fc None m (seg_rom psegs)).

(** [aicA_ms]: back from the memset: s2 := S + 88; state->window W read. W = 0 (K0): a0 := dest (s7), a1 := pv (s8),
    s10 := the shadow of S + 88, s4 := 0, at memcpy(dest, source, 112)'s entry. W <> 0 (KW): the shadow of pv + 64
    and pv + 80 checked again, s10 := the shadow of S + 88, wbits read, at zalloc(opaque, 1 << wbits, 1)'s entry
    (l.122965-      , l.123034-      ). No store; the frame is not touched. *)
Definition aicA_ms : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd S W wbits zah opq : Z)
         (Q : machine_state -> Prop) (m : mem)
         (y1 y3 y4 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y25 y28 y29 y30 y31 : word),
    aicA_geo sp lo pv pd -> aicA_fp RNG sp pv pd -> aicA_blk RNG lo pv pd S ->
    stk psegs m lo (sp - 112) -> mem_inv psegs m ->
    rw_cells psegs m (pv + 64) [C8 (wz zah)] -> rw_cells psegs m (pv + 80) [C8 (wz opq)] -> shz0 psegs m pv 112 ->
    rw_cells psegs m (S + 88) [C8 (wz W)] -> shz0 psegs m S 7176 ->
    0 <= W < 2 ^ 64 -> 0 < zah < 2 ^ 64 -> zah mod 2 = 0 -> 0 <= opq < 2 ^ 64 ->
    (W <> 0 -> rw_cells psegs m (S + 68) [C4 (wz wbits)] /\ 0 <= wbits <= 23) ->
    (* K0: no window *)
    (W = 0 ->
     forall (a3 : word),
       evtF psegs RNG Q
         (MS (mkR (wz A_IC_RA_M1) (wz (sp - 112)) y3 y4 y5 y6 y7 y8 (wz S) (wz pd) (wz pv) (wz 112) a3 y14 y15 y16 y17
                  (wz (S + 88)) y19 (wz 0) (wz (pv + 80)) (wz SHB) (wz pd) (wz pv)
                  y25 (wz (shadow_of (S + 88))) (wz (shadow_of (pv + 80))) y28 y29 y30 y31)
             F (wz A_MEMCPY) fc None m (seg_rom psegs))) ->
    (* KW: a window *)
    (W <> 0 ->
     evtF psegs RNG Q
       (MS (mkR (wz A_IC_RA_ZW) (wz (sp - 112)) y3 y4 y5 y6 y7 y8 (wz S) (wz opq) (wz (2 ^ wbits)) (wz 1) (wz opq) (wz zah)
                y15 y16 y17
                (wz (S + 88)) y19 (wz (pv + 64)) (wz (pv + 80)) (wz SHB) (wz pd) (wz pv)
                y25 (wz (shadow_of (S + 88))) (wz (shadow_of (pv + 80))) y28 y29 y30 y31)
           F (wz zah) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR y1 (wz (sp - 112)) y3 y4 y5 y6 y7 y8 (wz S) y10 y11 y12 y13 y14 y15 y16 y17
               y18 y19 (wz (pv + 64)) (wz (pv + 80)) (wz SHB) (wz pd) (wz pv)
               y25 (wz (shadow_of (pv + 64))) (wz (shadow_of (pv + 80))) y28 y29 y30 y31)
          F (wz A_IC_RA_MS) fc None m (seg_rom psegs)).

(** [aicA_zw0]: back from the window's zalloc with NULL: s4 := 0; the shadow of pv + 72 and pv + 80 checked: at
    zfree(opaque, C)'s entry, ra = A_IC_RA_ZF (l.122990-      ). The frame is not touched. *)
Definition aicA_zw0 : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd C zfh opq : Z)
         (Q : machine_state -> Prop) (m : mem)
         (y1 y3 y4 y5 y6 y7 y9 y11 y12 y13 y14 y15 y16 y17 y18 y20 y22 y23 y24 y26 y28 y29 y30 y31 : word),
    aicA_geo sp lo pv pd -> aicA_fp RNG sp pv pd ->
    stk psegs m lo (sp - 112) -> mem_inv psegs m ->
    rw_cells psegs m (pv + 72) [C8 (wz zfh); C8 (wz opq)] -> shz0 psegs m pv 112 ->
    0 < zfh < 2 ^ 64 -> zfh mod 2 = 0 -> 0 <= opq < 2 ^ 64 -> 0 < C < 2 ^ 64 ->
    evtF psegs RNG Q
      (MS (mkR (wz A_IC_RA_ZF) (wz (sp - 112)) y3 y4 y5 y6 y7 (wz C) y9 (wz opq) (wz C) (wz zfh)
               y13 y14 y15 y16 y17 y18 (wz (pv + 72)) (wz 0) (wz (pv + 80)) y22 y23 y24
               (wz (shadow_of (pv + 72))) y26 (wz (shadow_of (pv + 80))) y28 y29 y30 y31)
          F (wz zfh) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q
      (MS (mkR y1 (wz (sp - 112)) y3 y4 y5 y6 y7 (wz C) y9 (wz 0) y11 y12 y13 y14 y15 y16 y17
               y18 (wz (pv + 72)) y20 (wz (pv + 80)) y22 y23 y24
               (wz (shadow_of (pv + 72))) y26 (wz (shadow_of (pv + 80))) y28 y29 y30 y31)
          F (wz A_IC_RA_ZW) fc None m (seg_rom psegs)).

(** [aicA_zf]: back from zfree: s0 := 0, a0 := dest (s7), a2 := -4, the failure tail: dest->state := NULL,
    Z_MEM_ERROR (l.123002-      , the epilogue) *)
Definition aicA_zf : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd : Z) (Q : machine_state -> Prop) (m : mem)
         (j0 j56 : list byte) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y24 y25 y26 y27 y28 y29 y30 y31
          : word),
    aicA_geo sp lo pv pd -> aicA_fp RNG sp pv pd ->
    stk psegs m lo (sp - 112) -> mem_inv psegs m ->
    aicA_frame sp m (CB 8 j0) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    rw_cells psegs m (pd + 56) [CB 8 j56] -> shz0 psegs m pd 112 ->
    aicA_fail_post Q F fc sp lo pd m (-4) x1 y3 y4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    evtF psegs RNG Q
      (MS (mkR y1 (wz (sp - 112)) y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17
               y18 y19 y20 y21 (wz SHB) (wz pd) y24 y25 y26 y27 y28 y29 y30 y31)
          F (wz A_IC_RA_ZF) fc None m (seg_rom psegs)).

(** [aicA_zwW]: back from the window's zalloc with W' <> 0: s4 := W'; a0 := dest (s7), a1 := pv (s8): at
    memcpy(dest, source, 112)'s entry (l.122990-      , l.123038-      ). No memory access. *)
Definition aicA_zwW : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp pv pd W' : Z)
         (Q : machine_state -> Prop) (m : mem)
         (y1 y3 y4 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y25 y26 y27 y28 y29 y30 y31 : word),
    0 < W' < 2 ^ 64 ->
    evtF psegs RNG Q
      (MS (mkR (wz A_IC_RA_M1) (wz (sp - 112)) y3 y4 y5 y6 y7 y8 y9 (wz pd) (wz pv) (wz 112)
               y13 y14 y15 y16 y17 y18 y19 (wz W') y21 y22 (wz pd) (wz pv) y25 y26 y27 y28 y29 y30 y31)
          F (wz A_MEMCPY) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q
      (MS (mkR y1 (wz (sp - 112)) y3 y4 y5 y6 y7 y8 y9 (wz W') y11 y12 y13 y14 y15 y16 y17
               y18 y19 y20 y21 y22 (wz pd) (wz pv) y25 y26 y27 y28 y29 y30 y31)
          F (wz A_IC_RA_ZW) fc None m (seg_rom psegs)).

(** [aicA_mc1]: back from memcpy(dest, source, 112): at memcpy(copy, state, 7176)'s entry (l.123040-      ) *)
Definition aicA_mc1 : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp S C : Z) (Q : machine_state -> Prop) (m : mem)
         (y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    evtF psegs RNG Q
      (MS (mkR (wz A_IC_RA_M2) (wz (sp - 112)) y3 y4 y5 y6 y7 (wz C) (wz S) (wz C) (wz S) (wz 7176)
               y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (wz A_MEMCPY) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q
      (MS (mkR y1 (wz (sp - 112)) y3 y4 y5 y6 y7 (wz C) (wz S) y10 y11 y12 y13 y14 y15 y16 y17
               y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (wz A_IC_RA_M1) fc None m (seg_rom psegs)).

(** [aicA_mc2]: back from memcpy(copy, state, 7176): copy->strm := pd (s7); lencode := rebaseA of the source's;
    distcode := rebase_dcA (moved iff LENCODE is in the source's codes[]: the original's one test); next :=
    C + (nx - S). No window (W' = 0, in s4): copy->window := 0, dest->state := C, Z_OK (K0). A window: the shadow of
    S + 88 checked (s10), whave and state->window read, at memcpy(W', W, whave)'s entry (KW)
    (l.123045-      ; K0 goes on at l.123113-      , l.123007-      , l.123015, the epilogue) *)
Definition aicA_mc2 : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd S C W W' whave lc dc nx : Z)
         (Q : machine_state -> Prop) (m : mem) (j0 j00 j88 j160 j56 : list byte)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y21 y24 y25 y27 y28 y29 y30 y31 : word),
    aicA_geo sp lo pv pd -> aicA_fp RNG sp pv pd -> aicA_blk RNG lo pv pd S -> aicA_blk RNG lo pv pd C ->
    (S + 7176 <= C \/ C + 7176 <= S) ->
    stk psegs m lo (sp - 112) -> mem_inv psegs m ->
    aicA_frame sp m (CB 8 j0) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    rw_cells psegs m (S + 120) [C8 (wz lc); C8 (wz dc)] -> rw_cells psegs m (S + 160) [C8 (wz nx)] ->
    shz0 psegs m S 7176 ->
    rw_cells psegs m C [CB 8 j00] -> rw_cells psegs m (C + 88) [CB 8 j88] ->
    rw_cells psegs m (C + 120) [C8 (wz lc); C8 (wz dc)] -> rw_cells psegs m (C + 160) [CB 8 j160] ->
    shz0 psegs m C 7176 ->
    rw_cells psegs m (pd + 56) [CB 8 j56] -> shz0 psegs m pd 112 ->
    0 <= lc < 2 ^ 64 -> 0 <= dc < 2 ^ 64 -> S + 1384 <= nx <= S + 1384 + 5776 -> 0 <= W' < 2 ^ 64 ->
    (W' <> 0 -> rw_cells psegs m (S + 76) [C4 (wz whave)] /\ rw_cells psegs m (S + 88) [C8 (wz W)]
                /\ 0 <= whave < 2 ^ 32) ->
    let WR := [(C, C + 8); (C + 120, C + 136); (C + 160, C + 168)] in
    (* K0: no window *)
    (W' = 0 ->
     forall (m' : mem),
       munch (WR ++ [(C + 88, C + 96); (pd + 56, pd + 64)]) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       stk psegs m' lo sp ->
       rw_cells psegs m' C [C8 (wz pd)] -> rw_cells psegs m' (C + 88) [C8 (wz 0)] ->
       rw_cells psegs m' (C + 120) [C8 (wz (rebaseA S C lc)); C8 (wz (rebase_dcA S C lc dc))] ->
       rw_cells psegs m' (C + 160) [C8 (wz (C + (nx - S)))] -> rw_cells psegs m' (pd + 56) [C8 (wz C)] ->
       aicA_ret Q F fc sp m' 0 x1 y3 y4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
    (* KW: a window *)
    (W' <> 0 ->
     forall (m' : mem) (a3 a4 a5 : word),
       munch WR m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo (sp - 112) ->
       aicA_frame sp m' (CB 8 j0) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       rw_cells psegs m' C [C8 (wz pd)] -> rw_cells psegs m' (C + 88) [CB 8 j88] ->
       rw_cells psegs m' (C + 120) [C8 (wz (rebaseA S C lc)); C8 (wz (rebase_dcA S C lc dc))] ->
       rw_cells psegs m' (C + 160) [C8 (wz (C + (nx - S)))] -> rw_cells psegs m' (pd + 56) [CB 8 j56] ->
       shz0 psegs m' S 7176 -> shz0 psegs m' C 7176 -> shz0 psegs m' pd 112 ->
       evtF psegs RNG Q
         (MS (mkR (wz A_IC_RA_M3) (wz (sp - 112)) y3 y4 y5 y6 y7 (wz C) (wz S) (wz W') (wz W) (wz whave)
                  a3 a4 a5 y16 y17 y18 y19 (wz W') y21 (wz SHB) (wz pd) y24 y25
                  (wz (shadow_of (S + 88))) y27 y28 y29 y30 y31)
             F (wz A_MEMCPY) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR y1 (wz (sp - 112)) y3 y4 y5 y6 y7 (wz C) (wz S) y10 y11 y12 y13 y14 y15 y16 y17
               y18 y19 (wz W') y21 (wz SHB) (wz pd) y24 y25
               (wz (shadow_of (S + 88))) y27 y28 y29 y30 y31)
          F (wz A_IC_RA_M2) fc None m (seg_rom psegs)).

(** [aicA_mc3]: back from the window's memcpy: a0 := dest (s7); copy->window := W' (s4), dest->state := C, Z_OK
    (l.123112-      , l.123007-      , l.123015, the epilogue) *)
Definition aicA_mc3 : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd C W' : Z) (Q : machine_state -> Prop)
         (m : mem) (j0 j88 j56 : list byte) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y21 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    aicA_geo sp lo pv pd -> aicA_fp RNG sp pv pd -> aicA_blk RNG lo pv pd C ->
    stk psegs m lo (sp - 112) -> mem_inv psegs m ->
    aicA_frame sp m (CB 8 j0) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    rw_cells psegs m (C + 88) [CB 8 j88] -> shz0 psegs m C 7176 ->
    rw_cells psegs m (pd + 56) [CB 8 j56] -> shz0 psegs m pd 112 -> 0 <= W' < 2 ^ 64 ->
    (forall (m' : mem),
       munch [(C + 88, C + 96); (pd + 56, pd + 64)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       stk psegs m' lo sp ->
       rw_cells psegs m' (C + 88) [C8 (wz W')] -> rw_cells psegs m' (pd + 56) [C8 (wz C)] ->
       aicA_ret Q F fc sp m' 0 x1 y3 y4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
    evtF psegs RNG Q
      (MS (mkR y1 (wz (sp - 112)) y3 y4 y5 y6 y7 (wz C) y9 y10 y11 y12 y13 y14 y15 y16 y17
               y18 y19 (wz W') y21 (wz SHB) (wz pd) y24 y25 y26 y27 y28 y29 y30 y31)
          F (wz A_IC_RA_M3) fc None m (seg_rom psegs)).
End Stmts.
