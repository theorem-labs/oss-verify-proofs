(* reloc14 3e1c1bd24158b43ab3d3011d1b2451ec *)
(*                          (            ,        row 33): r2 port of         D17b/DUA/Zd/A_sdStmt.v. Relabelled by symbol + offset
   (          's               over r2 AddrA;                    ,               ;     decimal image bounds by
                    ; dsl.c strings by           's              where used), the five unlinked inflate entry points
   dropped as       's ZiStmtDP (marked in place), and repathed (                 ). Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.A_sdStmt. *)
(*              (ASan deflate,                      step 2, part 1 of                            ):
   deflateSetDictionary on the set-16 dsl ASan image ([a1115], 654 insns, a 288-byte frame), the pieces around its body,
   in the footprint form of A_drStmt / A_diStmt: machine pieces in evtF that stop at the adler32 call's entry and at the
   first fill_window call's entry (the body from there to the loop's exit is part 2). The function
   (partd/dis/a_deflateSetDictionary.s): deflateStateCheck (as deflateEnd's); dictionary == NULL, wrap == 2,
   wrap == 1 && status != INIT, lookahead != 0 refused (Z_STREAM_ERROR); wrap == 1: strm->adler := adler32(strm->adler,
   dictionary, dictLength); wrap := 0; dictLength >= w_size: (wrap was 0: CLEAR_HASH, strstart / block_start / insert
   := 0 - see A_sdcStmt) dictionary += dictLength - w_size, dictLength := w_size; next_in / avail_in saved to the frame
   and set to the dictionary; fill_window(s). Only legal streams are stated (deflateStateCheck passes).
   zlib 1.4 (                 ; read in the 1.4 link,                  holds the lines): the frame is 304
   bytes; a wrap == 0 stream runs its own block at + 0x6bc, which refuses the call when block_start <> strstart
   ([asdA_bad0], new) and holds the CLEAR_HASH path (A_sdcStmt); the address of avail_in is spilled to the
   frame's slot 80 before fill_window ([asdA_fwframe]). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require Import A_drkStmt.   (* drk_status_ok *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA.

Definition A_SD : Z := AddrA.f_deflateSetDictionary.                (** [a1115] *)
(* zlib 1.4 (                 ): `jal adler32` at + 0x1d8 and `jal fill_window` at + 0x2cc of the 1.4 link
   (1.3.1: + 0x1c8 / + 0x3a4) *)
Definition A_SD_RA_ADL : Z := AddrA.f_deflateSetDictionary + 0x1dc.  (** the ra of adler32(...) *)
Definition A_SD_RA_FW : Z := AddrA.f_deflateSetDictionary + 0x2d0.   (** the ra of the first fill_window(s) *)

(** the dictionary after the cut: its last w_size bytes when it is longer *)
Definition asd_dp (dp dl wsz : Z) : Z := if wsz <=? dl then dp + (dl - wsz) else dp.
Definition asd_dl (dl wsz : Z) : Z := if wsz <=? dl then wsz else dl.

(** zlib 1.4 (                 ): the frame is 304 bytes and every spill slot named here sits 8 or 16 higher: 48
    junk bytes, the four slots at 48 .. 72 (c40 .. c64 keep their 1.3.1 names), 112 bytes, the strm slot at 192
    (c176). 1.3.1: the frame at sp - 288: the spill slots 0 .. 176 (40 bytes, four slots 40 .. 64, 104 bytes, 176),
    then s11 .. s0 and ra *)
Definition asdA_frame (sp : Z) (m : mem) (jA : list byte) (c40 c48 c56 c64 : cell) (jB : list byte) (c176 : cell)
    (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : Prop :=
  rw_cells psegs m (sp - 304) [CB 48 jA; c40; c48; c56; c64; CB 112 jB; c176; C8 x27; C8 x26; C8 x25; C8 x24;
                               C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].

(** zlib 1.4 (                 ): the frame at fill_window's entry: asdA_frame with the slot 80 named. 1.4 keeps the
    address of avail_in (pv + 8) there (`sd a5,80(sp)` at + 0x298 of the 1.4 link); 1.3.1 kept it in s2 *)
Definition asdA_fwframe (sp : Z) (m : mem) (jA : list byte) (c40 c48 c56 c64 c80 : cell) (jB : list byte) (c176 : cell)
    (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : Prop :=
  rw_cells psegs m (sp - 304) [CB 48 jA; c40; c48; c56; c64; c80; CB 104 jB; c176; C8 x27; C8 x26; C8 x25; C8 x24;
                               C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].

(** where things lie: the frame on the thread stack in HighMem; the z_stream pv and the state S (application memory)
    apart from it and from each other *)
Definition asdA_geo (sp lo pv S : Z) : Prop :=
  lo + 304 <= sp /\ sp mod 16 = 0 /\ sp <= 2 ^ 47 /\ HIGHMEM_LO <= sp - 304
  /\ 0 < pv /\ pv mod 8 = 0 /\ amem_rng pv 112 /\ (pv + 112 <= lo \/ sp <= pv)
  /\ 0 < S /\ S mod 8 = 0 /\ amem_rng S 5968 /\ (S + 5968 <= lo \/ sp <= S)
  /\ (pv + 112 <= S \/ S + 5968 <= pv) /\ AddrA.img_hi <= S /\ AddrA.img_hi <= pv /\ AddrA.img_hi <= lo.

(** the footprint: the image, the frame, the z_stream and the state, with their shadow *)
Definition asdA_fp (RNG : footprint) (sp pv S : Z) : Prop :=
  rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) /\ rng RNG (sp - 304) 304
  /\ rng RNG pv 112 /\ rng RNG (shadow_of pv) 14
  /\ rng RNG S 5968 /\ rng RNG (shadow_of S) 746.

(** the z_stream's fields the checks read: state, zalloc, zfree *)
Definition asd_strm (S za zf : Z) : list cell := [C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 za); C8 (Z_to_bv 64 zf)].

Section Stmts.
Context {rc : runConstT}.

(** [asdA_bad]: a refused call on a legal stream: return Z_STREAM_ERROR; only the frame's bytes change *)
Definition asdA_bad : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (za zf st dp dl wr la : Z)
         (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    asdA_geo sp lo pv S -> asdA_fp RNG sp pv S ->
    stk psegs m lo sp -> mem_inv psegs m -> rt_cellsA m ->
    rw_cells psegs m (pv + 56) (asd_strm S za zf) ->
    rw_cells psegs m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 st)] -> rw_cells psegs m (S + 48) [C4 (Z_to_bv 64 wr)] ->
    rw_cells psegs m (S + 180) [C4 (Z_to_bv 64 la)] ->
    shz0 psegs m pv 112 -> shz0 psegs m S 5968 ->
    0 < za < 2 ^ 64 -> 0 < zf < 2 ^ 64 -> drk_status_ok st -> 0 <= dp < 2 ^ 64 -> 0 <= dl < 2 ^ 31 ->
    -2 ^ 31 <= wr < 2 ^ 31 -> -2 ^ 31 <= la < 2 ^ 31 ->
    (dp = 0 \/ wr = 2 \/ (wr = 1 /\ st <> 42) \/ la <> 0) ->
    (forall (m' : mem) (t0 a1 a2 a4 a5 a6 a7 : word),
       munch [(sp - 304, sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rt_cellsA m' -> stk psegs m' lo sp ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 t0 x6 x7 x8 x9 (Z_to_bv 64 (-2)) a1 a2 (Z_to_bv 64 (-2)) a4 a5 a6 a7
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 dl) x13 x14 x15 x16
               x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_SD) fc None m (seg_rom psegs)).

(** [asdA_enter1]: wrap == 1, accepted: at adler32's entry with a0 = strm->adler, a1 = dictionary, a2 = dictLength,
    ra = A_SD_RA_ADL. zlib 1.4 registers (                 , read at + 0x13c .. + 0x1d8 of the 1.4 link): s0 = SHB,
    s1 = S, s2 = dictionary, s3 = shadow(pv + 96), s4 = pv + 96, s5 = dictLength, s6 = S + 180, s7 = S + 5932 (the
    address of insert), s9 = S + 48, s10 = wrap, s11 = shadow(S + 48); the frame's slot 192 holds strm. (1.3.1:
    s3 = dictLength, s5 = shadow(pv + 96), s6 = S + 48, s7 = wrap, s8 = shadow(S + 48), s9 = S + 180.) *)
Definition asdA_enter1 : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (za zf dp dl adl : Z)
         (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    asdA_geo sp lo pv S -> asdA_fp RNG sp pv S ->
    stk psegs m lo sp -> mem_inv psegs m -> rt_cellsA m ->
    rw_cells psegs m (pv + 56) (asd_strm S za zf) -> rw_cells psegs m (pv + 96) [C8 (Z_to_bv 64 adl)] ->
    rw_cells psegs m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 42)] -> rw_cells psegs m (S + 48) [C4 (Z_to_bv 64 1)] ->
    rw_cells psegs m (S + 180) [C4 (Z_to_bv 64 0)] ->
    shz0 psegs m pv 112 -> shz0 psegs m S 5968 ->
    0 < za < 2 ^ 64 -> 0 < zf < 2 ^ 64 -> 0 < dp < 2 ^ 64 -> 0 <= dl < 2 ^ 31 -> 0 <= adl < 2 ^ 64 ->
    (forall (m' : mem) (jA j40 j48 j56 j64 jB : list byte) (t0 a3 a4 a5 a6 a7 : word),
       munch [(sp - 304, sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rt_cellsA m' -> stk psegs m' lo (sp - 304) ->
       asdA_frame sp m' jA (CB 8 j40) (CB 8 j48) (CB 8 j56) (CB 8 j64) jB (C8 (Z_to_bv 64 pv))
         x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       rw_cells psegs m' (pv + 56) (asd_strm S za zf) -> rw_cells psegs m' (pv + 96) [C8 (Z_to_bv 64 adl)] ->
       rw_cells psegs m' S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 42)] -> rw_cells psegs m' (S + 48) [C4 (Z_to_bv 64 1)] ->
       rw_cells psegs m' (S + 180) [C4 (Z_to_bv 64 0)] ->
       shz0 psegs m' pv 112 -> shz0 psegs m' S 5968 ->
       evtF psegs RNG Q
         (MS (mkR (Z_to_bv 64 A_SD_RA_ADL) (Z_to_bv 64 (sp - 304)) x3 x4 t0 x6 x7 (Z_to_bv 64 SHB) (Z_to_bv 64 S)
                  (Z_to_bv 64 adl) (Z_to_bv 64 dp) (Z_to_bv 64 dl) a3 a4 a5 a6 a7
                  (Z_to_bv 64 dp) (Z_to_bv 64 (shadow_of (pv + 96))) (Z_to_bv 64 (pv + 96)) (Z_to_bv 64 dl)
                  (Z_to_bv 64 (S + 180)) (Z_to_bv 64 (S + 5932)) x24 (Z_to_bv 64 (S + 48)) (Z_to_bv 64 1)
                  (Z_to_bv 64 (shadow_of (S + 48))) x28 x29 x30 x31)
             F (Z_to_bv 64 AddrA.f_adler32) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 dl) x13 x14 x15 x16
               x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_SD) fc None m (seg_rom psegs)).

(** [asdA_adl]: back from adler32 with the new adler ad: strm->adler := ad, wrap := 0, the cut, next_in / avail_in
    saved to the frame's slots 48 / 64 (their shadow addresses to 56 / 72, the address of avail_in to 80) and set to
    the dictionary's kept part; at fill_window's entry with a0 = S, ra = A_SD_RA_FW. zlib 1.4 (                 , read
    at + 0x1dc .. + 0x2cc): s2 = S + 180, s4 = S + 80, a5 = pv + 8, the other s-registers as adler32 was entered.
    (1.3.1: s2 = pv + 8, no slot 80.) *)
Definition asdA_adl : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (dp dl ad wsz nxt avl adl0 : Z) (jA j40 j48 j56 j64 jB : list byte)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y24 y28 y29 y30 y31 : word),
    asdA_geo sp lo pv S -> asdA_fp RNG sp pv S ->
    stk psegs m lo (sp - 304) -> mem_inv psegs m -> rt_cellsA m ->
    asdA_frame sp m jA (CB 8 j40) (CB 8 j48) (CB 8 j56) (CB 8 j64) jB (C8 (Z_to_bv 64 pv))
      x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    rw_cells psegs m pv [C8 (Z_to_bv 64 nxt); C4 (Z_to_bv 64 avl)] -> rw_cells psegs m (pv + 96) [C8 (Z_to_bv 64 adl0)] ->
    rw_cells psegs m (S + 48) [C4 (Z_to_bv 64 1)] -> rw_cells psegs m (S + 80) [C4 (Z_to_bv 64 wsz)] ->
    shz0 psegs m pv 112 -> shz0 psegs m S 5968 ->
    0 < dp < 2 ^ 64 -> 0 <= dl < 2 ^ 31 -> 0 <= ad < 2 ^ 64 -> 0 < wsz < 2 ^ 31 -> 0 <= nxt < 2 ^ 64 ->
    -2 ^ 31 <= avl < 2 ^ 31 -> dp + dl < 2 ^ 64 ->
    (forall (m' : mem) (jB' : list byte) (a3 : word),
       munch [(sp - 304, sp); (pv, pv + 12); (pv + 96, pv + 104); (S + 48, S + 52)] m m' -> wmono psegs m m' ->
       mem_inv psegs m' -> rt_cellsA m' -> stk psegs m' lo (sp - 304) ->
       asdA_fwframe sp m' jA (C8 (Z_to_bv 64 nxt)) (C8 (Z_to_bv 64 (shadow_of pv))) (C8 (Z_to_bv 64 avl))
         (C8 (Z_to_bv 64 (shadow_of (pv + 8)))) (C8 (Z_to_bv 64 (pv + 8))) jB' (C8 (Z_to_bv 64 pv))
         x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       rw_cells psegs m' pv [C8 (Z_to_bv 64 (asd_dp dp dl wsz)); C4 (Z_to_bv 64 (asd_dl dl wsz))] ->
       rw_cells psegs m' (pv + 96) [C8 (Z_to_bv 64 ad)] ->
       rw_cells psegs m' (S + 48) [C4 (Z_to_bv 64 0)] -> rw_cells psegs m' (S + 80) [C4 (Z_to_bv 64 wsz)] ->
       shz0 psegs m' pv 112 -> shz0 psegs m' S 5968 ->
       evtF psegs RNG Q
         (MS (mkR (Z_to_bv 64 A_SD_RA_FW) (Z_to_bv 64 (sp - 304)) y3 y4 y5 y6 y7 (Z_to_bv 64 SHB) (Z_to_bv 64 S)
                  (Z_to_bv 64 S) (Z_to_bv 64 (asd_dp dp dl wsz)) (Z_to_bv 64 (asd_dl dl wsz)) a3 y14
                  (Z_to_bv 64 (pv + 8)) y16 y17
                  (Z_to_bv 64 (S + 180)) (Z_to_bv 64 (shadow_of (pv + 96))) (Z_to_bv 64 (S + 80)) (Z_to_bv 64 dl)
                  (Z_to_bv 64 (S + 180)) (Z_to_bv 64 (S + 5932)) y24 (Z_to_bv 64 (S + 48)) (Z_to_bv 64 1)
                  (Z_to_bv 64 (shadow_of (S + 48))) y28 y29 y30 y31)
             F (Z_to_bv 64 AddrA.f_fill_window) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 304)) y3 y4 y5 y6 y7 (Z_to_bv 64 SHB) (Z_to_bv 64 S) (Z_to_bv 64 ad)
               y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 dp) (Z_to_bv 64 (shadow_of (pv + 96))) (Z_to_bv 64 (pv + 96)) (Z_to_bv 64 dl)
               (Z_to_bv 64 (S + 180)) (Z_to_bv 64 (S + 5932)) y24 (Z_to_bv 64 (S + 48)) (Z_to_bv 64 1)
               (Z_to_bv 64 (shadow_of (S + 48))) y28 y29 y30 y31)
          F (Z_to_bv 64 A_SD_RA_ADL) fc None m (seg_rom psegs)).

(** [asdA_enter0n]: wrap not 1 or 2, accepted, and no CLEAR_HASH (the dictionary shorter than the window, or wrap not
    0): wrap := 0, the cut, next_in / avail_in saved and set; at fill_window's entry with a0 = S, ra = A_SD_RA_FW.
    zlib 1.4 (                 ): a wrap == 0 stream goes through the block at + 0x6bc, which reads strstart and
    block_start and refuses the call when they differ ([asdA_bad0]); so this piece takes the two cells and
    `wr = 0 -> bs = ss`. s3 / s5 / s6 / s8 differ between the two paths (the wrap == 0 block uses them) and are left
    unknown at the cut; s2 = S + 180, s7 = S + 5932, a5 = pv + 8 on both. *)
Definition asdA_enter0n : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (za zf st dp dl wr wsz nxt avl bs ss : Z)
         (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    asdA_geo sp lo pv S -> asdA_fp RNG sp pv S ->
    stk psegs m lo sp -> mem_inv psegs m -> rt_cellsA m ->
    rw_cells psegs m (pv + 56) (asd_strm S za zf) -> rw_cells psegs m pv [C8 (Z_to_bv 64 nxt); C4 (Z_to_bv 64 avl)] ->
    rw_cells psegs m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 st)] -> rw_cells psegs m (S + 48) [C4 (Z_to_bv 64 wr)] ->
    rw_cells psegs m (S + 80) [C4 (Z_to_bv 64 wsz)] ->
    rw_cells psegs m (S + 152) [C8 (Z_to_bv 64 bs)] -> rw_cells psegs m (S + 172) [C4 (Z_to_bv 64 ss)] ->
    rw_cells psegs m (S + 180) [C4 (Z_to_bv 64 0)] ->
    shz0 psegs m pv 112 -> shz0 psegs m S 5968 ->
    0 < za < 2 ^ 64 -> 0 < zf < 2 ^ 64 -> drk_status_ok st -> 0 < dp < 2 ^ 64 -> 0 <= dl < 2 ^ 31 ->
    -2 ^ 31 <= wr < 2 ^ 31 -> wr <> 1 -> wr <> 2 -> 0 < wsz < 2 ^ 31 -> 0 <= nxt < 2 ^ 64 -> -2 ^ 31 <= avl < 2 ^ 31 ->
    dp + dl < 2 ^ 64 -> (dl < wsz \/ wr <> 0) -> 0 <= bs < 2 ^ 64 -> 0 <= ss < 2 ^ 32 -> (wr = 0 -> bs = ss) ->
    (forall (m' : mem) (jA jB : list byte) (t0 a3 a4 a6 a7 s3 s5 s6 s8 : word),
       munch [(sp - 304, sp); (pv, pv + 12); (S + 48, S + 52)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rt_cellsA m' -> stk psegs m' lo (sp - 304) ->
       asdA_fwframe sp m' jA (C8 (Z_to_bv 64 nxt)) (C8 (Z_to_bv 64 (shadow_of pv))) (C8 (Z_to_bv 64 avl))
         (C8 (Z_to_bv 64 (shadow_of (pv + 8)))) (C8 (Z_to_bv 64 (pv + 8))) jB (C8 (Z_to_bv 64 pv))
         x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       rw_cells psegs m' (pv + 56) (asd_strm S za zf) ->
       rw_cells psegs m' pv [C8 (Z_to_bv 64 (asd_dp dp dl wsz)); C4 (Z_to_bv 64 (asd_dl dl wsz))] ->
       rw_cells psegs m' S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 st)] -> rw_cells psegs m' (S + 48) [C4 (Z_to_bv 64 0)] ->
       rw_cells psegs m' (S + 80) [C4 (Z_to_bv 64 wsz)] ->
       rw_cells psegs m' (S + 152) [C8 (Z_to_bv 64 bs)] -> rw_cells psegs m' (S + 172) [C4 (Z_to_bv 64 ss)] ->
       rw_cells psegs m' (S + 180) [C4 (Z_to_bv 64 0)] ->
       shz0 psegs m' pv 112 -> shz0 psegs m' S 5968 ->
       evtF psegs RNG Q
         (MS (mkR (Z_to_bv 64 A_SD_RA_FW) (Z_to_bv 64 (sp - 304)) x3 x4 t0 x6 x7 (Z_to_bv 64 SHB) (Z_to_bv 64 S)
                  (Z_to_bv 64 S) (Z_to_bv 64 (asd_dp dp dl wsz)) (Z_to_bv 64 (asd_dl dl wsz)) a3 a4
                  (Z_to_bv 64 (pv + 8)) a6 a7
                  (Z_to_bv 64 (S + 180)) s3 (Z_to_bv 64 (S + 80)) s5 s6 (Z_to_bv 64 (S + 5932)) s8
                  (Z_to_bv 64 (S + 48)) (Z_to_bv 64 wr) (Z_to_bv 64 (shadow_of (S + 48))) x28 x29 x30 x31)
             F (Z_to_bv 64 AddrA.f_fill_window) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 dl) x13 x14 x15 x16
               x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_SD) fc None m (seg_rom psegs)).

(** [asdA_bad0] (zlib 1.4,                  ; read in the 1.4 link at + 0x22c and + 0x6bc .. + 0x6f0): wrap == 0, a
    dictionary, no lookahead, and block_start <> strstart (`lwu a4,172(s1) ; ld a5,0(s6) ; bne a5,a4,+0xb8`): return
    Z_STREAM_ERROR; only the frame's bytes change. 1.3.1 has no such refusal. *)
Definition asdA_bad0 : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (za zf st dp dl bs ss : Z)
         (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    asdA_geo sp lo pv S -> asdA_fp RNG sp pv S ->
    stk psegs m lo sp -> mem_inv psegs m -> rt_cellsA m ->
    rw_cells psegs m (pv + 56) (asd_strm S za zf) ->
    rw_cells psegs m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 st)] -> rw_cells psegs m (S + 48) [C4 (Z_to_bv 64 0)] ->
    rw_cells psegs m (S + 152) [C8 (Z_to_bv 64 bs)] -> rw_cells psegs m (S + 172) [C4 (Z_to_bv 64 ss)] ->
    rw_cells psegs m (S + 180) [C4 (Z_to_bv 64 0)] ->
    shz0 psegs m pv 112 -> shz0 psegs m S 5968 ->
    0 < za < 2 ^ 64 -> 0 < zf < 2 ^ 64 -> drk_status_ok st -> 0 < dp < 2 ^ 64 -> 0 <= dl < 2 ^ 31 ->
    0 <= bs < 2 ^ 64 -> 0 <= ss < 2 ^ 32 -> bs <> ss ->
    (forall (m' : mem) (t0 a1 a2 a4 a5 a6 a7 : word),
       munch [(sp - 304, sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rt_cellsA m' -> stk psegs m' lo sp ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 t0 x6 x7 x8 x9 (Z_to_bv 64 (-2)) a1 a2 (Z_to_bv 64 (-2)) a4 a5 a6 a7
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 dl) x13 x14 x15 x16
               x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_SD) fc None m (seg_rom psegs)).

End Stmts.
