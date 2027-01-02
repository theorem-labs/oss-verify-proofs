(*                          (            ,        row 33): r2 port of         D17b/DUA/Zd/A_sdcStmt.v. Relabelled by symbol + offset
   (          's               over r2 AddrA;                    ,               ;     decimal image bounds by
                    ; dsl.c strings by           's              where used), the five unlinked inflate entry points
   dropped as       's ZiStmtDP (marked in place), and repathed (                 ). Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.A_sdcStmt. *)
(*              (ASan deflate): deflateSetDictionary's CLEAR_HASH path, beside A_sdStmt: wrap == 0 and
   dictLength >= w_size. Cut at the __asan_memset call, as the hook calls are: [asdA_enter0c] runs from the entry to
   the memset's entry (wrap := 0, head[hash_size - 1] := 0 through its 2-byte shadow check, a0 = head,
   a1 = 0, a2 = 2 (hash_size - 1)); mmap-port's contract (D6A/CalleeR6a) runs the memset; [asdA_clr] runs from its
   return (strstart := block_start := insert := 0, the cut, next_in / avail_in) to fill_window's entry.
   zlib 1.4 (                 ; read in the 1.4 link at + 0x22c, + 0x6bc .. + 0x82c and + 0x268 .. + 0x2cc; tools/
              holds the lines): the path is the wrap == 0 block at + 0x6bc. It first reads strstart and block_start
   and goes on only when they are equal (the piece takes one value ss for both cells; the other case is
   A_sdStmt.asdA_bad0); the dictionary's pointer and length are spilled to the frame's slots 176 / 184 across the
   memset (1.3.1 kept them in s3 / s2); after the memset the code also stores slid (S + 5960) := 0. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require Import A_drkStmt A_sdStmt.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA.

(** the ra of __asan_memset(head, ...): `jal __asan_memset` at + 0x7b4 of the 1.4 link (1.3.1: + 0x2d4) *)
Definition A_SD_RA_MS : Z := AddrA.f_deflateSetDictionary + 0x7b8.

(** the head array: application memory apart from the stack, the z_stream and the state *)
Definition asdA_hgeo (sp lo pv S hd hs : Z) : Prop :=
  0 < hd /\ hd mod 8 = 0 /\ amem_rng hd (2 * hs) /\ (hd + 2 * hs <= lo \/ sp <= hd)
  /\ (hd + 2 * hs <= S \/ S + 5968 <= hd) /\ (hd + 2 * hs <= pv \/ pv + 112 <= hd) /\ AddrA.img_hi <= hd
  /\ 256 <= hs <= 65536.
Definition asdA_hfp (RNG : footprint) (hd hs : Z) : Prop :=
  rng RNG hd (2 * hs) /\ rng RNG (shadow_of hd) (Z.of_nat (nshz hd (2 * hs))).

(** zlib 1.4: the frame across the memset: 48 bytes, the four slots 48 .. 72 (not yet written), 96 bytes, the
    dictionary's pointer and length at 176 / 184, strm at 192, then s11 .. s0 and ra *)
Definition asdA_cframe (sp : Z) (m : mem) (jA j40 j48 j56 j64 jB : list byte) (dp dl pv : Z)
    (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : Prop :=
  rw_cells psegs m (sp - 304) [CB 48 jA; CB 8 j40; CB 8 j48; CB 8 j56; CB 8 j64; CB 96 jB; C8 (Z_to_bv 64 dp);
                               C8 (Z_to_bv 64 dl); C8 (Z_to_bv 64 pv); C8 x27; C8 x26; C8 x25; C8 x24;
                               C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].

Section Stmts.
Context {rc : runConstT}.

(** [asdA_enter0c]: wrap == 0, accepted, dictLength >= w_size, block_start = strstart: at __asan_memset's entry with
    a0 = head, a1 = 0, a2 = 2 (hash_size - 1), ra = A_SD_RA_MS; zlib 1.4 registers: s2 / s3 = the shadow of
    S + 172 / S + 152, s4 = S + 80, s5 = S + 172, s6 = S + 152, s7 = S + 5932, s8 = S + 180, s9 = S + 48, s10 = 0,
    s11 = shadow(S + 48) *)
Definition asdA_enter0c : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (za zf st dp dl wsz hd hs jih ss : Z) (jhl : word)
         (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    asdA_geo sp lo pv S -> asdA_fp RNG sp pv S -> asdA_hgeo sp lo pv S hd hs -> asdA_hfp RNG hd hs ->
    stk psegs m lo sp -> mem_inv psegs m -> rt_cellsA m ->
    rw_cells psegs m (pv + 56) (asd_strm S za zf) -> rw_cells psegs m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 st)] ->
    rw_cells psegs m (S + 48) [C4 (Z_to_bv 64 0)] -> rw_cells psegs m (S + 80) [C4 (Z_to_bv 64 wsz)] ->
    rw_cells psegs m (S + 120) [C8 (Z_to_bv 64 hd); C4 (Z_to_bv 64 jih); C4 (Z_to_bv 64 hs)] ->
    rw_cells psegs m (S + 152) [C8 (Z_to_bv 64 ss)] -> rw_cells psegs m (S + 172) [C4 (Z_to_bv 64 ss)] ->
    rw_cells psegs m (S + 180) [C4 (Z_to_bv 64 0)] -> rw_cells psegs m (hd + 2 * (hs - 1)) [C2 jhl] ->
    shz0 psegs m pv 112 -> shz0 psegs m S 5968 -> shz0 psegs m hd (2 * hs) ->
    0 < za < 2 ^ 64 -> 0 < zf < 2 ^ 64 -> drk_status_ok st -> 0 < dp < 2 ^ 64 -> 0 <= dl < 2 ^ 31 ->
    0 < wsz <= dl -> 0 <= jih < 2 ^ 32 -> 0 <= ss < 2 ^ 32 ->
    (forall (m' : mem) (jA j40 j48 j56 j64 jB : list byte) (t0 a3 a4 a5 a7 : word),
       munch [(sp - 304, sp); (S + 48, S + 52); (hd + 2 * (hs - 1), hd + 2 * hs)] m m' -> wmono psegs m m' ->
       mem_inv psegs m' -> rt_cellsA m' -> stk psegs m' lo (sp - 304) ->
       asdA_cframe sp m' jA j40 j48 j56 j64 jB dp dl pv x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       rw_cells psegs m' (pv + 56) (asd_strm S za zf) -> rw_cells psegs m' S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 st)] ->
       rw_cells psegs m' (S + 48) [C4 (Z_to_bv 64 0)] -> rw_cells psegs m' (S + 80) [C4 (Z_to_bv 64 wsz)] ->
       rw_cells psegs m' (S + 120) [C8 (Z_to_bv 64 hd); C4 (Z_to_bv 64 jih); C4 (Z_to_bv 64 hs)] ->
       rw_cells psegs m' (S + 152) [C8 (Z_to_bv 64 ss)] -> rw_cells psegs m' (S + 172) [C4 (Z_to_bv 64 ss)] ->
       rw_cells psegs m' (S + 180) [C4 (Z_to_bv 64 0)] -> rw_cells psegs m' (hd + 2 * (hs - 1)) [C2 (Z_to_bv 64 0)] ->
       shz0 psegs m' pv 112 -> shz0 psegs m' S 5968 -> shz0 psegs m' hd (2 * hs) ->
       evtF psegs RNG Q
         (MS (mkR (Z_to_bv 64 A_SD_RA_MS) (Z_to_bv 64 (sp - 304)) x3 x4 t0 x6 x7 (Z_to_bv 64 SHB) (Z_to_bv 64 S)
                  (Z_to_bv 64 hd) (Z_to_bv 64 0) (Z_to_bv 64 (2 * (hs - 1))) a3 a4 a5
                  (Z_to_bv 64 (shadow_of (pv + 56))) a7
                  (Z_to_bv 64 (shadow_of (S + 172))) (Z_to_bv 64 (shadow_of (S + 152))) (Z_to_bv 64 (S + 80))
                  (Z_to_bv 64 (S + 172)) (Z_to_bv 64 (S + 152)) (Z_to_bv 64 (S + 5932)) (Z_to_bv 64 (S + 180))
                  (Z_to_bv 64 (S + 48)) (Z_to_bv 64 0) (Z_to_bv 64 (shadow_of (S + 48))) x28 x29 x30 x31)
             F (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.A6A_ASAN_MEMSET) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 dl) x13 x14 x15 x16
               x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_SD) fc None m (seg_rom psegs)).

(** [asdA_clr]: back from the memset: slid := 0 (zlib 1.4), strstart := block_start := insert := 0, the cut (the
    dictionary's last w_size bytes), next_in / avail_in saved and set; at fill_window's entry with a0 = S,
    ra = A_SD_RA_FW; s2 = S + 180, a5 = pv + 8 *)
Definition asdA_clr : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (dp dl wsz nxt avl bs ss ins sld : Z) (jA j40 j48 j56 j64 jB : list byte)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    asdA_geo sp lo pv S -> asdA_fp RNG sp pv S ->
    stk psegs m lo (sp - 304) -> mem_inv psegs m -> rt_cellsA m ->
    asdA_cframe sp m jA j40 j48 j56 j64 jB dp dl pv x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    rw_cells psegs m pv [C8 (Z_to_bv 64 nxt); C4 (Z_to_bv 64 avl)] -> rw_cells psegs m (S + 80) [C4 (Z_to_bv 64 wsz)] ->
    rw_cells psegs m (S + 152) [C8 (Z_to_bv 64 bs)] -> rw_cells psegs m (S + 172) [C4 (Z_to_bv 64 ss)] ->
    rw_cells psegs m (S + 5932) [C4 (Z_to_bv 64 ins)] -> rw_cells psegs m (S + 5960) [C4 (Z_to_bv 64 sld)] ->
    shz0 psegs m pv 112 -> shz0 psegs m S 5968 ->
    0 < dp < 2 ^ 64 -> 0 <= dl < 2 ^ 31 -> 0 < wsz <= dl -> 0 <= nxt < 2 ^ 64 -> -2 ^ 31 <= avl < 2 ^ 31 -> dp + dl < 2 ^ 64 ->
    (forall (m' : mem) (jB' : list byte) (a3 : word),
       munch [(sp - 304, sp); (pv, pv + 12); (S + 152, S + 160); (S + 172, S + 176); (S + 5932, S + 5936);
              (S + 5960, S + 5964)] m m' ->
       wmono psegs m m' -> mem_inv psegs m' -> rt_cellsA m' -> stk psegs m' lo (sp - 304) ->
       asdA_fwframe sp m' jA (C8 (Z_to_bv 64 nxt)) (C8 (Z_to_bv 64 (shadow_of pv))) (C8 (Z_to_bv 64 avl))
         (C8 (Z_to_bv 64 (shadow_of (pv + 8)))) (C8 (Z_to_bv 64 (pv + 8))) jB' (C8 (Z_to_bv 64 pv))
         x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       rw_cells psegs m' pv [C8 (Z_to_bv 64 (dp + (dl - wsz))); C4 (Z_to_bv 64 wsz)] ->
       rw_cells psegs m' (S + 80) [C4 (Z_to_bv 64 wsz)] -> rw_cells psegs m' (S + 152) [C8 (Z_to_bv 64 0)] ->
       rw_cells psegs m' (S + 172) [C4 (Z_to_bv 64 0)] -> rw_cells psegs m' (S + 5932) [C4 (Z_to_bv 64 0)] ->
       rw_cells psegs m' (S + 5960) [C4 (Z_to_bv 64 0)] ->
       shz0 psegs m' pv 112 -> shz0 psegs m' S 5968 ->
       evtF psegs RNG Q
         (MS (mkR (Z_to_bv 64 A_SD_RA_FW) (Z_to_bv 64 (sp - 304)) y3 y4 y5 y6 y7 (Z_to_bv 64 SHB) (Z_to_bv 64 S)
                  (Z_to_bv 64 S) (Z_to_bv 64 (dp + (dl - wsz))) (Z_to_bv 64 wsz) a3 y14 (Z_to_bv 64 (pv + 8)) y16 y17
                  (Z_to_bv 64 (S + 180)) (Z_to_bv 64 (shadow_of (S + 152))) (Z_to_bv 64 (S + 80))
                  (Z_to_bv 64 (S + 172)) (Z_to_bv 64 (S + 152)) (Z_to_bv 64 (S + 5932)) (Z_to_bv 64 (S + 180))
                  (Z_to_bv 64 (S + 48)) (Z_to_bv 64 0) (Z_to_bv 64 (shadow_of (S + 48))) y28 y29 y30 y31)
             F (Z_to_bv 64 AddrA.f_fill_window) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 304)) y3 y4 y5 y6 y7 (Z_to_bv 64 SHB) (Z_to_bv 64 S) y10 y11 y12 y13 y14 y15 y16
               y17 (Z_to_bv 64 (shadow_of (S + 172))) (Z_to_bv 64 (shadow_of (S + 152))) (Z_to_bv 64 (S + 80))
               (Z_to_bv 64 (S + 172)) (Z_to_bv 64 (S + 152)) (Z_to_bv 64 (S + 5932)) (Z_to_bv 64 (S + 180))
               (Z_to_bv 64 (S + 48)) (Z_to_bv 64 0) (Z_to_bv 64 (shadow_of (S + 48))) y28 y29 y30 y31)
          F (Z_to_bv 64 A_SD_RA_MS) fc None m (seg_rom psegs)).

End Stmts.
