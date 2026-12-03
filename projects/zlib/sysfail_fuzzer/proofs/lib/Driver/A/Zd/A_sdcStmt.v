(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Segs6a RtCellsA Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require Import A_drkStmt A_sdStmt.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA.

 
Definition A_SD_RA_MS : Z := AddrAS.f_deflateSetDictionary + 0x7b8.

 
Definition asdA_hgeo (sp lo pv S hd hs : Z) : Prop :=
  0 < hd /\ hd mod 8 = 0 /\ amem_rng hd (2 * hs) /\ (hd + 2 * hs <= lo \/ sp <= hd)
  /\ (hd + 2 * hs <= S \/ S + 5968 <= hd) /\ (hd + 2 * hs <= pv \/ pv + 112 <= hd) /\ AddrAS.img_hi <= hd
  /\ 256 <= hs <= 65536.
Definition asdA_hfp (RNG : footprint) (hd hs : Z) : Prop :=
  rng RNG hd (2 * hs) /\ rng RNG (shadow_of hd) (Z.of_nat (nshz hd (2 * hs))).



Definition asdA_cframe (sp : Z) (m : mem) (jA j40 j48 j56 j64 jB : list byte) (dp dl pv : Z)
    (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : Prop :=
  rw_cells psegsAS m (sp - 304) [CB 48 jA; CB 8 j40; CB 8 j48; CB 8 j56; CB 8 j64; CB 96 jB; C8 (Z_to_bv 64 dp);
                               C8 (Z_to_bv 64 dl); C8 (Z_to_bv 64 pv); C8 x27; C8 x26; C8 x25; C8 x24;
                               C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].

Section Stmts.
Context {rc : runConstT}.



Definition asdA_enter0c : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (za zf st dp dl wsz hd hs jih ss : Z) (jhl : word)
         (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    asdA_geo sp lo pv S -> asdA_fp RNG sp pv S -> asdA_hgeo sp lo pv S hd hs -> asdA_hfp RNG hd hs ->
    stk psegsAS m lo sp -> mem_inv psegsAS m -> rt_cellsA m ->
    rw_cells psegsAS m (pv + 56) (asd_strm S za zf) -> rw_cells psegsAS m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 st)] ->
    rw_cells psegsAS m (S + 48) [C4 (Z_to_bv 64 0)] -> rw_cells psegsAS m (S + 80) [C4 (Z_to_bv 64 wsz)] ->
    rw_cells psegsAS m (S + 120) [C8 (Z_to_bv 64 hd); C4 (Z_to_bv 64 jih); C4 (Z_to_bv 64 hs)] ->
    rw_cells psegsAS m (S + 152) [C8 (Z_to_bv 64 ss)] -> rw_cells psegsAS m (S + 172) [C4 (Z_to_bv 64 ss)] ->
    rw_cells psegsAS m (S + 180) [C4 (Z_to_bv 64 0)] -> rw_cells psegsAS m (hd + 2 * (hs - 1)) [C2 jhl] ->
    shz0 psegsAS m pv 112 -> shz0 psegsAS m S 5968 -> shz0 psegsAS m hd (2 * hs) ->
    0 < za < 2 ^ 64 -> 0 < zf < 2 ^ 64 -> drk_status_ok st -> 0 < dp < 2 ^ 64 -> 0 <= dl < 2 ^ 31 ->
    0 < wsz <= dl -> 0 <= jih < 2 ^ 32 -> 0 <= ss < 2 ^ 32 ->
    (forall (m' : mem) (jA j40 j48 j56 j64 jB : list byte) (t0 a3 a4 a5 a7 : word),
       munch [(sp - 304, sp); (S + 48, S + 52); (hd + 2 * (hs - 1), hd + 2 * hs)] m m' -> wmono psegsAS m m' ->
       mem_inv psegsAS m' -> rt_cellsA m' -> stk psegsAS m' lo (sp - 304) ->
       asdA_cframe sp m' jA j40 j48 j56 j64 jB dp dl pv x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       rw_cells psegsAS m' (pv + 56) (asd_strm S za zf) -> rw_cells psegsAS m' S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 st)] ->
       rw_cells psegsAS m' (S + 48) [C4 (Z_to_bv 64 0)] -> rw_cells psegsAS m' (S + 80) [C4 (Z_to_bv 64 wsz)] ->
       rw_cells psegsAS m' (S + 120) [C8 (Z_to_bv 64 hd); C4 (Z_to_bv 64 jih); C4 (Z_to_bv 64 hs)] ->
       rw_cells psegsAS m' (S + 152) [C8 (Z_to_bv 64 ss)] -> rw_cells psegsAS m' (S + 172) [C4 (Z_to_bv 64 ss)] ->
       rw_cells psegsAS m' (S + 180) [C4 (Z_to_bv 64 0)] -> rw_cells psegsAS m' (hd + 2 * (hs - 1)) [C2 (Z_to_bv 64 0)] ->
       shz0 psegsAS m' pv 112 -> shz0 psegsAS m' S 5968 -> shz0 psegsAS m' hd (2 * hs) ->
       evtF psegsAS RNG Q
         (MS (mkR (Z_to_bv 64 A_SD_RA_MS) (Z_to_bv 64 (sp - 304)) x3 x4 t0 x6 x7 (Z_to_bv 64 SHB) (Z_to_bv 64 S)
                  (Z_to_bv 64 hd) (Z_to_bv 64 0) (Z_to_bv 64 (2 * (hs - 1))) a3 a4 a5
                  (Z_to_bv 64 (shadow_of (pv + 56))) a7
                  (Z_to_bv 64 (shadow_of (S + 172))) (Z_to_bv 64 (shadow_of (S + 152))) (Z_to_bv 64 (S + 80))
                  (Z_to_bv 64 (S + 172)) (Z_to_bv 64 (S + 152)) (Z_to_bv 64 (S + 5932)) (Z_to_bv 64 (S + 180))
                  (Z_to_bv 64 (S + 48)) (Z_to_bv 64 0) (Z_to_bv 64 (shadow_of (S + 48))) x28 x29 x30 x31)
             F (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.A6A_ASAN_MEMSET) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 dl) x13 x14 x15 x16
               x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_SD) fc None m (seg_rom psegsAS)).



Definition asdA_clr : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (dp dl wsz nxt avl bs ss ins sld : Z) (jA j40 j48 j56 j64 jB : list byte)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    asdA_geo sp lo pv S -> asdA_fp RNG sp pv S ->
    stk psegsAS m lo (sp - 304) -> mem_inv psegsAS m -> rt_cellsA m ->
    asdA_cframe sp m jA j40 j48 j56 j64 jB dp dl pv x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    rw_cells psegsAS m pv [C8 (Z_to_bv 64 nxt); C4 (Z_to_bv 64 avl)] -> rw_cells psegsAS m (S + 80) [C4 (Z_to_bv 64 wsz)] ->
    rw_cells psegsAS m (S + 152) [C8 (Z_to_bv 64 bs)] -> rw_cells psegsAS m (S + 172) [C4 (Z_to_bv 64 ss)] ->
    rw_cells psegsAS m (S + 5932) [C4 (Z_to_bv 64 ins)] -> rw_cells psegsAS m (S + 5960) [C4 (Z_to_bv 64 sld)] ->
    shz0 psegsAS m pv 112 -> shz0 psegsAS m S 5968 ->
    0 < dp < 2 ^ 64 -> 0 <= dl < 2 ^ 31 -> 0 < wsz <= dl -> 0 <= nxt < 2 ^ 64 -> -2 ^ 31 <= avl < 2 ^ 31 -> dp + dl < 2 ^ 64 ->
    (forall (m' : mem) (jB' : list byte) (a3 : word),
       munch [(sp - 304, sp); (pv, pv + 12); (S + 152, S + 160); (S + 172, S + 176); (S + 5932, S + 5936);
              (S + 5960, S + 5964)] m m' ->
       wmono psegsAS m m' -> mem_inv psegsAS m' -> rt_cellsA m' -> stk psegsAS m' lo (sp - 304) ->
       asdA_fwframe sp m' jA (C8 (Z_to_bv 64 nxt)) (C8 (Z_to_bv 64 (shadow_of pv))) (C8 (Z_to_bv 64 avl))
         (C8 (Z_to_bv 64 (shadow_of (pv + 8)))) (C8 (Z_to_bv 64 (pv + 8))) jB' (C8 (Z_to_bv 64 pv))
         x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       rw_cells psegsAS m' pv [C8 (Z_to_bv 64 (dp + (dl - wsz))); C4 (Z_to_bv 64 wsz)] ->
       rw_cells psegsAS m' (S + 80) [C4 (Z_to_bv 64 wsz)] -> rw_cells psegsAS m' (S + 152) [C8 (Z_to_bv 64 0)] ->
       rw_cells psegsAS m' (S + 172) [C4 (Z_to_bv 64 0)] -> rw_cells psegsAS m' (S + 5932) [C4 (Z_to_bv 64 0)] ->
       rw_cells psegsAS m' (S + 5960) [C4 (Z_to_bv 64 0)] ->
       shz0 psegsAS m' pv 112 -> shz0 psegsAS m' S 5968 ->
       evtF psegsAS RNG Q
         (MS (mkR (Z_to_bv 64 A_SD_RA_FW) (Z_to_bv 64 (sp - 304)) y3 y4 y5 y6 y7 (Z_to_bv 64 SHB) (Z_to_bv 64 S)
                  (Z_to_bv 64 S) (Z_to_bv 64 (dp + (dl - wsz))) (Z_to_bv 64 wsz) a3 y14 (Z_to_bv 64 (pv + 8)) y16 y17
                  (Z_to_bv 64 (S + 180)) (Z_to_bv 64 (shadow_of (S + 152))) (Z_to_bv 64 (S + 80))
                  (Z_to_bv 64 (S + 172)) (Z_to_bv 64 (S + 152)) (Z_to_bv 64 (S + 5932)) (Z_to_bv 64 (S + 180))
                  (Z_to_bv 64 (S + 48)) (Z_to_bv 64 0) (Z_to_bv 64 (shadow_of (S + 48))) y28 y29 y30 y31)
             F (Z_to_bv 64 AddrAS.f_fill_window) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 304)) y3 y4 y5 y6 y7 (Z_to_bv 64 SHB) (Z_to_bv 64 S) y10 y11 y12 y13 y14 y15 y16
               y17 (Z_to_bv 64 (shadow_of (S + 172))) (Z_to_bv 64 (shadow_of (S + 152))) (Z_to_bv 64 (S + 80))
               (Z_to_bv 64 (S + 172)) (Z_to_bv 64 (S + 152)) (Z_to_bv 64 (S + 5932)) (Z_to_bv 64 (S + 180))
               (Z_to_bv 64 (S + 48)) (Z_to_bv 64 0) (Z_to_bv 64 (shadow_of (S + 48))) y28 y29 y30 y31)
          F (Z_to_bv 64 A_SD_RA_MS) fc None m (seg_rom psegsAS)).

End Stmts.
