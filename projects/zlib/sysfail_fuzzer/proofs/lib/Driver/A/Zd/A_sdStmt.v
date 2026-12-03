(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Segs6a RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require Import A_drkStmtS.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA.

Definition A_SD : Z := AddrAS.f_deflateSetDictionary.

Definition A_SD_RA_ADL : Z := AddrAS.f_deflateSetDictionary + 0x1dc.
Definition A_SD_RA_FW : Z := AddrAS.f_deflateSetDictionary + 0x2d0.

Definition asd_dp (dp dl wsz : Z) : Z := if wsz <=? dl then dp + (dl - wsz) else dp.
Definition asd_dl (dl wsz : Z) : Z := if wsz <=? dl then wsz else dl.

Definition asdA_frame (sp : Z) (m : mem) (jA : list byte) (c40 c48 c56 c64 : cell) (jB : list byte) (c176 : cell)
    (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : Prop :=
  rw_cells psegsAS m (sp - 304) [CB 48 jA; c40; c48; c56; c64; CB 112 jB; c176; C8 x27; C8 x26; C8 x25; C8 x24;
                               C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].

Definition asdA_fwframe (sp : Z) (m : mem) (jA : list byte) (c40 c48 c56 c64 c80 : cell) (jB : list byte) (c176 : cell)
    (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : Prop :=
  rw_cells psegsAS m (sp - 304) [CB 48 jA; c40; c48; c56; c64; c80; CB 104 jB; c176; C8 x27; C8 x26; C8 x25; C8 x24;
                               C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].

Definition asdA_geo (sp lo pv S : Z) : Prop :=
  lo + 304 <= sp /\ sp mod 16 = 0 /\ sp <= 2 ^ 47 /\ HIGHMEM_LO <= sp - 304
  /\ 0 < pv /\ pv mod 8 = 0 /\ amem_rng pv 112 /\ (pv + 112 <= lo \/ sp <= pv)
  /\ 0 < S /\ S mod 8 = 0 /\ amem_rng S 5968 /\ (S + 5968 <= lo \/ sp <= S)
  /\ (pv + 112 <= S \/ S + 5968 <= pv) /\ AddrAS.img_hi <= S /\ AddrAS.img_hi <= pv /\ AddrAS.img_hi <= lo.

Definition asdA_fp (RNG : footprint) (sp pv S : Z) : Prop :=
  rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) /\ rng RNG (sp - 304) 304
  /\ rng RNG pv 112 /\ rng RNG (shadow_of pv) 14
  /\ rng RNG S 5968 /\ rng RNG (shadow_of S) 746.

Definition asd_strm (S za zf : Z) : list cell := [C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 za); C8 (Z_to_bv 64 zf)].

Section Stmts.
Context {rc : runConstT}.

Definition asdA_bad : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (za zf st dp dl wr la : Z)
         (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    asdA_geo sp lo pv S -> asdA_fp RNG sp pv S ->
    stk psegsAS m lo sp -> mem_inv psegsAS m -> rt_cellsA m ->
    rw_cells psegsAS m (pv + 56) (asd_strm S za zf) ->
    rw_cells psegsAS m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 st)] -> rw_cells psegsAS m (S + 48) [C4 (Z_to_bv 64 wr)] ->
    rw_cells psegsAS m (S + 180) [C4 (Z_to_bv 64 la)] ->
    shz0 psegsAS m pv 112 -> shz0 psegsAS m S 5968 ->
    0 < za < 2 ^ 64 -> 0 < zf < 2 ^ 64 -> drk_status_ok st -> 0 <= dp < 2 ^ 64 -> 0 <= dl < 2 ^ 31 ->
    -2 ^ 31 <= wr < 2 ^ 31 -> -2 ^ 31 <= la < 2 ^ 31 ->
    (dp = 0 \/ wr = 2 \/ (wr = 1 /\ st <> 42) \/ la <> 0) ->
    (forall (m' : mem) (t0 a1 a2 a4 a5 a6 a7 : word),
       munch [(sp - 304, sp)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> rt_cellsA m' -> stk psegsAS m' lo sp ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 t0 x6 x7 x8 x9 (Z_to_bv 64 (-2)) a1 a2 (Z_to_bv 64 (-2)) a4 a5 a6 a7
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 dl) x13 x14 x15 x16
               x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_SD) fc None m (seg_rom psegsAS)).

Definition asdA_enter1 : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (za zf dp dl adl : Z)
         (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    asdA_geo sp lo pv S -> asdA_fp RNG sp pv S ->
    stk psegsAS m lo sp -> mem_inv psegsAS m -> rt_cellsA m ->
    rw_cells psegsAS m (pv + 56) (asd_strm S za zf) -> rw_cells psegsAS m (pv + 96) [C8 (Z_to_bv 64 adl)] ->
    rw_cells psegsAS m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 42)] -> rw_cells psegsAS m (S + 48) [C4 (Z_to_bv 64 1)] ->
    rw_cells psegsAS m (S + 180) [C4 (Z_to_bv 64 0)] ->
    shz0 psegsAS m pv 112 -> shz0 psegsAS m S 5968 ->
    0 < za < 2 ^ 64 -> 0 < zf < 2 ^ 64 -> 0 < dp < 2 ^ 64 -> 0 <= dl < 2 ^ 31 -> 0 <= adl < 2 ^ 64 ->
    (forall (m' : mem) (jA j40 j48 j56 j64 jB : list byte) (t0 a3 a4 a5 a6 a7 : word),
       munch [(sp - 304, sp)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> rt_cellsA m' -> stk psegsAS m' lo (sp - 304) ->
       asdA_frame sp m' jA (CB 8 j40) (CB 8 j48) (CB 8 j56) (CB 8 j64) jB (C8 (Z_to_bv 64 pv))
         x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       rw_cells psegsAS m' (pv + 56) (asd_strm S za zf) -> rw_cells psegsAS m' (pv + 96) [C8 (Z_to_bv 64 adl)] ->
       rw_cells psegsAS m' S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 42)] -> rw_cells psegsAS m' (S + 48) [C4 (Z_to_bv 64 1)] ->
       rw_cells psegsAS m' (S + 180) [C4 (Z_to_bv 64 0)] ->
       shz0 psegsAS m' pv 112 -> shz0 psegsAS m' S 5968 ->
       evtF psegsAS RNG Q
         (MS (mkR (Z_to_bv 64 A_SD_RA_ADL) (Z_to_bv 64 (sp - 304)) x3 x4 t0 x6 x7 (Z_to_bv 64 SHB) (Z_to_bv 64 S)
                  (Z_to_bv 64 adl) (Z_to_bv 64 dp) (Z_to_bv 64 dl) a3 a4 a5 a6 a7
                  (Z_to_bv 64 dp) (Z_to_bv 64 (shadow_of (pv + 96))) (Z_to_bv 64 (pv + 96)) (Z_to_bv 64 dl)
                  (Z_to_bv 64 (S + 180)) (Z_to_bv 64 (S + 5932)) x24 (Z_to_bv 64 (S + 48)) (Z_to_bv 64 1)
                  (Z_to_bv 64 (shadow_of (S + 48))) x28 x29 x30 x31)
             F (Z_to_bv 64 AddrAS.f_adler32) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 dl) x13 x14 x15 x16
               x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_SD) fc None m (seg_rom psegsAS)).

Definition asdA_adl : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (dp dl ad wsz nxt avl adl0 : Z) (jA j40 j48 j56 j64 jB : list byte)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y24 y28 y29 y30 y31 : word),
    asdA_geo sp lo pv S -> asdA_fp RNG sp pv S ->
    stk psegsAS m lo (sp - 304) -> mem_inv psegsAS m -> rt_cellsA m ->
    asdA_frame sp m jA (CB 8 j40) (CB 8 j48) (CB 8 j56) (CB 8 j64) jB (C8 (Z_to_bv 64 pv))
      x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    rw_cells psegsAS m pv [C8 (Z_to_bv 64 nxt); C4 (Z_to_bv 64 avl)] -> rw_cells psegsAS m (pv + 96) [C8 (Z_to_bv 64 adl0)] ->
    rw_cells psegsAS m (S + 48) [C4 (Z_to_bv 64 1)] -> rw_cells psegsAS m (S + 80) [C4 (Z_to_bv 64 wsz)] ->
    shz0 psegsAS m pv 112 -> shz0 psegsAS m S 5968 ->
    0 < dp < 2 ^ 64 -> 0 <= dl < 2 ^ 31 -> 0 <= ad < 2 ^ 64 -> 0 < wsz < 2 ^ 31 -> 0 <= nxt < 2 ^ 64 ->
    -2 ^ 31 <= avl < 2 ^ 31 -> dp + dl < 2 ^ 64 ->
    (forall (m' : mem) (jB' : list byte) (a3 : word),
       munch [(sp - 304, sp); (pv, pv + 12); (pv + 96, pv + 104); (S + 48, S + 52)] m m' -> wmono psegsAS m m' ->
       mem_inv psegsAS m' -> rt_cellsA m' -> stk psegsAS m' lo (sp - 304) ->
       asdA_fwframe sp m' jA (C8 (Z_to_bv 64 nxt)) (C8 (Z_to_bv 64 (shadow_of pv))) (C8 (Z_to_bv 64 avl))
         (C8 (Z_to_bv 64 (shadow_of (pv + 8)))) (C8 (Z_to_bv 64 (pv + 8))) jB' (C8 (Z_to_bv 64 pv))
         x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       rw_cells psegsAS m' pv [C8 (Z_to_bv 64 (asd_dp dp dl wsz)); C4 (Z_to_bv 64 (asd_dl dl wsz))] ->
       rw_cells psegsAS m' (pv + 96) [C8 (Z_to_bv 64 ad)] ->
       rw_cells psegsAS m' (S + 48) [C4 (Z_to_bv 64 0)] -> rw_cells psegsAS m' (S + 80) [C4 (Z_to_bv 64 wsz)] ->
       shz0 psegsAS m' pv 112 -> shz0 psegsAS m' S 5968 ->
       evtF psegsAS RNG Q
         (MS (mkR (Z_to_bv 64 A_SD_RA_FW) (Z_to_bv 64 (sp - 304)) y3 y4 y5 y6 y7 (Z_to_bv 64 SHB) (Z_to_bv 64 S)
                  (Z_to_bv 64 S) (Z_to_bv 64 (asd_dp dp dl wsz)) (Z_to_bv 64 (asd_dl dl wsz)) a3 y14
                  (Z_to_bv 64 (pv + 8)) y16 y17
                  (Z_to_bv 64 (S + 180)) (Z_to_bv 64 (shadow_of (pv + 96))) (Z_to_bv 64 (S + 80)) (Z_to_bv 64 dl)
                  (Z_to_bv 64 (S + 180)) (Z_to_bv 64 (S + 5932)) y24 (Z_to_bv 64 (S + 48)) (Z_to_bv 64 1)
                  (Z_to_bv 64 (shadow_of (S + 48))) y28 y29 y30 y31)
             F (Z_to_bv 64 AddrAS.f_fill_window) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 304)) y3 y4 y5 y6 y7 (Z_to_bv 64 SHB) (Z_to_bv 64 S) (Z_to_bv 64 ad)
               y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 dp) (Z_to_bv 64 (shadow_of (pv + 96))) (Z_to_bv 64 (pv + 96)) (Z_to_bv 64 dl)
               (Z_to_bv 64 (S + 180)) (Z_to_bv 64 (S + 5932)) y24 (Z_to_bv 64 (S + 48)) (Z_to_bv 64 1)
               (Z_to_bv 64 (shadow_of (S + 48))) y28 y29 y30 y31)
          F (Z_to_bv 64 A_SD_RA_ADL) fc None m (seg_rom psegsAS)).

Definition asdA_enter0n : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (za zf st dp dl wr wsz nxt avl bs ss : Z)
         (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    asdA_geo sp lo pv S -> asdA_fp RNG sp pv S ->
    stk psegsAS m lo sp -> mem_inv psegsAS m -> rt_cellsA m ->
    rw_cells psegsAS m (pv + 56) (asd_strm S za zf) -> rw_cells psegsAS m pv [C8 (Z_to_bv 64 nxt); C4 (Z_to_bv 64 avl)] ->
    rw_cells psegsAS m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 st)] -> rw_cells psegsAS m (S + 48) [C4 (Z_to_bv 64 wr)] ->
    rw_cells psegsAS m (S + 80) [C4 (Z_to_bv 64 wsz)] ->
    rw_cells psegsAS m (S + 152) [C8 (Z_to_bv 64 bs)] -> rw_cells psegsAS m (S + 172) [C4 (Z_to_bv 64 ss)] ->
    rw_cells psegsAS m (S + 180) [C4 (Z_to_bv 64 0)] ->
    shz0 psegsAS m pv 112 -> shz0 psegsAS m S 5968 ->
    0 < za < 2 ^ 64 -> 0 < zf < 2 ^ 64 -> drk_status_ok st -> 0 < dp < 2 ^ 64 -> 0 <= dl < 2 ^ 31 ->
    -2 ^ 31 <= wr < 2 ^ 31 -> wr <> 1 -> wr <> 2 -> 0 < wsz < 2 ^ 31 -> 0 <= nxt < 2 ^ 64 -> -2 ^ 31 <= avl < 2 ^ 31 ->
    dp + dl < 2 ^ 64 -> (dl < wsz \/ wr <> 0) -> 0 <= bs < 2 ^ 64 -> 0 <= ss < 2 ^ 32 -> (wr = 0 -> bs = ss) ->
    (forall (m' : mem) (jA jB : list byte) (t0 a3 a4 a6 a7 s3 s5 s6 s8 : word),
       munch [(sp - 304, sp); (pv, pv + 12); (S + 48, S + 52)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       rt_cellsA m' -> stk psegsAS m' lo (sp - 304) ->
       asdA_fwframe sp m' jA (C8 (Z_to_bv 64 nxt)) (C8 (Z_to_bv 64 (shadow_of pv))) (C8 (Z_to_bv 64 avl))
         (C8 (Z_to_bv 64 (shadow_of (pv + 8)))) (C8 (Z_to_bv 64 (pv + 8))) jB (C8 (Z_to_bv 64 pv))
         x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       rw_cells psegsAS m' (pv + 56) (asd_strm S za zf) ->
       rw_cells psegsAS m' pv [C8 (Z_to_bv 64 (asd_dp dp dl wsz)); C4 (Z_to_bv 64 (asd_dl dl wsz))] ->
       rw_cells psegsAS m' S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 st)] -> rw_cells psegsAS m' (S + 48) [C4 (Z_to_bv 64 0)] ->
       rw_cells psegsAS m' (S + 80) [C4 (Z_to_bv 64 wsz)] ->
       rw_cells psegsAS m' (S + 152) [C8 (Z_to_bv 64 bs)] -> rw_cells psegsAS m' (S + 172) [C4 (Z_to_bv 64 ss)] ->
       rw_cells psegsAS m' (S + 180) [C4 (Z_to_bv 64 0)] ->
       shz0 psegsAS m' pv 112 -> shz0 psegsAS m' S 5968 ->
       evtF psegsAS RNG Q
         (MS (mkR (Z_to_bv 64 A_SD_RA_FW) (Z_to_bv 64 (sp - 304)) x3 x4 t0 x6 x7 (Z_to_bv 64 SHB) (Z_to_bv 64 S)
                  (Z_to_bv 64 S) (Z_to_bv 64 (asd_dp dp dl wsz)) (Z_to_bv 64 (asd_dl dl wsz)) a3 a4
                  (Z_to_bv 64 (pv + 8)) a6 a7
                  (Z_to_bv 64 (S + 180)) s3 (Z_to_bv 64 (S + 80)) s5 s6 (Z_to_bv 64 (S + 5932)) s8
                  (Z_to_bv 64 (S + 48)) (Z_to_bv 64 wr) (Z_to_bv 64 (shadow_of (S + 48))) x28 x29 x30 x31)
             F (Z_to_bv 64 AddrAS.f_fill_window) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 dl) x13 x14 x15 x16
               x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_SD) fc None m (seg_rom psegsAS)).

Definition asdA_bad0 : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (za zf st dp dl bs ss : Z)
         (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    asdA_geo sp lo pv S -> asdA_fp RNG sp pv S ->
    stk psegsAS m lo sp -> mem_inv psegsAS m -> rt_cellsA m ->
    rw_cells psegsAS m (pv + 56) (asd_strm S za zf) ->
    rw_cells psegsAS m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 st)] -> rw_cells psegsAS m (S + 48) [C4 (Z_to_bv 64 0)] ->
    rw_cells psegsAS m (S + 152) [C8 (Z_to_bv 64 bs)] -> rw_cells psegsAS m (S + 172) [C4 (Z_to_bv 64 ss)] ->
    rw_cells psegsAS m (S + 180) [C4 (Z_to_bv 64 0)] ->
    shz0 psegsAS m pv 112 -> shz0 psegsAS m S 5968 ->
    0 < za < 2 ^ 64 -> 0 < zf < 2 ^ 64 -> drk_status_ok st -> 0 < dp < 2 ^ 64 -> 0 <= dl < 2 ^ 31 ->
    0 <= bs < 2 ^ 64 -> 0 <= ss < 2 ^ 32 -> bs <> ss ->
    (forall (m' : mem) (t0 a1 a2 a4 a5 a6 a7 : word),
       munch [(sp - 304, sp)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> rt_cellsA m' -> stk psegsAS m' lo sp ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 t0 x6 x7 x8 x9 (Z_to_bv 64 (-2)) a1 a2 (Z_to_bv 64 (-2)) a4 a5 a6 a7
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 dl) x13 x14 x15 x16
               x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_SD) fc None m (seg_rom psegsAS)).

End Stmts.
