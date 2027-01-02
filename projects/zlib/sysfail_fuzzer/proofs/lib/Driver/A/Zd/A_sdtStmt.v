(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Segs6a RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require Import A_sdStmt.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA.

Definition asdA_tframe (sp : Z) (m : mem) (jA : list byte) (nxt avl pv S wr : Z) (jC : list byte)
    (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : Prop :=
  rw_cells psegsAS m (sp - 304)
    [CB 48 jA; C8 (Z_to_bv 64 nxt); C8 (Z_to_bv 64 (shadow_of pv)); C8 (Z_to_bv 64 avl);
     C8 (Z_to_bv 64 (shadow_of (pv + 8))); C8 (Z_to_bv 64 (pv + 8)); C8 (Z_to_bv 64 (S + 5932));
     C8 (Z_to_bv 64 (shadow_of (S + 48)));
     C8 (Z_to_bv 64 wr); C8 (Z_to_bv 64 (S + 48)); CB 72 jC; C8 (Z_to_bv 64 pv);
     C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].

Section Stmts.
Context {rc : runConstT}.

Definition asdA_tail : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (nxt avl wr la ss bs x160 x168 x176 x184 ins w0 cn ca : Z) (jA jC : list byte)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y8 y11 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y25 y26 y27 y28 y29 y30 y31 : word),
    asdA_geo sp lo pv S -> asdA_fp RNG sp pv S ->
    stk psegsAS m lo (sp - 304) -> mem_inv psegsAS m -> rt_cellsA m ->
    asdA_tframe sp m jA nxt avl pv S wr jC x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    rw_cells psegsAS m pv [C8 (Z_to_bv 64 cn); C4 (Z_to_bv 64 ca)] -> rw_cells psegsAS m (S + 48) [C4 (Z_to_bv 64 w0)] ->
    rw_cells psegsAS m (S + 152) [C8 (Z_to_bv 64 bs); C4 (Z_to_bv 64 x160)] ->
    rw_cells psegsAS m (S + 168) [C4 (Z_to_bv 64 x168); C4 (Z_to_bv 64 ss); C4 (Z_to_bv 64 x176); C4 (Z_to_bv 64 la);
                                C4 (Z_to_bv 64 x184)] ->
    rw_cells psegsAS m (S + 5932) [C4 (Z_to_bv 64 ins)] ->
    shz0 psegsAS m pv 112 -> shz0 psegsAS m S 5968 ->
    0 <= nxt < 2 ^ 64 -> -2 ^ 31 <= avl < 2 ^ 31 -> -2 ^ 31 <= wr < 2 ^ 31 -> 0 <= la < 2 ^ 31 -> 0 <= ss < 2 ^ 31 ->
    0 <= ss + la < 2 ^ 31 ->
    (forall (m' : mem) (t0 a1 a2 a3 a4 a5 a6 a7 : word),
       munch [(pv, pv + 12); (S + 48, S + 52); (S + 152, S + 164); (S + 168, S + 188); (S + 5932, S + 5936)] m m' -> wmono psegsAS m m' ->
       mem_inv psegsAS m' -> rt_cellsA m' -> stk psegsAS m' lo sp ->
       rw_cells psegsAS m' pv [C8 (Z_to_bv 64 nxt); C4 (Z_to_bv 64 avl)] -> rw_cells psegsAS m' (S + 48) [C4 (Z_to_bv 64 wr)] ->
       rw_cells psegsAS m' (S + 152) [C8 (Z_to_bv 64 (ss + la)); C4 (Z_to_bv 64 2)] ->
       rw_cells psegsAS m' (S + 168) [C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 (ss + la)); C4 (Z_to_bv 64 x176); C4 (Z_to_bv 64 0);
                                    C4 (Z_to_bv 64 2)] ->
       rw_cells psegsAS m' (S + 5932) [C4 (Z_to_bv 64 la)] ->
       shz0 psegsAS m' pv 112 -> shz0 psegsAS m' S 5968 ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 t0 y6 y7 x8 x9 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31) F (ret_pc x1) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 304)) y3 y4 y5 y6 y7 (Z_to_bv 64 SHB) (Z_to_bv 64 S) (Z_to_bv 64 pv) y11
               (Z_to_bv 64 la) y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 (Z_to_bv 64 (shadow_of (S + 180))) y25
               y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 (AddrAS.f_deflateSetDictionary + 0x5c0)) fc None m (seg_rom psegsAS)).

Definition asdA_tail0 : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (nxt avl wr la ss bs x160 x168 x176 x184 ins w0 cn ca : Z) (jA jC : list byte)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y8 y10 y11 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y25 y26 y27 y28 y29 y30 y31 : word),
    asdA_geo sp lo pv S -> asdA_fp RNG sp pv S ->
    stk psegsAS m lo (sp - 304) -> mem_inv psegsAS m -> rt_cellsA m ->
    asdA_tframe sp m jA nxt avl pv S wr jC x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    rw_cells psegsAS m pv [C8 (Z_to_bv 64 cn); C4 (Z_to_bv 64 ca)] -> rw_cells psegsAS m (S + 48) [C4 (Z_to_bv 64 w0)] ->
    rw_cells psegsAS m (S + 152) [C8 (Z_to_bv 64 bs); C4 (Z_to_bv 64 x160)] ->
    rw_cells psegsAS m (S + 168) [C4 (Z_to_bv 64 x168); C4 (Z_to_bv 64 ss); C4 (Z_to_bv 64 x176); C4 (Z_to_bv 64 la);
                                C4 (Z_to_bv 64 x184)] ->
    rw_cells psegsAS m (S + 5932) [C4 (Z_to_bv 64 ins)] ->
    shz0 psegsAS m pv 112 -> shz0 psegsAS m S 5968 ->
    0 <= nxt < 2 ^ 64 -> -2 ^ 31 <= avl < 2 ^ 31 -> -2 ^ 31 <= wr < 2 ^ 31 -> 0 <= la < 2 ^ 31 -> 0 <= ss < 2 ^ 31 ->
    0 <= ss + la < 2 ^ 31 ->
    (forall (m' : mem) (t0 a1 a2 a3 a4 a5 a6 a7 : word),
       munch [(pv, pv + 12); (S + 48, S + 52); (S + 152, S + 164); (S + 168, S + 188); (S + 5932, S + 5936)] m m' -> wmono psegsAS m m' ->
       mem_inv psegsAS m' -> rt_cellsA m' -> stk psegsAS m' lo sp ->
       rw_cells psegsAS m' pv [C8 (Z_to_bv 64 nxt); C4 (Z_to_bv 64 avl)] -> rw_cells psegsAS m' (S + 48) [C4 (Z_to_bv 64 wr)] ->
       rw_cells psegsAS m' (S + 152) [C8 (Z_to_bv 64 (ss + la)); C4 (Z_to_bv 64 2)] ->
       rw_cells psegsAS m' (S + 168) [C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 (ss + la)); C4 (Z_to_bv 64 x176); C4 (Z_to_bv 64 0);
                                    C4 (Z_to_bv 64 2)] ->
       rw_cells psegsAS m' (S + 5932) [C4 (Z_to_bv 64 la)] ->
       shz0 psegsAS m' pv 112 -> shz0 psegsAS m' S 5968 ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 t0 y6 y7 x8 x9 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31) F (ret_pc x1) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 304)) y3 y4 y5 y6 y7 (Z_to_bv 64 SHB) (Z_to_bv 64 S) y10 y11
               (Z_to_bv 64 la) y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 (Z_to_bv 64 (shadow_of (S + 180))) y25
               y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 (AddrAS.f_deflateSetDictionary + 0x5bc)) fc None m (seg_rom psegsAS)).

End Stmts.
