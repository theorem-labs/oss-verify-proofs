(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import A_drkStmtS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import A_sdStmt.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA.

 
Definition A_SD_RA_MS : Z := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_deflateSetDictionary + 0x35c.

 
Definition asdA_hgeo (sp lo pv S hd hs : Z) : Prop :=
  0 < hd /\ hd mod 8 = 0 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng hd (2 * hs) /\ (hd + 2 * hs <= lo \/ sp <= hd)
  /\ (hd + 2 * hs <= S \/ S + 5968 <= hd) /\ (hd + 2 * hs <= pv \/ pv + 112 <= hd) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= hd
  /\ 256 <= hs <= 65536.
Definition asdA_hfp (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (hd hs : Z) : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG hd (2 * hs) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of hd) (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz hd (2 * hs))).



Definition asdA_cframe (sp : Z) (m : mem) (jA jB : list byte) (pv S : Z)
    (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (sp - 288)
    [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 72 jA; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (S + 152)); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (S + 48))); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 0);
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (S + 48)); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (Z.shiftr (S + 5932) 3)); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (S + 5932)); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 40 jB;
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 pv); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 S); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (S + 172));
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x27; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x26; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x25; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x24; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x23; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x22; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x21; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x20; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x19; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x18; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x9; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x8; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x1].

Section Stmts.
Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.



Definition asdA_enter0c : Prop :=
  forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (za zf st dp dl wsz hd hs jih ss : Z) (jhl : word)
         (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_sdStmt.asdA_geo sp lo pv S -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_sdStmt.asdA_fp RNG sp pv S -> asdA_hgeo sp lo pv S hd hs -> asdA_hfp RNG hd hs ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m lo sp -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (pv + 56) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_sdStmt.asd_strm S za zf) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m S [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 pv); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 st)] ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (S + 48) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 0)] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (S + 80) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 wsz)] ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (S + 120) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 hd); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 jih); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 hs)] ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (S + 152) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 ss)] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (S + 172) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 ss)] ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (S + 180) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 0)] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (hd + 2 * (hs - 1)) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C2 jhl] ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m pv 112 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m S 5968 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m hd (2 * hs) ->
    0 < za < 2 ^ 64 -> 0 < zf < 2 ^ 64 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_drkStmtS.drk_status_ok st -> 0 < dp < 2 ^ 64 -> 0 <= dl < 2 ^ 31 ->
    0 < wsz <= dl -> 0 <= jih < 2 ^ 32 -> 0 <= ss < 2 ^ 32 ->
    (forall (m' : mem) (jA jB : list byte) (t0 t1 a3 a4 a5 a6 a7 : word),
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(sp - 288, sp); (S + 48, S + 52); (hd + 2 * (hs - 1), hd + 2 * hs)] m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m m' ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' lo (sp - 288) ->
       asdA_cframe sp m' jA jB pv S x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' (pv + 56) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_sdStmt.asd_strm S za zf) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' S [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 pv); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 st)] ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' (S + 48) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 0)] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' (S + 80) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 wsz)] ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' (S + 120) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 hd); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 jih); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 hs)] ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' (S + 152) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 ss)] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' (S + 172) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 ss)] ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' (S + 180) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 0)] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' (hd + 2 * (hs - 1)) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C2 (Z_to_bv 64 0)] ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' pv 112 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' S 5968 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' hd (2 * hs) ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR (Z_to_bv 64 A_SD_RA_MS) (Z_to_bv 64 (sp - 288)) x3 x4 t0 t1 x7
                  (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (S + 80))) x9
                  (Z_to_bv 64 hd) (Z_to_bv 64 0) (Z_to_bv 64 (2 * (hs - 1))) a3 a4 a5 a6 a7
                  (Z_to_bv 64 dp) (Z_to_bv 64 (S + 80)) (Z_to_bv 64 dl) x21
                  (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB) (Z_to_bv 64 0) x24 (Z_to_bv 64 (S + 180))
                  (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (S + 180))) (Z_to_bv 64 (S + 152)) x28 x29 x30 x31)
             F (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.A6A_ASAN_MEMSET) fc None m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS))) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 dl) x13 x14 x15 x16
               x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_sdStmt.A_SD) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).



Definition asdA_clr : Prop :=
  forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (dp dl wsz nxt avl bs ss ins sld : Z) (jA jB : list byte)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y21 y24 y28 y29 y30 y31 : word),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_sdStmt.asdA_geo sp lo pv S -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_sdStmt.asdA_fp RNG sp pv S ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m lo (sp - 288) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m ->
    asdA_cframe sp m jA jB pv S x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m pv [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 nxt); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 avl)] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (S + 80) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 wsz)] ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (S + 152) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 bs)] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (S + 172) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 ss)] ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (S + 5932) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 ins)] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (S + 5960) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 sld)] ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m pv 112 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m S 5968 ->
    0 < dp < 2 ^ 64 -> 0 <= dl < 2 ^ 31 -> 0 < wsz <= dl -> 0 <= nxt < 2 ^ 64 -> -2 ^ 31 <= avl < 2 ^ 31 -> dp + dl < 2 ^ 64 ->
    (forall (m' : mem) (jA' j40 j64 jB' : list byte) (t1 a2 a4 a5 : word),
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(sp - 288, sp); (pv, pv + 12); (S + 152, S + 160); (S + 172, S + 176); (S + 5932, S + 5936);
              (S + 5960, S + 5964)] m m' ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' lo (sp - 288) ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_sdStmt.asdA_fwframe sp m' jA' j40 j64 jB' nxt avl pv S 0 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' pv [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (dp + (dl - wsz))); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 wsz)] ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' (S + 80) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 wsz)] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' (S + 152) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 0)] ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' (S + 172) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 0)] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' (S + 5932) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 0)] ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' (S + 5960) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 0)] ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' pv 112 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' S 5968 ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_sdStmt.A_SD_RA_FW) (Z_to_bv 64 (sp - 288)) y3 y4 y5 t1 y7 (Z_to_bv 64 (pv + 8)) y9
                  (Z_to_bv 64 S) (Z_to_bv 64 (dp + (dl - wsz))) a2 (Z_to_bv 64 wsz) a4 a5 y16 y17
                  (Z_to_bv 64 (S + 172)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of pv)) (Z_to_bv 64 dl) y21
                  (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB) (Z_to_bv 64 0) y24 (Z_to_bv 64 (S + 180))
                  (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (S + 180))) (Z_to_bv 64 (S + 152)) y28 y29 y30 y31)
             F (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_fill_window) fc None m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS))) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR y1 (Z_to_bv 64 (sp - 288)) y3 y4 y5 y6 y7 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (S + 80))) y9 y10 y11 y12 y13 y14 y15 y16
               y17 (Z_to_bv 64 dp) (Z_to_bv 64 (S + 80)) (Z_to_bv 64 dl) y21
               (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB) (Z_to_bv 64 0) y24 (Z_to_bv 64 (S + 180))
               (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (S + 180))) (Z_to_bv 64 (S + 152)) y28 y29 y30 y31)
          F (Z_to_bv 64 A_SD_RA_MS) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).

End Stmts.
