(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require FillWin6uA.




From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Segs6a RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState DeflateLz FillWinModel Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel DSLayout ZSLayout FillWinMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.D6U Require FillWin6uA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require DKBase6a FillWin6aA FillWinF6aK SetDict6aA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require Import A_sdStmt A_sdtStmt.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA.
Module FM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.FillWinMem.
Module MR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.
Module DL := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.
Module ZL := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.ZSLayout.
Module F6A := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FillWin6aA.
Module F6U := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.FillWin6uA.
Module SDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.SetDict6aA.

 
Definition asd_Y (ds : deflate_state) : deflate_state :=
  setdict_outer (Z.to_nat (cs_avail_in (ds_strm ds) + 2)) (fill_window ds).



Definition asd_exit (ds : deflate_state) : Z :=
  if 3 <=? ds_lookahead (fill_window ds) then AddrAS.f_deflateSetDictionary + 0x5c0
  else AddrAS.f_deflateSetDictionary + 0x5bc.



Definition asd_env (RNG : footprint) (m : mem) (sp : Z) (S : Z) (p : DL.ds_ptrs) (zp : ZL.zs_ptrs) (ds : deflate_state)
    (ROM : mem -> Prop) : Prop :=
  FM.fw_pre Segs6a.s6a_segs AddrAS.d_static_l_desc AddrAS.d_static_d_desc AddrAS.d_static_bl_desc F6A.FW_STK m S
    (sp - 304) p zp ds
  /\ FillWinF6aK.FWF RNG S (sp - 304) p zp ds
  /\ ds_wrap ds = 0 /\ 2 <= DL.p_head p /\ 2 <= DL.p_prev p
  /\ ROM m /\ DKBase6a.rom_local6a ROM /\ F6U.ub_pre S p zp
  /\ F6A.SHW S p zp ds (sp - 304) m /\ F6A.FWAM S p zp ds (sp - 304)
  /\ (0 < ZL.zp_in zp \/ arr_len (cs_input (ds_strm ds)) = 0)
  /\ (forall x, MR.in_franges (F6A.LF S (sp - 304) p ds) x -> DKBase6a.IMG6A_LO <= x < DKBase6a.IMG6A_HI -> False)
  /\ MR.disj_franges (SDA.RGS S p zp ds) (sp - 304) 304
  /\ ds_lookahead ds = 0 /\ F6U.BSI ds
  /\ ds_strstart ds - ds_block_start ds + cs_avail_in (ds_strm ds) <= 2 ^ 62
  /\ 0 <= ds_high_water ds <= 2 * ds_w_size ds.

 
Definition asd_out (m m' : mem) (sp S : Z) (p : DL.ds_ptrs) (zp : ZL.zs_ptrs) (ds : deflate_state)
    (ROM : mem -> Prop) : Prop :=
  FM.zst Segs6a.s6a_segs AddrAS.d_static_l_desc AddrAS.d_static_d_desc AddrAS.d_static_bl_desc m' S p zp (asd_Y ds)
  /\ MR.agree_out (SDA.LFF S (sp - 304) p ds) m m' /\ (forall x, m x <> None -> m' x <> None) /\ ROM m'
  /\ SDA.SC ds (asd_Y ds) /\ fw_wf (ds_w_size ds) (ds_hash_size ds) (asd_Y ds)
  /\ 0 <= ds_high_water (asd_Y ds) <= 2 * ds_w_size ds /\ ds_lookahead (asd_Y ds) < 3.

Section Stmts.
Context {rc : runConstT}.



Definition asdA_body : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (p : DL.ds_ptrs) (zp : ZL.zs_ptrs) (ds : deflate_state) (ROM : mem -> Prop)
         (nxt avl wv : Z) (jA jB : list byte)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y3 y4 y5 y6 y7 a1 a2 a3 y14 y15 y16 y17 y19 y20 y21 y22 y24 y28 y29 y30 y31 : word),
    asdA_geo sp lo pv S -> asdA_fp RNG sp pv S ->
    stk psegsAS m lo (sp - 304) -> mem_inv psegsAS m -> rt_cellsA m ->
    asdA_fwframe sp m jA (C8 (Z_to_bv 64 nxt)) (C8 (Z_to_bv 64 (shadow_of pv))) (C8 (Z_to_bv 64 avl))
      (C8 (Z_to_bv 64 (shadow_of (pv + 8)))) (C8 (Z_to_bv 64 (pv + 8))) jB (C8 (Z_to_bv 64 pv))
      x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    DL.p_strm p = pv -> asd_env RNG m sp S p zp ds ROM -> 0 <= wv < 2 ^ 64 ->
    (forall (m' : mem) (jA' jC : list byte)
            (z1 z5 z6 z7 z10 z11 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 z23 z25 z26 z27 z28 z29 z30 z31 : word),
       stk psegsAS m' lo (sp - 304) -> mem_inv psegsAS m' -> rt_cellsA m' ->
       asdA_tframe sp m' jA' nxt avl pv S wv jC x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       rw_cells psegsAS m' pv [C8 (Z_to_bv 64 (ZL.zp_in zp + cs_next_in (ds_strm (asd_Y ds))));
                             C4 (Z_to_bv 64 (cs_avail_in (ds_strm (asd_Y ds))))] ->
       rw_cells psegsAS m' (S + 48) [C4 (Z_to_bv 64 (ds_wrap (asd_Y ds)))] ->
       rw_cells psegsAS m' (S + 152) [C8 (Z_to_bv 64 (ds_block_start (asd_Y ds)));
                                    C4 (Z_to_bv 64 (ds_match_length (asd_Y ds)))] ->
       rw_cells psegsAS m' (S + 168) [C4 (Z_to_bv 64 (ds_match_available (asd_Y ds)));
                                    C4 (Z_to_bv 64 (ds_strstart (asd_Y ds)));
                                    C4 (Z_to_bv 64 (ds_match_start (asd_Y ds)));
                                    C4 (Z_to_bv 64 (ds_lookahead (asd_Y ds)));
                                    C4 (Z_to_bv 64 (ds_prev_length (asd_Y ds)))] ->
       rw_cells psegsAS m' (S + 5932) [C4 (Z_to_bv 64 (ds_insert (asd_Y ds)))] ->
       shz0 psegsAS m' pv 112 -> shz0 psegsAS m' S 5968 ->
       asd_out m m' sp S p zp ds ROM ->
       (3 <= ds_lookahead (fill_window ds) -> z10 = Z_to_bv 64 pv) ->
       evtF psegsAS RNG Q
         (MS (mkR z1 (Z_to_bv 64 (sp - 304)) y3 y4 z5 z6 z7 (Z_to_bv 64 SHB) (Z_to_bv 64 S) z10 z11
                  (Z_to_bv 64 (ds_lookahead (asd_Y ds))) z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 z23
                  (Z_to_bv 64 (shadow_of (S + 180))) z25 z26 z27 z28 z29 z30 z31)
             F (Z_to_bv 64 (asd_exit ds)) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR (Z_to_bv 64 A_SD_RA_FW) (Z_to_bv 64 (sp - 304)) y3 y4 y5 y6 y7 (Z_to_bv 64 SHB) (Z_to_bv 64 S)
               (Z_to_bv 64 S) a1 a2 a3 y14 y15 y16 y17 (Z_to_bv 64 (S + 180)) y19 y20 y21 y22
               (Z_to_bv 64 (S + 5932)) y24 (Z_to_bv 64 (S + 48)) (Z_to_bv 64 wv) (Z_to_bv 64 (shadow_of (S + 48)))
               y28 y29 y30 y31)
          F (Z_to_bv 64 AddrAS.f_fill_window) fc None m (seg_rom psegsAS)).

End Stmts.
