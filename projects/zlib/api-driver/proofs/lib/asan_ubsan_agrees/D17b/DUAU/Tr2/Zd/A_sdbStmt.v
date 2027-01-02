(*            (shared C5               , rules                ):                             ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths and short qualifiers only. Image values: see the RETARGET notes below (none yet = the 11-15
   values). *)
(*                             (      ): over                                                                1 border Require(s) re-pointed at the twin's D17b/ texts, 1 full-path use(s) of shared modules that leave the cone written at the twin's path, 2 line(s) changed; nothing else differs *)
(*                  , the BOTH (ASan + UBSan) image: the both twin of                   , RE-STATED BY HAND from
   today's template beside b5's laid both A_sdStmt / A_sdtStmt (the head pieces that reach fill_window's entry and
   the tail pieces that leave from the body's two exits) and the both listing of deflateSetDictionary
   (both-patched.dis         , <11-15 addr>; the first fill_window call l.96819, the short exit l.96820-     , the long
   exit l.96996-     , read by me). What the both code does differently, and so what differs here:
   - the frame is 288 bytes (ASan 1.4: 304), base sp - 288, apart from the state's regions as a whole;
   - fill_window returns to + 0x438; the tail's entries are + 0x780 (the first fill left fewer than MIN_MATCH
     bytes) and + 0x788 (after the loops) (ASan 1.4: + 0x2d0; + 0x5bc / + 0x5c0);
   - THE REGISTERS' ROLES DIFFER. At the entry (what A_sdStmt.asdA_adl and asdA_enter0n both leave): s0 = pv + 8,
     s2 = S + 172, s3 = the shadow of pv, s6 = the shadow base, s7 = the saved wrap, s9 = S + 180, s10 = the shadow
     of S + 180, s11 = S + 152; s1, s4, s5 and s8 are any words (ASan: s0 = the base, s1 = S, s2 = S + 180,
     s7 = S + 5932, s9 = S + 48, s10 = the saved wrap, s11 = the shadow of S + 48). At the exit (what
     A_sdtStmt.asdA_tail / asdA_tail0 take): a5 = the lookahead, s2 = S + 172, s6 = the base, t5 = the shadow of
     S + 180, and after the loops also ra = S and a0 = strm (ASan: s0 = the base, s1 = S, a2 = the lookahead,
     s8 = the shadow of S + 180, a0 = strm after the loops);
   - the frame at the entry is A_sdStmt.asdA_fwframe's (the both code keeps next_in, avail_in, the saved wrap and
     the addresses the tail needs in slots 32 .. 112 and strm / S / S + 172 in 160 .. 176) and at the exit
     A_sdtStmt.asdA_tframe's: the body adds the shadow of pv at slot 40 and pv + 8 at slot 64 (l.96823-     );
   - UBSan: the both fill_window takes TrApi6a.UBT S p (the state and the stream 8-aligned and not NULL, the window
     and pending_buf not NULL); [asd_env] carries it. That is the ONE new conjunct; nothing is dropped. *)
(*              (ASan deflate, deflateSetDictionary): the body as a machine piece beside A_sdStmt / A_sdtStmt, in the
   footprint form. [asdA_body] runs from fill_window's entry, where asdA_adl / asdA_enter0n / asdA_clr leave the walk
   (ra = A_SD_RA_FW, sp = the frame's base), to the tail's entry, where asdA_tail0 / asdA_tail take over. The run is
   D6A/SetDict6aD.sd_loopsA (the E1 walk, against Deflate.setdict_outer (avail_in + 2) (fill_window ds)); its
   premises are the E1 view of the state at the call (fill_window's fw_pre, footprint FWF, shadow facts SHW, bands
   FWAM), which a caller builds from the state's representation, plus the frame the head left. The continuation
   receives what the tail pieces read (cells, the frame, the stream's two cursors, the shadow) and the E1 view of
   the state after the loops, for the representation. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState DeflateLz FillWinModel Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel DSLayout ZSLayout FillWinMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require FillWin6uA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FillWin6aA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FillWinF6aK. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require SetDict6aA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TrApi6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_sdStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_sdtStmt.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.
Module FM := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.
Module MR := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.
Module DL := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.
Module ZL := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.
Module F6A := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.
Module F6U := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.FillWin6uA.
Module SDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.SetDict6aA.

(** the state after the loops *)
Definition asd_Y (ds : deflate_state) : deflate_state :=
  setdict_outer (Z.to_nat (cs_avail_in (ds_strm ds) + 2)) (fill_window ds).

(** the tail's entry (BOTH image): + 0x788 after the loops (l.97006 `       `), + 0x780 when the first fill left
    fewer than MIN_MATCH bytes (l.96828 `                `) (ASan 1.4: + 0x5c0 / + 0x5bc) *)
Definition asd_exit (ds : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) : Z :=
  if 3 <=? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.fill_window ds) then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateSetDictionary + 0x788
  else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateSetDictionary + 0x780.

(** the E1 view of the state at the first fill_window call: fill_window's precondition and footprint at the frame's
    base sp - 288 (BOTH image; ASan 1.4: sp - 304), the shadow facts and bands, wrap 0, lookahead 0, setdict's frame
    (288 bytes) apart from the state's regions, and (BOTH) UBSan's premise of fill_window *)
Definition asd_env (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem) (sp : Z) (S : Z) (p : DL.ds_ptrs) (zp : ZL.zs_ptrs) (ds : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state)
    (ROM : mem -> Prop) : Prop :=
  FM.fw_pre OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_l_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_d_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_bl_desc F6A.FW_STK m S
    (sp - 288) p zp ds
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWinF6aK.FWF RNG S (sp - 288) p zp ds
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_wrap ds = 0 /\ 2 <= DL.p_head p /\ 2 <= DL.p_prev p
  /\ ROM m /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.rom_local6a ROM /\ F6U.ub_pre S p zp
  /\ F6A.SHW S p zp ds (sp - 288) m /\ F6A.FWAM S p zp ds (sp - 288)
  /\ (0 < ZL.zp_in zp \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_input (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm ds)) = 0)
  /\ (forall x, MR.in_franges (F6A.LF S (sp - 288) p ds) x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_LO <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_HI -> False)
  /\ MR.disj_franges (SDA.RGS S p zp ds) (sp - 288) 288
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead ds = 0 /\ F6U.BSI ds
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart ds - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_block_start ds + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm ds) <= 2 ^ 62
  /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_high_water ds <= 2 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size ds
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TrApi6a.UBT S p.

(** the E1 view of the state after the loops, for the representation *)
Definition asd_out (m m' : mem) (sp S : Z) (p : DL.ds_ptrs) (zp : ZL.zs_ptrs) (ds : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state)
    (ROM : mem -> Prop) : Prop :=
  FM.zst OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_l_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_d_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_bl_desc m' S p zp (asd_Y ds)
  /\ MR.agree_out (SDA.LFF S (sp - 288) p ds) m m' /\ (forall x, m x <> None -> m' x <> None) /\ ROM m'
  /\ SDA.SC ds (asd_Y ds) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.FillWinModel.fw_wf (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size ds) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_hash_size ds) (asd_Y ds)
  /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_high_water (asd_Y ds) <= 2 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size ds /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead (asd_Y ds) < 3.

Section Stmts.
Context {rc : runConstT}.

(** [asdA_body] (BOTH image): fill_window's entry with ra = A_SD_RA_FW, a0 = S, s0 = pv + 8, s2 = S + 172,
    s3 = the shadow of pv, s6 = SHB, s7 = the saved wrap (wv), s9 = S + 180, s10 = the shadow of S + 180,
    s11 = S + 152, the frame as the head left it (A_sdStmt.asdA_fwframe) .. the tail's entry with gp / tp kept,
    a5 = the lookahead, s2 = S + 172, s6 = SHB, t5 = the shadow of S + 180, and after the loops ra = S and
    a0 = strm; the frame as the tail reads it (A_sdtStmt.asdA_tframe: the shadow of pv at slot 40 and pv + 8 at
    slot 64 are the body's). *)
Definition asdA_body : Prop :=
  forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (p : DL.ds_ptrs) (zp : ZL.zs_ptrs) (ds : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) (ROM : mem -> Prop)
         (nxt avl wv : Z) (jA j40 j64 jB : list byte)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y3 y4 y5 y6 y7 y9 a1 a2 a3 y14 y15 y16 y17 y20 y21 y24 y28 y29 y30 y31 : word),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_sdStmt.asdA_geo sp lo pv S -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_sdStmt.asdA_fp RNG sp pv S ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo (sp - 288) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> rt_cellsA m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_sdStmt.asdA_fwframe sp m jA j40 j64 jB nxt avl pv S wv x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    DL.p_strm p = pv -> asd_env RNG m sp S p zp ds ROM -> 0 <= wv < 2 ^ 64 ->
    (forall (m' : mem) (jA' jC : list byte)
            (z1 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z16 z17 z19 z20 z21 z23 z24 z25 z26 z27 z28 z29 z31 : word),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo (sp - 288) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> rt_cellsA m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_sdtStmt.asdA_tframe sp m' jA' nxt avl pv S wv jC x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' pv [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (ZL.zp_in zp + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_next_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm (asd_Y ds))));
                             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm (asd_Y ds))))] ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (S + 48) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_wrap (asd_Y ds)))] ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (S + 152) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_block_start (asd_Y ds)));
                                    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_match_length (asd_Y ds)))] ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (S + 168) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_match_available (asd_Y ds)));
                                    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart (asd_Y ds)));
                                    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_match_start (asd_Y ds)));
                                    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead (asd_Y ds)));
                                    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev_length (asd_Y ds)))] ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (S + 5932) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_insert (asd_Y ds)))] ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' pv 112 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' S 5968 ->
       asd_out m m' sp S p zp ds ROM ->
       (3 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.fill_window ds) -> z1 = Z_to_bv 64 S /\ z10 = Z_to_bv 64 pv) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR z1 (Z_to_bv 64 (sp - 288)) y3 y4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14
                  (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead (asd_Y ds))) z16 z17 (Z_to_bv 64 (S + 172)) z19 z20 z21
                  (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) z23 z24 z25 z26 z27 z28 z29 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 180))) z31)
             F (Z_to_bv 64 (asd_exit ds)) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_sdStmt.A_SD_RA_FW) (Z_to_bv 64 (sp - 288)) y3 y4 y5 y6 y7 (Z_to_bv 64 (pv + 8)) y9
               (Z_to_bv 64 S) a1 a2 a3 y14 y15 y16 y17 (Z_to_bv 64 (S + 172)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of pv)) y20 y21
               (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) (Z_to_bv 64 wv) y24 (Z_to_bv 64 (S + 180)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 180)))
               (Z_to_bv 64 (S + 152)) y28 y29 y30 y31)
          F (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).

End Stmts.
