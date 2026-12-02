(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Deflate DeflateLz Trees TreeModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import DSLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DS6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdReset2A1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdReset2A2. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdInitRstA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_drStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdLiftKitA.    
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).

 

Lemma lm_fin_invI : forall s S p,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitRstA.dsk_rangesAI s -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitRstA.dsizesAI s -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.dsk_bytesA s -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitRstA.dsk_invAI s S p ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_pending s = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_pending_out s = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_bi_valid s = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_bi_buf s = 0 ->
  let d := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdReset2A1.lm_set14 s in
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.dsk_rangesA d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.dsizesA d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.dsk_bytesA d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.dsk_invA d S p.
Proof.
  intros s S p RG DZ DB DI P0 PO0 BV0 BB0. cbv zeta.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdReset2A1.lm14_fin s) as LF. cbv zeta in LF.
  destruct LF as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19
                  & E20 & E21 & E22 & E23 & E24 & E25 & E26 & E27 & E28 & E29 & E30 & E31 & E32 & E33 & _ & _ & _ & _ & _
                  & _ & _ & E41 & _).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.dsk_rangesA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.dsizesA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.dsk_bytesA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.dsk_invA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitRstA.dsk_rangesAI,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitRstA.dsizesAI, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitRstA.dsk_invAI, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitRstA.dsk_placeA in *.
  rewrite E1, E2, E7, E9, E10, E15, E16, E17, E18, E19, E20, E21, E22, E23, E24, E25, E26, E27, E28, E29, E30, E31, E32,
    E33, E41.
  rewrite arr_len_fill, arr_len_set.
  rewrite P0, PO0, BV0, BB0.
  destruct RG as (R1 & R2 & R3 & R4 & R5 & R6 & R7).
  destruct DZ as (Z1 & Z2 & Z3 & Z4 & Z5 & Z6 & Z7 & Z8 & Z10 & Z11 & Z12 & Z13 & Z14).
  destruct DI as (I1 & I2 & (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16 & P17
                             & P18 & P19 & P20 & P21 & P22) & HW).
  assert (WP : 0 < ds_w_size s) by (rewrite Z3; apply Z.pow_pos_nonneg; lia).
  assert (LBP : 0 < ds_lit_bufsize s) by (rewrite Z8; apply Z.pow_pos_nonneg; lia).
  

  split.
  { repeat split.
    all: try (clear - R1 R2 R3 R4 R5 R6 R7 Z1 Z2 Z3 Z4 Z5 Z6 Z7 Z8 Z10 Z11 Z12 Z13 Z14 WP LBP; lia).
    all: lia. }
  split; [repeat split; first [assumption | lia]|].
  split; [exact DB|].
  repeat split; first [assumption | lia].
Qed.

 

Lemma srep_lmI : forall za zf hdr (m m' : mem) L HA pv z Y S p gh W,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitRstA.srep_defA_atI za zf hdr m L HA pv z Y S p gh -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m m' ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_pending Y = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_pending_out Y = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_bi_valid Y = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_bi_buf Y = 0 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from W S 104 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from W (S + 112) 16 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from W (S + 132) 20 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from W (S + 212) 5716 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from W (S + 5936) 24 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from W (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_window p) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_window Y)) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from W (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_prev p) (2 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_prev Y)) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from W (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_pending_buf p) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_pending_buf Y)) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.dsk_shA m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdReset2A1.lm_set14 Y) S p -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.zsrepA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.zmsg_defA za zf m' pv S z ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m' (S + 104) 8 (2 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_w_size Y) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m' (S + 128) 4 0 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m' (S + 152) 8 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m' (S + 160) 4 2 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m' (S + 164) 4 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_prev_match Y) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m' (S + 168) 4 0 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m' (S + 172) 4 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m' (S + 176) 4 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_match_start Y) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m' (S + 180) 4 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m' (S + 184) 4 2 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m' (S + 188) 4 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_drStmtS.cfgA_chain (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_level Y)) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m' (S + 192) 4 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_drStmtS.cfgA_lazy (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_level Y)) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m' (S + 196) 4 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_level Y) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m' (S + 200) 4 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_strategy Y) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m' (S + 204) 4 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_drStmtS.cfgA_good (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_level Y)) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m' (S + 208) 4 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_drStmtS.cfgA_nice (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_level Y)) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m' (S + 5928) 4 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m' (S + 5932) 4 0 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m' (S + 5960) 4 0 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_head p + 2 * (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_hash_size Y - 1)) 2 0 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_head p) 2 2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_hash_size Y - 1) (fun _ => 0) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.srep_defA_at_hz za zf hdr m' L HA pv z (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdReset2A1.lm_set14 Y) S p gh.
Proof.
  intros za zf hdr m m' L HA pv z Y S p gh W SA MU WM P0 PO0 BV0 BB0 D1 D2 D3 D4 D5 DW DP DB SH' ZS' C104 C128 C152 C160
    C164 C168 C172 C176 C180 C184 C188 C192 C196 C200 C204 C208 C5928 C5932 C5960 CL CR.
  pose proof SA as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & PB & BL & WR & AP & DI & SH).
  pose proof DZ as (WB & HBr & EWS & _ & EHS & _ & _ & _ & LW & LP & LH & _ & _).
  pose proof DI as (_ & _ & (_ & _ & S47 & _) & _).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in S47.
  assert (HS1 : 1 <= ds_hash_size Y) by (rewrite EHS; assert (1 = 2 ^ 0) as -> by reflexivity; apply Z.pow_le_mono_r; lia).
  assert (EHD : ds_head (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdReset2A1.lm_set14 Y)
                = arr_fill (arr_set (ds_head Y) (ds_hash_size Y - 1) NIL) 0 (ds_hash_size Y - 1) 0) by reflexivity.
  assert (ELH : arr_len (ds_head (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdReset2A1.lm_set14 Y)) = arr_len (ds_head Y))
    by (rewrite EHD, arr_len_fill, arr_len_set; reflexivity).
  destruct (lm_fin_invI Y S p RG DZ BY DI P0 PO0 BV0 BB0) as (RG' & DZ' & BY' & DI').
  apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitRstA.srepAI_upd2 za zf hdr m m' L HA pv z z Y (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdReset2A1.lm_set14 Y) S p gh W SA MU WM DW DP DB
           ltac:(apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.disj_subA W (S + 212) 5716 _ _ D4); clear; lia) SH' ZS').
  - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdReset2A2.dsl_lmA m m' S p Y gh W SC MU D1 D2 D3 D4 D5 ltac:(clear - S0; lia) ltac:(clear - S47; lia)
             C104 C128 C152 C160 C164 C168 C172 C176 C180 C184 C188 C192 C196 C200 C204 C208 C5928 C5932 C5960).
  - unfold DS6a.ds6a_headA, MemRel.cells. rewrite ELH, LH. intros i Hi. rewrite EHD.
    rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdReset2A1.clear_head_getA (ds_head Y) (ds_hash_size Y) i) by (clear - LH HS1 Hi; lia).
    destruct (Z.lt_ge_cases i (ds_hash_size Y - 1)) as [Hl|Hg].
    + exact (CR i ltac:(clear - Hi Hl; lia)).
    + replace i with (ds_hash_size Y - 1) by (clear - Hi Hg; lia). exact CL.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - exact ELH.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - intros mm H. exact H.
  - exact TL.
  - exact RG'.
  - exact DZ'.
  - exact BY'.
  - exact DI'.
Qed.
