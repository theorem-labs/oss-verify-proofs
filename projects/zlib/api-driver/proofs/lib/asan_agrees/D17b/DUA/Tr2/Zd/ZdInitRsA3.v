(*                     (                   ; C5 DUA group A10,                  ): r2 port of         D17b/DUA/Zd/ZdInitRsA3.v by           's relabel_a1 + repath_a1 (base md5         ); hand rows:      speed: the dsizesAI range conjuncts are tried first over a narrow clear list (R1-R7, Z1-Z14, WP, LBP), with the original whole-context lia as fallback (a87: 2.05 s at load 128); BYTECMP: the deflate functions of api-driver.asan are equal to               ; statements and proofs as 11-15. *)
(*              (ASan deflate, deflateInit2_'s whole call,           ): lm_init on the state deflateResetKeep left from
   deflateInit2_'s (ZdInitRstA.srep_defA_atI) ends in the full srep_defA_at_hz (U's ZdInitRstU.srepI_upd2 /
   ZdInitRsU.drI_lm_part's srep step):
   - [lm_fin_invI]: srep_defA's model facts after lm_init, from the I-facts and the four fields deflateResetKeep zeroed
     (pending, pending_out, bi_valid, bi_buf; ZdReset2A1.lm_fin_invA's twin);
   - [srep_lmI]: ZdReset2A2.srep_lmA from srep_defA_atI, through ZdInitRstA.srepAI_upd2.
   zlib 1.4 (                 ; STATEMENT CHANGES following ZdReset2A1 / A2 at 1.4): the state after lm_init is
   ZdReset2A1.lm_set14 (matches := 0, slid := 0 with CLEAR_HASH; was ZdReset2U.lm_set); srep_lmI's write-set
   premises are ZdReset2A2.srep_lmA's (S + 212 for 5716, S + 5936 for 24) with the two new cells S + 5928 and
   S + 5960; the configuration row is A_drStmt's cfgA_good / lazy / nice / chain (the bodies of ZdReset2RawU's four). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Deflate DeflateLz Trees TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.   (* qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a DS6a Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA ZdReset2A1 ZdReset2A2 ZdInitRstA A_drStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdLiftKitA.   (*         the general lemmas of the setdict lift texts *)
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).

(** ** srep_defA's model facts after lm_init, from the I-facts *)

Lemma lm_fin_invI : forall s S p,
  ZdInitRstA.dsk_rangesAI s -> ZdInitRstA.dsizesAI s -> ZdRepA.dsk_bytesA s -> ZdInitRstA.dsk_invAI s S p ->
  ds_pending s = 0 -> ds_pending_out s = 0 -> ds_bi_valid s = 0 -> ds_bi_buf s = 0 ->
  let d := ZdReset2A1.lm_set14 s in
  ZdRepA.dsk_rangesA d /\ ZdRepA.dsizesA d /\ ZdRepA.dsk_bytesA d /\ ZdRepA.dsk_invA d S p.
Proof.
  intros s S p RG DZ DB DI P0 PO0 BV0 BB0. cbv zeta.
  pose proof (ZdReset2A1.lm14_fin s) as LF. cbv zeta in LF.
  destruct LF as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19
                  & E20 & E21 & E22 & E23 & E24 & E25 & E26 & E27 & E28 & E29 & E30 & E31 & E32 & E33 & _ & _ & _ & _ & _
                  & _ & _ & E41 & _).
  unfold ZdRepA.dsk_rangesA, ZdRepA.dsizesA, ZdRepA.dsk_bytesA, ZdRepA.dsk_invA, ZdInitRstA.dsk_rangesAI,
    ZdInitRstA.dsizesAI, ZdInitRstA.dsk_invAI, ZdInitRstA.dsk_placeA in *.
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
  split; [first [ (clear - R1 R2 R3 R4 R5 R6 R7 Z1 Z2 Z3 Z4 Z5 Z6 Z7 Z8 Z10 Z11 Z12 Z13 Z14 WP LBP; repeat split; lia) | (repeat split; lia) ]|].
  split; [repeat split; first [assumption | lia]|].
  split; [exact DB|].
  repeat split; first [assumption | lia].
Qed.

(** ** srep_defA_at after lm_init, from the I-form (ZdReset2A2.srep_lmA's proof) *)

Lemma srep_lmI : forall za zf hdr (m m' : mem) L HA pv z Y S p gh W,
  ZdInitRstA.srep_defA_atI za zf hdr m L HA pv z Y S p gh -> munch W m m' -> wmono psegs m m' ->
  ds_pending Y = 0 -> ds_pending_out Y = 0 -> ds_bi_valid Y = 0 -> ds_bi_buf Y = 0 ->
  disjoint_from W S 104 -> disjoint_from W (S + 112) 16 -> disjoint_from W (S + 132) 20 ->
  disjoint_from W (S + 212) 5716 -> disjoint_from W (S + 5936) 24 ->
  disjoint_from W (p_window p) (arr_len (ds_window Y)) -> disjoint_from W (p_prev p) (2 * arr_len (ds_prev Y)) ->
  disjoint_from W (p_pending_buf p) (arr_len (ds_pending_buf Y)) ->
  ZdRepA.dsk_shA m' (ZdReset2A1.lm_set14 Y) S p -> ZRepA.zsrepA ZdRepA.zmsg_defA za zf m' pv S z ->
  MemRel.cell Segs6a.s6a_segs m' (S + 104) 8 (2 * ds_w_size Y) -> MemRel.cell Segs6a.s6a_segs m' (S + 128) 4 0 ->
  MemRel.cell Segs6a.s6a_segs m' (S + 152) 8 0 -> MemRel.cell Segs6a.s6a_segs m' (S + 160) 4 2 ->
  MemRel.cell Segs6a.s6a_segs m' (S + 164) 4 (ds_prev_match Y) -> MemRel.cell Segs6a.s6a_segs m' (S + 168) 4 0 ->
  MemRel.cell Segs6a.s6a_segs m' (S + 172) 4 0 -> MemRel.cell Segs6a.s6a_segs m' (S + 176) 4 (ds_match_start Y) ->
  MemRel.cell Segs6a.s6a_segs m' (S + 180) 4 0 -> MemRel.cell Segs6a.s6a_segs m' (S + 184) 4 2 ->
  MemRel.cell Segs6a.s6a_segs m' (S + 188) 4 (A_drStmt.cfgA_chain (ds_level Y)) ->
  MemRel.cell Segs6a.s6a_segs m' (S + 192) 4 (A_drStmt.cfgA_lazy (ds_level Y)) ->
  MemRel.cell Segs6a.s6a_segs m' (S + 196) 4 (ds_level Y) -> MemRel.cell Segs6a.s6a_segs m' (S + 200) 4 (ds_strategy Y) ->
  MemRel.cell Segs6a.s6a_segs m' (S + 204) 4 (A_drStmt.cfgA_good (ds_level Y)) ->
  MemRel.cell Segs6a.s6a_segs m' (S + 208) 4 (A_drStmt.cfgA_nice (ds_level Y)) ->
  MemRel.cell Segs6a.s6a_segs m' (S + 5928) 4 0 -> MemRel.cell Segs6a.s6a_segs m' (S + 5932) 4 0 ->
  MemRel.cell Segs6a.s6a_segs m' (S + 5960) 4 0 ->
  MemRel.cell Segs6a.s6a_segs m' (p_head p + 2 * (ds_hash_size Y - 1)) 2 0 ->
  MemRel.cells Segs6a.s6a_segs m' (p_head p) 2 2 (ds_hash_size Y - 1) (fun _ => 0) ->
  ZdRepA.srep_defA_at_hz za zf hdr m' L HA pv z (ZdReset2A1.lm_set14 Y) S p gh.
Proof.
  intros za zf hdr m m' L HA pv z Y S p gh W SA MU WM P0 PO0 BV0 BB0 D1 D2 D3 D4 D5 DW DP DB SH' ZS' C104 C128 C152 C160
    C164 C168 C172 C176 C180 C184 C188 C192 C196 C200 C204 C208 C5928 C5932 C5960 CL CR.
  pose proof SA as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & PB & BL & WR & AP & DI & SH).
  pose proof DZ as (WB & HBr & EWS & _ & EHS & _ & _ & _ & LW & LP & LH & _ & _).
  pose proof DI as (_ & _ & (_ & _ & S47 & _) & _).
  unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in S47.
  assert (HS1 : 1 <= ds_hash_size Y) by (rewrite EHS; assert (1 = 2 ^ 0) as -> by reflexivity; apply Z.pow_le_mono_r; lia).
  assert (EHD : ds_head (ZdReset2A1.lm_set14 Y)
                = arr_fill (arr_set (ds_head Y) (ds_hash_size Y - 1) NIL) 0 (ds_hash_size Y - 1) 0) by reflexivity.
  assert (ELH : arr_len (ds_head (ZdReset2A1.lm_set14 Y)) = arr_len (ds_head Y))
    by (rewrite EHD, arr_len_fill, arr_len_set; reflexivity).
  destruct (lm_fin_invI Y S p RG DZ BY DI P0 PO0 BV0 BB0) as (RG' & DZ' & BY' & DI').
  apply (ZdInitRstA.srepAI_upd2 za zf hdr m m' L HA pv z z Y (ZdReset2A1.lm_set14 Y) S p gh W SA MU WM DW DP DB
           ltac:(apply (ZdLiftKitA.disj_subA W (S + 212) 5716 _ _ D4); clear; lia) SH' ZS').
  - exact (ZdReset2A2.dsl_lmA m m' S p Y gh W SC MU D1 D2 D3 D4 D5 ltac:(clear - S0; lia) ltac:(clear - S47; lia)
             C104 C128 C152 C160 C164 C168 C172 C176 C180 C184 C188 C192 C196 C200 C204 C208 C5928 C5932 C5960).
  - unfold DS6a.ds6a_headA, MemRel.cells. rewrite ELH, LH. intros i Hi. rewrite EHD.
    rewrite (ZdReset2A1.clear_head_getA (ds_head Y) (ds_hash_size Y) i) by (clear - LH HS1 Hi; lia).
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
