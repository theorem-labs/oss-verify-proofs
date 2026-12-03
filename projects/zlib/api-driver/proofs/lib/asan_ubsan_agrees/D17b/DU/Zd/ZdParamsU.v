(*         (Part D, unit E, E7.5,           ): deflateParams_stmtU (ZdStmt2DU r10, E7.0e) for srep_def (ZdRepU r15),
   directly over the twin form: the raw walks (ZdParamsRawU) + srep_def's field facts + the model
   (DeflateGz.deflateParams_pm), in ZdReset2U's style. Memory represents a twin of the model state; the switch runs on
   the twin with prev[] normalised to u16 (twin16) and ZdDeqParamsU.switch_deqs moves the result to the model state.
   Section hypotheses (deflateParams_stmtU_ok takes them as arguments):
   - ZD_BLOCK, the inner deflate(strm, Z_BLOCK) at next_in = NULL:             's deflate_stmtU instance
     (                     ) with r2's stack premise lowered by 64, r3's model fact `cs_avail_in (ds_strm ds') = 0` on
     the new state (                         ) and r10's output byte below; E7.1 - E7.4 discharge it
     (ZdDeflCallU.deflate_block_ok, once its model facts are);
   - BS_ROOM: UBSan's `(strstart - block_start) + lookahead` after the flush stays below 2^63 on any represented state
     (                     named until srep_def carries a block_start bound). NEW.
   r16 rider (                       , E15 M3): ZdRepU r16's dsk_legal has no di_live conjuncts (two patterns), and
   DEQs r16's deq_gze is kept by set_strm (deqs_set_strm).
   r17 rider (                  ,                     item 2; RDI r3         ): srep_def carries ZdRdiDefU.dsk_rdi LAST.
   The returns of the input and of the flush's result carry their own dsk_rdi; the call-stream returns keep it by
   ZdRdiStrmU.rdi_set_strm; the switch takes it from RDI_PSW (ZdRdiStmtU.RDI_PARAMS_SWITCH, a Section hypothesis beside
   ZD_BLOCK / BS_ROOM), whose class-change premise comes from Params' BUF_ERROR test after the flush (ss - bs + la = 0)
   and from driver patch D2 without it (r17e's premise `dslp_params_d2 ds level strategy = false`,              YES       ).
   r17g rider (                  ,           item 3): RDI_PARAMS_SWITCH r17g (                     ) takes HZ1,
   projected from DEQs' HZ, and a class-change consequent with `level = 0 -> sym_next = 0`: after the flush
   from ZBLK0 (ZdZbTopU.zblk0_ok) on the input, then the guard's fact GSN_PU (a Section hypothesis, the one input
   the guard settles), without it from that fact directly; TBYX (trep's extra-field bytes) is ZBLK0's premise. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Deflate DeflateApi2 DeflateLz Trees TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU F_memset.   (* qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require HookU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require DSLayout MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Segs6u DS6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require RDriver_iface.   (* PRELRO_LO / PRELRO_HI, qualified (              swap) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsD.   (* patch C1 (       ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateInv.   (* patch C1: di_sn0 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdRawU ZdModelU ZdRepU ZdFrameU ZdSmallU ZdUpdU ZdCellsU ZdResetRawU ZdReset2RawU ZdParamsRawU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdReset2U.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require ZdStmtDU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require ZdStmt2DU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflateDeq DeflateDeqCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateInvHash DeflateParams DeflateGz DeflInvBk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeqU ZdDeqBaseU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeqParamsU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeqResetU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdTwinU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require LibRepP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZDefKeepG.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Prelim Stdio.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateHdrpDef.   (* E7.0f: HDRP, qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdHdrpU.   (* E7.0f: HDRP_hpk / hp_params_switch, model level, qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiDefU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiStmtU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiStrmU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdZbTopU.   (* r17: dsk_rdi, RDI_PSW, qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdHzPswU.   (* the flip: HZ1v, RDI_PARAMS_SWITCH14; qualified only *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** srep_at across the switch's stores *)

(** the table row the switch stores (deflateParams_switch's level branch, without the slide / clear) *)
Definition dp_row (X : deflate_state) (nl : Z) : deflate_state :=
  set_max_chain_length (set_nice_match (set_good_match (set_max_lazy_match (set_level X nl) (cfg_lazy nl)) (cfg_good nl))
                                       (cfg_nice nl)) (cfg_chain nl).

(** strategy alone (the level unchanged): + 0x254 *)
Lemma srep_set_strategy : forall (m m' : mem) L HA pv z X S p gh st,
  srep_at m L HA pv z X S p gh -> munch [(S + 200, S + 204)] m m' -> wmono psegs m m' ->
  rw_cells psegs m' (S + AddrU.o_deflate_state__strategy) [C4 (Z_to_bv 64 st)] ->
  srep_at m' L HA pv z (set_strategy X st) S p gh.
Proof.
  intros m m' L HA pv z X S p gh st SAt MU WM HST.
  pose proof SAt as SAt0.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof DIv as (WRR & LVR & BVR & BBR & POR & POP & STR0 & LAR & SLR & PM2 & HM2 & IS & SU & IW & WU & IP & PU & IH & HU
                     & IB & BU & HWR).
  pose proof (dsk_apart_all pv S p X APt) as AP. cbv zeta in AP.
  destruct AP as (A_zs & A_zw & A_zp & A_zh & A_zb & A_sw & A_sp & A_sh & A_sb & A_wp & A_wh & A_wb & A_ph & A_pb & A_hb).
  unfold DS6u.ds6u_SIZE in *.
  eapply (srep_at_upd m m' L HA pv z z X (set_strategy X st) S p gh _ SAt0 MU WM).
  - cbn [disjoint_from]. split; [lia | exact I].
  - cbn [disjoint_from]. split; [lia | exact I].
  - cbn [disjoint_from]. split; [lia | exact I].
  - eapply zsrep_munch; [exact ZS | exact MU | exact WM | cbn [disjoint_from]; split; [lia | exact I]].
  - (*             speed (    ): the 60 field cases see only the facts they use (z14: 21.2 s u over the whole context) *)
    clear - SC MU HST S0 SH.
    eapply fields_upd; [exact SC | reflexivity |].
    intros k o w v v' HL HV HV' C.
    do 30 (destruct k as [|k];
           [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
             first [ eapply cell_munch; [exact C | exact MU | lia | lia | cbn [disjoint_from]; lia ]
                   | apply rw_C4_cell; exact HST ]
           | ]).   (*             speed: do 60 as two sentences *)
    do 30 (destruct k as [|k];
           [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
             first [ eapply cell_munch; [exact C | exact MU | lia | lia | cbn [disjoint_from]; lia ]
                   | apply rw_C4_cell; exact HST ]
           | ]).
    destruct k; cbn in HL; discriminate.
  - eapply ds6u_arrays_munch; [exact AR | exact MU | cbn [disjoint_from]; split; [lia | exact I] | lia | lia].
  - unfold DS6u.ds6u_pendA in *; cbn [set_strategy ds_pending_buf]. eapply arr_munch; [exact PB | exact MU | rewrite Z.mul_1_l; cbn [disjoint_from]; split; [lia | exact I] | lia | right; lia | reflexivity].
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - exact TL.
  - exact RG.
  - exact DZ.
  - exact DB8.
  - exact DIv.
Qed.

(** the level, the row's four fields and the strategy (dp_set's six stores): + 0x224 *)
Lemma srep_set_row : forall (m m' : mem) L HA pv z X S p gh nl st,
  srep_at m L HA pv z X S p gh -> munch [(S + 188, S + 212)] m m' -> wmono psegs m m' -> 0 <= nl <= 9 ->
  rw_cells psegs m' (S + AddrU.o_deflate_state__max_chain_length) [C4 (Z_to_bv 64 (cfg_chain nl))] ->
  rw_cells psegs m' (S + AddrU.o_deflate_state__max_lazy_match) [C4 (Z_to_bv 64 (cfg_lazy nl))] ->
  rw_cells psegs m' (S + AddrU.o_deflate_state__level) [C4 (Z_to_bv 64 nl)] ->
  rw_cells psegs m' (S + AddrU.o_deflate_state__strategy) [C4 (Z_to_bv 64 st)] ->
  rw_cells psegs m' (S + AddrU.o_deflate_state__good_match) [C4 (Z_to_bv 64 (cfg_good nl))] ->
  rw_cells psegs m' (S + AddrU.o_deflate_state__nice_match) [C4 (Z_to_bv 64 (cfg_nice nl))] ->
  srep_at m' L HA pv z (set_strategy (dp_row X nl) st) S p gh.
Proof.
  intros m m' L HA pv z X S p gh nl st SAt MU WM NLR HMC HML HLV HST HGD HNC.
  pose proof SAt as SAt0.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof DIv as (WRR & LVR & BVR & BBR & POR & POP & STR0 & LAR & SLR & PM2 & HM2 & IS & SU & IW & WU & IP & PU & IH & HU
                     & IB & BU & HWR).
  pose proof (dsk_apart_all pv S p X APt) as AP. cbv zeta in AP.
  destruct AP as (A_zs & A_zw & A_zp & A_zh & A_zb & A_sw & A_sp & A_sh & A_sb & A_wp & A_wh & A_wb & A_ph & A_pb & A_hb).
  unfold DS6u.ds6u_SIZE in *.
  eapply (srep_at_upd m m' L HA pv z z X (set_strategy (dp_row X nl) st) S p gh _ SAt0 MU WM).
  - cbn [disjoint_from]. split; [lia | exact I].
  - cbn [disjoint_from]. split; [lia | exact I].
  - cbn [disjoint_from]. split; [lia | exact I].
  - eapply zsrep_munch; [exact ZS | exact MU | exact WM | cbn [disjoint_from]; split; [lia | exact I]].
  - (*             speed (    ): the 60 field cases see only the facts they use (z14: 21.1 s u over the whole context) *)
    clear - SC MU HMC HML HLV HST HGD HNC S0 SH.
    eapply fields_upd; [exact SC | reflexivity |].
    intros k o w v v' HL HV HV' C.
    do 30 (destruct k as [|k];
           [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
             first [ eapply cell_munch; [exact C | exact MU | lia | lia | cbn [disjoint_from]; lia ]
                   | apply rw_C4_cell; exact HMC | apply rw_C4_cell; exact HML | apply rw_C4_cell; exact HLV
                   | apply rw_C4_cell; exact HST | apply rw_C4_cell; exact HGD | apply rw_C4_cell; exact HNC ]
           | ]).   (*             speed: do 60 as two sentences *)
    do 30 (destruct k as [|k];
           [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
             first [ eapply cell_munch; [exact C | exact MU | lia | lia | cbn [disjoint_from]; lia ]
                   | apply rw_C4_cell; exact HMC | apply rw_C4_cell; exact HML | apply rw_C4_cell; exact HLV
                   | apply rw_C4_cell; exact HST | apply rw_C4_cell; exact HGD | apply rw_C4_cell; exact HNC ]
           | ]).
    destruct k; cbn in HL; discriminate.
  - eapply ds6u_arrays_munch; [exact AR | exact MU | cbn [disjoint_from]; split; [lia | exact I] | lia | lia].
  - unfold DS6u.ds6u_pendA in *; cbn [set_strategy dp_row set_max_chain_length set_nice_match set_good_match
                                       set_max_lazy_match set_level ds_pending_buf].
    eapply arr_munch; [exact PB | exact MU | rewrite Z.mul_1_l; cbn [disjoint_from]; split; [lia | exact I] | lia | right; lia | reflexivity].
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - exact TL.
  - unfold dsk_ranges in RG |- *. cbn -[Z.pow]. lia.
  - exact DZ.
  - exact DB8.
  - unfold dsk_inv. cbn -[Z.pow]. repeat match goal with |- _ /\ _ => split end; first [assumption | lia].
Qed.

(** srep_at when head[] and prev[] are rewritten (slide_hash) and the struct is not: ZdUpdU.srep_at_upd2 with prev too *)
Lemma srep_at_upd3 : forall (m m' : mem) L HA pv z ds ds' S p gh W,
  srep_at m L HA pv z ds S p gh -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W pv 112 -> disjoint_from W S DS6u.ds6u_SIZE ->
  disjoint_from W (DSLayout.p_window p) (arr_len (ds_window ds)) ->
  disjoint_from W (DSLayout.p_pending_buf p) (arr_len (ds_pending_buf ds)) ->
  DS6u.ds6u_scalars m S p (set_gzhead ds' gh) -> DS6u.ds6u_arrays m S ds' ->
  DS6u.ds6u_prevA m' p ds' -> DS6u.ds6u_headA m' p ds' -> DS6u.ds6u_pendA m p ds' ->
  ds_gzhead ds' = ds_gzhead ds -> ds_window ds' = ds_window ds ->
  arr_len (ds_prev ds') = arr_len (ds_prev ds) -> arr_len (ds_head ds') = arr_len (ds_head ds) ->
  ds_pending_buf ds' = ds_pending_buf ds ->
  ds_self_blk ds' = ds_self_blk ds -> ds_window_blk ds' = ds_window_blk ds -> ds_prev_blk ds' = ds_prev_blk ds ->
  ds_head_blk ds' = ds_head_blk ds -> ds_pending_buf_blk ds' = ds_pending_buf_blk ds ->
  tree_lens ds' -> dsk_ranges ds' -> dsizesU ds' -> dsk_bytes ds' -> dsk_inv ds' S p ->
  srep_at m' L HA pv z ds' S p gh.
Proof.
  intros m m' L HA pv z ds ds' S p gh W SAt MU WM DZ DS DW DB SC' AR' PA' HD' PB' EG EW EP EH EB ES EWB EPB EHB EBB
    TL' RG' DZ' DB' DI'.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZs & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof DIv as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & IS & SU & IW & WU & IP & PU & IH & HU & IB & BU).
  unfold DS6u.ds6u_SIZE in *.
  unfold srep_at, srep_at_hz. split; [exact (zsrep_munch W m m' pv S z ZS MU WM DZ)|].
  split; [exact PSTRM|]. split; [exact S0|]. split; [exact S8|]. split; [exact SH|]. split; [rewrite EG; exact GZ|].
  split; [eapply fields_munch; [exact SC' | exact DS6u.ds6u_layout_within | exact MU | exact DS | lia | unfold DS6u.ds6u_SIZE; lia]|].
  split; [eapply ds6u_arrays_munch; [exact AR' | exact MU | eapply disjoint_from_sub; [exact DS | lia | lia | lia] | lia | lia]|].
  split; [exact TL'|]. split; [exact RG'|]. split; [exact DZ'|]. split; [exact DB'|].
  split; [unfold DS6u.ds6u_windowA; rewrite EW; eapply arr_munch; [exact WA | exact MU | rewrite Z.mul_1_l; exact DW | lia | right; lia | reflexivity]|].
  split; [exact PA'|]. split; [exact HD'|].
  split; [unfold DS6u.ds6u_pendA in *; rewrite EB in PB' |- *; eapply arr_munch; [exact PB' | exact MU | rewrite Z.mul_1_l; exact DB | lia | right; lia | reflexivity]|].
  split; [unfold dsk_blocks, dsk_blocks_hz, dsk_bout, LibInvD.def_blks in *; rewrite ES, EWB, EPB, EHB, EBB, EW, EP, EH, EB; exact BLK|].
  split; [unfold dsk_wr in *; rewrite EW, EP, EH, EB; destruct WRb as (W1 & W2 & W3 & W4 & W5 & W6);
          repeat match goal with |- _ /\ _ => split end; eapply wr_at_transport; eassumption|].
  split; [unfold dsk_apart in *; rewrite EW, EP, EH, EB; exact APt | exact DI'].
Qed.

(** zlib 1.4 (                 ): srep_at_upd3 when the struct is written too (slide_hash ends with `s->slid = 1`):
    the scalars and the inline arrays are given at the NEW memory *)
Lemma srep_at_upd3s : forall (m m' : mem) L HA pv z ds ds' S p gh W,
  srep_at m L HA pv z ds S p gh -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W pv 112 ->
  disjoint_from W (DSLayout.p_window p) (arr_len (ds_window ds)) ->
  disjoint_from W (DSLayout.p_pending_buf p) (arr_len (ds_pending_buf ds)) ->
  DS6u.ds6u_scalars m' S p (set_gzhead ds' gh) -> DS6u.ds6u_arrays m' S ds' ->
  DS6u.ds6u_prevA m' p ds' -> DS6u.ds6u_headA m' p ds' -> DS6u.ds6u_pendA m p ds' ->
  ds_gzhead ds' = ds_gzhead ds -> ds_window ds' = ds_window ds ->
  arr_len (ds_prev ds') = arr_len (ds_prev ds) -> arr_len (ds_head ds') = arr_len (ds_head ds) ->
  ds_pending_buf ds' = ds_pending_buf ds ->
  ds_self_blk ds' = ds_self_blk ds -> ds_window_blk ds' = ds_window_blk ds -> ds_prev_blk ds' = ds_prev_blk ds ->
  ds_head_blk ds' = ds_head_blk ds -> ds_pending_buf_blk ds' = ds_pending_buf_blk ds ->
  tree_lens ds' -> dsk_ranges ds' -> dsizesU ds' -> dsk_bytes ds' -> dsk_inv ds' S p ->
  srep_at m' L HA pv z ds' S p gh.
Proof.
  intros m m' L HA pv z ds ds' S p gh W SAt MU WM DZ DW DB SC' AR' PA' HD' PB' EG EW EP EH EB ES EWB EPB EHB EBB
    TL' RG' DZ' DB' DI'.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZs & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof DIv as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & IS & SU & IW & WU & IP & PU & IH & HU & IB & BU).
  unfold DS6u.ds6u_SIZE in *.
  unfold srep_at, srep_at_hz. split; [exact (zsrep_munch W m m' pv S z ZS MU WM DZ)|].
  split; [exact PSTRM|]. split; [exact S0|]. split; [exact S8|]. split; [exact SH|]. split; [rewrite EG; exact GZ|].
  split; [exact SC'|]. split; [exact AR'|].
  split; [exact TL'|]. split; [exact RG'|]. split; [exact DZ'|]. split; [exact DB'|].
  split; [unfold DS6u.ds6u_windowA; rewrite EW; eapply arr_munch; [exact WA | exact MU | rewrite Z.mul_1_l; exact DW | lia | right; lia | reflexivity]|].
  split; [exact PA'|]. split; [exact HD'|].
  split; [unfold DS6u.ds6u_pendA in *; rewrite EB in PB' |- *; eapply arr_munch; [exact PB' | exact MU | rewrite Z.mul_1_l; exact DB | lia | right; lia | reflexivity]|].
  split; [unfold dsk_blocks, dsk_blocks_hz, dsk_bout, LibInvD.def_blks in *; rewrite ES, EWB, EPB, EHB, EBB, EW, EP, EH, EB; exact BLK|].
  split; [unfold dsk_wr in *; rewrite EW, EP, EH, EB; destruct WRb as (W1 & W2 & W3 & W4 & W5 & W6);
          repeat match goal with |- _ /\ _ => split end; eapply wr_at_transport; eassumption|].
  split; [unfold dsk_apart in *; rewrite EW, EP, EH, EB; exact APt | exact DI'].
Qed.

(** matches := 0 (dp_fin218's store) *)
Lemma srep_set_matches0 : forall (m m' : mem) L HA pv z X S p gh,
  srep_at m L HA pv z X S p gh -> munch [(S + 5928, S + 5932)] m m' -> wmono psegs m m' ->
  rw_cells psegs m' (S + AddrU.o_deflate_state__matches) [C4 (Z_to_bv 64 0)] ->
  srep_at m' L HA pv z (set_matches X 0) S p gh.
Proof.
  intros m m' L HA pv z X S p gh SAt MU WM HMT.
  pose proof SAt as SAt0.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof DIv as (WRR & LVR & BVR & BBR & POR & POP & STR0 & LAR & SLR & PM2 & HM2 & IS & SU & IW & WU & IP & PU & IH & HU
                     & IB & BU & HWR).
  pose proof (dsk_apart_all pv S p X APt) as AP. cbv zeta in AP.
  destruct AP as (A_zs & A_zw & A_zp & A_zh & A_zb & A_sw & A_sp & A_sh & A_sb & A_wp & A_wh & A_wb & A_ph & A_pb & A_hb).
  unfold DS6u.ds6u_SIZE in *.
  eapply (srep_at_upd m m' L HA pv z z X (set_matches X 0) S p gh _ SAt0 MU WM).
  - cbn [disjoint_from]. split; [lia | exact I].
  - cbn [disjoint_from]. split; [lia | exact I].
  - cbn [disjoint_from]. split; [lia | exact I].
  - eapply zsrep_munch; [exact ZS | exact MU | exact WM | cbn [disjoint_from]; split; [lia | exact I]].
  - (*             speed (    ): the 60 field cases see only the facts they use (z14: 22.6 s u over the whole context) *)
    clear - SC MU HMT S0 SH.
    eapply fields_upd; [exact SC | reflexivity |].
    intros k o w v v' HL HV HV' C.
    do 30 (destruct k as [|k];
           [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
             first [ eapply cell_munch; [exact C | exact MU | lia | lia | cbn [disjoint_from]; lia ]
                   | apply rw_C4_cell; exact HMT ]
           | ]).   (*             speed: do 60 as two sentences *)
    do 30 (destruct k as [|k];
           [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
             first [ eapply cell_munch; [exact C | exact MU | lia | lia | cbn [disjoint_from]; lia ]
                   | apply rw_C4_cell; exact HMT ]
           | ]).
    destruct k; cbn in HL; discriminate.
  - eapply ds6u_arrays_munch; [exact AR | exact MU | cbn [disjoint_from]; split; [lia | exact I] | lia | lia].
  - unfold DS6u.ds6u_pendA in *; cbn [set_matches ds_pending_buf].
    eapply arr_munch; [exact PB | exact MU | rewrite Z.mul_1_l; cbn [disjoint_from]; split; [lia | exact I] | lia | right; lia | reflexivity].
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - exact TL.
  - exact RG.
  - exact DZ.
  - exact DB8.
  - exact DIv.
Qed.

(* ===================================================================== *)
(** ** the twin's prev[] as u16 values (the walk slides the 16-bit cells; srep_def's twin may hold any Z there) *)

Definition norm16 (a : arr) : arr := arr_init (arr_len a) (fun i => arr_get a i mod 65536).
Definition twin16 (X : deflate_state) : deflate_state := set_prev X (norm16 (ds_prev X)).

Lemma twin16_range : forall X i, 0 <= arr_get (ds_prev (twin16 X)) i < 65536.
Proof. intros X i. unfold twin16, norm16. cbn [ds_prev set_prev]. rewrite arr_get_init. apply Z.mod_pos_bound. lia. Qed.

(** the same memory represents the normalised twin *)
Lemma srep_twin16 : forall (m : mem) L HA pv z X S p gh,
  srep_at m L HA pv z X S p gh -> srep_at m L HA pv z (twin16 X) S p gh.
Proof.
  intros m L HA pv z X S p gh SAt.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  unfold srep_at, srep_at_hz.
  refine (conj ZS (conj PSTRM (conj S0 (conj S8 (conj SH (conj GZ (conj SC (conj AR (conj TL (conj RG (conj DZ
           (conj DB8 (conj WA (conj _ (conj HD (conj PB (conj BLK (conj WRb (conj APt DIv))))))))))))))))))).
  unfold DS6u.ds6u_prevA, MemRel.cells in *. unfold twin16, norm16. cbn [ds_prev set_prev]. rewrite arr_len_init.
  intros i Hi. rewrite arr_get_init. apply (cell_mod m _ 2 (arr_get (ds_prev X) i)); [exact (PA i Hi)|].
  change (2 ^ (8 * Z.of_nat 2)) with 65536. rewrite Z.mod_mod by lia. reflexivity.
Qed.

Lemma prev_agree16 : forall Ins str ws p1 p2, prev_agree Ins str ws p1 p2 -> 0 < ws ->
  (forall i, 0 <= i < ws -> 0 <= arr_get p1 i < 65536) -> prev_agree Ins str ws p1 (norm16 p2).
Proof.
  intros Ins str ws p1 p2 H Hws R q Hq Hs. unfold norm16. rewrite arr_get_init. rewrite (H q Hq Hs).
  apply Z.mod_small. apply R. apply Z.mod_pos_bound. lia.
Qed.

(** the model state's DEQs to the normalised twin: prev agrees where it agreed (the model's values are u16: dcells) *)
Lemma deqs_twin16 : forall Y X, DEQs Y X -> 0 < ds_w_size Y -> DEQs Y (twin16 X).
Proof.
  intros Y X (DR & HZ0 & P0 & BS & LA & DC & SH) Wp.
  pose proof DC as (_ & DCP & _).
  split; [| split; [| exact (conj P0 (conj BS (conj LA (conj DC SH))))]].
  - unfold DREL, DRELh in *. destruct DR as (CORE & MS & PM & LENS & HD & WIN & PB & SB & FL & FD & FB & PRV).
    refine (conj CORE (conj MS (conj PM (conj LENS (conj HD (conj WIN (conj PB (conj SB (conj FL (conj FD (conj FB _))))))))))).
    intros L0. destruct (PRV L0) as (Ins & HC & PA). exists Ins. split; [exact HC|].
    unfold twin16. cbn [ds_prev set_prev]. apply prev_agree16; [exact PA | exact Wp | exact DCP].
  - (* zlib 1.4 (the flip; as                                 ): the pair ZdHzNewU.HZ14 reads the twin only through
       its prev, in the raw agreement *)
    destruct HZ0 as [HN HR]. split; [| exact HR].
    intros L0 M2. destruct (HN L0 M2) as (Ins & HC & HB & HE & PA).
    exists Ins. split; [exact HC | split; [exact HB | split; [exact HE |]]].
    unfold twin16. cbn [ds_prev set_prev]. apply prev_agree16; [exact PA | exact Wp | exact DCP].
Qed.

(* ===================================================================== *)
(** ** srep_at across slide_hash and CLEAR_HASH *)

(** slide_hash's model, entry by entry, on u16 values (DeflateInvHash.slide_hash_loop_get) *)
Lemma slide_loop_get : forall a n ws i, n = arr_len a -> 0 <= ws ->
  (forall j, 0 <= j < arr_len a -> 0 <= arr_get a j < 65536) -> 0 <= i < n ->
  arr_get (slide_hash_loop (Z.to_nat n) a n ws) i = slid ws (arr_get a i).
Proof.
  intros a n ws i En Hws R Hi. rewrite (DeflateInvHash.slide_hash_loop_get (Z.to_nat n) a n ws i) by first [lia | exact R].
  replace ((0 <=? i) && (i <? n)) with true by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
  reflexivity.
Qed.

Lemma srep_slide : forall (m m' : mem) L HA pv z X S p gh,
  srep_at m L HA pv z X S p gh ->
  munch [(DSLayout.p_head p, DSLayout.p_head p + 2 * ds_hash_size X); (DSLayout.p_prev p, DSLayout.p_prev p + 2 * ds_w_size X);
         (S + 5960, S + 5964)] m m' ->
  wmono psegs m m' ->
  (forall i, 0 <= i < ds_hash_size X -> 0 <= arr_get (ds_head X) i < 65536) ->
  (forall i, 0 <= i < ds_w_size X -> 0 <= arr_get (ds_prev X) i < 65536) ->
  MemRel.cells psegs m' (DSLayout.p_head p) 2 2 (ds_hash_size X) (fun i => slid (ds_w_size X) (arr_get (ds_head X) i)) ->
  MemRel.cells psegs m' (DSLayout.p_prev p) 2 2 (ds_w_size X) (fun i => slid (ds_w_size X) (arr_get (ds_prev X) i)) ->
  rw_cells psegs m' (S + 5960) [C4 (Z_to_bv 64 1)] ->
  srep_at m' L HA pv z (slide_hash X) S p gh.
Proof.
  (* zlib 1.4 (                 , STATEMENT CHANGE on a 1.4 code fact): slide_hash ends with `s->slid = 1`
     (ZdParamsRawU.slide_post), so the write set has the 4 bytes at S + 5960 and the lemma takes that cell; the
     scalars are redone by fields_upd (cell 59 from the slid cell, the other 59 untouched) *)
  intros m m' L HA pv z X S p gh SAt MU WM RH RP CH CP HSL.
  pose proof SAt as SAt0.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof DZ as (WBR & HBR & EWS & EWM & EHS & EHM & EHSh & ELB & EWSz & EWL & EPL & EHL & EBL & EPBS).
  pose proof (dsk_apart_all pv S p X APt) as AP. cbv zeta in AP.
  destruct AP as (A_zs & A_zw & A_zp & A_zh & A_zb & A_sw & A_sp & A_sh & A_sb & A_wp & A_wh & A_wb & A_ph & A_pb & A_hb).
  unfold DS6u.ds6u_SIZE in *.
  assert (WS0 : 0 < ds_w_size X) by (rewrite EWS; apply Z.pow_pos_nonneg; clear - WBR; lia).
  rewrite slide_hash_eq.
  eapply (srep_at_upd3s m m' L HA pv z X _ S p gh _ SAt0 MU WM).
  - cbn [disjoint_from]. clear - A_zh A_zp A_zs EHL EPL. repeat split; lia.
  - cbn [disjoint_from]. clear - A_wh A_wp A_sw EHL EPL. repeat split; lia.
  - cbn [disjoint_from]. clear - A_hb A_pb A_sb EHL EPL. repeat split; lia.
  - clear - SC MU HSL A_sh A_sp EHL EPL S0 SH.
    eapply fields_upd; [exact SC | reflexivity |].
    intros k o w v v' HL HV HV' C.
    do 20 (destruct k as [|k];
           [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
             first [ eapply cell_munch; [exact C | exact MU | lia | lia | cbn [disjoint_from]; repeat split; lia ]
                   | apply rw_C4_cell; exact HSL ]
           | ]).   (*             speed: do 60 as three sentences *)
    do 20 (destruct k as [|k];
           [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
             first [ eapply cell_munch; [exact C | exact MU | lia | lia | cbn [disjoint_from]; repeat split; lia ]
                   | apply rw_C4_cell; exact HSL ]
           | ]).
    do 20 (destruct k as [|k];
           [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
             first [ eapply cell_munch; [exact C | exact MU | lia | lia | cbn [disjoint_from]; repeat split; lia ]
                   | apply rw_C4_cell; exact HSL ]
           | ]).
    destruct k; cbn in HL; discriminate.
  - eapply ds6u_arrays_munch; [exact AR | exact MU | cbn [disjoint_from]; clear - A_sh A_sp EHL EPL S0 SH; repeat split; lia
                              | lia | lia].
  - unfold DS6u.ds6u_prevA, MemRel.cells. cbn [ds_prev set_prev set_slid]. rewrite DeflateInvHash.slide_hash_loop_len.
    intros i Hi. rewrite (slide_loop_get (ds_prev X) (ds_w_size X))
      by first [clear - EPL WS0 Hi; lia | intros j Hj; apply RP; clear - EPL Hj; lia].
    apply CP. clear - EPL Hi. lia.
  - unfold DS6u.ds6u_headA, MemRel.cells. cbn [ds_head set_prev set_head set_slid]. rewrite DeflateInvHash.slide_hash_loop_len.
    intros i Hi. rewrite (slide_loop_get (ds_head X) (ds_hash_size X))
      by first [clear - EHL WS0 Hi; lia | intros j Hj; apply RH; clear - EHL Hj; lia].
    apply CH. clear - EHL Hi. lia.
  - exact PB.
  - reflexivity.
  - reflexivity.
  - cbn [ds_prev set_prev set_slid]. apply DeflateInvHash.slide_hash_loop_len.
  - cbn [ds_head set_prev set_head set_slid]. apply DeflateInvHash.slide_hash_loop_len.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - exact TL.
  - exact RG.
  - unfold dsizesU in *. cbn [ds_prev ds_head set_prev set_head set_slid]. rewrite !DeflateInvHash.slide_hash_loop_len. exact DZ.
  - exact DB8.
  - unfold dsk_inv in *. cbn [ds_prev ds_head set_prev set_head set_slid]. rewrite !DeflateInvHash.slide_hash_loop_len. exact DIv.
Qed.

(** CLEAR_HASH: head[hash_size - 1] = 0 and the rest zeroed (ZdReset2U's lm_init step, at any state) *)
Lemma srep_clear : forall (m m' : mem) L HA pv z X S p gh,
  srep_at m L HA pv z X S p gh ->
  munch [(DSLayout.p_head p + 2 * (ds_hash_size X - 1), DSLayout.p_head p + 2 * ds_hash_size X);
         (DSLayout.p_head p, DSLayout.p_head p + 2 * (ds_hash_size X - 1)); (S + 5960, S + 5964)] m m' ->
  wmono psegs m m' ->
  MemRel.cell psegs m' (DSLayout.p_head p + 2 * (ds_hash_size X - 1)) 2 0 ->
  MemRel.cells psegs m' (DSLayout.p_head p) 2 2 (ds_hash_size X - 1) (fun _ => 0) ->
  rw_cells psegs m' (S + 5960) [C4 (Z_to_bv 64 0)] ->
  srep_at m' L HA pv z (clear_hash X) S p gh.
Proof.
  (* zlib 1.4 (                 , STATEMENT CHANGE on a 1.4 code fact): CLEAR_HASH also stores `s->slid = 0`
     (ZdParamsRawU.dp_slid218), so the write set has the 4 bytes at S + 5960 and the lemma takes that cell *)
  intros m m' L HA pv z X S p gh SAt MU WM CL CR HSL.
  pose proof SAt as SAt0.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof DZ as (WBR & HBR & EWS & EWM & EHS & EHM & EHSh & ELB & EWSz & EWL & EPL & EHL & EBL & EPBS).
  pose proof (dsk_apart_all pv S p X APt) as AP. cbv zeta in AP.
  destruct AP as (A_zs & A_zw & A_zp & A_zh & A_zb & A_sw & A_sp & A_sh & A_sb & A_wp & A_wh & A_wb & A_ph & A_pb & A_hb).
  assert (HS0 : 1 <= ds_hash_size X) by (rewrite EHS; assert (1 = 2 ^ 0) as -> by reflexivity; apply Z.pow_le_mono_r; clear - HBR; lia).
  unfold DS6u.ds6u_SIZE in *.
  unfold clear_hash, NIL. cbn [ds_head ds_hash_size set_head].
  eapply (srep_at_upd2 m m' L HA pv z z X _ S p gh _ SAt0 MU WM).
  - cbn [disjoint_from]. clear - A_wh A_sw EHL HS0. repeat split; lia.
  - cbn [disjoint_from]. clear - A_ph A_sp EHL HS0. repeat split; lia.
  - eapply zsrep_munch; [exact ZS | exact MU | exact WM | cbn [disjoint_from]; clear - A_zh A_zs EHL HS0; repeat split; lia].
  - clear - SC MU HSL A_sh EHL HS0 S0 SH.
    eapply fields_upd; [exact SC | reflexivity |].
    intros k o w v v' HL HV HV' C.
    do 20 (destruct k as [|k];
           [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
             first [ eapply cell_munch; [exact C | exact MU | lia | lia | cbn [disjoint_from]; repeat split; lia ]
                   | apply rw_C4_cell; exact HSL ]
           | ]).   (*             speed: do 60 as three sentences *)
    do 20 (destruct k as [|k];
           [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
             first [ eapply cell_munch; [exact C | exact MU | lia | lia | cbn [disjoint_from]; repeat split; lia ]
                   | apply rw_C4_cell; exact HSL ]
           | ]).
    do 20 (destruct k as [|k];
           [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
             first [ eapply cell_munch; [exact C | exact MU | lia | lia | cbn [disjoint_from]; repeat split; lia ]
                   | apply rw_C4_cell; exact HSL ]
           | ]).
    destruct k; cbn in HL; discriminate.
  - eapply ds6u_arrays_munch; [exact AR | exact MU | cbn [disjoint_from]; clear - A_sh EHL HS0 S0 SH; repeat split; lia | lia | lia].
  - unfold DS6u.ds6u_pendA in *. cbn [ds_pending_buf set_head set_slid].
    eapply arr_munch; [exact PB | exact MU | rewrite Z.mul_1_l; cbn [disjoint_from]; clear - A_hb A_sb EHL HS0; repeat split; lia
                      | clear - DIv; unfold dsk_inv in DIv; lia | right; clear - DIv; unfold dsk_inv in DIv; lia | reflexivity].
  - unfold DS6u.ds6u_headA, MemRel.cells. cbn [ds_head set_head set_slid]. rewrite arr_len_fill, arr_len_set.
    intros i Hi. rewrite (ZdReset2U.clear_head_get (ds_head X) (ds_hash_size X) i) by (clear - EHL HS0 Hi; lia).
    destruct (Z.lt_ge_cases i (ds_hash_size X - 1)) as [Hl|Hg].
    + exact (CR i ltac:(clear - Hi Hl; lia)).
    + replace i with (ds_hash_size X - 1) by (clear - EHL Hi Hg; lia). exact CL.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - cbn [ds_head set_head set_slid]. rewrite arr_len_fill, arr_len_set. reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - exact TL.
  - exact RG.
  - unfold dsizesU in *. cbn [ds_head set_head set_slid]. rewrite arr_len_fill, arr_len_set. exact DZ.
  - exact DB8.
  - unfold dsk_inv in *. cbn [ds_head set_head set_slid]. rewrite arr_len_fill, arr_len_set. exact DIv.
Qed.

(* ===================================================================== *)
(** ** the model's switch, as the code runs it *)

Lemma dp_switch_eq : forall X nl st,
  DeflateParams.deflateParams_switch X nl st =
  if ds_level X =? nl then set_strategy X st
  else set_strategy (dp_row (if (ds_level X =? 0) && negb (ds_matches X =? 0)
                             then set_matches (if ds_matches X =? 1 then slide_hash X else clear_hash X) 0 else X) nl) st.
Proof.
  intros X nl st. unfold DeflateParams.deflateParams_switch, dp_row.
  destruct (Z.eqb (ds_level X) nl); cbn [negb]; [reflexivity|].
  unfold cfg_good, cfg_lazy, cfg_nice, cfg_chain.
  destruct (DeflateLz.configuration_table nl) as [[[g l] n] c]. reflexivity.
Qed.

(** matches as a cell (DSLayout's field 54) *)
Lemma ds6u_matchesP : forall (m : mem) S p ds, DS6u.ds6u_scalars m S p ds -> MemRel.cell psegs m (S + 5928) 4 (ds_matches ds).
Proof. intros m S p ds H. exact (MemRel.fields_nth Segs6u.s6u_segs m S _ _ 54 5928 4%nat _ H eq_refl eq_refl). Qed.

(** the Z_OK return through the epilogue, as the statement's zd_ret, with the earlier stores of the switch *)
Lemma ok_to_ret : forall (F : bvmap 5 word) (fc : bv 32) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    lo W Wa W' (m1 m3 : mem) (P Q' : mem -> Prop) ms,
  dp_ok_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo W' m3 P ms ->
  munch Wa m1 m3 -> wmono psegs m1 m3 -> sub_fp Wa (W ++ [(lo, bv_unsigned sp)]) -> sub_fp W' (W ++ [(lo, bv_unsigned sp)]) ->
  frm0 fc -> (forall m', munch W' m3 m' -> wmono psegs m3 m' -> P m' -> Q' m') ->
  ZdStmt2DU.zd_ret F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo W m1 0 Q' ms.
Proof.
  intros F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo W Wa W' m1 m3 P Q' ms
    (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & E & MU' & WM' & MI' & ST' & HP)
    MUa WMa SA SB FRM HQ.
  unfold ZdStmt2DU.zd_ret. exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', fc, m'.
  split; [exact E|]. split; [exact FRM|]. split; [lia|].
  split; [apply (munch_trans _ m1 m3 m'); [eapply munch_weaken; [exact SA | exact MUa] | eapply munch_weaken; [exact SB | exact MU']]|].
  split; [exact (wmono_trans psegs m1 m3 m' WMa WM')|]. split; [exact MI'|]. split; [exact ST'|].
  exact (HQ m' MU' WM' HP).
Qed.

(* ===================================================================== *)
(** ** the switch's tails over srep_at *)

(** the state struct lies outside the image, so apart from configuration_table *)
Lemma state_apart_table : forall X S p, dsk_inv X S p ->
  S + 5968 <= AddrU.d_configuration_table \/ AddrU.d_configuration_table + 160 <= S.
Proof.
  intros X S p DIv. pose proof DIv as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & IS & _).
  unfold DS6u.ds6u_SIZE in IS. lia.
Qed.

(** + 0x224 with the state represented: the row, the strategy, the return *)
Lemma dp_set_srep : forall L HA (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 a0 a3 a4 a5 a6 a7 ra' s1' s4' s5' : word)
    (lo pv : Z) z Y S p gh nl st (j : list byte),
  srep_at m L HA pv z Y S p gh -> mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -64) -> lo + 64 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -64) [CB 8 j; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  (S + 5968 <= lo \/ bv_unsigned sp <= S) -> ro_cells psegs m AddrU.d_configuration_table [CB 160 cfg_tab_bytes] ->
  0 <= nl <= 9 ->
  evt psegs (dp_ok_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo [(S + 188, S + 212)] m
               (fun m' => srep_at m' L HA pv z (set_strategy (dp_row Y nl) st) S p gh))
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 S) s1' a0 (Z_to_bv 64 nl) (Z_to_bv 64 st)
             a3 a4 a5 a6 a7 (Z_to_bv 64 AddrU.d_configuration_table) (Z_to_bv 64 (2^64 - 1 - AddrU.d_configuration_table))
             s4' s5' s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x228))) fc None m (seg_rom psegs)).
Proof.
  intros until j. intros SAt MI ST LOSP FR SS CTAB NLR.
  pose proof SAt as SAt0.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  destruct WRb as (WS1 & _).
  pose proof (state_apart_table Y S p DIv) as STB.
  pose proof (DS6u.ds6u_max_chain_length _ _ _ _ SC) as F1. pose proof (DS6u.ds6u_max_lazy_match _ _ _ _ SC) as F2.
  pose proof (DS6u.ds6u_level _ _ _ _ SC) as F3. pose proof (DS6u.ds6u_strategy _ _ _ _ SC) as F4.
  pose proof (DS6u.ds6u_good_match _ _ _ _ SC) as F5. pose proof (DS6u.ds6u_nice_match _ _ _ _ SC) as F6.
  unfold Segs6u.s6u_segs in F1, F2, F3, F4, F5, F6.
  apply cell_rw_C4 with (S := S) in F1; [|exact WS1|lia|unfold DS6u.ds6u_SIZE; lia|lia].
  apply cell_rw_C4 with (S := S) in F2; [|exact WS1|lia|unfold DS6u.ds6u_SIZE; lia|lia].
  apply cell_rw_C4 with (S := S) in F3; [|exact WS1|lia|unfold DS6u.ds6u_SIZE; lia|lia].
  apply cell_rw_C4 with (S := S) in F4; [|exact WS1|lia|unfold DS6u.ds6u_SIZE; lia|lia].
  apply cell_rw_C4 with (S := S) in F5; [|exact WS1|lia|unfold DS6u.ds6u_SIZE; lia|lia].
  apply cell_rw_C4 with (S := S) in F6; [|exact WS1|lia|unfold DS6u.ds6u_SIZE; lia|lia].
  eapply evt_mono.
  { exact (dp_set m F fc ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 a0 a3 a4 a5 a6 a7 ra' s1' s4' s5'
             lo S nl st j _ _ _ _ _ _ MI ST LOSP FR S0 SH SS NLR CTAB STB F1 F2 F3 F4 F5 F6). }
  intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & E & MU & WM & MI' & ST' & H1 & H2 & H3 & H4 & H5 & H6).
  exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
  repeat (split; [eassumption|]).
  exact (srep_set_row m m' L HA pv z Y S p gh nl st SAt0 MU WM NLR H1 H2 H3 H4 H5 H6).
Qed.

(** + 0x254 with the state represented: the strategy, the return *)
Lemma dp_same_srep : forall L HA (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 a0 a1 a3 a4 a5 a6 a7 ra' s1' s2' s3' s4' s5' : word)
    (lo pv : Z) z Y S p gh st (j : list byte),
  srep_at m L HA pv z Y S p gh -> mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -64) -> lo + 64 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -64) [CB 8 j; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  (S + 5968 <= lo \/ bv_unsigned sp <= S) ->
  evt psegs (dp_ok_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo [(S + 200, S + 204)] m
               (fun m' => srep_at m' L HA pv z (set_strategy Y st) S p gh))
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 S) s1' a0 a1 (Z_to_bv 64 st)
             a3 a4 a5 a6 a7 s2' s3' s4' s5' s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x258))) fc None m (seg_rom psegs)).
Proof.
  intros until j. intros SAt MI ST LOSP FR SS.
  pose proof SAt as SAt0.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  destruct WRb as (WS1 & _).
  pose proof (DS6u.ds6u_strategy _ _ _ _ SC) as F4. unfold Segs6u.s6u_segs in F4.
  apply cell_rw_C4 with (S := S) in F4; [|exact WS1|lia|unfold DS6u.ds6u_SIZE; lia|lia].
  eapply evt_mono.
  { exact (dp_same m F fc ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 a0 a1 a3 a4 a5 a6 a7
             ra' (Z_to_bv 64 S) s1' s2' s3' s4' s5' lo S st j _ MI ST LOSP FR S0 SH SS F4). }
  intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & E & MU & WM & MI' & ST' & H4).
  exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
  repeat (split; [eassumption|]).
  exact (srep_set_strategy m m' L HA pv z Y S p gh st SAt0 MU WM H4).
Qed.

(** + 0x218 with the state represented: matches := 0, then dp_set_srep *)
Lemma dp_fin_srep : forall L HA (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 a0 a1 a2 a3 a4 a5 a6 a7 ra' : word)
    (lo pv : Z) z Y S p gh nl st (j : list byte),
  srep_at m L HA pv z Y S p gh -> mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -64) -> lo + 64 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -64) [CB 8 j; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  (S + 5968 <= lo \/ bv_unsigned sp <= S) -> ro_cells psegs m AddrU.d_configuration_table [CB 160 cfg_tab_bytes] ->
  0 <= nl <= 9 ->
  evt psegs (dp_ok_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo [(S + 5928, S + 5932); (S + 188, S + 212)] m
               (fun m' => srep_at m' L HA pv z (set_strategy (dp_row (set_matches Y 0) nl) st) S p gh))
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 S) (Z_to_bv 64 (S + AddrU.o_deflate_state__matches))
             a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 AddrU.d_configuration_table) (Z_to_bv 64 (2^64 - 1 - AddrU.d_configuration_table))
             (Z_to_bv 64 nl) (Z_to_bv 64 st) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x21c))) fc None m (seg_rom psegs)).
Proof.
  intros until j. intros SAt MI ST LOSP FR SS CTAB NLR.
  pose proof SAt as SAt0.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  destruct WRb as (WS1 & _).
  pose proof (state_apart_table Y S p DIv) as STB.
  pose proof (ds6u_matchesP _ _ _ _ SC) as FM.
  apply cell_rw_C4 with (S := S) in FM; [|exact WS1|lia|unfold DS6u.ds6u_SIZE; lia|lia].
  pose proof (proj1 ST) as LO0.
  pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2^64) in SPR.
  eapply (dp_fin218 _ m F fc ra' (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 S) a0 a1 a2 a3 a4 a5 a6 a7
            (Z_to_bv 64 AddrU.d_configuration_table) (Z_to_bv 64 (2^64 - 1 - AddrU.d_configuration_table))
            s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 S nl st _ MI S0 SH FM).
  intros m3 MI3 MU3 WM3 HMT3.
  pose proof (srep_set_matches0 m m3 L HA pv z Y S p gh SAt0 MU3 WM3 HMT3) as SAt3.
  pose proof (rw_cells_transport psegs _ m m3 _ _ FR MU3 WM3
                ltac:(cbn [disjoint_from]; simpl_sizes; clear - SS LOSP SPR; repeat split; lia)) as FR3.
  assert (ST3 : stk psegs m3 lo (bv_unsigned sp + -64)).
  { eapply stk_transport_disjoint; [exact ST | exact MU3 | exact WM3 |]. cbn [disjoint_from]. clear - SS LOSP. repeat split; lia. }
  pose proof (ro_cells_transport psegs _ m m3 _ _ CTAB MU3
                ltac:(cbn [disjoint_from]; simpl_sizes; clear - STB; repeat split; lia)) as CT3.
  eapply evt_mono.
  { exact (dp_set_srep L HA m3 F fc ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 a0 a3 a4 a5 a6 a7 ra'
             (Z_to_bv 64 (S + AddrU.o_deflate_state__matches)) (Z_to_bv 64 nl) (Z_to_bv 64 st) lo pv z (set_matches Y 0) S p gh nl st j
             SAt3 MI3 ST3 LOSP FR3 SS CT3 NLR). }
  intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & E & MU & WM & MI' & ST' & HP).
  exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
  split; [exact E|].
  split.
  { apply (munch_trans _ m m3 m').
    - eapply munch_weaken; [|exact MU3]. intros x Hx. cbn [outside] in Hx |- *. tauto.
    - eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *. tauto. }
  split; [exact (wmono_trans psegs m m3 m' WM3 WM)|]. split; [exact MI'|]. split; [exact ST'|]. exact HP.
Qed.

(* ===================================================================== *)
(** ** the whole switch over srep_at: + 0x110 / + 0x114 / + 0x254 to the return, srep_at at deflateParams_switch *)

(** everything the switch may write: head[], prev[], matches, the row's fields and the strategy *)
Definition dp_W (S : Z) (p : DSLayout.ds_ptrs) (Y : deflate_state) : list (Z * Z) :=
  [(DSLayout.p_head p, DSLayout.p_head p + 2 * ds_hash_size Y); (DSLayout.p_prev p, DSLayout.p_prev p + 2 * ds_w_size Y);
   (S + 5928, S + 5932); (S + 188, S + 212); (S + 5960, S + 5964)].   (* zlib 1.4: and slid *)

Lemma ok_post_sub : forall F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo W W' (m : mem) (P P' : mem -> Prop) ms,
  dp_ok_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo W m P ms -> sub_fp W W' ->
  (forall m', P m' -> P' m') -> dp_ok_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo W' m P' ms.
Proof.
  intros until ms.
  intros (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & E & MU & WM & MI & ST & HP) SB IMP.
  exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
  split; [exact E|]. split; [eapply munch_weaken; [exact SB | exact MU]|]. split; [exact WM|]. split; [exact MI|].
  split; [exact ST|]. exact (IMP _ HP).
Qed.

Lemma ok_post_pre : forall F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo W W1 W2 (m m2 : mem) (P : mem -> Prop) ms,
  dp_ok_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo W2 m2 P ms -> munch W1 m m2 -> wmono psegs m m2 ->
  sub_fp W1 W -> sub_fp W2 W -> dp_ok_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo W m P ms.
Proof.
  intros until ms.
  intros (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & E & MU & WM & MI & ST & HP)
    MU1 WM1 S1 S2.
  exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
  split; [exact E|].
  split; [apply (munch_trans _ m m2 m'); [eapply munch_weaken; [exact S1 | exact MU1] | eapply munch_weaken; [exact S2 | exact MU]]|].
  split; [exact (wmono_trans psegs m m2 m' WM1 WM)|]. split; [exact MI|]. split; [exact ST|]. exact HP.
Qed.

(** a disjunction kept out of lia's sight (lia case-splits every disjunction in context); [unfold dp_hide] to use it *)
Definition dp_hide (P : Prop) : Prop := P.
Local Ltac dp_hide_disj := repeat match goal with H : ?A \/ ?B |- _ => change (dp_hide (A \/ B)) in H end.

(** + 0x114 (the level changes): from level 0 with matches, slide_hash (matches 1) or CLEAR_HASH (matches 2) and
    + 0x218; else straight to the row at + 0x224 *)
Lemma dp_sw_srep : forall L HA (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 s1r a3 a4 a5 a6 a7 ra' s4r s5r : word)
    (lo pv : Z) z Y S p gh nl st (j : list byte),
  srep_at m L HA pv z Y S p gh -> mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -64) -> lo + 64 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -64) [CB 8 j; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  (S + 5968 <= lo \/ bv_unsigned sp <= S) ->
  (DSLayout.p_prev p + 2 * arr_len (ds_prev Y) <= lo \/ bv_unsigned sp <= DSLayout.p_prev p) ->
  (DSLayout.p_head p + 2 * arr_len (ds_head Y) <= lo \/ bv_unsigned sp <= DSLayout.p_head p) ->
  ro_cells psegs m AddrU.d_configuration_table [CB 160 cfg_tab_bytes] ->
  0 <= nl <= 9 -> ds_level Y <> nl -> 0 <= ds_matches Y <= 2 ->
  (forall i, 0 <= i < ds_hash_size Y -> 0 <= arr_get (ds_head Y) i < 65536) ->
  (forall i, 0 <= i < ds_w_size Y -> 0 <= arr_get (ds_prev Y) i < 65536) ->
  evt psegs (dp_ok_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (dp_W S p Y) m
               (fun m' => srep_at m' L HA pv z (DeflateParams.deflateParams_switch Y nl st) S p gh))
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 S) s1r (Z_to_bv 64 (ds_level Y))
             (Z_to_bv 64 nl) (Z_to_bv 64 st) a3 a4 a5 a6 a7 (Z_to_bv 64 AddrU.d_configuration_table)
             (Z_to_bv 64 (2^64 - 1 - AddrU.d_configuration_table)) s4r s5r s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x114))) fc None m (seg_rom psegs)).
Proof.
  intros until j. intros SAt MI ST LOSP FR SS PS0 HS0 CTAB NLR LNE MTR RH RP.
  pose proof SAt as SAt0.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof DIv as (WRR & LVR & BVR & BBR & POR & POP & STR0 & LAR & SLR & PM2 & HM2 & IS & SU & IW & WU & IP & PU & IH & HU
                     & IB & BU & HWR).
  pose proof DZ as (WBR & HBR & EWS & EWM & EHS & EHM & EHSh & ELB & EWSz & EWL & EPL & EHL & EBL & EPBS).
  pose proof (dsk_apart_all pv S p Y APt) as AP. cbv zeta in AP.
  destruct AP as (A_zs & A_zw & A_zp & A_zh & A_zb & A_sw & A_sp & A_sh & A_sb & A_wp & A_wh & A_wb & A_ph & A_pb & A_hb).
  destruct WRb as (WS1 & WW1 & WP1 & WH1 & WB1 & WZ1).
  pose proof (proj1 ST) as LO0.
  pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2^64) in SPR.
  pose proof (state_apart_table Y S p DIv) as STB.
  unfold DS6u.ds6u_SIZE in *.
  rewrite EHL in WH1, HS0, IH, HU, A_sh, A_ph. rewrite EPL in WP1, PS0, IP, PU, A_sp, A_ph.
  assert (WSR : 2^9 <= ds_w_size Y <= 2^15) by (rewrite EWS; split; apply Z.pow_le_mono_r; lia).
  assert (HSR : 2^8 <= ds_hash_size Y <= 2^16) by (rewrite EHS; split; apply Z.pow_le_mono_r; lia).
  (* the numeric facts the paths need, then every disjunction hidden *)
  assert (PH0 : 0 < DSLayout.p_head p) by (clear - IH; lia).
  assert (PP0 : 0 < DSLayout.p_prev p) by (clear - IP; lia).
  assert (HPD : DSLayout.p_head p + 2 * ds_hash_size Y <= DSLayout.p_prev p
                \/ DSLayout.p_prev p + 2 * ds_w_size Y <= DSLayout.p_head p) by (clear - A_ph; lia).
  assert (SHD : S + 5968 <= DSLayout.p_head p \/ DSLayout.p_head p + 2 * ds_hash_size Y <= S) by (clear - A_sh; lia).
  assert (TH : DSLayout.p_head p + 2 * ds_hash_size Y <= AddrU.d_configuration_table
               \/ AddrU.d_configuration_table + 160 <= DSLayout.p_head p) by (clear - IH; lia).
  assert (TP : DSLayout.p_prev p + 2 * ds_w_size Y <= AddrU.d_configuration_table
               \/ AddrU.d_configuration_table + 160 <= DSLayout.p_prev p) by (clear - IP; lia).
  (* zlib 1.4 (                 ): slid's 4 bytes at S + 5960 as bytes (slide_hash's and dp_slid218's stores take
     them), and prev[] apart from the struct (slide_hash_spec's new premise) *)
  assert (WSL : wr_at psegs m (S + 5960) 4) by (eapply wr_at_sub; [exact WS1 | lia ..]).
  destruct (ZdReset2U.junk_CB4 m (S + 5960) WSL ltac:(clear - IS; lia)) as (jsl & HSL).
  assert (SPD : S + 5968 <= DSLayout.p_prev p \/ DSLayout.p_prev p + 2 * ds_w_size Y <= S) by (clear - A_sp; lia).
  clear A_zs A_zw A_zp A_zh A_zb A_sw A_sp A_sh A_sb A_wp A_wh A_wb A_ph A_pb A_hb IS IW IP IH IB.
  dp_hide_disj.
  (* the cells the switch reads *)
  pose proof (DS6u.ds6u_w_size _ _ _ _ SC) as CW. pose proof (DS6u.ds6u_hash_size _ _ _ _ SC) as CH.
  pose proof (DS6u.ds6u_head _ _ _ _ SC) as CHD. pose proof (DS6u.ds6u_prev _ _ _ _ SC) as CPV.
  pose proof (ds6u_matchesP _ _ _ _ SC) as CMT.
  cbn [ds_w_size ds_hash_size ds_matches set_gzhead] in CW, CH, CMT.
  unfold Segs6u.s6u_segs in CW, CH, CHD, CPV.
  apply CellBridge.cell_ro_cells_C4 in CW; [|lia|lia]. apply CellBridge.cell_ro_cells_C4 in CH; [|lia|lia].
  apply CellBridge.cell_ro_cells_C8 in CHD; [|lia|lia]. apply CellBridge.cell_ro_cells_C8 in CPV; [|lia|lia].
  apply CellBridge.cell_ro_cells_C4 in CMT; [|lia|lia].
  assert (HC : MemRel.cells psegs m (DSLayout.p_head p) 2 2 (ds_hash_size Y) (arr_get (ds_head Y))).
  { unfold DS6u.ds6u_headA, Segs6u.s6u_segs in HD. rewrite <- EHL. exact HD. }
  assert (PC : MemRel.cells psegs m (DSLayout.p_prev p) 2 2 (ds_w_size Y) (arr_get (ds_prev Y))).
  { unfold DS6u.ds6u_prevA, Segs6u.s6u_segs in PA. rewrite <- EPL. exact PA. }
  assert (CLH : rw_cells psegs m (DSLayout.p_head p + 2 * (ds_hash_size Y - 1))
                  [C2 (Z_to_bv 64 (arr_get (ds_head Y) (ds_hash_size Y - 1)))]).
  { eapply cell_rw_C2_inP; [apply HC; lia | exact WH1 | lia | lia | lia]. }
  rewrite dp_switch_eq.
  destruct (Z.eqb_spec (ds_level Y) nl) as [E|_]; [contradiction|].
  eapply (dp_sw _ m F fc ra' (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 s1r a3 a4 a5 a6 a7 s4r s5r
            s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 S (ds_level Y) nl st (ds_matches Y) (ds_hash_size Y) (DSLayout.p_head p)
            _ MI S0 SH S8 LVR NLR LNE CMT MTR CH ltac:(lia) CHD PH0 HM2 ltac:(lia) (fun _ _ => CLH)).
  - (* no hash work: the row *)
    intros HN a0' s1' a3' a4' a5'.
    replace ((ds_level Y =? 0) && negb (ds_matches Y =? 0)) with false
      by (destruct HN as [HN|HN]; [rewrite (proj2 (Z.eqb_neq _ _) HN); reflexivity
                                  | rewrite HN; cbn [Z.eqb negb]; destruct (ds_level Y =? 0); reflexivity]).
    eapply evt_mono; [eapply dp_set_srep; [exact SAt0 | exact MI | exact ST | exact LOSP | exact FR | exact SS | exact CTAB
                                          | exact NLR] |].
    intros ms' H. eapply ok_post_sub; [exact H | | intros m' X; exact X].
    intros x Hx. unfold dp_W in Hx. cbn [outside] in Hx |- *. destruct Hx as (_ & _ & _ & H4 & _). split; [exact H4 | exact I].
  - (* matches 1: slide_hash, back at + 0x144, on to + 0x218 *)
    intros L0 M1 a3'.
    replace ((ds_level Y =? 0) && negb (ds_matches Y =? 0)) with true by (rewrite L0, M1; reflexivity).
    replace (ds_matches Y =? 1) with true by (rewrite M1; reflexivity).
    eapply evt_cut.
    { eapply (slide_hash_spec m F) with (ws := ds_w_size Y) (hs := ds_hash_size Y) (ph := DSLayout.p_head p)
        (pp := DSLayout.p_prev p) (fh := arr_get (ds_head Y)) (fp := arr_get (ds_prev Y)) (jsl := jsl).
      all: first [ exact MI | exact S0 | exact SH | exact S8 | exact CW | exact CH | exact CHD | exact CPV | exact HM2 | exact PM2
                 | exact HC | exact PC | exact WH1 | exact WP1 | exact RH | exact RP
                 | exact PH0 | exact PP0 | exact HPD | exact SHD | exact SPD | exact HSL | lia
                 | rewrite unsigned_lit by lia; reflexivity ]. }
    intros ms1 (b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & m1 & E1 & MU1 & WM1 & MI1 & HC1 & PC1 & SL1). subst ms1.
    rewrite ret_pc_even by (first [lia | reflexivity]).
    apply dp_j144.
    pose proof (srep_slide m m1 L HA pv z Y S p gh SAt0 MU1 WM1 RH RP HC1 PC1 SL1) as SAt1.
    pose proof (rw_cells_transport psegs _ m m1 _ _ FR MU1 WM1
                  ltac:(cbn [disjoint_from]; simpl_sizes; unfold dp_hide in *; clear - HS0 PS0 SS LOSP SPR; repeat split; lia))
      as FR1.
    assert (ST1 : stk psegs m1 lo (bv_unsigned sp + -64)).
    { eapply stk_transport_disjoint; [exact ST | exact MU1 | exact WM1 |].
      cbn [disjoint_from]. unfold dp_hide in *. clear - HS0 PS0 SS LOSP. repeat split; lia. }
    pose proof (ro_cells_transport psegs _ m m1 _ _ CTAB MU1
                  ltac:(cbn [disjoint_from]; simpl_sizes; unfold dp_hide in *; clear - TH TP STB; repeat split; lia)) as CT1.
    eapply evt_mono.
    { eapply dp_fin_srep; [exact SAt1 | exact MI1 | exact ST1 | exact LOSP | exact FR1 | exact SS | exact CT1 | exact NLR]. }
    intros ms' H. eapply ok_post_pre; [exact H | exact MU1 | exact WM1 | |].
    + intros x Hx. unfold dp_W in Hx. cbn [outside] in Hx |- *. tauto.
    + intros x Hx. unfold dp_W in Hx. cbn [outside] in Hx |- *. tauto.
  - (* matches 2: CLEAR_HASH, head[hs - 1] = 0 then memset of the rest, back at + 0x218 *)
    intros L0 M2 m1 c4 c5 c6 MI1 MU1 WM1 CL1.
    replace ((ds_level Y =? 0) && negb (ds_matches Y =? 0)) with true by (rewrite L0, M2; reflexivity).
    replace (ds_matches Y =? 1) with false by (rewrite M2; reflexivity).
    assert (HDP : MemRel.cells psegs m1 (DSLayout.p_head p) 2 2 (ds_hash_size Y - 1) (arr_get (ds_head Y))).
    { intros i Hi. eapply cell_munch; [apply HC; lia | exact MU1 | lia | lia |].
      cbn [disjoint_from]. split; [lia | exact I]. }
    assert (HCB : rw_cells psegs m1 (bv_unsigned (Z_to_bv 64 (DSLayout.p_head p)))
                    [CB (Z.to_nat (bv_unsigned (Z_to_bv 64 (2 * (ds_hash_size Y - 1)))))
                        (u16_bytes (arr_get (ds_head Y)) (Z.to_nat (ds_hash_size Y - 1)))]).
    { rewrite !unsigned_lit by lia. apply cells2_CB; [exact HDP | lia | lia | lia |].
      eapply wr_at_sub; [eapply wr_at_transport; [exact WH1 | exact WM1] | lia ..]. }
    eapply evt_cut; [eapply F_memset.memset_spec; [exact HCB | exact MI1] |].
    intros ms3 (t0' & t1' & t2' & d1 & d2 & d3 & d4 & d5 & d6 & d7 & t3' & t4' & t5' & t6' & m3 & E3 & MU3 & WM3 & MI3 & CB3).
    subst ms3. rewrite !unsigned_lit in MU3, CB3 by lia. change (0 mod 256) with 0 in CB3.
    rewrite ret_pc_even by (first [lia | reflexivity]).
    assert (MU13 : munch [(DSLayout.p_head p + 2 * (ds_hash_size Y - 1), DSLayout.p_head p + 2 * ds_hash_size Y);
                          (DSLayout.p_head p, DSLayout.p_head p + 2 * (ds_hash_size Y - 1))] m m3).
    { apply (munch_trans _ m m1 m3).
      - eapply munch_weaken; [|exact MU1]. intros x Hx. cbn [outside] in Hx |- *. tauto.
      - eapply munch_weaken; [|exact MU3]. intros x Hx. cbn [outside] in Hx |- *. tauto. }
    pose proof (wmono_trans psegs m m1 m3 WM1 WM3) as WM13.
    pose proof (rw_cells_transport psegs _ m1 m3 _ _ CL1 MU3 WM3
                  ltac:(cbn [disjoint_from]; simpl_sizes; split; [lia | exact I])) as CL3.
    pose proof (CB0_cells2 m3 (DSLayout.p_head p) (ds_hash_size Y - 1) CB3 ltac:(lia)) as Z3.
    (* zlib 1.4 (                 ): + 0x218, CLEAR_HASH's `s->slid = 0` (ZdParamsRawU.dp_slid218), then + 0x21c *)
    pose proof (rw_cells_transport psegs _ m m3 _ _ HSL MU13 WM13
                  ltac:(cbn [disjoint_from]; simpl_sizes; unfold dp_hide in *; clear - SHD HSR; repeat split; lia)) as HSL3.
    eapply (dp_slid218 _ m3); [exact MI3 | exact S0 | exact SH | exact HSL3 |].
    intros m4 MI4 MU4 WM4 SL4.
    assert (MU14 : munch [(DSLayout.p_head p + 2 * (ds_hash_size Y - 1), DSLayout.p_head p + 2 * ds_hash_size Y);
                          (DSLayout.p_head p, DSLayout.p_head p + 2 * (ds_hash_size Y - 1)); (S + 5960, S + 5964)] m m4).
    { apply (munch_trans _ m m3 m4).
      - eapply munch_weaken; [|exact MU13]. intros x Hx. cbn [outside] in Hx |- *. tauto.
      - eapply munch_weaken; [|exact MU4]. intros x Hx. cbn [outside] in Hx |- *. tauto. }
    pose proof (wmono_trans psegs m m3 m4 WM13 WM4) as WM14.
    pose proof (rw_cells_transport psegs _ m3 m4 _ _ CL3 MU4 WM4
                  ltac:(cbn [disjoint_from]; simpl_sizes; unfold dp_hide in *; clear - SHD HSR; split; [lia | exact I])) as CL4.
    assert (Z4 : MemRel.cells psegs m4 (DSLayout.p_head p) 2 2 (ds_hash_size Y - 1) (fun _ => 0)).
    { intros i Hi. eapply cell_munch; [apply Z3; exact Hi | exact MU4 | lia | lia |].
      cbn [disjoint_from]. unfold dp_hide in *. clear - SHD HSR Hi. split; [lia | exact I]. }
    pose proof (srep_clear m m4 L HA pv z Y S p gh SAt0 MU14 WM14 (rw_C2z_cell m4 _ CL4) Z4 SL4) as SAt4.
    pose proof (rw_cells_transport psegs _ m m4 _ _ FR MU14 WM14
                  ltac:(cbn [disjoint_from]; simpl_sizes; unfold dp_hide in *; clear - HS0 SS LOSP SPR HSR; repeat split; lia))
      as FR4.
    assert (ST4 : stk psegs m4 lo (bv_unsigned sp + -64)).
    { eapply stk_transport_disjoint; [exact ST | exact MU14 | exact WM14 |].
      cbn [disjoint_from]. unfold dp_hide in *. clear - HS0 SS LOSP HSR. repeat split; lia. }
    pose proof (ro_cells_transport psegs _ m m4 _ _ CTAB MU14
                  ltac:(cbn [disjoint_from]; simpl_sizes; unfold dp_hide in *; clear - TH STB HSR; repeat split; lia)) as CT4.
    eapply evt_mono.
    { eapply dp_fin_srep; [exact SAt4 | exact MI4 | exact ST4 | exact LOSP | exact FR4 | exact SS | exact CT4 | exact NLR]. }
    intros ms' H. eapply ok_post_pre; [exact H | exact MU14 | exact WM14 | |].
    + intros x Hx. unfold dp_W in Hx. cbn [outside] in Hx |- *. destruct Hx as (H1 & _ & _ & _ & H5 & _).
      clear - H1 H5 HSR. repeat split; lia.
    + intros x Hx. unfold dp_W in Hx. cbn [outside] in Hx |- *. tauto.
Qed.

(** + 0x254 (the level unchanged), as the switch *)
Lemma dp_same_sw : forall L HA (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 a0 a1 a3 a4 a5 a6 a7 ra' s1' s2' s3' s4' s5' : word)
    (lo pv : Z) z Y S p gh nl st (j : list byte),
  srep_at m L HA pv z Y S p gh -> mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -64) -> lo + 64 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -64) [CB 8 j; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  (S + 5968 <= lo \/ bv_unsigned sp <= S) -> ds_level Y = nl ->
  evt psegs (dp_ok_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (dp_W S p Y) m
               (fun m' => srep_at m' L HA pv z (DeflateParams.deflateParams_switch Y nl st) S p gh))
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 S) s1' a0 a1 (Z_to_bv 64 st)
             a3 a4 a5 a6 a7 s2' s3' s4' s5' s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x258))) fc None m (seg_rom psegs)).
Proof.
  intros until j. intros SAt MI ST LOSP FR SS EL.
  rewrite dp_switch_eq. rewrite (proj2 (Z.eqb_eq _ _) EL).
  eapply evt_mono; [eapply dp_same_srep; [exact SAt | exact MI | exact ST | exact LOSP | exact FR | exact SS] |].
  intros ms' H. eapply ok_post_sub; [exact H | | intros m' X; exact X].
  intros x Hx. unfold dp_W in Hx. cbn [outside] in Hx |- *. destruct Hx as (_ & _ & _ & H4 & _).
  split; [lia | exact I].
Qed.

(** + 0x110 (no flush): the level test, then + 0x254 or + 0x114 *)
Lemma dp_sw110 : forall L HA (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 s1r a3 a4 a5 a6 a7 ra' s4r s5r : word)
    (lo pv : Z) z Y S p gh nl st (j : list byte),
  srep_at m L HA pv z Y S p gh -> mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -64) -> lo + 64 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -64) [CB 8 j; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  (S + 5968 <= lo \/ bv_unsigned sp <= S) ->
  (DSLayout.p_prev p + 2 * arr_len (ds_prev Y) <= lo \/ bv_unsigned sp <= DSLayout.p_prev p) ->
  (DSLayout.p_head p + 2 * arr_len (ds_head Y) <= lo \/ bv_unsigned sp <= DSLayout.p_head p) ->
  ro_cells psegs m AddrU.d_configuration_table [CB 160 cfg_tab_bytes] ->
  0 <= nl <= 9 -> 0 <= ds_matches Y <= 2 ->
  (forall i, 0 <= i < ds_hash_size Y -> 0 <= arr_get (ds_head Y) i < 65536) ->
  (forall i, 0 <= i < ds_w_size Y -> 0 <= arr_get (ds_prev Y) i < 65536) ->
  evt psegs (dp_ok_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (dp_W S p Y) m
               (fun m' => srep_at m' L HA pv z (DeflateParams.deflateParams_switch Y nl st) S p gh))
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 S) s1r (Z_to_bv 64 (ds_level Y))
             (Z_to_bv 64 nl) (Z_to_bv 64 st) a3 a4 a5 a6 a7 (Z_to_bv 64 AddrU.d_configuration_table)
             (Z_to_bv 64 (2^64 - 1 - AddrU.d_configuration_table)) s4r s5r s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x110))) fc None m (seg_rom psegs)).
Proof.
  intros until j. intros SAt MI ST LOSP FR SS PS0 HS0 CTAB NLR MTR RH RP.
  assert (LVR : 0 <= ds_level Y <= 9).
  { destruct SAt as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & DIv).
    exact (proj1 (proj2 DIv)). }
  apply dp_sw0; [exact LVR | exact NLR | intros EL | intros NE].
  - eapply dp_same_sw; [exact SAt | exact MI | exact ST | exact LOSP | exact FR | exact SS | exact EL].
  - eapply dp_sw_srep; eassumption.
Qed.

(* ===================================================================== *)
(** ** the model's three paths (DeflateGz.deflateParams_pm), the switch's scalars *)

Lemma zs_call_oc : forall oc z, zstrm_of_cs (cstrm_of_call (mkZCall [] oc z)) = z.
Proof. intros oc z. destruct z. reflexivity. Qed.

(** bad arguments: Z_STREAM_ERROR, the state as the call left it *)
Lemma dpm_bad : forall gzh ds zc level st nl, deflateStateCheck ds = false -> nl = (if level =? -1 then 6 else level) ->
  (nl < 0 \/ 9 < nl \/ st < 0 \/ 4 < st) ->
  DeflateGz.deflateParams_pm gzh ds zc level st
  = (set_strm ds (cstrm_of_call zc), zret_of_cs (cstrm_of_call zc) Z_STREAM_ERROR).
Proof.
  intros gzh ds zc level st nl CHK Enl BAD. unfold DeflateGz.deflateParams_pm, DeflateGz.deflateParams_pcore. cbv zeta.
  remember (cstrm_of_call zc) as cs eqn:Ecs. clear Ecs.
  replace (deflateStateCheck (set_strm ds cs)) with false by (rewrite <- CHK; reflexivity).
  unfold Z_DEFAULT_COMPRESSION, Z_FIXED. rewrite <- Enl.
  replace ((nl <? 0) || (9 <? nl) || (st <? 0) || (4 <? st)) with true; [reflexivity|].
  symmetry. destruct (Z.ltb_spec nl 0), (Z.ltb_spec 9 nl), (Z.ltb_spec st 0), (Z.ltb_spec 4 st); try reflexivity; lia.
Qed.

(** the switch's scalars: what it keeps, what it sets *)
Lemma sw_eqs : forall s nl st,
  let d := DeflateParams.deflateParams_switch s nl st in
  ds_strm d = ds_strm s /\ ds_status d = ds_status s /\ ds_last_flush d = ds_last_flush s
  /\ ds_block_start d = ds_block_start s /\ ds_bi_valid d = ds_bi_valid s /\ ds_sym_next d = ds_sym_next s
  /\ ds_lit_bufsize d = ds_lit_bufsize s /\ ds_pending_buf_size d = ds_pending_buf_size s
  /\ ds_match_available d = ds_match_available s /\ ds_strategy d = st /\ ds_gzhead d = ds_gzhead s
  /\ (ds_matches d = 0 \/ ds_matches d = ds_matches s)
  /\ (ds_nice_match d = ds_nice_match s \/ ds_nice_match d = cfg_nice nl).
Proof.
  intros s nl st. cbv zeta. rewrite dp_switch_eq. unfold dp_row.
  destruct (ds_level s =? nl).
  - repeat split; first [reflexivity | left; reflexivity | right; reflexivity].
  - destruct ((ds_level s =? 0) && negb (ds_matches s =? 0));
      [destruct (ds_matches s =? 1); [rewrite slide_hash_eq | unfold clear_hash] |];
      repeat split; first [reflexivity | left; reflexivity | right; reflexivity].
Qed.

(** no flush: the switch on the call's state, Z_OK *)
Lemma dpm_noflush : forall gzh ds zc level st nl, deflateStateCheck ds = false -> nl = (if level =? -1 then 6 else level) ->
  0 <= nl <= 9 -> 0 <= st <= 4 ->
  ((st = ds_strategy ds /\ DeflateParams.cfg_func (ds_level ds) = DeflateParams.cfg_func nl) \/ ds_last_flush ds = -2) ->
  DeflateGz.deflateParams_pm gzh ds zc level st
  = (DeflateParams.deflateParams_switch (set_strm ds (cstrm_of_call zc)) nl st, zret_of_cs (cstrm_of_call zc) Z_OK).
Proof.
  intros gzh ds zc level st nl CHK Enl NLR STR NF. unfold DeflateGz.deflateParams_pm, DeflateGz.deflateParams_pcore. cbv zeta.
  remember (cstrm_of_call zc) as cs eqn:Ecs. clear Ecs.
  replace (deflateStateCheck (set_strm ds cs)) with false by (rewrite <- CHK; reflexivity).
  unfold Z_DEFAULT_COMPRESSION, Z_FIXED. rewrite <- Enl.
  replace ((nl <? 0) || (9 <? nl) || (st <? 0) || (4 <? st)) with false
    by (symmetry; destruct (Z.ltb_spec nl 0), (Z.ltb_spec 9 nl), (Z.ltb_spec st 0), (Z.ltb_spec 4 st); try reflexivity; lia).
  change (ds_strategy (set_strm ds cs)) with (ds_strategy ds). change (ds_level (set_strm ds cs)) with (ds_level ds).
  change (ds_last_flush (set_strm ds cs)) with (ds_last_flush ds).
  replace ((negb (st =? ds_strategy ds) || negb (DeflateParams.cfg_func (ds_level ds) =? DeflateParams.cfg_func nl))
           && negb (ds_last_flush ds =? -2)) with false.
  - cbv beta iota. destruct (sw_eqs (set_strm ds cs) nl st) as (E1 & _). cbv zeta in E1. rewrite E1. reflexivity.
  - symmetry. apply andb_false_iff. destruct NF as [(E1 & E2) | E3].
    + left. apply orb_false_intro; apply negb_false_iff, Z.eqb_eq; [exact E1 | exact E2].
    + right. apply negb_false_iff, Z.eqb_eq. exact E3.
Qed.

(** the flush: deflate(strm, Z_BLOCK), then its error, the buffer test, or the switch *)
Lemma dpm_flush : forall gzh ds zc level st nl, deflateStateCheck ds = false -> nl = (if level =? -1 then 6 else level) ->
  0 <= nl <= 9 -> 0 <= st <= 4 ->
  (st <> ds_strategy ds \/ DeflateParams.cfg_func (ds_level ds) <> DeflateParams.cfg_func nl) -> ds_last_flush ds <> -2 ->
  DeflateGz.deflateParams_pm gzh ds zc level st
  = let '(y, zr) := DeflateGz.deflate_gm gzh ds zc Z_BLOCK in
    if zr_rc zr =? Z_STREAM_ERROR then (y, zr)
    else if negb (cs_avail_in (ds_strm y) =? 0) || negb (ds_strstart y - ds_block_start y + ds_lookahead y =? 0)
    then (y, zret_of_cs (ds_strm y) Z_BUF_ERROR)
    else (DeflateParams.deflateParams_switch y nl st, zret_of_cs (ds_strm y) Z_OK).
Proof.
  intros gzh ds zc level st nl CHK Enl NLR STR FL LF. rewrite ZdDeqParamsU.deflate_gm_eq.
  unfold DeflateGz.deflateParams_pm, DeflateGz.deflateParams_pcore. cbv zeta.
  remember (cstrm_of_call zc) as cs eqn:Ecs. clear Ecs.
  replace (deflateStateCheck (set_strm ds cs)) with false by (rewrite <- CHK; reflexivity).
  unfold Z_DEFAULT_COMPRESSION, Z_FIXED. rewrite <- Enl.
  replace ((nl <? 0) || (9 <? nl) || (st <? 0) || (4 <? st)) with false
    by (symmetry; destruct (Z.ltb_spec nl 0), (Z.ltb_spec 9 nl), (Z.ltb_spec st 0), (Z.ltb_spec 4 st); try reflexivity; lia).
  change (ds_strategy (set_strm ds cs)) with (ds_strategy ds). change (ds_level (set_strm ds cs)) with (ds_level ds).
  change (ds_last_flush (set_strm ds cs)) with (ds_last_flush ds).
  replace ((negb (st =? ds_strategy ds) || negb (DeflateParams.cfg_func (ds_level ds) =? DeflateParams.cfg_func nl))
           && negb (ds_last_flush ds =? -2)) with true.
  2: { symmetry. apply andb_true_intro. split.
       - apply orb_true_intro. destruct FL as [N|N]; [left | right]; apply negb_true_iff, Z.eqb_neq; exact N.
       - apply negb_true_iff, Z.eqb_neq. exact LF. }
  cbv beta iota.
  destruct (DeflateGz.deflate_core_g gzh (set_strm ds cs) Z_BLOCK) as [y e]. cbn [fst snd zr_rc zret_of_cs].
  destruct (e =? Z_STREAM_ERROR); [reflexivity|].
  destruct (negb (cs_avail_in (ds_strm y) =? 0) || negb (ds_strstart y - ds_block_start y + ds_lookahead y =? 0));
    [reflexivity|].
  destruct (sw_eqs y nl st) as (E1 & _). cbv zeta in E1. rewrite E1. reflexivity.
Qed.

(** the patch-14x guard's flush test agrees with the code's on the flushing path *)
Lemma pflush_true : forall ds level st nl, nl = (if level =? -1 then 6 else level) -> 0 <= nl <= 9 -> 0 <= st <= 4 ->
  (st <> ds_strategy ds \/ DeflateParams.cfg_func (ds_level ds) <> DeflateParams.cfg_func nl) -> ds_last_flush ds <> -2 ->
  ZArmsD.dslp_params_flush ds level st = true.
Proof.
  intros ds level st nl Enl NLR STR FL LF. unfold ZArmsD.dslp_params_flush. cbv zeta.
  unfold Z_DEFAULT_COMPRESSION, Z_FIXED. rewrite <- Enl.
  rewrite (proj2 (Z.eqb_neq _ _) LF), orb_false_r.
  replace ((nl <? 0) || (9 <? nl) || (st <? 0) || (4 <? st)) with false
    by (symmetry; destruct (Z.ltb_spec nl 0), (Z.ltb_spec 9 nl), (Z.ltb_spec st 0), (Z.ltb_spec 4 st); try reflexivity; lia).
  cbv beta iota. apply orb_true_intro. destruct FL as [N|N]; [left | right]; apply negb_true_iff, Z.eqb_neq; exact N.
Qed.

(** the switch keeps srep_def's model-side facts *)
Lemma sw_R : forall s nl st, dsk_ranges4 s /\ dsk_legal s /\ dsk_sym s -> 0 <= nl <= 9 -> 0 <= st <= 4 ->
  dsk_ranges4 (DeflateParams.deflateParams_switch s nl st) /\ dsk_legal (DeflateParams.deflateParams_switch s nl st)
  /\ dsk_sym (DeflateParams.deflateParams_switch s nl st).
Proof.
  intros s nl st ((R1 & R2 & R3 & R5) & (L1 & L2 & L3 & L8 & L9) & (Y1 & Y2)) NLR STR.   (* r16: no di_live *)
  destruct (sw_eqs s nl st) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13). cbv zeta in *.
  pose proof (cfg_row_range nl NLR) as (_ & _ & CN & _).
  unfold dsk_ranges4, dsk_legal, dsk_sym, Deflate.deflateStateCheck in *.
  rewrite E2, E3, E4, E5, E6, E7, E8, E9, E10.
  (*             speed (    ): the plain lia without the two disjunctions E12 / E13 (z14 5.7 s u: lia split on them) *)
  repeat split; first [ assumption | (clear E12 E13; lia) | (destruct E12 as [E|E]; rewrite E; clear E13; lia)
                      | (destruct E13 as [E|E]; rewrite E; clear E12; lia) | lia ].
Qed.

(* ===================================================================== *)
(** ** the twin side: srep_def from srep_at of a twin *)

Lemma deqs_set_strm : forall X Y c, DEQs X Y -> DEQs (set_strm X c) (set_strm Y c).
Proof.
  intros X Y c DQ. pose proof DQ as (DR & _).
  apply (DEQs_by X Y (set_strm X c) (set_strm Y c) DQ); [apply set_strm_relh; exact DR | reflexivity | reflexivity |].
  (* r16: deq_gze; set_strm keeps status and gzindex *)
  pose proof DQ as (_ & _ & _ & _ & _ & _ & _ & GZ0). apply (deq_gze_keep _ _ _ _ GZ0); destruct X, Y; reflexivity.
Qed.

Lemma R4_strm : forall X c, dsk_ranges4 X /\ dsk_legal X /\ dsk_sym X ->
  dsk_ranges4 (set_strm X c) /\ dsk_legal (set_strm X c) /\ dsk_sym (set_strm X c).
Proof. intros X c H. exact H. Qed.

Lemma shape0 : forall (m : mem) L HA pv z X Y S p gh, DEQs X Y -> srep_at m L HA pv z Y S p gh -> ZdDeqParamsU.dshape0 X.
Proof.
  intros m L HA pv z X Y S p gh DQ SAt.
  destruct SAt as (_ & _ & _ & _ & _ & _ & _ & _ & TL & _ & DZ & _ & _ & _ & _ & _ & _ & _ & _ & DIv).
  destruct (ZdDeqResetU.shape_twin X Y (proj1 DQ) DZ TL (ex_intro _ S (ex_intro _ p DIv))) as (Lh & Lp & Wp & Hs & Ss & _).
  exact (conj Lh (conj Lp (conj Wp (conj Hs Ss)))).
Qed.

Lemma srep_def_tw : forall (m : mem) L HA pv zz X Y S p gh, DEQs X Y -> dsk_ranges4 X /\ dsk_legal X /\ dsk_sym X ->
  ZdRdiDefU.dsk_rdi X zz -> srep_at m L HA pv zz Y S p gh -> srep_def m L HA pv zz X.
Proof.
  intros m L HA pv zz X Y S p gh DQ (R1 & R2 & R3) RD SAt. exists Y. split; [exact DQ|].
  split; [exists S, p, gh; exact SAt|]. split; [exact R1|]. split; [exact R2|]. split; [exact R3 | exact RD].
Qed.

(** r17: driver patch D2 said no: a strategy or func-class change without a flush meets an empty window *)
Lemma d2_window : forall ds level st, ZArmsD.dslp_params_d2 ds level st = false ->
  0 <= (if level =? -1 then 6 else level) <= 9 -> 0 <= st <= 4 ->
  ((st = ds_strategy ds /\ DeflateParams.cfg_func (ds_level ds) = DeflateParams.cfg_func (if level =? -1 then 6 else level))
   \/ ds_last_flush ds = -2) ->
  (negb (st =? ds_strategy ds)
   || negb (DeflateParams.cfg_func (if level =? -1 then 6 else level) =? DeflateParams.cfg_func (ds_level ds))) = true ->
  ds_strstart ds = ds_block_start ds /\ ds_lookahead ds = 0.
Proof.
  intros ds level st D2 NLR STR NF CH.
  set (nl := if level =? -1 then 6 else level) in *.
  assert (CF : forall l, ZArmsD.dslp_func_class l = DeflateParams.cfg_func l) by reflexivity.
  unfold ZArmsD.dslp_params_d2 in D2. unfold Z_DEFAULT_COMPRESSION, Z_FIXED in D2. fold nl in D2. rewrite !CF in D2.
  replace ((nl <? 0) || (9 <? nl) || (st <? 0) || (4 <? st)) with false in D2
    by (symmetry; destruct (Z.ltb_spec nl 0), (Z.ltb_spec 9 nl), (Z.ltb_spec st 0), (Z.ltb_spec 4 st); try reflexivity; lia).
  cbn [orb] in D2.
  destruct NF as [(E1 & E2) | LF].
  - exfalso. rewrite E1, E2, !Z.eqb_refl in CH. discriminate CH.
  - rewrite LF in D2. cbn [Z.eqb negb] in D2.
    replace ((st =? ds_strategy ds) && (DeflateParams.cfg_func (ds_level ds) =? DeflateParams.cfg_func nl)) with false in D2.
    + apply orb_false_iff in D2 as [A B]. apply negb_false_iff, Z.eqb_eq in A. apply negb_false_iff, Z.eqb_eq in B.
      split; [exact A | exact B].
    + symmetry. apply andb_false_iff. apply orb_true_iff in CH as [C|C]; apply negb_true_iff in C; [left; exact C|].
      right. rewrite Z.eqb_sym. exact C.
Qed.

(** r17g: HZ1, DEQs' HZ without its prev_agree half.
    s2b            (the flip: DEQs' second conjunct is ZdHzNewU.HZ14; the     's              , way (B)): the
    level-0 hash on one state is ZdHzPswU.HZ1v (through the pending slide), and the switch's RDI row is
    ZdHzPswU.RDI_PARAMS_SWITCH14, which ZdHzPswU.rdi_params_switch14 PROVES (the closing texts discharge it) *)
Lemma hz1_of_deqs : forall X Y, DEQs X Y -> ZdHzPswU.HZ1v X.
Proof. intros X Y (_ & HZ & _). exact (ZdHzPswU.hz1v_of_hz14 X Y HZ). Qed.

(** the switch row's level-0 premise (ZdDeqParamsU.switch_deqs, the flip): leaving level 0 changes the compress
    function, so the call's own guard gives lookahead = 0; no new premise reaches a statement *)
Lemma sw_look0 : forall X nl st,
  ((negb (st =? ds_strategy X) || negb (DeflateParams.cfg_func nl =? DeflateParams.cfg_func (ds_level X))) = true ->
     ds_strstart X = ds_block_start X /\ ds_lookahead X = 0 /\ (nl = 0 -> ds_sym_next X = 0)) ->
  ds_level X = 0 -> ds_level X <> nl -> ds_lookahead X = 0.
Proof.
  intros X nl st CC L0 NE.
  refine (proj1 (proj2 (CC _))). apply orb_true_iff. right. apply negb_true_iff, Z.eqb_neq.
  rewrite L0 in NE |- *. change (DeflateParams.cfg_func 0) with 0. unfold DeflateParams.cfg_func.
  destruct (Z.eqb_spec nl 0) as [E|E]; [congruence|]. destruct (nl <=? 3); discriminate.
Qed.

Section Sw.
  (* r17: deflateParams' switch keeps the RDI text (            's row of its own, outside rdi_apisU) *)
  Hypothesis RDI_PSW : ZdHzPswU.RDI_PARAMS_SWITCH14.

  Lemma srep_def_sw : forall (m : mem) L HA pv zz X Y S p gh nl st,
    DEQs X Y -> ZdDeqParamsU.dshape0 X -> dsk_ranges4 X /\ dsk_legal X /\ dsk_sym X -> 0 <= nl <= 9 -> 0 <= st <= 4 ->
    ZdRdiDefU.dsk_rdi X zz ->
    ((negb (st =? ds_strategy X) || negb (DeflateParams.cfg_func nl =? DeflateParams.cfg_func (ds_level X))) = true ->
       ds_strstart X = ds_block_start X /\ ds_lookahead X = 0 /\ (nl = 0 -> ds_sym_next X = 0)) ->
    srep_at m L HA pv zz (DeflateParams.deflateParams_switch Y nl st) S p gh ->
    srep_def m L HA pv zz (DeflateParams.deflateParams_switch X nl st).
  Proof.
    intros m L HA pv zz X Y S p gh nl st DQ SH R NLR STR RD CC SAt.
    exact (srep_def_tw m L HA pv zz _ _ S p gh (ZdDeqParamsU.switch_deqs X Y nl st DQ SH (sw_look0 X nl st CC))
             (sw_R X nl st R NLR STR)
             (RDI_PSW X zz nl st R RD (hz1_of_deqs X Y DQ) NLR STR CC) SAt).
  Qed.
End Sw.

(** the state struct's address is its block's (dsk_blocks' grant), so two representations of states with the same
    blocks agree on it *)
Lemma grant_same : forall hdr L b p1 p2 n1 n2, grant_at_hz hdr L b p1 n1 -> grant_at_hz hdr L b p2 n2 -> p1 = p2.
Proof. intros hdr L b p1 p2 n1 n2 (b1 & E1 & P1 & _) (b2 & E2 & P2 & _). rewrite E1 in E2. injection E2 as <-. lia. Qed.

(* ===================================================================== *)
(** ** the z_stream's cursors and the output buffer across the switch's stores *)

Lemma bytes_at_pt : forall W (m m' : mem) A bs, bytes_at psegs m A bs -> munch W m m' ->
  (forall x, A <= x < A + Z.of_nat (length bs) -> outside W x) -> bytes_at psegs m' A bs.
Proof.
  intros W m m' A bs (Ha & Hl & H) Hm Hd. split; [lia|]. split; [lia|].
  intros i Hi. unfold mrd. rewrite Hm.
  - apply H. exact Hi.
  - rewrite wa_unsigned by lia. apply Hd. lia.
Qed.

(** rw_cells_transport, pointwise (an empty range needs no apartness) *)
Lemma rw_cells_pt : forall W (m m' : mem) A cs, rw_cells psegs m A cs -> munch W m m' -> wmono psegs m m' ->
  (forall x, A <= x < A + Z.of_nat (cells_size cs) -> outside W x) -> rw_cells psegs m' A cs.
Proof.
  intros W m m' A cs [[Hwf Hb] Hw] Hm Hmono Hd. split; [split; [exact Hwf|]|].
  - eapply bytes_at_pt; [exact Hb | exact Hm |]. rewrite cells_bytes_length by assumption. exact Hd.
  - eapply wr_at_transport; eauto.
Qed.

(** the switch's stores lie in the state's blocks *)
Lemma blk_pts : forall L Y S p a, dsk_blocks L Y S p ->
  (S <= a < S + 5968 \/ DSLayout.p_head p <= a < DSLayout.p_head p + 2 * arr_len (ds_head Y)
   \/ DSLayout.p_prev p <= a < DSLayout.p_prev p + 2 * arr_len (ds_prev Y)) ->
  LibRepP.fp_blks L (LibInvD.def_blks Y) a.
Proof.
  intros L Y S p a ((bs & LS & ES & RS) & (iw & EW & (bw & LW & EWa & RW)) & (ip & EP & (bp & LP & EPa & RP))
                    & (ih & EH & (bh & LH & EHa & RH)) & (ib & EB & (bb & LB & EBa & RB)) & _) Ha.
  unfold LibRepP.fp_blks, LibInvD.def_blks. rewrite EW, EP, EH, EB. cbn [LibInvD.oblk app].
  unfold HookU.HOOK_HDR, DS6u.ds6u_SIZE in *.
  destruct Ha as [Ha|[Ha|Ha]].
  - exists (ds_self_blk Y), bs. split; [left; reflexivity|]. split; [exact LS | lia].
  - exists ih, bh. split; [right; right; right; left; reflexivity|]. split; [exact LH | lia].
  - exists ip, bp. split; [right; right; left; reflexivity|]. split; [exact LP | lia].
Qed.

Lemma sw_bufs : forall L HA (m3 m' : mem) pv zz Yt S p gh X outp oc no ao cs,
  srep_at m3 L HA pv zz Yt S p gh -> munch (dp_W S p Yt) m3 m' -> wmono psegs m3 m' ->
  LibInvD.def_blks Yt = LibInvD.def_blks X ->
  (forall a, outp <= a < outp + oc -> ~ LibRepP.fp_blks L (LibInvD.def_blks X) a) ->
  Z.of_nat (cells_size cs) = oc ->
  ZdStmt2DU.zs_cursors m3 pv 0 0 no ao -> rw_cells psegs m3 outp cs ->
  ZdStmt2DU.zs_cursors m' pv 0 0 no ao /\ rw_cells psegs m' outp cs.
Proof.
  intros L HA m3 m' pv zz Yt S p gh X outp oc no ao cs SAt MU WM DB OBA SZ (C1 & C2 & C3 & C4) OB.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof DZ as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EPL & EHL & _).
  pose proof (dsk_apart_all pv S p Yt APt) as AP. cbv zeta in AP.
  destruct AP as (A_zs & _ & A_zp & A_zh & _).
  unfold DS6u.ds6u_SIZE in *. rewrite EHL in A_zh. rewrite EPL in A_zp.
  assert (DZW : forall o n, 0 <= o -> o + n <= 112 -> disjoint_from (dp_W S p Yt) (pv + o) n).
  { intros o n Ho Hn. unfold dp_W. cbn [disjoint_from]. clear - A_zs A_zp A_zh Ho Hn. repeat split; lia. }
  split; [unfold ZdStmt2DU.zs_cursors; split; [|split; [|split]] |].
  - eapply rw_cells_transport; [exact C1 | exact MU | exact WM | simpl_sizes; apply DZW; lia].
  - eapply rw_cells_transport; [exact C2 | exact MU | exact WM | simpl_sizes; apply DZW; lia].
  - eapply rw_cells_transport; [exact C3 | exact MU | exact WM | simpl_sizes; apply DZW; lia].
  - eapply rw_cells_transport; [exact C4 | exact MU | exact WM | simpl_sizes; apply DZW; lia].
  - eapply rw_cells_pt; [exact OB | exact MU | exact WM |]. rewrite SZ. intros x Hx.
    pose proof (OBA x Hx) as NB. rewrite <- DB in NB.
    unfold dp_W. cbn [outside]. rewrite <- EHL, <- EPL.
    repeat split; intros Hin; apply NB; apply (blk_pts L Yt S p x BLK); lia.
Qed.

(** the normalised twin keeps prev's length; the twin's head is u16 where the model's is (DREL's head agreement) *)
Lemma twin16_len : forall X, arr_len (ds_prev (twin16 X)) = arr_len (ds_prev X).
Proof. intros X. unfold twin16, norm16. cbn [ds_prev set_prev]. apply arr_len_init. Qed.

Lemma head16 : forall X Y, DEQs X Y -> forall i, 0 <= i < ds_hash_size Y -> 0 <= arr_get (ds_head Y) i < 65536.
Proof.
  intros X Y DQ i Hi. pose proof DQ as (DR & _ & _ & _ & _ & (_ & _ & DCH) & _).
  assert (EH : ds_hash_size Y = ds_hash_size X) by ZdTwinU.deq_eq DQ. rewrite EH in Hi.
  destruct DR as (_ & _ & _ & _ & AG & _). rewrite (AG i Hi). exact (DCH i Hi).
Qed.

(** write sets: the frame and the stack below the inner call inside the statement's [lo, sp); the switch's stores inside
    the stream's blocks *)
Lemma outside_app_l : forall A B x, outside (A ++ B) x -> outside A x.
Proof. induction A as [|[l h] A IH]; intros B x H; cbn [app outside] in *; [exact I|]. destruct H as (H1 & H2). exact (conj H1 (IH B x H2)). Qed.

Lemma outside_app_r : forall A B x, outside (A ++ B) x -> outside B x.
Proof. induction A as [|[l h] A IH]; intros B x H; cbn [app outside] in *; [exact H|]. exact (IH B x (proj2 H)). Qed.

Lemma outside_app_join : forall A B x, outside A x -> outside B x -> outside (A ++ B) x.
Proof.
  induction A as [|[l h] A IH]; intros B x HA HB; cbn [app outside] in *; [exact HB|].
  destruct HA as (H1 & H2). exact (conj H1 (IH B x H2 HB)).
Qed.

Lemma frame_sub : forall W lo (sp : word), lo + 64 <= bv_unsigned sp ->
  sub_fp [(bv_unsigned sp + -64, bv_unsigned sp)] (W ++ [(lo, bv_unsigned sp)]).
Proof.
  intros W lo sp H x Hx. apply outside_app_r in Hx. cbn [outside] in Hx |- *. destruct Hx as (Hx & _). split; [lia | exact I].
Qed.

Lemma app_lo_sub : forall W lo a b, a <= b -> sub_fp (W ++ [(lo, a)]) (W ++ [(lo, b)]).
Proof.
  induction W as [|[l h] W IH]; intros lo a b Hab x Hx; cbn [app outside] in *.
  - destruct Hx as (Hx & _). split; [lia | exact I].
  - destruct Hx as (H1 & H2). exact (conj H1 (IH lo a b Hab x H2)).
Qed.

Lemma outside_blks : forall L ids x, outside (ZdStmt2DU.blk_ivls L ids) x -> ~ LibRepP.fp_blks L ids x.
Proof.
  intros L ids x H (b & blk & Hin & Lb & R). induction ids as [|i ids IH]; [destruct Hin|].
  unfold ZdStmt2DU.blk_ivls in H. cbn [flat_map] in H. destruct Hin as [<-|Hin].
  - rewrite Lb in H. cbn [app outside] in H. destruct H as (H & _). lia.
  - apply IH; [|exact Hin]. unfold ZdStmt2DU.blk_ivls.
    destruct (L i) as [bi|]; cbn [app outside] in H; [exact (proj2 H) | exact H].
Qed.

Lemma dpW_sub : forall L pv X Yt S p lo (sp : word) outp oc, dsk_blocks L Yt S p ->
  LibInvD.def_blks Yt = LibInvD.def_blks X ->
  arr_len (ds_head Yt) = ds_hash_size Yt -> arr_len (ds_prev Yt) = ds_w_size Yt ->
  sub_fp (dp_W S p Yt) ((ZdStmt2DU.strm_ivls L pv X ++ [(outp, outp + oc)]) ++ [(lo, bv_unsigned sp)]).
Proof.
  intros L pv X Yt S p lo sp outp oc BLK DB EHL EPL x Hx.
  apply outside_app_l, outside_app_l in Hx. unfold ZdStmt2DU.strm_ivls in Hx. cbn [outside] in Hx.
  pose proof (outside_blks L _ x (proj2 Hx)) as NB. rewrite <- DB in NB.
  unfold dp_W. cbn [outside]. rewrite <- EHL, <- EPL.
  repeat split; intros Hin; apply NB; apply (blk_pts L Yt S p x BLK); lia.
Qed.

(** the empty output prefix (ZdDictU's rw_CB0_cons / rw_CB0) *)
Lemma dp_CB_join : forall (m : mem) a n1 n2 l1 l2,
  rw_cells psegs m a [CB n1 l1] -> rw_cells psegs m (a + Z.of_nat n1) [CB n2 l2] -> rw_cells psegs m a [CB n1 l1; CB n2 l2].
Proof.
  intros m a n1 n2 l1 l2 ((WF1 & B1) & W1) ((WF2 & B2) & W2).
  cbn [cells_wf cell_wf cells_bytes cbytes cells_size csize] in WF1, B1, W1, WF2, B2, W2.
  rewrite app_nil_r in B1, B2. rewrite Nat.add_0_r in W1, W2. destruct WF1 as (L1 & _). destruct WF2 as (L2 & _).
  split; [split|].
  - cbn [cells_wf cell_wf]. split; [exact L1|]. split; [exact L2 | exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. apply (proj2 (bytes_at_app psegs m a _ _)). rewrite L1. split; assumption.
  - cbn [cells_size csize]. rewrite Nat.add_0_r. pose proof W1 as (A0 & A1 & WA1). pose proof W2 as (B0 & B1' & WB2).
    split; [lia|]. split; [lia|]. intros i Hi.
    destruct (Z_lt_ge_dec i (Z.of_nat n1)) as [Hl|Hg]; [apply WA1; lia|].
    replace (a + i) with (a + Z.of_nat n1 + (i - Z.of_nat n1)) by lia. apply WB2. lia.
Qed.

Lemma dp_CB0_cons : forall (m : mem) a n l, rw_cells psegs m a [CB n l] -> rw_cells psegs m a [CB 0 []; CB n l].
Proof.
  intros m a n l H. apply dp_CB_join; [| rewrite Z.add_0_r; exact H].
  pose proof H as ((_ & B) & W). pose proof W as (W0 & W1 & _).
  split; [split|].
  - cbn. split; [reflexivity | exact I].
  - cbn [cells_bytes cbytes]. split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
  - cbn [cells_size csize]. split; [lia|]. split; [cbn in *; lia|]. intros i Hi. cbn in Hi. lia.
Qed.


(* ===================================================================== *)
(** ** deflateParams_stmtU *)

(** r17g (          item 4): the guard's fact at deflateParams' switch on Params' input (pc-inflate's GSN_PA, this
    image's form): the one input the guard settles; Section Params takes it as [GSN_PU] *)
Definition gsn_stmtU : Prop :=
  forall (m : mem) L HA pv z ds level strategy,
    srep_def m L HA pv z ds -> ZArmsD.dslp_params_d2 ds level strategy = false ->
    ZArmsD.dslp_params_c1 ds level strategy = false -> 0 <= strategy <= Z_FIXED ->   (* patch C1 *)
    (negb (strategy =? ds_strategy ds)
     || negb (DeflateParams.cfg_func (if level =? -1 then 6 else level) =? DeflateParams.cfg_func (ds_level ds))) = true ->
    (if level =? -1 then 6 else level) = 0 -> ds_strstart ds = ds_block_start ds -> ds_lookahead ds = 0 -> ds_sym_next ds = 0.

(** patch C1 (       ): the guard's fact, PROVED. At a nonzero source level C1 not refusing says the sym buffer is
    empty (ZArmsD.c1_false_sym); at level 0, DI's di_sn0 says so (DI from dsk_rdi at gzhead 0, from DIG's normalized
    twin, same level and sym_next, otherwise) *)
Lemma gsn_okU : gsn_stmtU.
Proof.
  unfold gsn_stmtU. intros m L HA pv z ds level strategy SR _ PC STR _ L0 SB LA.
  destruct (ZArmsD.c1_false_sym ds level strategy PC STR L0 SB LA) as [LV|SN]; [| exact SN].
  destruct SR as (ds' & _ & _ & _ & _ & _ & RD). destruct RD as (_ & D0 & DG & _).
  destruct (Z.eq_dec (ds_gzhead ds) 0) as [G|G].
  - destruct (D0 G) as [_ I]. exact (DeflateInv.di_sn0 _ _ _ _ I LV).
  - destruct (DG G) as ((DI1 & _) & _). destruct DI1 as [_ I]. pose proof (DeflateInv.di_sn0 _ _ _ _ I) as S0.
    assert (E : ds_level (ZdRdiDefU.r_hn ds) = ds_level ds /\ ds_sym_next (ZdRdiDefU.r_hn ds) = ds_sym_next ds)
      by (unfold ZdRdiDefU.r_hn, ZdRdiDefU.r_zb, ZdRdiDefU.r_hs, ZdRdiDefU.r_sg;
          destruct (ZdRdiDefU.r_hz ds); destruct ds; split; reflexivity).
    destruct E as (E1 & E2). change (ds_level (ZdRdiDefU.r_hn ds) = 0 -> ds_sym_next (ZdRdiDefU.r_hn ds) = 0) in S0.
    rewrite E1, E2 in S0. exact (S0 LV).
Qed.

Section Params.
  Context {rc : runConstT}.
  Variable trep : mem -> DslZlib.zt -> list block -> (Z -> option Z) -> Prop.

  (** the inner deflate(strm, Z_BLOCK) at next_in = NULL:             's deflate_stmtU instance (                     ),
      r2's stack premise lowered by 64 for deflateParams' frame, r3's model fact on the new state's avail_in
      (                         ); E7.1 - E7.4 discharge it *)
  Hypothesis ZD_BLOCK : forall (L : N -> option block) (HA : Z -> option Z) (LA : list block) (t : DslZlib.zt) (m : mem)
         (F : bvmap 5 word) (fc : bv 32)
         (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (lo pv outp out_cap : Z) (z : zstrm) (ds : deflate_state) (junk : list byte),
      srep_def m L HA pv z ds -> trep m t LA HA ->
      mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + (ZdStmtDU.ZD_STACK_U - 64) <= bv_unsigned sp ->
      bv_unsigned sp mod 16 = 0 -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      ZdStmt2DU.stk_apart L pv ds lo sp ->
      ArmStmtP.prelro_cells0 m -> ATOP <= lo -> (pv + 112 <= AddrU.img_lo \/ AddrU.img_hi <= pv) ->
      ZdStmt2DU.zs_cursors m pv 0 0 outp out_cap ->
      rw_cells psegs m outp [CB (Z.to_nat out_cap) junk] -> 0 <= out_cap < 2^31 ->
      (outp + out_cap <= AddrU.img_lo \/ AddrU.img_hi <= outp) -> 0 < outp -> (bv_unsigned sp <= outp \/ outp + out_cap <= lo) ->
      ZArmsD.dslp_deflate_bad (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) ds 0 out_cap Z_BLOCK = false ->
      (forall a, outp - 1 <= a < outp + out_cap -> ~ LibRepP.fp_strm pv a /\ ~ LibRepP.fp_blks L (LibInvD.def_blks ds) a) ->
      bv_unsigned sp <= 2^63 -> pv + ZdStmtDU.ZSTRM_SIZE <= 2^63 -> outp + out_cap <= 2^63 ->
      (* E7.0f (E15 M4, ZdStmt2DU r12): the header progress lies inside the current record (ztinv's DEF conjunct holds it),
         and a non-NULL gzhead names a header whose name / comment carry their NUL and whose extra_len fits its
         extra buffer (ztinv's DEF_GZHEAD_NUL / DEF_GZHEAD_XLEN, inline as deflateBound_stmtU) *)
      DeflateHdrpDef.HDRP (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) ds ->
      (ds_gzhead ds <> 0 ->
         (forall l, GzHeader.gzh_name (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) = Some l -> In 0 l) /\ (forall l, GzHeader.gzh_comment (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) = Some l -> In 0 l)
         /\ (forall l, GzHeader.gzh_extra (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) = Some l -> Z.land (GzHeader.gzh_extra_len (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds))) 65535 <= ZIface.zlength l)) ->
      (* r12b (E15 M1's call facts,                    ): the table's representation reads nothing deflate writes:
         the stream and its blocks, the output with the byte below it, the free stack (r9's munch form) *)
      (forall m' : mem, munch (ZdStmt2DU.strm_ivls L pv ds ++ [(outp - 1, outp + out_cap); (lo, bv_unsigned sp)])
                              m m' -> trep m' t LA HA) ->
      evt psegs
        (fun ms' => let '(ds', zr) := DeflateGz.deflate_gm (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) ds
                                        (mkZCall [] out_cap z) Z_BLOCK in
           ZdStmt2DU.zd_ret F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
             (ZdStmt2DU.strm_ivls L pv ds ++ [(outp, outp + out_cap)]) m (zr_rc zr)
             (fun m' => srep_def m' L HA pv (zr_strm zr) ds'
                        /\ ZdStmt2DU.zs_cursors m' pv 0 0 (outp + Prelim.zlength (zr_output zr)) (out_cap - Prelim.zlength (zr_output zr))
                        /\ (exists junk', rw_cells psegs m' outp [CB (length (zr_output zr)) (Stdio.to_bytes (zr_output zr));
                                                                 CB (Z.to_nat (out_cap - Prelim.zlength (zr_output zr))) junk'])
                        /\ Prelim.zlength (zr_output zr) <= out_cap
                        /\ Forall (fun b => 0 <= b < 256) (zr_output zr)
                        /\ cs_avail_in (ds_strm ds') = 0
                        /\ DeflateHdrpDef.HDRP (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) ds')
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 Z_BLOCK) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 ZdStmt2DU.U_DEFLATE) fc None m (seg_rom psegs)).

  (** UBSan's `(strstart - block_start) + lookahead` after the flush (                     a named hypothesis until srep_def
      carries a block_start bound) *)
  Hypothesis BS_ROOM : forall (m : mem) L HA pv z ds, srep_def m L HA pv z ds ->
    ds_strstart ds - ds_block_start ds + ds_lookahead ds < 2^63.
  (** r17: deflateParams' switch keeps the RDI text (ZdRdiStmtU's row of its own) *)
  Hypothesis RDI_PSW : ZdHzPswU.RDI_PARAMS_SWITCH14.
  (** r17g (          item 4): the guard's fact at the switch on Params' input (pc-inflate's GSN_PA, this image's
      form). It is the one input the guard settles *)
  (* patch C1 (       ): GSN_PU is gsn_okU, proved above *)
  (** r17g: the header record's extra field is bytes (ZBLK0's premise; trep's, ZdRdiProj*'s byx lemma at the top) *)
  Hypothesis TBYX : forall (m : mem) t LA HA g, trep m t LA HA ->
    Forall (fun b => 0 <= b < 256)
      (match GzHeader.gzh_extra (DslZlib.hd_lookup (DslZlib.zt_heads t) g) with Some l => l | None => [] end).


  Theorem deflateParams_stmtU_ok : ZdStmt2DU.deflateParams_stmtU srep_def trep.
  Proof.
    unfold ZdStmt2DU.deflateParams_stmtU, ZdStmt2DU.zd_pre, ZdStmt2DU.U_DEFLATEPARAMS.
    intros L HA LA t m F fc ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      lo pv level strategy outp oc z ds junk SR TR (MI & ST & LOSP & SP16 & RA2 & FRM) SA URO ATL PVI CUR OBUF OCR OBI OB0 OBS
      LVL STG GUARD PD2 PCP OBA SPH PVH2 OBH TRF HDP NXL.
    unfold ZdStmtDU.ZD_STACK_U in LOSP.
    dp_hide_disj.
    pose proof SR as SR0.
    destruct SR as (ds2 & DQ & (S & p & gh & SAt) & R4x & R4y & R4z & RD).
    pose proof (conj R4x (conj R4y R4z)) as R4. clear R4x R4y R4z.
    pose proof R4 as (R4a & (CHK & MTR0 & _) & _).
    pose proof SAt as SAt0.
    destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
    pose proof ZS as ZS0. unfold zsrep, zsrep_hz in ZS.
    destruct ZS as (ZST & ZAL & ZFR & _ & _ & _ & _ & _ & _ & _ & ZTI & ZTO & _ & ZDT & PV0 & PV8 & PVH).
    pose proof (proj1 ST) as LO0. pose proof (@ATOP_lo rc) as AL.
    pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2^64) in SPR.
    assert (SA2 : ZdStmt2DU.stk_apart L pv ds2 lo sp).
    { unfold ZdStmt2DU.stk_apart, ZdStmt2DU.strm_ivls in *. rewrite (ZdTwinU.DEQs_def_blks _ _ DQ). exact SA. }
    pose proof (stk_apart_ranges L pv ds2 S p lo sp BLK SA2) as (PVS & SS & WS0 & PS0 & HS0 & BS0).
    dp_hide_disj.
    destruct (strm_ivls_explicit L pv ds2 S p BLK)
      as (bs & bw & bp & bh & bb & ER & ES & ES' & EWp & EW' & EPp & EP' & EHp & EH' & EBp & EB').
    assert (ER0 : ZdStmt2DU.strm_ivls L pv ds = ZdStmt2DU.strm_ivls L pv ds2).
    { unfold ZdStmt2DU.strm_ivls. rewrite (ZdTwinU.DEQs_def_blks _ _ DQ). reflexivity. }
    pose proof DIv as (WRR & LVR & _).
    pose proof DZ as (WBR & HBR & EWS & EWM & EHS & EHM & EHSh & ELB & EWSz & EWL & EPL & EHL & EBL & EPBS).
    unfold DS6u.ds6u_SIZE in *.
    assert (EST : ds_status ds2 = ds_status ds) by ZdTwinU.deq_eq DQ.
    assert (ESG : ds_strategy ds2 = ds_strategy ds) by ZdTwinU.deq_eq DQ.
    assert (ELF : ds_last_flush ds2 = ds_last_flush ds) by ZdTwinU.deq_eq DQ.
    assert (EMT : ds_matches ds2 = ds_matches ds) by ZdTwinU.deq_eq DQ.
    assert (ELV : ds_level ds2 = ds_level ds) by ZdTwinU.deq_eq DQ.
    assert (EWZ : ds_w_size ds2 = ds_w_size ds) by ZdTwinU.deq_eq DQ.
    assert (WP : 0 < ds_w_size ds) by (rewrite <- EWZ, EWS; apply Z.pow_pos_nonneg; lia).
    pose proof (proj1 (deflateStateCheck_false ds) CHK) as SOK.
    destruct R4a as (SGR & LFR & _).
    pose proof (deqs_twin16 ds ds2 DQ WP) as DQY.
    (* the cells the entry reads *)
    pose proof (DS6u.ds6u_strm _ _ _ _ SC) as CSTRM. pose proof (DS6u.ds6u_status _ _ _ _ SC) as CST.
    unfold Segs6u.s6u_segs in CSTRM, CST. rewrite PSTRM in CSTRM. cbn [ds_status set_gzhead] in CST.
    apply CellBridge.cell_ro_cells_C8 in CSTRM; [|lia|lia]. apply CellBridge.cell_ro_cells_C4 in CST; [|lia|lia].
    assert (ZAN : bv_unsigned (Z_to_bv 64 AddrU.f_fa_zalloc_hook) <> 0) by (vm_compute; discriminate).
    assert (ZFN : bv_unsigned (Z_to_bv 64 AddrU.f_fa_zfree_hook) <> 0) by (vm_compute; discriminate).
    (* the blocks apart from the stack, as stk_apart lists them *)
    pose proof SA2 as SAe. unfold ZdStmt2DU.stk_apart in SAe. rewrite ER in SAe. rewrite !Forall_cons_iff in SAe.
    cbn [fst snd] in SAe. destruct SAe as (K0 & K1 & K2 & K3 & K4 & K5 & _).
    dp_hide_disj.
    assert (LOSP64 : lo + 64 <= bv_unsigned sp) by lia.
    assert (SPM : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64)) = bv_unsigned sp + -64) by (rewrite unsigned_lit by lia; reflexivity).
    dp_hide_disj.
    (* the entry: the frame and the state checks *)
    eapply (dp_entry _ m F fc ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 level) (Z_to_bv 64 strategy) a3 a4 a5 a6 a7
              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo pv S (ds_status ds2)
              (Z_to_bv 64 AddrU.f_fa_zalloc_hook) (Z_to_bv 64 AddrU.f_fa_zfree_hook)
              MI ST LOSP64 PV0 PVH PV8 S0 SH S8 PVS SS (proj1 ZAL) ZAN (proj1 ZFR) ZFN (proj1 ZST) CSTRM CST
              ltac:(rewrite EST; exact SOK)).
    intros m0 j a3' a4' a5' MI0 ST0 FR0 MU0 WM0.
    pose proof (frame_sub (ZdStmt2DU.strm_ivls L pv ds ++ [(outp, outp + oc)]) lo sp LOSP64) as FS.
    assert (SAt1 : srep_at m0 L HA pv z ds2 S p gh).
    { eapply srep_at_munch_off; [exact SAt0 | exact MU0 | exact WM0 | ..].
      all: cbn [disjoint_from]; unfold DS6u.ds6u_SIZE; unfold dp_hide in *; clear - PVS SS WS0 PS0 HS0 BS0 LOSP;
        repeat split; lia. }
    pose proof (srep_twin16 m0 L HA pv z ds2 S p gh SAt1) as SAtY1.
    assert (URO0 : ArmStmtP.prelro_cells0 m0).
    { unfold ArmStmtP.prelro_cells0 in *. intros a Ha. rewrite <- (URO a Ha). apply MU0.
      change (bv_unsigned (?f a)) with (bv_unsigned (Z_to_bv 64 a)).
      unfold D17b.DU.RDriver_iface.PRELRO_LO, D17b.DU.RDriver_iface.PRELRO_HI in Ha.
      rewrite unsigned_lit by lia. cbn [outside]. clear - Ha ATL AL LOSP. split; [lia | exact I]. }
    pose proof (ZdReset2U.cfg_tab_cells m0 URO0) as CT0.
    pose proof SAt1 as (_ & _ & _ & _ & _ & _ & SC1 & _).
    pose proof (DS6u.ds6u_level _ _ _ _ SC1) as CLV. pose proof (DS6u.ds6u_strategy _ _ _ _ SC1) as CSG.
    pose proof (DS6u.ds6u_last_flush _ _ _ _ SC1) as CLF.
    cbn [ds_level ds_strategy ds_last_flush set_gzhead] in CLV, CSG, CLF. unfold Segs6u.s6u_segs in CLV, CSG, CLF.
    apply CellBridge.cell_ro_cells_C4 in CLV; [|lia|lia]. apply CellBridge.cell_ro_cells_C4 in CSG; [|lia|lia].
    apply CellBridge.cell_ro_cells_C4 in CLF; [|lia|lia].
    assert (CUR0 : ZdStmt2DU.zs_cursors m0 pv 0 0 outp oc).
    { destruct CUR as (C1 & C2 & C3 & C4). unfold ZdStmt2DU.zs_cursors. unfold dp_hide in PVS.
      assert (DC : forall o n, 0 <= o -> o + n <= 112 -> disjoint_from [(bv_unsigned sp + -64, bv_unsigned sp)] (pv + o) n).
      { intros o n Ho Hn. cbn [disjoint_from]. clear - PVS LOSP Ho Hn. split; [lia | exact I]. }
      split; [|split; [|split]].
      - exact (rw_cells_transport psegs _ m m0 _ _ C1 MU0 WM0 ltac:(simpl_sizes; apply DC; lia)).
      - exact (rw_cells_transport psegs _ m m0 _ _ C2 MU0 WM0 ltac:(simpl_sizes; apply DC; lia)).
      - exact (rw_cells_transport psegs _ m m0 _ _ C3 MU0 WM0 ltac:(simpl_sizes; apply DC; lia)).
      - exact (rw_cells_transport psegs _ m m0 _ _ C4 MU0 WM0 ltac:(simpl_sizes; apply DC; lia)). }
    assert (OBUF0 : rw_cells psegs m0 outp [CB (Z.to_nat oc) junk]).
    { eapply rw_cells_transport; [exact OBUF | exact MU0 | exact WM0 |].
      cbn [disjoint_from cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by lia.
      unfold dp_hide in *. clear - OBS LOSP OCR. split; [lia | exact I]. }
    (* + 0xa4: the arguments and the flush test *)
    eapply (dp_args _ m0 F fc ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 a3' a4' a5' a6 a7
              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 S pv level strategy (if level =? -1 then 6 else level)
              (ds_level ds2) (ds_strategy ds2) (ds_last_flush ds2)
              S0 SH S8 LVL STG eq_refl CLV LVR CSG ltac:(rewrite ESG; lia) CLF ltac:(rewrite ELF; lia) CT0).
    - (* bad arguments: Z_STREAM_ERROR *)
      intros BAD a1' a3'' a4'' a5''.
      rewrite (dpm_bad _ ds _ level strategy _ CHK eq_refl BAD). cbv beta iota.
      eapply evt_mono; [eapply dp_ret; [exact ST0 | exact LOSP64 | exact FR0] |].
      intros ms' (E & ST').
      unfold ZdStmt2DU.zd_ret. do 16 eexists.
      split; [exact E|]. split; [exact FRM|]. split; [cbn; unfold Z_STREAM_ERROR; lia|].
      split; [eapply munch_weaken; [exact FS | exact MU0]|].
      split; [exact WM0|]. split; [exact MI0|]. split; [exact ST'|].
      cbn [zr_strm zr_output zret_of_cs]. rewrite zs_call_oc.
      replace (cs_output (cstrm_of_call (mkZCall [] oc z))) with (@nil Z) by reflexivity.
      change (Prelim.zlength (@nil Z)) with 0. rewrite ?Z.add_0_r, ?Z.sub_0_r.
      split; [exact (srep_def_tw m0 L HA pv z _ _ S p gh (deqs_set_strm ds ds2 _ DQ) (R4_strm ds _ R4)
                       (ZdRdiStrmU.rdi_set_strm ds z _ RD) (srep_at_set_strm m0 L HA pv z ds2 S p gh _ SAt1))|].
      split; [exact CUR0|]. split; [exists junk; apply dp_CB0_cons; exact OBUF0|].
      split; [lia|]. split; [constructor | exact (ZdHdrpU.HDRP_hpk _ _ ds eq_refl HDP)].
    - (* the flush: deflate(strm, Z_BLOCK), then + 0x170 *)
      intros NLR STR FL LFN a3'' a4'' a5''.
      rewrite ESG, ELV in FL. rewrite ELF in LFN.
      rewrite (dpm_flush _ ds _ level strategy _ CHK eq_refl NLR STR FL LFN).
      pose proof (pflush_true ds level strategy _ eq_refl NLR STR FL LFN) as PF.
      assert (GD : ZArmsD.dslp_deflate_bad (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) ds 0 oc Z_BLOCK = false).
      { unfold dp_hide in GUARD. destruct GUARD as [G|G]; [rewrite PF in G; discriminate | exact G]. }
      remember (DeflateGz.deflate_gm (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) ds (mkZCall [] oc z) Z_BLOCK)
        as DG eqn:EDG.
      destruct DG as [y1 zr1].
      (* r17g: sym_next at a switch to level 0 after the flush: ZBLK0 on the input ds keeps the four fields (then the
         guard's fact on ds), empties the symbols, or leaves block_start < strstart (which Params' check refuses) *)
      assert (SNF : ds_strstart y1 = ds_block_start y1 -> ds_lookahead y1 = 0 -> (if level =? -1 then 6 else level) = 0 ->
                    ds_sym_next y1 = 0).
      { intros W1 W2 L0.
        pose proof (ZdZbTopU.zblk0_ok (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) ds z [] oc R4 RD ZTI ZTO ZDT
                      (Forall_nil _) ltac:(change (ZIface.zlength (@nil Z)) with 0; clear; lia) OCR GD HDP NXL
                      (fun _ => TBYX _ t LA HA (ds_gzhead ds) TR)) as ZB.
        rewrite <- EDG in ZB. cbn [fst] in ZB.
        destruct ZB as [(Z1 & Z2 & Z3 & Z4) | [ZB | ZB]].
        - rewrite Z4. rewrite Z1, Z2 in W1. rewrite Z3 in W2.
          apply (gsn_okU _ L HA pv z ds level strategy SR0 PD2 PCP STR); [| exact L0 | exact W1 | exact W2].
          apply orb_true_intro. destruct FL as [N|N]; [left | right]; apply negb_true_iff, Z.eqb_neq;
            [exact N | intros E; apply N; symmetry; exact E].
        - exact ZB.
        - exfalso. clear - W1 ZB. lia. }
      pose proof (ZDefKeepG.deflate_gm_facts _ _ _ _ _ _ (eq_sym EDG) CHK) as (BKE & _).
      pose proof BKE as BKE'. unfold DeflInvBk.bk in BKE'. injection BKE' as B1 B2 B3 B4 B5 B6 B7 B8.
      assert (DB1 : LibInvD.def_blks y1 = LibInvD.def_blks ds).
      { unfold LibInvD.def_blks. rewrite B1, B2, B3, B4, B5. reflexivity. }
      assert (EZR : zr1 = zret_of_cs (ds_strm y1) (zr_rc zr1)).
      { rewrite ZdDeqParamsU.deflate_gm_eq in EDG. injection EDG as E1 E2. rewrite E2, E1. reflexivity. }
      remember (zr_rc zr1) as e1 eqn:Ee1. subst zr1. clear Ee1.
      cbv beta iota. change (zr_rc (zret_of_cs (ds_strm y1) e1)) with e1.
      eapply evt_cut.
      { eapply (ZD_BLOCK L HA LA t m0 F fc (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x170))) (Z_to_bv 64 (bv_unsigned sp + -64))
                  gp tp t0 t1 t2 (Z_to_bv 64 S) (Z_to_bv 64 pv) (Z_to_bv 64 strategy) a3'' a4'' a5'' a6 a7
                  (Z_to_bv 64 AddrU.d_configuration_table) (Z_to_bv 64 (2^64 - 1 - AddrU.d_configuration_table))
                  (Z_to_bv 64 (if level =? -1 then 6 else level)) (Z_to_bv 64 strategy) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                  lo pv outp oc z ds junk).
        all: rewrite ?SPM.
        - exact (srep_def_tw m0 L HA pv z ds ds2 S p gh DQ R4 RD SAt1).
        - apply TRF. eapply munch_weaken; [|exact MU0]. intros x Hx. apply outside_app_r in Hx. cbn [outside] in Hx |- *.
          destruct Hx as (_ & Hx & _). split; [first [ (clear - Hx; lia) | (clear - Hx LOSP; lia) | lia ] | exact I].
        - exact MI0.
        - exact ST0.
        - unfold ZdStmtDU.ZD_STACK_U. lia.
        - clear - SP16 SPR LOSP. Z.div_mod_to_equations. lia.
        - rewrite unsigned_lit by lia. reflexivity.
        - exact FRM.
        - eapply stk_apart_mono; [exact SA | rewrite SPM; lia].
        - exact URO0.
        - exact ATL.
        - exact PVI.
        - exact CUR0.
        - exact OBUF0.
        - exact OCR.
        - exact OBI.
        - exact OB0.
        - unfold dp_hide in OBS. clear - OBS LOSP. lia.
        - exact GD.
        - exact OBA.
        - lia.
        - exact PVH2.
        - exact OBH.
        - exact HDP.
        - exact NXL.
        - (* r12b at the inner call: m0 differs from m only in deflateParams' frame, inside [lo, sp) *)
          intros m' MU'. apply TRF. apply (munch_trans _ m m0 m').
          + eapply munch_weaken; [|exact MU0]. intros x Hx. apply outside_app_r in Hx. cbn [outside] in Hx |- *.
            destruct Hx as (_ & Hx & _). split; [first [ (clear - Hx; lia) | (clear - Hx LOSP; lia) | lia ] | exact I].
          + eapply munch_weaken; [|exact MU']. intros x Hx.
            pose proof (outside_app_l _ _ _ Hx) as Hl. apply outside_app_r in Hx. cbn [outside] in Hx.
            destruct Hx as (Ha & Hb & _). apply outside_app_join; [exact Hl|]. cbn [outside].
            split; [exact Ha|]. split; [lia | exact I]. }
      intros ms1 POST1. rewrite <- EDG in POST1. cbv beta iota in POST1.
      destruct POST1 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & fc' & m2
                         & E2 & FRM2 & RCR & MU2 & WM2 & MI2 & ST2 & (SR2 & CUR2 & OBUF2 & OLE2 & OBY2 & AI0 & HDP1)).
      subst ms1. rewrite ret_pc_even by (first [lia | reflexivity]).
      change (zr_rc (zret_of_cs (ds_strm y1) e1)) with e1 in RCR.
      rewrite SPM in MU2, ST2.
      (* m -> m2 in one write set; the frame and the table at m2 *)
      assert (MUA : munch ((ZdStmt2DU.strm_ivls L pv ds ++ [(outp, outp + oc)]) ++ [(lo, bv_unsigned sp)]) m m2).
      { apply (munch_trans _ m m0 m2); [eapply munch_weaken; [exact FS | exact MU0] |].
        eapply munch_weaken; [| exact MU2]. apply app_lo_sub. lia. }
      pose proof (wmono_trans psegs m m0 m2 WM0 WM2) as WMA.
      assert (DW1 : disjoint_from ((ZdStmt2DU.strm_ivls L pv ds ++ [(outp, outp + oc)]) ++ [(lo, bv_unsigned sp + -64)])
                      (bv_unsigned sp + -64) 64).
      { rewrite ER0, ER. cbn [app disjoint_from]. unfold dp_hide in *. unfold ZdStmtDU.ZSTRM_SIZE.
        clear - PVS K1 K2 K3 K4 K5 OBS LOSP SPR. repeat split; lia. }
      pose proof (rw_cells_transport psegs _ m0 m2 _ _ FR0 MU2 WM2 ltac:(simpl_sizes; exact DW1)) as FR2.
      assert (DT : disjoint_from ((ZdStmt2DU.strm_ivls L pv ds ++ [(outp, outp + oc)]) ++ [(lo, bv_unsigned sp + -64)])
                     AddrU.d_configuration_table 160).
      { rewrite ER0. unfold ZdStmt2DU.strm_ivls. rewrite <- !app_assoc. cbn [app disjoint_from].
        split; [unfold ZdStmtDU.ZSTRM_SIZE; unfold dp_hide in PVI; clear - PVI; lia|].
        apply disjoint_out_img; [exact (blk_ivls_out L ds2 S p BLK) | lia | lia |].
        cbn [disjoint_from]. unfold dp_hide in OBI. clear - OBI ATL AL. repeat split; lia. }
      pose proof (ro_cells_transport psegs _ m0 m2 _ _ CT0 MU2 ltac:(simpl_sizes; exact DT)) as CT2.
      (* the new state's twin, at the same struct *)
      destruct SR2 as (y2 & DQ2 & (S2 & p2 & gh2 & SAt2) & R42x & R42y & R42z & RD2).
      pose proof (conj R42x (conj R42y R42z)) as R42. clear R42x R42y R42z.
      assert (ES2 : S2 = S).
      { pose proof SAt2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (G2 & _) & _).
        pose proof BLK as (G1 & _).
        assert (EB2 : ds_self_blk y2 = ds_self_blk y1) by ZdTwinU.deq_eq DQ2.
        assert (EB0 : ds_self_blk ds2 = ds_self_blk ds) by ZdTwinU.deq_eq DQ.
        rewrite EB2, B1, <- EB0 in G2. exact (grant_same _ _ _ _ _ _ _ G2 G1). }
      subst S2.
      pose proof (srep_twin16 m2 L HA pv _ y2 S p2 gh2 SAt2) as SAtY2.
      pose proof (shape0 m2 L HA pv _ y1 y2 S p2 gh2 DQ2 SAt2) as SH1.
      pose proof (deqs_twin16 y1 y2 DQ2 (proj1 (proj2 (proj2 SH1)))) as DQY2.
      pose proof SAt2 as (_ & _ & _ & _ & _ & _ & SC2 & _ & _ & RG2 & DZ2 & _ & _ & _ & _ & _ & BLK2 & _ & _ & DIv2).
      pose proof DIv2 as (_ & LVR2 & _ & _ & _ & _ & STR2 & LAR2 & _).
      pose proof RG2 as (_ & _ & _ & _ & SSR2 & _).
      assert (SA3 : ZdStmt2DU.stk_apart L pv y2 lo sp).
      { unfold ZdStmt2DU.stk_apart, ZdStmt2DU.strm_ivls in *. rewrite (ZdTwinU.DEQs_def_blks _ _ DQ2), DB1. exact SA. }
      pose proof (stk_apart_ranges L pv y2 S p2 lo sp BLK2 SA3) as (_ & _ & _ & PS2 & HS2 & _).
      assert (DBY : LibInvD.def_blks (twin16 y2) = LibInvD.def_blks ds).
      { change (LibInvD.def_blks (twin16 y2)) with (LibInvD.def_blks y2). rewrite (ZdTwinU.DEQs_def_blks _ _ DQ2). exact DB1. }
      pose proof SAtY2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & DZY & _ & _ & _ & _ & _ & BLKY & _).
      pose proof DZY as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EPLY & EHLY & _).
      dp_hide_disj.
      (* the cells + 0x170 reads *)
      pose proof (DS6u.ds6u_block_start _ _ _ _ SC2) as CBS. pose proof (DS6u.ds6u_strstart _ _ _ _ SC2) as CSS.
      pose proof (DS6u.ds6u_lookahead _ _ _ _ SC2) as CLA. pose proof (DS6u.ds6u_level _ _ _ _ SC2) as CLV2.
      cbn [ds_block_start ds_strstart ds_lookahead ds_level set_gzhead] in CBS, CSS, CLA, CLV2.
      unfold Segs6u.s6u_segs in CBS, CSS, CLA, CLV2.
      apply CellBridge.cell_ro_cells_C8 in CBS; [|lia|lia]. apply CellBridge.cell_ro_cells_C4 in CSS; [|lia|lia].
      apply CellBridge.cell_ro_cells_C4 in CLA; [|lia|lia]. apply CellBridge.cell_ro_cells_C4 in CLV2; [|lia|lia].
      pose proof CUR2 as (_ & CAI & _). apply proj1 in CAI.
      assert (EBS : ds_block_start y2 = ds_block_start y1) by ZdTwinU.deq_eq DQ2.
      assert (ESS : ds_strstart y2 = ds_strstart y1) by ZdTwinU.deq_eq DQ2.
      assert (ELA : ds_lookahead y2 = ds_lookahead y1) by ZdTwinU.deq_eq DQ2.
      assert (EMT2 : ds_matches y2 = ds_matches y1) by ZdTwinU.deq_eq DQ2.
      pose proof DQ2 as (_ & _ & _ & BSS1 & LA1 & _).
      pose proof R42 as (_ & (_ & MTR1 & _ & BSL1 & _) & _).   (* r16: no di_live *)
      pose proof (BS_ROOM m2 L HA pv _ y1 (srep_def_tw m2 L HA pv _ y1 y2 S p2 gh2 DQ2 R42 RD2 SAt2)) as ROOM.
      (* dp_post's arithmetic premises, one sentence each, first in a small context (inline lia over the whole context,
         one after a rewrite in every hypothesis, made this eapply 3.8 s u in z14) *)
      assert (PBS : -2^63 <= ds_block_start y2 < 2^63)
        by first [ (clear - EBS ESS ELA BSS1 LA1 BSL1 STR2 LAR2 ROOM; lia) | (rewrite EBS, ESS in *; lia) ].
      assert (PSS : 0 <= ds_strstart y2 < 2^32) by first [ (clear - EBS ESS ELA BSS1 LA1 BSL1 STR2 LAR2 ROOM; lia) | lia ].
      assert (PLA : 0 <= ds_lookahead y2 < 2^32) by first [ (clear - EBS ESS ELA BSS1 LA1 BSL1 STR2 LAR2 ROOM; lia) | lia ].
      assert (PBSS : ds_block_start y2 <= ds_strstart y2) by first [ (clear - EBS ESS BSS1; lia) | (rewrite EBS, ESS; lia) ].
      assert (PSUM : ds_strstart y2 - ds_block_start y2 + ds_lookahead y2 < 2^63)
        by first [ (clear - EBS ESS ELA BSS1 LA1 BSL1 STR2 LAR2 ROOM; lia) | (rewrite EBS, ESS, ELA; lia) ].
      eapply (dp_post _ m2 F fc' (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x170))) (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp
                u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 (Z_to_bv 64 AddrU.d_configuration_table)
                (Z_to_bv 64 (2^64 - 1 - AddrU.d_configuration_table)) s6 s7 s8 s9 s10 s11 u3 u4 u5 u6
                S pv (if level =? -1 then 6 else level) strategy e1 0 (ds_block_start y2) (ds_strstart y2) (ds_lookahead y2)
                (ds_level y2)
                PV0 PVH PV8 S0 SH S8 RCR NLR STG CAI ltac:(clear - PV0; lia) CBS PBS CSS PSS CLA PLA PBSS PSUM CLV2 LVR2).
      + (* deflate's Z_STREAM_ERROR *)
        intros E2' a3x. subst e1.
        replace (-2 =? Z_STREAM_ERROR) with true by reflexivity. cbv beta iota.
        eapply evt_mono; [eapply dp_ret; [exact ST2 | exact LOSP64 | exact FR2] |].
        intros ms' (E & ST').
        unfold ZdStmt2DU.zd_ret. do 16 eexists.
        split; [exact E|]. split; [exact FRM2|]. split; [cbn; lia|].
        split; [exact MUA|]. split; [exact WMA|]. split; [exact MI2|]. split; [exact ST'|].
        exact (conj (srep_def_tw m2 L HA pv _ y1 y2 S p2 gh2 DQ2 R42 RD2 SAt2) (conj CUR2 (conj OBUF2 (conj OLE2 (conj OBY2 HDP1))))).
      + (* Z_BUF_ERROR: input left (none) or window data left *)
        intros N2 NZ a3x a4x a5x.
        assert (SN : ds_strstart y1 - ds_block_start y1 + ds_lookahead y1 <> 0).
        { rewrite <- EBS, <- ESS, <- ELA. destruct NZ as [NZ|NZ]; [lia | exact NZ]. }
        replace (e1 =? Z_STREAM_ERROR) with false by (symmetry; apply Z.eqb_neq; exact N2).
        replace (negb (cs_avail_in (ds_strm y1) =? 0) || negb (ds_strstart y1 - ds_block_start y1 + ds_lookahead y1 =? 0))
          with true by (rewrite AI0, (proj2 (Z.eqb_neq _ _) SN); reflexivity).
        cbv beta iota.
        eapply evt_mono; [eapply dp_ret; [exact ST2 | exact LOSP64 | exact FR2] |].
        intros ms' (E & ST').
        unfold ZdStmt2DU.zd_ret. do 16 eexists.
        split; [exact E|]. split; [exact FRM2|]. split; [cbn; unfold Z_BUF_ERROR; lia|].
        split; [exact MUA|]. split; [exact WMA|]. split; [exact MI2|]. split; [exact ST'|].
        exact (conj (srep_def_tw m2 L HA pv _ y1 y2 S p2 gh2 DQ2 R42 RD2 SAt2) (conj CUR2 (conj OBUF2 (conj OLE2 (conj OBY2 HDP1))))).
      + (* the level changes: the switch over the normalised twin *)
        intros N2 A0 SZ0 NL a3x a4x a5x.
        assert (SZ : ds_strstart y1 - ds_block_start y1 + ds_lookahead y1 = 0) by (rewrite <- EBS, <- ESS, <- ELA; exact SZ0).
        assert (CCy : ds_strstart y1 = ds_block_start y1 /\ ds_lookahead y1 = 0) by (clear - SZ BSS1 LA1; lia).
        replace (e1 =? Z_STREAM_ERROR) with false by (symmetry; apply Z.eqb_neq; exact N2).
        replace (negb (cs_avail_in (ds_strm y1) =? 0) || negb (ds_strstart y1 - ds_block_start y1 + ds_lookahead y1 =? 0))
          with false by (rewrite AI0, SZ; reflexivity).
        cbv beta iota.
        change (Z_to_bv 64 (ds_level y2)) with (Z_to_bv 64 (ds_level (twin16 y2))).
        eapply evt_mono.
        { eapply (dp_sw_srep L HA m2) with (Y := twin16 y2);
            [exact SAtY2 | exact MI2 | exact ST2 | exact LOSP64 | exact FR2 | exact SS
            | rewrite twin16_len; exact PS2 | exact HS2 | exact CT2 | exact NLR | exact NL
            | change (ds_matches (twin16 y2)) with (ds_matches y2); rewrite EMT2; exact MTR1
            | exact (head16 _ _ DQY2) | intros i _; exact (twin16_range y2 i)]. }
        intros ms' H.
        eapply ok_to_ret; [exact H | exact MUA | exact WMA | intros x Hx; exact Hx | | exact FRM2 |].
        { apply (dpW_sub L pv ds (twin16 y2) S p2 lo sp outp oc BLKY DBY EHLY EPLY). }
        intros m' MU' WM' SAt'.
        split; [exact (srep_def_sw RDI_PSW m' L HA pv _ y1 (twin16 y2) S p2 gh2 _ strategy DQY2 SH1 R42 NLR STR RD2
                        (fun _ => conj (proj1 CCy) (conj (proj2 CCy) (SNF (proj1 CCy) (proj2 CCy)))) SAt')|].
        destruct OBUF2 as (jk & OB2).
        match type of OB2 with rw_cells _ _ _ ?cs => assert (SZ2 : Z.of_nat (cells_size cs) = oc) end.
        { cbn [cells_size csize]. rewrite Nat.add_0_r, Nat2Z.inj_add, Z2Nat.id by lia. unfold Prelim.zlength in *. lia. }
        destruct (sw_bufs L HA m2 m' pv _ (twin16 y2) S p2 gh2 ds outp oc _ _ _ SAtY2 MU' WM' DBY
                    (fun a Ha => proj2 (OBA a ltac:(lia))) SZ2 CUR2 OB2) as (CUR' & OB').
        split; [exact CUR'|]. split; [exists jk; exact OB'|]. split; [exact OLE2|]. split; [exact OBY2|].
        apply (ZdHdrpU.HDRP_hpk _ _ y1); [apply ZdHdrpU.hp_params_switch | exact HDP1].
      + (* the level unchanged: the strategy alone *)
        intros N2 A0 SZ0 EL a3x a4x a5x.
        assert (SZ : ds_strstart y1 - ds_block_start y1 + ds_lookahead y1 = 0) by (rewrite <- EBS, <- ESS, <- ELA; exact SZ0).
        assert (CCy : ds_strstart y1 = ds_block_start y1 /\ ds_lookahead y1 = 0) by (clear - SZ BSS1 LA1; lia).
        replace (e1 =? Z_STREAM_ERROR) with false by (symmetry; apply Z.eqb_neq; exact N2).
        replace (negb (cs_avail_in (ds_strm y1) =? 0) || negb (ds_strstart y1 - ds_block_start y1 + ds_lookahead y1 =? 0))
          with false by (rewrite AI0, SZ; reflexivity).
        cbv beta iota.
        eapply evt_mono.
        { eapply dp_same_sw; [exact SAtY2 | exact MI2 | exact ST2 | exact LOSP64 | exact FR2 | exact SS | exact EL]. }
        intros ms' H.
        eapply ok_to_ret; [exact H | exact MUA | exact WMA | intros x Hx; exact Hx | | exact FRM2 |].
        { apply (dpW_sub L pv ds (twin16 y2) S p2 lo sp outp oc BLKY DBY EHLY EPLY). }
        intros m' MU' WM' SAt'.
        split; [exact (srep_def_sw RDI_PSW m' L HA pv _ y1 (twin16 y2) S p2 gh2 _ strategy DQY2 SH1 R42 NLR STR RD2
                        (fun _ => conj (proj1 CCy) (conj (proj2 CCy) (SNF (proj1 CCy) (proj2 CCy)))) SAt')|].
        destruct OBUF2 as (jk & OB2).
        match type of OB2 with rw_cells _ _ _ ?cs => assert (SZ2 : Z.of_nat (cells_size cs) = oc) end.
        { cbn [cells_size csize]. rewrite Nat.add_0_r, Nat2Z.inj_add, Z2Nat.id by lia. unfold Prelim.zlength in *. lia. }
        destruct (sw_bufs L HA m2 m' pv _ (twin16 y2) S p2 gh2 ds outp oc _ _ _ SAtY2 MU' WM' DBY
                    (fun a Ha => proj2 (OBA a ltac:(lia))) SZ2 CUR2 OB2) as (CUR' & OB').
        split; [exact CUR'|]. split; [exists jk; exact OB'|]. split; [exact OLE2|]. split; [exact OBY2|].
        apply (ZdHdrpU.HDRP_hpk _ _ y1); [apply ZdHdrpU.hp_params_switch | exact HDP1].
    - (* no flush: the switch on the call's state, over the normalised twin *)
      intros NLR STR NF a3'' a4'' a5''.
      rewrite ESG, ELV, ELF in NF.
      rewrite (dpm_noflush _ ds _ level strategy _ CHK eq_refl NLR STR NF). cbv beta iota.
      pose proof (srep_at_set_strm m0 L HA pv z (twin16 ds2) S p gh (cstrm_of_call (mkZCall [] oc z)) SAtY1) as SAtC.
      pose proof (deqs_set_strm ds (twin16 ds2) (cstrm_of_call (mkZCall [] oc z)) DQY) as DQC.
      pose proof (shape0 m0 L HA pv z _ _ S p gh DQC SAtC) as SHC.
      change (Z_to_bv 64 (ds_level ds2)) with (Z_to_bv 64 (ds_level (set_strm (twin16 ds2) (cstrm_of_call (mkZCall [] oc z))))).
      eapply evt_mono.
      { eapply (dp_sw110 L HA m0) with (Y := set_strm (twin16 ds2) (cstrm_of_call (mkZCall [] oc z)));
          [exact SAtC | exact MI0 | exact ST0 | exact LOSP64 | exact FR0 | exact SS
          | first [exact PS0 | rewrite twin16_len; exact PS0] | exact HS0 | exact CT0 | exact NLR
          | change (ds_matches (set_strm (twin16 ds2) (cstrm_of_call (mkZCall [] oc z)))) with (ds_matches ds2);
            rewrite EMT; exact MTR0
          | exact (head16 _ _ DQC) | intros i _; exact (twin16_range ds2 i)]. }
      intros ms' H.
      eapply ok_to_ret; [exact H | exact MU0 | exact WM0 | exact FS | | exact FRM |].
      { apply (dpW_sub L pv ds _ S p lo sp outp oc); [exact BLK | exact (ZdTwinU.DEQs_def_blks _ _ DQ) | exact EHL
                                                     | first [exact EPL | rewrite twin16_len; exact EPL]]. }
      intros m' MU' WM' SAt'.
      cbn [zr_strm zr_output zret_of_cs]. rewrite zs_call_oc.
      replace (cs_output (cstrm_of_call (mkZCall [] oc z))) with (@nil Z) by reflexivity.
      change (Prelim.zlength (@nil Z)) with 0. rewrite ?Z.add_0_r, ?Z.sub_0_r.
      split; [exact (srep_def_sw RDI_PSW m' L HA pv z _ _ S p gh _ strategy DQC SHC (R4_strm ds _ R4) NLR STR
                       (ZdRdiStrmU.rdi_set_strm ds z _ RD) (fun CH => let W := d2_window ds level strategy PD2 NLR STR NF CH in
                                  conj (proj1 W) (conj (proj2 W) (fun L0 => gsn_okU _ L HA pv z ds level strategy SR0 PD2 PCP STR CH L0
                                                                          (proj1 W) (proj2 W)))) SAt')|].
      destruct (sw_bufs L HA m0 m' pv z _ S p gh ds outp oc outp oc [CB (Z.to_nat oc) junk] SAtC MU' WM'
                  (ZdTwinU.DEQs_def_blks _ _ DQ) (fun a Ha => proj2 (OBA a ltac:(lia)))
                  ltac:(cbn [cells_size csize]; rewrite Nat.add_0_r; apply Z2Nat.id; lia) CUR0 OBUF0) as (CUR' & OB').
      split; [exact CUR'|]. split; [exists junk; apply dp_CB0_cons; exact OB'|].
      split; [lia|]. split; [constructor|].
      apply (ZdHdrpU.HDRP_hpk _ _ ds); [rewrite ZdHdrpU.hp_params_switch; reflexivity | exact HDP].
  Qed.
End Params.
