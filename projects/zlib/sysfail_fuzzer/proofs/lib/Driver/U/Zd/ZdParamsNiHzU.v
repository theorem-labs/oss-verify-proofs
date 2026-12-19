(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Slide Require Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Intervals.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Deflate DeflateApi2 DeflateLz Trees TreeModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS F_memset.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require HookU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require DSLayout MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Segs6u DS6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RDriver_iface.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateInv.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require Import ZdRawU ZdModelU ZdRepU ZdFrameU ZdSmallU ZdUpdU ZdCellsU ZdResetRawU ZdReset2RawU ZdParamsRawU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdReset2U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZdStmtDU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZdStmt2DU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import DeflateDeq DeflateDeqCore.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateInvHash DeflateParams DeflateGz DeflInvBk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require Import ZdDeqU ZdDeqBaseU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdDeqParamsU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdDeqResetU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdTwinU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require LibRepP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZDefKeepG.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Prelim Stdio.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateHdrpDef.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdHdrpU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiDefU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiStmtU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiStrmU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdZbTopU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdHzPswU.    
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require Import ZdParamsU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require Import ZdInitRstHzU ZdUpdHzU ZdUpd2HzU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdParamsNiStmtU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdDeflTopU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU Require ZtKeepD.    

 
Lemma gzhead_params_pm : forall gzh ds zc level st,
  ds_gzhead (fst (DeflateGz.deflateParams_pm gzh ds zc level st)) = ds_gzhead ds.
Proof.
  intros gzh ds zc level st. unfold DeflateGz.deflateParams_pm, DeflateGz.deflateParams_pcore. cbv zeta.
  assert (GT : ds_gzhead (set_strm ds (cstrm_of_call zc)) = ds_gzhead ds) by (destruct ds; reflexivity).
  revert GT. generalize (set_strm ds (cstrm_of_call zc)). intros s GT.
  assert (GS : forall y nl st', ds_gzhead (DeflateParams.deflateParams_switch y nl st') = ds_gzhead y)
    by (intros y nl st'; destruct (sw_eqs y nl st') as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E & _); exact E).
  pose proof (ZtKeepD.gzk_deflate_core_g gzh s Z_BLOCK) as GK. unfold ZtKeepD.gzk in GK.
  destruct (deflateStateCheck s); [exact GT|].
  match goal with |- context [if ?b then _ else _] => destruct b; [exact GT|] end.
  match goal with |- context [if ?b then _ else _] => destruct b end.
  - destruct (DeflateGz.deflate_core_g gzh s Z_BLOCK) as [y e]. cbn [fst] in GK.
    destruct (e =? Z_STREAM_ERROR); [cbn [fst]; congruence|].
    match goal with |- context [if ?b then _ else _] => destruct b end; cbn [fst]; [congruence|].
    rewrite GS. congruence.
  - cbn [fst]. rewrite GS. exact GT.
Qed.



Definition zd_block_ni_stmt {rc : runConstT} (za zf hdr : Z)
    (trep : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop) (ni : Z) (gzok : Z -> Prop) : Prop :=
    forall (L : N -> option block) (HA : Z -> option Z) (LA : list block) (t : DslZlibS.zt) (m : mem)
         (F : bvmap 5 word) (fc : bv 32)
         (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (lo pv outp out_cap : Z) (z : zstrm) (ds : deflate_state) (junk : list byte),
      (srep_def_hz za zf hdr) m L HA pv z ds -> gzok (ds_gzhead ds) -> trep m t LA HA ->
      mem_inv psegsUS m -> stk psegsUS m lo (bv_unsigned sp) -> lo + (ZdStmtDU.ZD_STACK_U - 64) <= bv_unsigned sp ->
      bv_unsigned sp mod 16 = 0 -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      ZdStmt2DU.stk_apart L pv ds lo sp ->
      ArmStmtSU.prelro_cells0 m -> ATOP <= lo -> (pv + 112 <= AddrUS.img_lo \/ AddrUS.img_hi <= pv) ->
      ZdStmt2DU.zs_cursors m pv ni 0 outp out_cap ->
      rw_cells psegsUS m outp [CB (Z.to_nat out_cap) junk] -> 0 <= out_cap < 2^31 ->
      (outp + out_cap <= AddrUS.img_lo \/ AddrUS.img_hi <= outp) -> 0 < outp -> (bv_unsigned sp <= outp \/ outp + out_cap <= lo) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.dslp_deflate_bad (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) ds 0 out_cap Z_BLOCK = false ->
      (forall a, outp - 1 <= a < outp + out_cap -> ~ LibRepP.fp_strm pv a /\ ~ LibRepP.fp_blks L (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) a) ->
      bv_unsigned sp <= 2^63 -> pv + ZdStmtDU.ZSTRM_SIZE <= 2^63 -> outp + out_cap <= 2^63 ->
      

      DeflateHdrpDef.HDRP (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) ds ->
      (ds_gzhead ds <> 0 ->
         (forall l, GzHeader.gzh_name (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) = Some l -> In 0 l) /\ (forall l, GzHeader.gzh_comment (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) = Some l -> In 0 l)
         /\ (forall l, GzHeader.gzh_extra (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) = Some l -> Z.land (GzHeader.gzh_extra_len (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds))) 65535 <= ZIface.zlength l)) ->
      

      (forall m' : mem, munch (ZdStmt2DU.strm_ivls L pv ds ++ [(outp - 1, outp + out_cap); (lo, bv_unsigned sp)])
                              m m' -> trep m' t LA HA) ->
      evt psegsUS
        (fun ms' => let '(ds', zr) := DeflateGz.deflate_gm (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) ds
                                        (mkZCall [] out_cap z) Z_BLOCK in
           ZdStmt2DU.zd_ret F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
             (ZdStmt2DU.strm_ivls L pv ds ++ [(outp, outp + out_cap)]) m (zr_rc zr)
             (fun m' => (srep_def_hz za zf hdr) m' L HA pv (zr_strm zr) ds'
                        /\ ZdStmt2DU.zs_cursors m' pv ni 0 (outp + Prelim.zlength (zr_output zr)) (out_cap - Prelim.zlength (zr_output zr))
                        /\ (exists junk', rw_cells psegsUS m' outp [CB (length (zr_output zr)) (Stdio.to_bytes (zr_output zr));
                                                                 CB (Z.to_nat (out_cap - Prelim.zlength (zr_output zr))) junk'])
                        /\ Prelim.zlength (zr_output zr) <= out_cap
                        /\ Forall (fun b => 0 <= b < 256) (zr_output zr)
                        /\ cs_avail_in (ds_strm ds') = 0
                        /\ DeflateHdrpDef.HDRP (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) ds')
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 Z_BLOCK) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 ZdStmt2DU.U_DEFLATE) fc None m (seg_rom psegsUS)).

Section ParamsHz.
  Variables (za zf hdr : Z).
  Hypothesis ZA0 : bv_unsigned (Z_to_bv 64 za) <> 0.
  Hypothesis ZF0 : bv_unsigned (Z_to_bv 64 zf) <> 0.
  Hypothesis HDR0 : 0 <= hdr.

 
Lemma srep_set_strategy_hz : forall (m m' : mem) L HA pv z X S p gh st,
  (srep_at_hz za zf hdr) m L HA pv z X S p gh -> munch [(S + 200, S + 204)] m m' -> wmono psegsUS m m' ->
  rw_cells psegsUS m' (S + AddrUS.o_deflate_state__strategy) [C4 (Z_to_bv 64 st)] ->
  (srep_at_hz za zf hdr) m' L HA pv z (set_strategy X st) S p gh.
Proof.
  intros m m' L HA pv z X S p gh st SAt MU WM HST.
  pose proof SAt as SAt0.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof DIv as (WRR & LVR & BVR & BBR & POR & POP & STR0 & LAR & SLR & PM2 & HM2 & IS & SU & IW & WU & IP & PU & IH & HU
                     & IB & BU & HWR).
  pose proof (dsk_apart_all pv S p X APt) as AP. cbv zeta in AP.
  destruct AP as (A_zs & A_zw & A_zp & A_zh & A_zb & A_sw & A_sp & A_sh & A_sb & A_wp & A_wh & A_wb & A_ph & A_pb & A_hb).
  unfold DS6u.ds6u_SIZE in *.
  eapply ((srep_at_upd_hz za zf hdr) m m' L HA pv z z X (set_strategy X st) S p gh _ SAt0 MU WM).
  - cbn [disjoint_from]. split; [lia | exact I].
  - cbn [disjoint_from]. split; [lia | exact I].
  - cbn [disjoint_from]. split; [lia | exact I].
  - eapply (zsrep_hz_munch za zf); [exact ZS | exact MU | exact WM | cbn [disjoint_from]; split; [lia | exact I]].
  -  
    clear - SC MU HST S0 SH.
    eapply fields_upd; [exact SC | reflexivity |].
    intros k o w v v' HL HV HV' C.
    do 30 (destruct k as [|k];
           [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
             first [ eapply cell_munch; [exact C | exact MU | lia | lia | cbn [disjoint_from]; lia ]
                   | apply rw_C4_cell; exact HST ]
           | ]).    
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

 
Lemma srep_set_row_hz : forall (m m' : mem) L HA pv z X S p gh nl st,
  (srep_at_hz za zf hdr) m L HA pv z X S p gh -> munch [(S + 188, S + 212)] m m' -> wmono psegsUS m m' -> 0 <= nl <= 9 ->
  rw_cells psegsUS m' (S + AddrUS.o_deflate_state__max_chain_length) [C4 (Z_to_bv 64 (cfg_chain nl))] ->
  rw_cells psegsUS m' (S + AddrUS.o_deflate_state__max_lazy_match) [C4 (Z_to_bv 64 (cfg_lazy nl))] ->
  rw_cells psegsUS m' (S + AddrUS.o_deflate_state__level) [C4 (Z_to_bv 64 nl)] ->
  rw_cells psegsUS m' (S + AddrUS.o_deflate_state__strategy) [C4 (Z_to_bv 64 st)] ->
  rw_cells psegsUS m' (S + AddrUS.o_deflate_state__good_match) [C4 (Z_to_bv 64 (cfg_good nl))] ->
  rw_cells psegsUS m' (S + AddrUS.o_deflate_state__nice_match) [C4 (Z_to_bv 64 (cfg_nice nl))] ->
  (srep_at_hz za zf hdr) m' L HA pv z (set_strategy (dp_row X nl) st) S p gh.
Proof.
  intros m m' L HA pv z X S p gh nl st SAt MU WM NLR HMC HML HLV HST HGD HNC.
  pose proof SAt as SAt0.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof DIv as (WRR & LVR & BVR & BBR & POR & POP & STR0 & LAR & SLR & PM2 & HM2 & IS & SU & IW & WU & IP & PU & IH & HU
                     & IB & BU & HWR).
  pose proof (dsk_apart_all pv S p X APt) as AP. cbv zeta in AP.
  destruct AP as (A_zs & A_zw & A_zp & A_zh & A_zb & A_sw & A_sp & A_sh & A_sb & A_wp & A_wh & A_wb & A_ph & A_pb & A_hb).
  unfold DS6u.ds6u_SIZE in *.
  eapply ((srep_at_upd_hz za zf hdr) m m' L HA pv z z X (set_strategy (dp_row X nl) st) S p gh _ SAt0 MU WM).
  - cbn [disjoint_from]. split; [lia | exact I].
  - cbn [disjoint_from]. split; [lia | exact I].
  - cbn [disjoint_from]. split; [lia | exact I].
  - eapply (zsrep_hz_munch za zf); [exact ZS | exact MU | exact WM | cbn [disjoint_from]; split; [lia | exact I]].
  -  
    clear - SC MU HMC HML HLV HST HGD HNC S0 SH.
    eapply fields_upd; [exact SC | reflexivity |].
    intros k o w v v' HL HV HV' C.
    do 30 (destruct k as [|k];
           [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
             first [ eapply cell_munch; [exact C | exact MU | lia | lia | cbn [disjoint_from]; lia ]
                   | apply rw_C4_cell; exact HMC | apply rw_C4_cell; exact HML | apply rw_C4_cell; exact HLV
                   | apply rw_C4_cell; exact HST | apply rw_C4_cell; exact HGD | apply rw_C4_cell; exact HNC ]
           | ]).    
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


 
Lemma srep_at_upd3_hz : forall (m m' : mem) L HA pv z ds ds' S p gh W,
  (srep_at_hz za zf hdr) m L HA pv z ds S p gh -> munch W m m' -> wmono psegsUS m m' ->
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
  (srep_at_hz za zf hdr) m' L HA pv z ds' S p gh.
Proof.
  intros m m' L HA pv z ds ds' S p gh W SAt MU WM DZ DS DW DB SC' AR' PA' HD' PB' EG EW EP EH EB ES EWB EPB EHB EBB
    TL' RG' DZ' DB' DI'.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZs & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof DIv as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & IS & SU & IW & WU & IP & PU & IH & HU & IB & BU).
  unfold DS6u.ds6u_SIZE in *.
  unfold srep_at_hz. split; [exact ((zsrep_hz_munch za zf) W m m' pv S z ZS MU WM DZ)|].
  split; [exact PSTRM|]. split; [exact S0|]. split; [exact S8|]. split; [exact SH|]. split; [rewrite EG; exact GZ|].
  split; [eapply fields_munch; [exact SC' | exact DS6u.ds6u_layout_within | exact MU | exact DS | lia | unfold DS6u.ds6u_SIZE; lia]|].
  split; [eapply ds6u_arrays_munch; [exact AR' | exact MU | eapply disjoint_from_sub; [exact DS | lia | lia | lia] | lia | lia]|].
  split; [exact TL'|]. split; [exact RG'|]. split; [exact DZ'|]. split; [exact DB'|].
  split; [unfold DS6u.ds6u_windowA; rewrite EW; eapply arr_munch; [exact WA | exact MU | rewrite Z.mul_1_l; exact DW | lia | right; lia | reflexivity]|].
  split; [exact PA'|]. split; [exact HD'|].
  split; [unfold DS6u.ds6u_pendA in *; rewrite EB in PB' |- *; eapply arr_munch; [exact PB' | exact MU | rewrite Z.mul_1_l; exact DB | lia | right; lia | reflexivity]|].
  split; [unfold dsk_blocks_hz, dsk_bout, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks in *; rewrite ES, EWB, EPB, EHB, EBB, EW, EP, EH, EB; exact BLK|].
  split; [unfold dsk_wr in *; rewrite EW, EP, EH, EB; destruct WRb as (W1 & W2 & W3 & W4 & W5 & W6);
          repeat match goal with |- _ /\ _ => split end; eapply wr_at_transport; eassumption|].
  split; [unfold dsk_apart in *; rewrite EW, EP, EH, EB; exact APt | exact DI'].
Qed.




Lemma srep_at_upd3s_hz : forall (m m' : mem) L HA pv z ds ds' S p gh W,
  (srep_at_hz za zf hdr) m L HA pv z ds S p gh -> munch W m m' -> wmono psegsUS m m' ->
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
  (srep_at_hz za zf hdr) m' L HA pv z ds' S p gh.
Proof.
  intros m m' L HA pv z ds ds' S p gh W SAt MU WM DZ DW DB SC' AR' PA' HD' PB' EG EW EP EH EB ES EWB EPB EHB EBB
    TL' RG' DZ' DB' DI'.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZs & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof DIv as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & IS & SU & IW & WU & IP & PU & IH & HU & IB & BU).
  unfold DS6u.ds6u_SIZE in *.
  unfold srep_at_hz. split; [exact ((zsrep_hz_munch za zf) W m m' pv S z ZS MU WM DZ)|].
  split; [exact PSTRM|]. split; [exact S0|]. split; [exact S8|]. split; [exact SH|]. split; [rewrite EG; exact GZ|].
  split; [exact SC'|]. split; [exact AR'|].
  split; [exact TL'|]. split; [exact RG'|]. split; [exact DZ'|]. split; [exact DB'|].
  split; [unfold DS6u.ds6u_windowA; rewrite EW; eapply arr_munch; [exact WA | exact MU | rewrite Z.mul_1_l; exact DW | lia | right; lia | reflexivity]|].
  split; [exact PA'|]. split; [exact HD'|].
  split; [unfold DS6u.ds6u_pendA in *; rewrite EB in PB' |- *; eapply arr_munch; [exact PB' | exact MU | rewrite Z.mul_1_l; exact DB | lia | right; lia | reflexivity]|].
  split; [unfold dsk_blocks_hz, dsk_bout, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks in *; rewrite ES, EWB, EPB, EHB, EBB, EW, EP, EH, EB; exact BLK|].
  split; [unfold dsk_wr in *; rewrite EW, EP, EH, EB; destruct WRb as (W1 & W2 & W3 & W4 & W5 & W6);
          repeat match goal with |- _ /\ _ => split end; eapply wr_at_transport; eassumption|].
  split; [unfold dsk_apart in *; rewrite EW, EP, EH, EB; exact APt | exact DI'].
Qed.

 
Lemma srep_set_matches0_hz : forall (m m' : mem) L HA pv z X S p gh,
  (srep_at_hz za zf hdr) m L HA pv z X S p gh -> munch [(S + 5928, S + 5932)] m m' -> wmono psegsUS m m' ->
  rw_cells psegsUS m' (S + AddrUS.o_deflate_state__matches) [C4 (Z_to_bv 64 0)] ->
  (srep_at_hz za zf hdr) m' L HA pv z (set_matches X 0) S p gh.
Proof.
  intros m m' L HA pv z X S p gh SAt MU WM HMT.
  pose proof SAt as SAt0.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof DIv as (WRR & LVR & BVR & BBR & POR & POP & STR0 & LAR & SLR & PM2 & HM2 & IS & SU & IW & WU & IP & PU & IH & HU
                     & IB & BU & HWR).
  pose proof (dsk_apart_all pv S p X APt) as AP. cbv zeta in AP.
  destruct AP as (A_zs & A_zw & A_zp & A_zh & A_zb & A_sw & A_sp & A_sh & A_sb & A_wp & A_wh & A_wb & A_ph & A_pb & A_hb).
  unfold DS6u.ds6u_SIZE in *.
  eapply ((srep_at_upd_hz za zf hdr) m m' L HA pv z z X (set_matches X 0) S p gh _ SAt0 MU WM).
  - cbn [disjoint_from]. split; [lia | exact I].
  - cbn [disjoint_from]. split; [lia | exact I].
  - cbn [disjoint_from]. split; [lia | exact I].
  - eapply (zsrep_hz_munch za zf); [exact ZS | exact MU | exact WM | cbn [disjoint_from]; split; [lia | exact I]].
  -  
    clear - SC MU HMT S0 SH.
    eapply fields_upd; [exact SC | reflexivity |].
    intros k o w v v' HL HV HV' C.
    do 30 (destruct k as [|k];
           [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
             first [ eapply cell_munch; [exact C | exact MU | lia | lia | cbn [disjoint_from]; lia ]
                   | apply rw_C4_cell; exact HMT ]
           | ]).    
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

 
Lemma srep_twin16_hz : forall (m : mem) L HA pv z X S p gh,
  (srep_at_hz za zf hdr) m L HA pv z X S p gh -> (srep_at_hz za zf hdr) m L HA pv z (twin16 X) S p gh.
Proof.
  intros m L HA pv z X S p gh SAt.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  unfold srep_at_hz.
  refine (conj ZS (conj PSTRM (conj S0 (conj S8 (conj SH (conj GZ (conj SC (conj AR (conj TL (conj RG (conj DZ
           (conj DB8 (conj WA (conj _ (conj HD (conj PB (conj BLK (conj WRb (conj APt DIv))))))))))))))))))).
  unfold DS6u.ds6u_prevA, MemRel.cells in *. unfold twin16, norm16. cbn [ds_prev set_prev]. rewrite arr_len_init.
  intros i Hi. rewrite arr_get_init. apply (cell_mod m _ 2 (arr_get (ds_prev X) i)); [exact (PA i Hi)|].
  change (2 ^ (8 * Z.of_nat 2)) with 65536. rewrite Z.mod_mod by lia. reflexivity.
Qed.

Lemma srep_slide_hz : forall (m m' : mem) L HA pv z X S p gh,
  (srep_at_hz za zf hdr) m L HA pv z X S p gh ->
  munch [(DSLayout.p_head p, DSLayout.p_head p + 2 * ds_hash_size X); (DSLayout.p_prev p, DSLayout.p_prev p + 2 * ds_w_size X);
         (S + 5960, S + 5964)] m m' ->
  wmono psegsUS m m' ->
  (forall i, 0 <= i < ds_hash_size X -> 0 <= arr_get (ds_head X) i < 65536) ->
  (forall i, 0 <= i < ds_w_size X -> 0 <= arr_get (ds_prev X) i < 65536) ->
  MemRel.cells psegsUS m' (DSLayout.p_head p) 2 2 (ds_hash_size X) (fun i => slid (ds_w_size X) (arr_get (ds_head X) i)) ->
  MemRel.cells psegsUS m' (DSLayout.p_prev p) 2 2 (ds_w_size X) (fun i => slid (ds_w_size X) (arr_get (ds_prev X) i)) ->
  rw_cells psegsUS m' (S + 5960) [C4 (Z_to_bv 64 1)] ->
  (srep_at_hz za zf hdr) m' L HA pv z (slide_hash X) S p gh.
Proof.
  

  intros m m' L HA pv z X S p gh SAt MU WM RH RP CH CP HSL.
  pose proof SAt as SAt0.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof DZ as (WBR & HBR & EWS & EWM & EHS & EHM & EHSh & ELB & EWSz & EWL & EPL & EHL & EBL & EPBS).
  pose proof (dsk_apart_all pv S p X APt) as AP. cbv zeta in AP.
  destruct AP as (A_zs & A_zw & A_zp & A_zh & A_zb & A_sw & A_sp & A_sh & A_sb & A_wp & A_wh & A_wb & A_ph & A_pb & A_hb).
  unfold DS6u.ds6u_SIZE in *.
  assert (WS0 : 0 < ds_w_size X) by (rewrite EWS; apply Z.pow_pos_nonneg; clear - WBR; lia).
  rewrite slide_hash_eq.
  eapply (srep_at_upd3s_hz m m' L HA pv z X _ S p gh _ SAt0 MU WM).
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
           | ]).    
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

 
Lemma srep_clear_hz : forall (m m' : mem) L HA pv z X S p gh,
  (srep_at_hz za zf hdr) m L HA pv z X S p gh ->
  munch [(DSLayout.p_head p + 2 * (ds_hash_size X - 1), DSLayout.p_head p + 2 * ds_hash_size X);
         (DSLayout.p_head p, DSLayout.p_head p + 2 * (ds_hash_size X - 1)); (S + 5960, S + 5964)] m m' ->
  wmono psegsUS m m' ->
  MemRel.cell psegsUS m' (DSLayout.p_head p + 2 * (ds_hash_size X - 1)) 2 0 ->
  MemRel.cells psegsUS m' (DSLayout.p_head p) 2 2 (ds_hash_size X - 1) (fun _ => 0) ->
  rw_cells psegsUS m' (S + 5960) [C4 (Z_to_bv 64 0)] ->
  (srep_at_hz za zf hdr) m' L HA pv z (clear_hash X) S p gh.
Proof.
  

  intros m m' L HA pv z X S p gh SAt MU WM CL CR HSL.
  pose proof SAt as SAt0.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof DZ as (WBR & HBR & EWS & EWM & EHS & EHM & EHSh & ELB & EWSz & EWL & EPL & EHL & EBL & EPBS).
  pose proof (dsk_apart_all pv S p X APt) as AP. cbv zeta in AP.
  destruct AP as (A_zs & A_zw & A_zp & A_zh & A_zb & A_sw & A_sp & A_sh & A_sb & A_wp & A_wh & A_wb & A_ph & A_pb & A_hb).
  assert (HS0 : 1 <= ds_hash_size X) by (rewrite EHS; assert (1 = 2 ^ 0) as -> by reflexivity; apply Z.pow_le_mono_r; clear - HBR; lia).
  unfold DS6u.ds6u_SIZE in *.
  unfold clear_hash, NIL. cbn [ds_head ds_hash_size set_head].
  eapply ((srep_at_upd2_hz za zf hdr) m m' L HA pv z z X _ S p gh _ SAt0 MU WM).
  - cbn [disjoint_from]. clear - A_wh A_sw EHL HS0. repeat split; lia.
  - cbn [disjoint_from]. clear - A_ph A_sp EHL HS0. repeat split; lia.
  - eapply (zsrep_hz_munch za zf); [exact ZS | exact MU | exact WM | cbn [disjoint_from]; clear - A_zh A_zs EHL HS0; repeat split; lia].
  - clear - SC MU HSL A_sh EHL HS0 S0 SH.
    eapply fields_upd; [exact SC | reflexivity |].
    intros k o w v v' HL HV HV' C.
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
    intros i Hi. rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdReset2U.clear_head_get (ds_head X) (ds_hash_size X) i) by (clear - EHL HS0 Hi; lia).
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


 
Lemma dp_set_srep_hz : forall L HA (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 a0 a3 a4 a5 a6 a7 ra' s1' s4' s5' : word)
    (lo pv : Z) z Y S p gh nl st (j : list byte),
  (srep_at_hz za zf hdr) m L HA pv z Y S p gh -> mem_inv psegsUS m -> stk psegsUS m lo (bv_unsigned sp + -64) -> lo + 64 <= bv_unsigned sp ->
  rw_cells psegsUS m (bv_unsigned sp + -64) [CB 8 j; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  (S + 5968 <= lo \/ bv_unsigned sp <= S) -> ro_cells psegsUS m AddrUS.d_configuration_table [CB 160 cfg_tab_bytes] ->
  0 <= nl <= 9 ->
  evt psegsUS (dp_ok_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo [(S + 188, S + 212)] m
               (fun m' => (srep_at_hz za zf hdr) m' L HA pv z (set_strategy (dp_row Y nl) st) S p gh))
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 S) s1' a0 (Z_to_bv 64 nl) (Z_to_bv 64 st)
             a3 a4 a5 a6 a7 (Z_to_bv 64 AddrUS.d_configuration_table) (Z_to_bv 64 (2^64 - 1 - AddrUS.d_configuration_table))
             s4' s5' s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrUS.f_deflateParams + 0x228))) fc None m (seg_rom psegsUS)).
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
  exact (srep_set_row_hz m m' L HA pv z Y S p gh nl st SAt0 MU WM NLR H1 H2 H3 H4 H5 H6).
Qed.

 
Lemma dp_same_srep_hz : forall L HA (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 a0 a1 a3 a4 a5 a6 a7 ra' s1' s2' s3' s4' s5' : word)
    (lo pv : Z) z Y S p gh st (j : list byte),
  (srep_at_hz za zf hdr) m L HA pv z Y S p gh -> mem_inv psegsUS m -> stk psegsUS m lo (bv_unsigned sp + -64) -> lo + 64 <= bv_unsigned sp ->
  rw_cells psegsUS m (bv_unsigned sp + -64) [CB 8 j; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  (S + 5968 <= lo \/ bv_unsigned sp <= S) ->
  evt psegsUS (dp_ok_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo [(S + 200, S + 204)] m
               (fun m' => (srep_at_hz za zf hdr) m' L HA pv z (set_strategy Y st) S p gh))
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 S) s1' a0 a1 (Z_to_bv 64 st)
             a3 a4 a5 a6 a7 s2' s3' s4' s5' s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrUS.f_deflateParams + 0x258))) fc None m (seg_rom psegsUS)).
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
  exact (srep_set_strategy_hz m m' L HA pv z Y S p gh st SAt0 MU WM H4).
Qed.


 
Lemma dp_fin_srep_hz : forall L HA (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 a0 a1 a2 a3 a4 a5 a6 a7 ra' : word)
    (lo pv : Z) z Y S p gh nl st (j : list byte),
  (srep_at_hz za zf hdr) m L HA pv z Y S p gh -> mem_inv psegsUS m -> stk psegsUS m lo (bv_unsigned sp + -64) -> lo + 64 <= bv_unsigned sp ->
  rw_cells psegsUS m (bv_unsigned sp + -64) [CB 8 j; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  (S + 5968 <= lo \/ bv_unsigned sp <= S) -> ro_cells psegsUS m AddrUS.d_configuration_table [CB 160 cfg_tab_bytes] ->
  0 <= nl <= 9 ->
  evt psegsUS (dp_ok_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo [(S + 5928, S + 5932); (S + 188, S + 212)] m
               (fun m' => (srep_at_hz za zf hdr) m' L HA pv z (set_strategy (dp_row (set_matches Y 0) nl) st) S p gh))
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 S) (Z_to_bv 64 (S + AddrUS.o_deflate_state__matches))
             a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 AddrUS.d_configuration_table) (Z_to_bv 64 (2^64 - 1 - AddrUS.d_configuration_table))
             (Z_to_bv 64 nl) (Z_to_bv 64 st) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrUS.f_deflateParams + 0x21c))) fc None m (seg_rom psegsUS)).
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
            (Z_to_bv 64 AddrUS.d_configuration_table) (Z_to_bv 64 (2^64 - 1 - AddrUS.d_configuration_table))
            s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 S nl st _ MI S0 SH FM).
  intros m3 MI3 MU3 WM3 HMT3.
  pose proof (srep_set_matches0_hz m m3 L HA pv z Y S p gh SAt0 MU3 WM3 HMT3) as SAt3.
  pose proof (rw_cells_transport psegsUS _ m m3 _ _ FR MU3 WM3
                ltac:(cbn [disjoint_from]; simpl_sizes; clear - SS LOSP SPR; repeat split; lia)) as FR3.
  assert (ST3 : stk psegsUS m3 lo (bv_unsigned sp + -64)).
  { eapply stk_transport_disjoint; [exact ST | exact MU3 | exact WM3 |]. cbn [disjoint_from]. clear - SS LOSP. repeat split; lia. }
  pose proof (ro_cells_transport psegsUS _ m m3 _ _ CTAB MU3
                ltac:(cbn [disjoint_from]; simpl_sizes; clear - STB; repeat split; lia)) as CT3.
  eapply evt_mono.
  { exact (dp_set_srep_hz L HA m3 F fc ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 a0 a3 a4 a5 a6 a7 ra'
             (Z_to_bv 64 (S + AddrUS.o_deflate_state__matches)) (Z_to_bv 64 nl) (Z_to_bv 64 st) lo pv z (set_matches Y 0) S p gh nl st j
             SAt3 MI3 ST3 LOSP FR3 SS CT3 NLR). }
  intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & E & MU & WM & MI' & ST' & HP).
  exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
  split; [exact E|].
  split.
  { apply (munch_trans _ m m3 m').
    - eapply munch_weaken; [|exact MU3]. intros x Hx. cbn [outside] in Hx |- *. tauto.
    - eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *. tauto. }
  split; [exact (wmono_trans psegsUS m m3 m' WM3 WM)|]. split; [exact MI'|]. split; [exact ST'|]. exact HP.
Qed.
Local Ltac dp_hide_disj := repeat match goal with H : ?A \/ ?B |- _ => change (dp_hide (A \/ B)) in H end.




Lemma dp_sw_srep_hz : forall L HA (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 s1r a3 a4 a5 a6 a7 ra' s4r s5r : word)
    (lo pv : Z) z Y S p gh nl st (j : list byte),
  (srep_at_hz za zf hdr) m L HA pv z Y S p gh -> mem_inv psegsUS m -> stk psegsUS m lo (bv_unsigned sp + -64) -> lo + 64 <= bv_unsigned sp ->
  rw_cells psegsUS m (bv_unsigned sp + -64) [CB 8 j; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  (S + 5968 <= lo \/ bv_unsigned sp <= S) ->
  (DSLayout.p_prev p + 2 * arr_len (ds_prev Y) <= lo \/ bv_unsigned sp <= DSLayout.p_prev p) ->
  (DSLayout.p_head p + 2 * arr_len (ds_head Y) <= lo \/ bv_unsigned sp <= DSLayout.p_head p) ->
  ro_cells psegsUS m AddrUS.d_configuration_table [CB 160 cfg_tab_bytes] ->
  0 <= nl <= 9 -> ds_level Y <> nl -> 0 <= ds_matches Y <= 2 ->
  (forall i, 0 <= i < ds_hash_size Y -> 0 <= arr_get (ds_head Y) i < 65536) ->
  (forall i, 0 <= i < ds_w_size Y -> 0 <= arr_get (ds_prev Y) i < 65536) ->
  evt psegsUS (dp_ok_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (dp_W S p Y) m
               (fun m' => (srep_at_hz za zf hdr) m' L HA pv z (DeflateParams.deflateParams_switch Y nl st) S p gh))
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 S) s1r (Z_to_bv 64 (ds_level Y))
             (Z_to_bv 64 nl) (Z_to_bv 64 st) a3 a4 a5 a6 a7 (Z_to_bv 64 AddrUS.d_configuration_table)
             (Z_to_bv 64 (2^64 - 1 - AddrUS.d_configuration_table)) s4r s5r s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrUS.f_deflateParams + 0x114))) fc None m (seg_rom psegsUS)).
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
   
  assert (PH0 : 0 < DSLayout.p_head p) by (clear - IH; lia).
  assert (PP0 : 0 < DSLayout.p_prev p) by (clear - IP; lia).
  assert (HPD : DSLayout.p_head p + 2 * ds_hash_size Y <= DSLayout.p_prev p
                \/ DSLayout.p_prev p + 2 * ds_w_size Y <= DSLayout.p_head p) by (clear - A_ph; lia).
  assert (SHD : S + 5968 <= DSLayout.p_head p \/ DSLayout.p_head p + 2 * ds_hash_size Y <= S) by (clear - A_sh; lia).
  assert (TH : DSLayout.p_head p + 2 * ds_hash_size Y <= AddrUS.d_configuration_table
               \/ AddrUS.d_configuration_table + 160 <= DSLayout.p_head p) by (clear - IH; lia).
  assert (TP : DSLayout.p_prev p + 2 * ds_w_size Y <= AddrUS.d_configuration_table
               \/ AddrUS.d_configuration_table + 160 <= DSLayout.p_prev p) by (clear - IP; lia).
  

  assert (WSL : wr_at psegsUS m (S + 5960) 4) by (eapply wr_at_sub; [exact WS1 | lia ..]).
  destruct (ZdReset2U.junk_CB4 m (S + 5960) WSL ltac:(clear - IS; lia)) as (jsl & HSL).
  assert (SPD : S + 5968 <= DSLayout.p_prev p \/ DSLayout.p_prev p + 2 * ds_w_size Y <= S) by (clear - A_sp; lia).
  clear A_zs A_zw A_zp A_zh A_zb A_sw A_sp A_sh A_sb A_wp A_wh A_wb A_ph A_pb A_hb IS IW IP IH IB.
  dp_hide_disj.
   
  pose proof (DS6u.ds6u_w_size _ _ _ _ SC) as CW. pose proof (DS6u.ds6u_hash_size _ _ _ _ SC) as CH.
  pose proof (DS6u.ds6u_head _ _ _ _ SC) as CHD. pose proof (DS6u.ds6u_prev _ _ _ _ SC) as CPV.
  pose proof (ds6u_matchesP _ _ _ _ SC) as CMT.
  cbn [ds_w_size ds_hash_size ds_matches set_gzhead] in CW, CH, CMT.
  unfold Segs6u.s6u_segs in CW, CH, CHD, CPV.
  apply CellBridge.cell_ro_cells_C4 in CW; [|lia|lia]. apply CellBridge.cell_ro_cells_C4 in CH; [|lia|lia].
  apply CellBridge.cell_ro_cells_C8 in CHD; [|lia|lia]. apply CellBridge.cell_ro_cells_C8 in CPV; [|lia|lia].
  apply CellBridge.cell_ro_cells_C4 in CMT; [|lia|lia].
  assert (HC : MemRel.cells psegsUS m (DSLayout.p_head p) 2 2 (ds_hash_size Y) (arr_get (ds_head Y))).
  { unfold DS6u.ds6u_headA, Segs6u.s6u_segs in HD. rewrite <- EHL. exact HD. }
  assert (PC : MemRel.cells psegsUS m (DSLayout.p_prev p) 2 2 (ds_w_size Y) (arr_get (ds_prev Y))).
  { unfold DS6u.ds6u_prevA, Segs6u.s6u_segs in PA. rewrite <- EPL. exact PA. }
  assert (CLH : rw_cells psegsUS m (DSLayout.p_head p + 2 * (ds_hash_size Y - 1))
                  [C2 (Z_to_bv 64 (arr_get (ds_head Y) (ds_hash_size Y - 1)))]).
  { eapply cell_rw_C2_inP; [apply HC; lia | exact WH1 | lia | lia | lia]. }
  rewrite dp_switch_eq.
  destruct (Z.eqb_spec (ds_level Y) nl) as [E|_]; [contradiction|].
  eapply (dp_sw _ m F fc ra' (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 s1r a3 a4 a5 a6 a7 s4r s5r
            s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 S (ds_level Y) nl st (ds_matches Y) (ds_hash_size Y) (DSLayout.p_head p)
            _ MI S0 SH S8 LVR NLR LNE CMT MTR CH ltac:(lia) CHD PH0 HM2 ltac:(lia) (fun _ _ => CLH)).
  -  
    intros HN a0' s1' a3' a4' a5'.
    replace ((ds_level Y =? 0) && negb (ds_matches Y =? 0)) with false
      by (destruct HN as [HN|HN]; [rewrite (proj2 (Z.eqb_neq _ _) HN); reflexivity
                                  | rewrite HN; cbn [Z.eqb negb]; destruct (ds_level Y =? 0); reflexivity]).
    eapply evt_mono; [eapply dp_set_srep_hz; [exact SAt0 | exact MI | exact ST | exact LOSP | exact FR | exact SS | exact CTAB
                                          | exact NLR] |].
    intros ms' H. eapply ok_post_sub; [exact H | | intros m' X; exact X].
    intros x Hx. unfold dp_W in Hx. cbn [outside] in Hx |- *. destruct Hx as (_ & _ & _ & H4 & _). split; [exact H4 | exact I].
  -  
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
    intros ms1 (b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & m1 & E1 & Returned).
    destruct (Slide.Spec.invoke Returned) as (FrameSlide & WM1 & MI1 & HC1 & PC1 & SL1).
    pose proof (Intervals.read FrameSlide) as MU1. cbv beta iota zeta delta [Slide.Spec.writes] in MU1. subst ms1.
    rewrite ret_pc_even by (first [lia | reflexivity]).
    apply dp_j144.
    pose proof (srep_slide_hz m m1 L HA pv z Y S p gh SAt0 MU1 WM1 RH RP HC1 PC1 SL1) as SAt1.
    pose proof (rw_cells_transport psegsUS _ m m1 _ _ FR MU1 WM1
                  ltac:(cbn [disjoint_from]; simpl_sizes; unfold dp_hide in *; clear - HS0 PS0 SS LOSP SPR; repeat split; lia))
      as FR1.
    assert (ST1 : stk psegsUS m1 lo (bv_unsigned sp + -64)).
    { eapply stk_transport_disjoint; [exact ST | exact MU1 | exact WM1 |].
      cbn [disjoint_from]. unfold dp_hide in *. clear - HS0 PS0 SS LOSP. repeat split; lia. }
    pose proof (ro_cells_transport psegsUS _ m m1 _ _ CTAB MU1
                  ltac:(cbn [disjoint_from]; simpl_sizes; unfold dp_hide in *; clear - TH TP STB; repeat split; lia)) as CT1.
    eapply evt_mono.
    { eapply dp_fin_srep_hz; [exact SAt1 | exact MI1 | exact ST1 | exact LOSP | exact FR1 | exact SS | exact CT1 | exact NLR]. }
    intros ms' H. eapply ok_post_pre; [exact H | exact MU1 | exact WM1 | |].
    + intros x Hx. unfold dp_W in Hx. cbn [outside] in Hx |- *. tauto.
    + intros x Hx. unfold dp_W in Hx. cbn [outside] in Hx |- *. tauto.
  -  
    intros L0 M2 m1 c4 c5 c6 MI1 MU1 WM1 CL1.
    replace ((ds_level Y =? 0) && negb (ds_matches Y =? 0)) with true by (rewrite L0, M2; reflexivity).
    replace (ds_matches Y =? 1) with false by (rewrite M2; reflexivity).
    assert (HDP : MemRel.cells psegsUS m1 (DSLayout.p_head p) 2 2 (ds_hash_size Y - 1) (arr_get (ds_head Y))).
    { intros i Hi. eapply cell_munch; [apply HC; lia | exact MU1 | lia | lia |].
      cbn [disjoint_from]. split; [lia | exact I]. }
    assert (HCB : rw_cells psegsUS m1 (bv_unsigned (Z_to_bv 64 (DSLayout.p_head p)))
                    [CB (Z.to_nat (bv_unsigned (Z_to_bv 64 (2 * (ds_hash_size Y - 1)))))
                        (u16_bytes (arr_get (ds_head Y)) (Z.to_nat (ds_hash_size Y - 1)))]).
    { rewrite !unsigned_lit by lia. apply cells2_CB; [exact HDP | lia | lia | lia |].
      eapply wr_at_sub; [eapply wr_at_transport; [exact WH1 | exact WM1] | lia ..]. }
    eapply evt_cut; [eapply F_memset.memset_spec; [exact HCB | exact MI1] |].
    intros ms3 (t0' & t1' & t2' & d1 & d2 & d3 & d4 & d5 & d6 & d7 & t3' & t4' & t5' & t6' & m3 & E3 & MU3 & WM3 & MI3 & CB3).
    subst ms3. rewrite !unsigned_lit in MU3, CB3 by first [ solve [ clear - PH0 HU HSR EHL; lia ] | lia ]. change (0 mod 256) with 0 in CB3.
    rewrite ret_pc_even by (first [lia | reflexivity]).
    assert (MU13 : munch [(DSLayout.p_head p + 2 * (ds_hash_size Y - 1), DSLayout.p_head p + 2 * ds_hash_size Y);
                          (DSLayout.p_head p, DSLayout.p_head p + 2 * (ds_hash_size Y - 1))] m m3).
    { apply (munch_trans _ m m1 m3).
      - eapply munch_weaken; [|exact MU1]. intros x Hx. cbn [outside] in Hx |- *. tauto.
      - eapply munch_weaken; [|exact MU3]. intros x Hx. cbn [outside] in Hx |- *. tauto. }
    pose proof (wmono_trans psegsUS m m1 m3 WM1 WM3) as WM13.
    pose proof (rw_cells_transport psegsUS _ m1 m3 _ _ CL1 MU3 WM3
                  ltac:(cbn [disjoint_from]; simpl_sizes; split; [lia | exact I])) as CL3.
    pose proof (CB0_cells2 m3 (DSLayout.p_head p) (ds_hash_size Y - 1) CB3 ltac:(lia)) as Z3.
     
    pose proof (rw_cells_transport psegsUS _ m m3 _ _ HSL MU13 WM13
                  ltac:(cbn [disjoint_from]; simpl_sizes; unfold dp_hide in *; clear - SHD HSR; repeat split; lia)) as HSL3.
    eapply (dp_slid218 _ m3); [exact MI3 | exact S0 | exact SH | exact HSL3 |].
    intros m4 MI4 MU4 WM4 SL4.
    assert (MU14 : munch [(DSLayout.p_head p + 2 * (ds_hash_size Y - 1), DSLayout.p_head p + 2 * ds_hash_size Y);
                          (DSLayout.p_head p, DSLayout.p_head p + 2 * (ds_hash_size Y - 1)); (S + 5960, S + 5964)] m m4).
    { apply (munch_trans _ m m3 m4).
      - eapply munch_weaken; [|exact MU13]. intros x Hx. cbn [outside] in Hx |- *. tauto.
      - eapply munch_weaken; [|exact MU4]. intros x Hx. cbn [outside] in Hx |- *. tauto. }
    pose proof (wmono_trans psegsUS m m3 m4 WM13 WM4) as WM14.
    pose proof (rw_cells_transport psegsUS _ m3 m4 _ _ CL3 MU4 WM4
                  ltac:(cbn [disjoint_from]; simpl_sizes; unfold dp_hide in *; clear - SHD HSR; split; [lia | exact I])) as CL4.
    assert (Z4 : MemRel.cells psegsUS m4 (DSLayout.p_head p) 2 2 (ds_hash_size Y - 1) (fun _ => 0)).
    { intros i Hi. eapply cell_munch; [apply Z3; exact Hi | exact MU4 | lia | lia |].
      cbn [disjoint_from]. unfold dp_hide in *. clear - SHD HSR Hi. split; [lia | exact I]. }
    pose proof (srep_clear_hz m m4 L HA pv z Y S p gh SAt0 MU14 WM14 (rw_C2z_cell m4 _ CL4) Z4 SL4) as SAt4.
    pose proof (rw_cells_transport psegsUS _ m m4 _ _ FR MU14 WM14
                  ltac:(cbn [disjoint_from]; simpl_sizes; unfold dp_hide in *; clear - HS0 SS LOSP SPR HSR; repeat split; lia))
      as FR4.
    assert (ST4 : stk psegsUS m4 lo (bv_unsigned sp + -64)).
    { eapply stk_transport_disjoint; [exact ST | exact MU14 | exact WM14 |].
      cbn [disjoint_from]. unfold dp_hide in *. clear - HS0 SS LOSP HSR. repeat split; lia. }
    pose proof (ro_cells_transport psegsUS _ m m4 _ _ CTAB MU14
                  ltac:(cbn [disjoint_from]; simpl_sizes; unfold dp_hide in *; clear - TH STB HSR; repeat split; lia)) as CT4.
    eapply evt_mono.
    { eapply dp_fin_srep_hz; [exact SAt4 | exact MI4 | exact ST4 | exact LOSP | exact FR4 | exact SS | exact CT4 | exact NLR]. }
    intros ms' H. eapply ok_post_pre; [exact H | exact MU14 | exact WM14 | |].
    + intros x Hx. unfold dp_W in Hx. cbn [outside] in Hx |- *. destruct Hx as (H1 & _ & _ & _ & H5 & _).
      clear - H1 H5 HSR. repeat split; lia.
    + intros x Hx. unfold dp_W in Hx. cbn [outside] in Hx |- *. tauto.
Qed.

 
Lemma dp_same_sw_hz : forall L HA (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 a0 a1 a3 a4 a5 a6 a7 ra' s1' s2' s3' s4' s5' : word)
    (lo pv : Z) z Y S p gh nl st (j : list byte),
  (srep_at_hz za zf hdr) m L HA pv z Y S p gh -> mem_inv psegsUS m -> stk psegsUS m lo (bv_unsigned sp + -64) -> lo + 64 <= bv_unsigned sp ->
  rw_cells psegsUS m (bv_unsigned sp + -64) [CB 8 j; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  (S + 5968 <= lo \/ bv_unsigned sp <= S) -> ds_level Y = nl ->
  evt psegsUS (dp_ok_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (dp_W S p Y) m
               (fun m' => (srep_at_hz za zf hdr) m' L HA pv z (DeflateParams.deflateParams_switch Y nl st) S p gh))
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 S) s1' a0 a1 (Z_to_bv 64 st)
             a3 a4 a5 a6 a7 s2' s3' s4' s5' s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrUS.f_deflateParams + 0x258))) fc None m (seg_rom psegsUS)).
Proof.
  intros until j. intros SAt MI ST LOSP FR SS EL.
  rewrite dp_switch_eq. rewrite (proj2 (Z.eqb_eq _ _) EL).
  eapply evt_mono; [eapply dp_same_srep_hz; [exact SAt | exact MI | exact ST | exact LOSP | exact FR | exact SS] |].
  intros ms' H. eapply ok_post_sub; [exact H | | intros m' X; exact X].
  intros x Hx. unfold dp_W in Hx. cbn [outside] in Hx |- *. destruct Hx as (_ & _ & _ & H4 & _).
  split; [lia | exact I].
Qed.

 
Lemma dp_sw110_hz : forall L HA (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 s1r a3 a4 a5 a6 a7 ra' s4r s5r : word)
    (lo pv : Z) z Y S p gh nl st (j : list byte),
  (srep_at_hz za zf hdr) m L HA pv z Y S p gh -> mem_inv psegsUS m -> stk psegsUS m lo (bv_unsigned sp + -64) -> lo + 64 <= bv_unsigned sp ->
  rw_cells psegsUS m (bv_unsigned sp + -64) [CB 8 j; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  (S + 5968 <= lo \/ bv_unsigned sp <= S) ->
  (DSLayout.p_prev p + 2 * arr_len (ds_prev Y) <= lo \/ bv_unsigned sp <= DSLayout.p_prev p) ->
  (DSLayout.p_head p + 2 * arr_len (ds_head Y) <= lo \/ bv_unsigned sp <= DSLayout.p_head p) ->
  ro_cells psegsUS m AddrUS.d_configuration_table [CB 160 cfg_tab_bytes] ->
  0 <= nl <= 9 -> 0 <= ds_matches Y <= 2 ->
  (forall i, 0 <= i < ds_hash_size Y -> 0 <= arr_get (ds_head Y) i < 65536) ->
  (forall i, 0 <= i < ds_w_size Y -> 0 <= arr_get (ds_prev Y) i < 65536) ->
  evt psegsUS (dp_ok_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (dp_W S p Y) m
               (fun m' => (srep_at_hz za zf hdr) m' L HA pv z (DeflateParams.deflateParams_switch Y nl st) S p gh))
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 S) s1r (Z_to_bv 64 (ds_level Y))
             (Z_to_bv 64 nl) (Z_to_bv 64 st) a3 a4 a5 a6 a7 (Z_to_bv 64 AddrUS.d_configuration_table)
             (Z_to_bv 64 (2^64 - 1 - AddrUS.d_configuration_table)) s4r s5r s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrUS.f_deflateParams + 0x110))) fc None m (seg_rom psegsUS)).
Proof.
  intros until j. intros SAt MI ST LOSP FR SS PS0 HS0 CTAB NLR MTR RH RP.
  assert (LVR : 0 <= ds_level Y <= 9).
  { destruct SAt as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & DIv).
    exact (proj1 (proj2 DIv)). }
  apply dp_sw0; [exact LVR | exact NLR | intros EL | intros NE].
  - eapply dp_same_sw_hz; [exact SAt | exact MI | exact ST | exact LOSP | exact FR | exact SS | exact EL].
  - eapply dp_sw_srep_hz; eassumption.
Qed.

Lemma shape0_hz : forall (m : mem) L HA pv z X Y S p gh, DEQs X Y -> (srep_at_hz za zf hdr) m L HA pv z Y S p gh -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdDeqParamsU.dshape0 X.
Proof.
  intros m L HA pv z X Y S p gh DQ SAt.
  destruct SAt as (_ & _ & _ & _ & _ & _ & _ & _ & TL & _ & DZ & _ & _ & _ & _ & _ & _ & _ & _ & DIv).
  destruct (ZdDeqResetU.shape_twin X Y (proj1 DQ) DZ TL (ex_intro _ S (ex_intro _ p DIv))) as (Lh & Lp & Wp & Hs & Ss & _).
  exact (conj Lh (conj Lp (conj Wp (conj Hs Ss)))).
Qed.

Lemma srep_def_tw_hz : forall (m : mem) L HA pv zz X Y S p gh, DEQs X Y -> dsk_ranges4 X /\ dsk_legal X /\ dsk_sym X ->
  ZdRdiDefU.dsk_rdi X zz -> (srep_at_hz za zf hdr) m L HA pv zz Y S p gh -> (srep_def_hz za zf hdr) m L HA pv zz X.
Proof.
  intros m L HA pv zz X Y S p gh DQ (R1 & R2 & R3) RD SAt. exists Y. split; [exact DQ|].
  split; [exists S, p, gh; exact SAt|]. split; [exact R1|]. split; [exact R2|]. split; [exact R3 | exact RD].
Qed.

Section Sw.
   
  Hypothesis RDI_PSW : ZdHzPswU.RDI_PARAMS_SWITCH14.

  Lemma srep_def_sw_hz : forall (m : mem) L HA pv zz X Y S p gh nl st,
    DEQs X Y -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdDeqParamsU.dshape0 X -> dsk_ranges4 X /\ dsk_legal X /\ dsk_sym X -> 0 <= nl <= 9 -> 0 <= st <= 4 ->
    ZdRdiDefU.dsk_rdi X zz ->
    ((negb (st =? ds_strategy X) || negb (DeflateParams.cfg_func nl =? DeflateParams.cfg_func (ds_level X))) = true ->
       ds_strstart X = ds_block_start X /\ ds_lookahead X = 0 /\ (nl = 0 -> ds_sym_next X = 0)) ->
    (srep_at_hz za zf hdr) m L HA pv zz (DeflateParams.deflateParams_switch Y nl st) S p gh ->
    (srep_def_hz za zf hdr) m L HA pv zz (DeflateParams.deflateParams_switch X nl st).
  Proof.
    intros m L HA pv zz X Y S p gh nl st DQ SH R NLR STR RD CC SAt.
    exact (srep_def_tw_hz m L HA pv zz _ _ S p gh (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdDeqParamsU.switch_deqs X Y nl st DQ SH (sw_look0 X nl st CC))
             (sw_R X nl st R NLR STR)
             (RDI_PSW X zz nl st R RD (hz1_of_deqs X Y DQ) NLR STR CC) SAt).
  Qed.
End Sw.

 
Lemma blk_pts_hz : forall L Y S p a, (dsk_blocks_hz hdr) L Y S p ->
  (S <= a < S + 5968 \/ DSLayout.p_head p <= a < DSLayout.p_head p + 2 * arr_len (ds_head Y)
   \/ DSLayout.p_prev p <= a < DSLayout.p_prev p + 2 * arr_len (ds_prev Y)) ->
  LibRepP.fp_blks L (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks Y) a.
Proof.
  intros L Y S p a ((bs & LS & ES & RS) & (iw & EW & (bw & LW & EWa & RW)) & (ip & EP & (bp & LP & EPa & RP))
                    & (ih & EH & (bh & LH & EHa & RH)) & (ib & EB & (bb & LB & EBa & RB)) & _) Ha.
  unfold LibRepP.fp_blks, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks. rewrite EW, EP, EH, EB. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.oblk app].
  unfold DS6u.ds6u_SIZE in *.
  destruct Ha as [Ha|[Ha|Ha]].
  - exists (ds_self_blk Y), bs. split; [left; reflexivity|]. split; [exact LS | lia].
  - exists ih, bh. split; [right; right; right; left; reflexivity|]. split; [exact LH | lia].
  - exists ip, bp. split; [right; right; left; reflexivity|]. split; [exact LP | lia].
Qed.

Lemma sw_bufs_hz : forall L HA (m3 m' : mem) pv zz Yt S p gh X outp oc no ao cs ni,
  (srep_at_hz za zf hdr) m3 L HA pv zz Yt S p gh -> munch (dp_W S p Yt) m3 m' -> wmono psegsUS m3 m' ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks Yt = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks X ->
  (forall a, outp <= a < outp + oc -> ~ LibRepP.fp_blks L (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks X) a) ->
  Z.of_nat (cells_size cs) = oc ->
  ZdStmt2DU.zs_cursors m3 pv ni 0 no ao -> rw_cells psegsUS m3 outp cs ->
  ZdStmt2DU.zs_cursors m' pv ni 0 no ao /\ rw_cells psegsUS m' outp cs.
Proof.
  intros L HA m3 m' pv zz Yt S p gh X outp oc no ao cs ni SAt MU WM DB OBA SZ (C1 & C2 & C3 & C4) OB.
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
    repeat split; intros Hin; apply NB; apply (blk_pts_hz L Yt S p x BLK); lia.
Qed.
Lemma dpW_sub_hz : forall L pv X Yt S p lo (sp : word) outp oc, (dsk_blocks_hz hdr) L Yt S p ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks Yt = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks X ->
  arr_len (ds_head Yt) = ds_hash_size Yt -> arr_len (ds_prev Yt) = ds_w_size Yt ->
  sub_fp (dp_W S p Yt) ((ZdStmt2DU.strm_ivls L pv X ++ [(outp, outp + oc)]) ++ [(lo, bv_unsigned sp)]).
Proof.
  intros L pv X Yt S p lo sp outp oc BLK DB EHL EPL x Hx.
  apply outside_app_l, outside_app_l in Hx. unfold ZdStmt2DU.strm_ivls in Hx. cbn [outside] in Hx.
  pose proof (outside_blks L _ x (proj2 Hx)) as NB. rewrite <- DB in NB.
  unfold dp_W. cbn [outside]. rewrite <- EHL, <- EPL.
  repeat split; intros Hin; apply NB; apply (blk_pts_hz L Yt S p x BLK); lia.
Qed.


 
 



Definition gsn_stmtU_hz : Prop :=
  forall (m : mem) L HA pv z ds level strategy,
    (srep_def_hz za zf hdr) m L HA pv z ds -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.dslp_params_d2 ds level strategy = false ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.dslp_params_c1 ds level strategy = false -> 0 <= strategy <= Z_FIXED ->    
    (negb (strategy =? ds_strategy ds)
     || negb (DeflateParams.cfg_func (if level =? -1 then 6 else level) =? DeflateParams.cfg_func (ds_level ds))) = true ->
    (if level =? -1 then 6 else level) = 0 -> ds_strstart ds = ds_block_start ds -> ds_lookahead ds = 0 -> ds_sym_next ds = 0.



Lemma gsn_okU_hz : gsn_stmtU_hz.
Proof.
  unfold gsn_stmtU_hz. intros m L HA pv z ds level strategy SR _ PC STR _ L0 SB LA.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.c1_false_sym ds level strategy PC STR L0 SB LA) as [LV|SN]; [| exact SN].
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
  Variable trep : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.
   
  Variable ni : Z.
   
  Variable gzok : Z -> Prop.

  

  Hypothesis ZD_BLOCK : @zd_block_ni_stmt rc za zf hdr trep ni gzok.

  

  Hypothesis BS_ROOM : forall (m : mem) L HA pv z ds, (srep_def_hz za zf hdr) m L HA pv z ds ->
    ds_strstart ds - ds_block_start ds + ds_lookahead ds < 2^63.
   
  Hypothesis RDI_PSW : ZdHzPswU.RDI_PARAMS_SWITCH14.
  

   
   
  Hypothesis TBYX : forall (m : mem) t LA HA g, trep m t LA HA ->
    Forall (fun b => 0 <= b < 256)
      (match GzHeader.gzh_extra (DslZlib.hd_lookup (DslZlibS.zt_heads t) g) with Some l => l | None => [] end).


  Theorem deflateParams_stmtU_ni_ok_hz :
    ZdParamsNiStmtU.deflateParams_stmtU_ni
      (fun m L HA pv z ds => (srep_def_hz za zf hdr) m L HA pv z ds /\ gzok (ds_gzhead ds)) trep ni.
  Proof.
    unfold ZdParamsNiStmtU.deflateParams_stmtU_ni.
    intros L HA LA t m F fc ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      lo pv level strategy outp oc z ds junk (SR & GOK) TR PRE SA URO ATL PVI CUR OBUF OCR OBI OB0 OBS
      LVL STG GUARD PD2 PCP OBA SPH PVH2 OBH TRF HDP NXL.
     
    enough (KEY : evt psegsUS
      (fun ms' => let '(ds', zr) := DeflateGz.deflateParams_pm (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) ds
                                      (mkZCall [] oc z) level strategy in
         ZdStmt2DU.zd_ret F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
           (ZdStmt2DU.strm_ivls L pv ds ++ [(outp, outp + oc)]) m (zr_rc zr)
           (fun m' => (srep_def_hz za zf hdr) m' L HA pv (zr_strm zr) ds'
                      /\ ZdStmt2DU.zs_cursors m' pv ni 0 (outp + Prelim.zlength (zr_output zr)) (oc - Prelim.zlength (zr_output zr))
                      /\ (exists junk', rw_cells psegsUS m' outp [CB (length (zr_output zr)) (Stdio.to_bytes (zr_output zr));
                                                               CB (Z.to_nat (oc - Prelim.zlength (zr_output zr))) junk'])
                      /\ Prelim.zlength (zr_output zr) <= oc /\ Forall (fun b => 0 <= b < 256) (zr_output zr)
                      /\ DeflateHdrpDef.HDRP (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) ds')
           ms')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 level) (Z_to_bv 64 strategy) a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 ZdStmt2DU.U_DEFLATEPARAMS) fc None m (seg_rom psegsUS))).
    { eapply evt_mono; [exact KEY|]. intros ms'. cbv beta.
      pose proof (gzhead_params_pm (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) ds (mkZCall [] oc z) level strategy)
        as GP.
      destruct (DeflateGz.deflateParams_pm (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) ds (mkZCall [] oc z) level
                  strategy) as [ds' zr].
      cbn [fst] in GP.
      apply ZdDeflTopU.zd_ret_mono. intros m' (A & B). split; [split; [exact A | rewrite GP; exact GOK] | exact B]. }
    revert PRE. unfold ZdStmt2DU.zd_pre, ZdStmt2DU.U_DEFLATEPARAMS. intros (MI & ST & LOSP & SP16 & RA2 & FRM).
    unfold ZdStmtDU.ZD_STACK_U in LOSP.
    dp_hide_disj.
    pose proof SR as SR0.
    destruct SR as (ds2 & DQ & (S & p & gh & SAt) & R4x & R4y & R4z & RD).
    pose proof (conj R4x (conj R4y R4z)) as R4. clear R4x R4y R4z.
    pose proof R4 as (R4a & (CHK & MTR0 & _) & _).
    pose proof SAt as SAt0.
    destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
    pose proof ZS as ZS0. unfold zsrep_hz in ZS.
    destruct ZS as (ZST & ZAL & ZFR & _ & _ & _ & _ & _ & _ & _ & ZTI & ZTO & _ & ZDT & PV0 & PV8 & PVH).
    pose proof (proj1 ST) as LO0. pose proof (@ATOP_lo rc) as AL.
    pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2^64) in SPR.
    assert (SA2 : ZdStmt2DU.stk_apart L pv ds2 lo sp).
    { unfold ZdStmt2DU.stk_apart, ZdStmt2DU.strm_ivls in *. rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdTwinU.DEQs_def_blks _ _ DQ). exact SA. }
    pose proof ((stk_apart_ranges_hz hdr HDR0) L pv ds2 S p lo sp BLK SA2) as (PVS & SS & WS0 & PS0 & HS0 & BS0).
    dp_hide_disj.
    destruct ((strm_ivls_explicit_hz hdr) L pv ds2 S p BLK)
      as (bs & bw & bp & bh & bb & ER & ES & ES' & EWp & EW' & EPp & EP' & EHp & EH' & EBp & EB').
    assert (ER0 : ZdStmt2DU.strm_ivls L pv ds = ZdStmt2DU.strm_ivls L pv ds2).
    { unfold ZdStmt2DU.strm_ivls. rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdTwinU.DEQs_def_blks _ _ DQ). reflexivity. }
    pose proof DIv as (WRR & LVR & _).
    pose proof DZ as (WBR & HBR & EWS & EWM & EHS & EHM & EHSh & ELB & EWSz & EWL & EPL & EHL & EBL & EPBS).
    unfold DS6u.ds6u_SIZE in *.
    assert (EST : ds_status ds2 = ds_status ds) by OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdTwinU.deq_eq DQ.
    assert (ESG : ds_strategy ds2 = ds_strategy ds) by OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdTwinU.deq_eq DQ.
    assert (ELF : ds_last_flush ds2 = ds_last_flush ds) by OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdTwinU.deq_eq DQ.
    assert (EMT : ds_matches ds2 = ds_matches ds) by OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdTwinU.deq_eq DQ.
    assert (ELV : ds_level ds2 = ds_level ds) by OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdTwinU.deq_eq DQ.
    assert (EWZ : ds_w_size ds2 = ds_w_size ds) by OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdTwinU.deq_eq DQ.
    assert (WP : 0 < ds_w_size ds) by (rewrite <- EWZ, EWS; apply Z.pow_pos_nonneg; lia).
    pose proof (proj1 (deflateStateCheck_false ds) CHK) as SOK.
    destruct R4a as (SGR & LFR & _).
    pose proof (deqs_twin16 ds ds2 DQ WP) as DQY.
     
    pose proof (DS6u.ds6u_strm _ _ _ _ SC) as CSTRM. pose proof (DS6u.ds6u_status _ _ _ _ SC) as CST.
    unfold Segs6u.s6u_segs in CSTRM, CST. rewrite PSTRM in CSTRM. cbn [ds_status set_gzhead] in CST.
    apply CellBridge.cell_ro_cells_C8 in CSTRM; [|lia|lia]. apply CellBridge.cell_ro_cells_C4 in CST; [|lia|lia].
    assert (ZAN : bv_unsigned (Z_to_bv 64 za) <> 0) by exact ZA0.
    assert (ZFN : bv_unsigned (Z_to_bv 64 zf) <> 0) by exact ZF0.
     
    pose proof SA2 as SAe. unfold ZdStmt2DU.stk_apart in SAe. rewrite ER in SAe. rewrite !Forall_cons_iff in SAe.
    cbn [fst snd] in SAe. destruct SAe as (K0 & K1 & K2 & K3 & K4 & K5 & _).
    dp_hide_disj.
    assert (LOSP64 : lo + 64 <= bv_unsigned sp) by lia.
    assert (SPM : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64)) = bv_unsigned sp + -64) by (rewrite unsigned_lit by lia; reflexivity).
    dp_hide_disj.
     
    eapply (dp_entry _ m F fc ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 level) (Z_to_bv 64 strategy) a3 a4 a5 a6 a7
              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo pv S (ds_status ds2)
              (Z_to_bv 64 za) (Z_to_bv 64 zf)
              MI ST LOSP64 PV0 PVH PV8 S0 SH S8 PVS SS (proj1 ZAL) ZAN (proj1 ZFR) ZFN (proj1 ZST) CSTRM CST
              ltac:(rewrite EST; exact SOK)).
    intros m0 j a3' a4' a5' MI0 ST0 FR0 MU0 WM0.
    pose proof (frame_sub (ZdStmt2DU.strm_ivls L pv ds ++ [(outp, outp + oc)]) lo sp LOSP64) as FS.
    assert (SAt1 : (srep_at_hz za zf hdr) m0 L HA pv z ds2 S p gh).
    { eapply (srep_at_munch_off_hz za zf hdr); [exact SAt0 | exact MU0 | exact WM0 | ..].
      all: cbn [disjoint_from]; unfold DS6u.ds6u_SIZE; unfold dp_hide in *; clear - PVS SS WS0 PS0 HS0 BS0 LOSP;
        repeat split; lia. }
    pose proof (srep_twin16_hz m0 L HA pv z ds2 S p gh SAt1) as SAtY1.
    assert (URO0 : ArmStmtSU.prelro_cells0 m0).
    { unfold ArmStmtSU.prelro_cells0 in *. intros a Ha. rewrite <- (URO a Ha). apply MU0.
      change (bv_unsigned (?f a)) with (bv_unsigned (Z_to_bv 64 a)).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RDriver_iface.PRELRO_LO, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RDriver_iface.PRELRO_HI in Ha.
      rewrite unsigned_lit by lia. cbn [outside]. clear - Ha ATL AL LOSP. split; [lia | exact I]. }
    pose proof (ZdReset2U.cfg_tab_cells m0 URO0) as CT0.
    pose proof SAt1 as (_ & _ & _ & _ & _ & _ & SC1 & _).
    pose proof (DS6u.ds6u_level _ _ _ _ SC1) as CLV. pose proof (DS6u.ds6u_strategy _ _ _ _ SC1) as CSG.
    pose proof (DS6u.ds6u_last_flush _ _ _ _ SC1) as CLF.
    cbn [ds_level ds_strategy ds_last_flush set_gzhead] in CLV, CSG, CLF. unfold Segs6u.s6u_segs in CLV, CSG, CLF.
    apply CellBridge.cell_ro_cells_C4 in CLV; [|lia|lia]. apply CellBridge.cell_ro_cells_C4 in CSG; [|lia|lia].
    apply CellBridge.cell_ro_cells_C4 in CLF; [|lia|lia].
    assert (CUR0 : ZdStmt2DU.zs_cursors m0 pv ni 0 outp oc).
    { destruct CUR as (C1 & C2 & C3 & C4). unfold ZdStmt2DU.zs_cursors. unfold dp_hide in PVS.
      assert (DC : forall o n, 0 <= o -> o + n <= 112 -> disjoint_from [(bv_unsigned sp + -64, bv_unsigned sp)] (pv + o) n).
      { intros o n Ho Hn. cbn [disjoint_from]. clear - PVS LOSP Ho Hn. split; [lia | exact I]. }
      split; [|split; [|split]].
      - exact (rw_cells_transport psegsUS _ m m0 _ _ C1 MU0 WM0 ltac:(simpl_sizes; apply DC; lia)).
      - exact (rw_cells_transport psegsUS _ m m0 _ _ C2 MU0 WM0 ltac:(simpl_sizes; apply DC; lia)).
      - exact (rw_cells_transport psegsUS _ m m0 _ _ C3 MU0 WM0 ltac:(simpl_sizes; apply DC; lia)).
      - exact (rw_cells_transport psegsUS _ m m0 _ _ C4 MU0 WM0 ltac:(simpl_sizes; apply DC; lia)). }
    assert (OBUF0 : rw_cells psegsUS m0 outp [CB (Z.to_nat oc) junk]).
    { eapply rw_cells_transport; [exact OBUF | exact MU0 | exact WM0 |].
      cbn [disjoint_from cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by lia.
      unfold dp_hide in *. clear - OBS LOSP OCR. split; [lia | exact I]. }
     
    eapply (dp_args _ m0 F fc ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 a3' a4' a5' a6 a7
              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 S pv level strategy (if level =? -1 then 6 else level)
              (ds_level ds2) (ds_strategy ds2) (ds_last_flush ds2)
              S0 SH S8 LVL STG eq_refl CLV LVR CSG ltac:(rewrite ESG; lia) CLF ltac:(rewrite ELF; lia) CT0).
    -  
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
      split; [exact (srep_def_tw_hz m0 L HA pv z _ _ S p gh (deqs_set_strm ds ds2 _ DQ) (R4_strm ds _ R4)
                       (ZdRdiStrmU.rdi_set_strm ds z _ RD) ((srep_at_set_strm_hz za zf hdr) m0 L HA pv z ds2 S p gh _ SAt1))|].
      split; [exact CUR0|]. split; [exists junk; apply dp_CB0_cons; exact OBUF0|].
      split; [lia|]. split; [constructor | exact (ZdHdrpU.HDRP_hpk _ _ ds eq_refl HDP)].
    -  
      intros NLR STR FL LFN a3'' a4'' a5''.
      rewrite ESG, ELV in FL. rewrite ELF in LFN.
      rewrite (dpm_flush _ ds _ level strategy _ CHK eq_refl NLR STR FL LFN).
      pose proof (pflush_true ds level strategy _ eq_refl NLR STR FL LFN) as PF.
      assert (GD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.dslp_deflate_bad (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) ds 0 oc Z_BLOCK = false).
      { unfold dp_hide in GUARD. destruct GUARD as [G|G]; [rewrite PF in G; discriminate | exact G]. }
      remember (DeflateGz.deflate_gm (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) ds (mkZCall [] oc z) Z_BLOCK)
        as DG eqn:EDG.
      destruct DG as [y1 zr1].
      

      assert (SNF : ds_strstart y1 = ds_block_start y1 -> ds_lookahead y1 = 0 -> (if level =? -1 then 6 else level) = 0 ->
                    ds_sym_next y1 = 0).
      { intros W1 W2 L0.
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdZbTopU.zblk0_ok (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) ds z [] oc R4 RD ZTI ZTO ZDT
                      (Forall_nil _) ltac:(change (ZIface.zlength (@nil Z)) with 0; clear; lia) OCR GD HDP NXL
                      (fun _ => TBYX _ t LA HA (ds_gzhead ds) TR)) as ZB.
        rewrite <- EDG in ZB. cbn [fst] in ZB.
        destruct ZB as [(Z1 & Z2 & Z3 & Z4) | [ZB | ZB]].
        - rewrite Z4. rewrite Z1, Z2 in W1. rewrite Z3 in W2.
          apply (gsn_okU_hz _ L HA pv z ds level strategy SR0 PD2 PCP STR); [| exact L0 | exact W1 | exact W2].
          apply orb_true_intro. destruct FL as [N|N]; [left | right]; apply negb_true_iff, Z.eqb_neq;
            [exact N | intros E; apply N; symmetry; exact E].
        - exact ZB.
        - exfalso. clear - W1 ZB. lia. }
      pose proof (ZDefKeepG.deflate_gm_facts _ _ _ _ _ _ (eq_sym EDG) CHK) as (BKE & _).
      pose proof BKE as BKE'. unfold DeflInvBk.bk in BKE'. injection BKE' as B1 B2 B3 B4 B5 B6 B7 B8.
      assert (DB1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks y1 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds).
      { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks. rewrite B1, B2, B3, B4, B5. reflexivity. }
      assert (EZR : zr1 = zret_of_cs (ds_strm y1) (zr_rc zr1)).
      { rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdDeqParamsU.deflate_gm_eq in EDG. injection EDG as E1 E2. rewrite E2, E1. reflexivity. }
      remember (zr_rc zr1) as e1 eqn:Ee1. subst zr1. clear Ee1.
      cbv beta iota. change (zr_rc (zret_of_cs (ds_strm y1) e1)) with e1.
      eapply evt_cut.
      { eapply (ZD_BLOCK L HA LA t m0 F fc (Z_to_bv 64 (addr! (AddrUS.f_deflateParams + 0x170))) (Z_to_bv 64 (bv_unsigned sp + -64))
                  gp tp t0 t1 t2 (Z_to_bv 64 S) (Z_to_bv 64 pv) (Z_to_bv 64 strategy) a3'' a4'' a5'' a6 a7
                  (Z_to_bv 64 AddrUS.d_configuration_table) (Z_to_bv 64 (2^64 - 1 - AddrUS.d_configuration_table))
                  (Z_to_bv 64 (if level =? -1 then 6 else level)) (Z_to_bv 64 strategy) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                  lo pv outp oc z ds junk).
        all: rewrite ?SPM.
        - exact (srep_def_tw_hz m0 L HA pv z ds ds2 S p gh DQ R4 RD SAt1).
        - exact GOK.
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
        -  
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
       
      assert (MUA : munch ((ZdStmt2DU.strm_ivls L pv ds ++ [(outp, outp + oc)]) ++ [(lo, bv_unsigned sp)]) m m2).
      { apply (munch_trans _ m m0 m2); [eapply munch_weaken; [exact FS | exact MU0] |].
        eapply munch_weaken; [| exact MU2]. apply app_lo_sub. lia. }
      pose proof (wmono_trans psegsUS m m0 m2 WM0 WM2) as WMA.
      assert (DW1 : disjoint_from ((ZdStmt2DU.strm_ivls L pv ds ++ [(outp, outp + oc)]) ++ [(lo, bv_unsigned sp + -64)])
                      (bv_unsigned sp + -64) 64).
      { rewrite ER0, ER. cbn [app disjoint_from]. unfold dp_hide in *. unfold ZdStmtDU.ZSTRM_SIZE.
        clear - PVS K1 K2 K3 K4 K5 OBS LOSP SPR. repeat split; lia. }
      pose proof (rw_cells_transport psegsUS _ m0 m2 _ _ FR0 MU2 WM2 ltac:(simpl_sizes; exact DW1)) as FR2.
      assert (DT : disjoint_from ((ZdStmt2DU.strm_ivls L pv ds ++ [(outp, outp + oc)]) ++ [(lo, bv_unsigned sp + -64)])
                     AddrUS.d_configuration_table 160).
      { rewrite ER0. unfold ZdStmt2DU.strm_ivls. rewrite <- !app_assoc. cbn [app disjoint_from].
        split; [unfold ZdStmtDU.ZSTRM_SIZE; unfold dp_hide in PVI; clear - PVI; lia|].
        apply disjoint_out_img; [exact ((blk_ivls_out_hz hdr) L ds2 S p BLK) | lia | lia |].
        cbn [disjoint_from]. unfold dp_hide in OBI. clear - OBI ATL AL. repeat split; lia. }
      pose proof (ro_cells_transport psegsUS _ m0 m2 _ _ CT0 MU2 ltac:(simpl_sizes; exact DT)) as CT2.
       
      destruct SR2 as (y2 & DQ2 & (S2 & p2 & gh2 & SAt2) & R42x & R42y & R42z & RD2).
      pose proof (conj R42x (conj R42y R42z)) as R42. clear R42x R42y R42z.
      assert (ES2 : S2 = S).
      { pose proof SAt2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (G2 & _) & _).
        pose proof BLK as (G1 & _).
        assert (EB2 : ds_self_blk y2 = ds_self_blk y1) by OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdTwinU.deq_eq DQ2.
        assert (EB0 : ds_self_blk ds2 = ds_self_blk ds) by OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdTwinU.deq_eq DQ.
        rewrite EB2, B1, <- EB0 in G2. exact (grant_same _ _ _ _ _ _ _ G2 G1). }
      subst S2.
      pose proof (srep_twin16_hz m2 L HA pv _ y2 S p2 gh2 SAt2) as SAtY2.
      pose proof (shape0_hz m2 L HA pv _ y1 y2 S p2 gh2 DQ2 SAt2) as SH1.
      pose proof (deqs_twin16 y1 y2 DQ2 (proj1 (proj2 (proj2 SH1)))) as DQY2.
      pose proof SAt2 as (_ & _ & _ & _ & _ & _ & SC2 & _ & _ & RG2 & DZ2 & _ & _ & _ & _ & _ & BLK2 & _ & _ & DIv2).
      pose proof DIv2 as (_ & LVR2 & _ & _ & _ & _ & STR2 & LAR2 & _).
      pose proof RG2 as (_ & _ & _ & _ & SSR2 & _).
      assert (SA3 : ZdStmt2DU.stk_apart L pv y2 lo sp).
      { unfold ZdStmt2DU.stk_apart, ZdStmt2DU.strm_ivls in *. rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdTwinU.DEQs_def_blks _ _ DQ2), DB1. exact SA. }
      pose proof ((stk_apart_ranges_hz hdr HDR0) L pv y2 S p2 lo sp BLK2 SA3) as (_ & _ & _ & PS2 & HS2 & _).
      assert (DBY : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks (twin16 y2) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds).
      { change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks (twin16 y2)) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks y2). rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdTwinU.DEQs_def_blks _ _ DQ2). exact DB1. }
      pose proof SAtY2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & DZY & _ & _ & _ & _ & _ & BLKY & _).
      pose proof DZY as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EPLY & EHLY & _).
      dp_hide_disj.
       
      pose proof (DS6u.ds6u_block_start _ _ _ _ SC2) as CBS. pose proof (DS6u.ds6u_strstart _ _ _ _ SC2) as CSS.
      pose proof (DS6u.ds6u_lookahead _ _ _ _ SC2) as CLA. pose proof (DS6u.ds6u_level _ _ _ _ SC2) as CLV2.
      cbn [ds_block_start ds_strstart ds_lookahead ds_level set_gzhead] in CBS, CSS, CLA, CLV2.
      unfold Segs6u.s6u_segs in CBS, CSS, CLA, CLV2.
      apply CellBridge.cell_ro_cells_C8 in CBS; [|lia|lia]. apply CellBridge.cell_ro_cells_C4 in CSS; [|lia|lia].
      apply CellBridge.cell_ro_cells_C4 in CLA; [|lia|lia]. apply CellBridge.cell_ro_cells_C4 in CLV2; [|lia|lia].
      pose proof CUR2 as (_ & CAI & _). apply proj1 in CAI.
      assert (EBS : ds_block_start y2 = ds_block_start y1) by OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdTwinU.deq_eq DQ2.
      assert (ESS : ds_strstart y2 = ds_strstart y1) by OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdTwinU.deq_eq DQ2.
      assert (ELA : ds_lookahead y2 = ds_lookahead y1) by OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdTwinU.deq_eq DQ2.
      assert (EMT2 : ds_matches y2 = ds_matches y1) by OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdTwinU.deq_eq DQ2.
      pose proof DQ2 as (_ & _ & _ & BSS1 & LA1 & _).
      pose proof R42 as (_ & (_ & MTR1 & _ & BSL1 & _) & _).    
      pose proof (BS_ROOM m2 L HA pv _ y1 (srep_def_tw_hz m2 L HA pv _ y1 y2 S p2 gh2 DQ2 R42 RD2 SAt2)) as ROOM.
      

      assert (PBS : -2^63 <= ds_block_start y2 < 2^63)
        by first [ (clear - EBS ESS ELA BSS1 LA1 BSL1 STR2 LAR2 ROOM; lia) | (rewrite EBS, ESS in *; lia) ].
      assert (PSS : 0 <= ds_strstart y2 < 2^32) by first [ (clear - EBS ESS ELA BSS1 LA1 BSL1 STR2 LAR2 ROOM; lia) | lia ].
      assert (PLA : 0 <= ds_lookahead y2 < 2^32) by first [ (clear - EBS ESS ELA BSS1 LA1 BSL1 STR2 LAR2 ROOM; lia) | lia ].
      assert (PBSS : ds_block_start y2 <= ds_strstart y2) by first [ (clear - EBS ESS BSS1; lia) | (rewrite EBS, ESS; lia) ].
      assert (PSUM : ds_strstart y2 - ds_block_start y2 + ds_lookahead y2 < 2^63)
        by first [ (clear - EBS ESS ELA BSS1 LA1 BSL1 STR2 LAR2 ROOM; lia) | (rewrite EBS, ESS, ELA; lia) ].
      eapply (dp_post _ m2 F fc' (Z_to_bv 64 (addr! (AddrUS.f_deflateParams + 0x170))) (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp
                u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 (Z_to_bv 64 AddrUS.d_configuration_table)
                (Z_to_bv 64 (2^64 - 1 - AddrUS.d_configuration_table)) s6 s7 s8 s9 s10 s11 u3 u4 u5 u6
                S pv (if level =? -1 then 6 else level) strategy e1 0 (ds_block_start y2) (ds_strstart y2) (ds_lookahead y2)
                (ds_level y2)
                PV0 PVH PV8 S0 SH S8 RCR NLR STG CAI ltac:(clear - PV0; lia) CBS PBS CSS PSS CLA PLA PBSS PSUM CLV2 LVR2).
      +  
        intros E2' a3x. subst e1.
        replace (-2 =? Z_STREAM_ERROR) with true by reflexivity. cbv beta iota.
        eapply evt_mono; [eapply dp_ret; [exact ST2 | exact LOSP64 | exact FR2] |].
        intros ms' (E & ST').
        unfold ZdStmt2DU.zd_ret. do 16 eexists.
        split; [exact E|]. split; [exact FRM2|]. split; [cbn; lia|].
        split; [exact MUA|]. split; [exact WMA|]. split; [exact MI2|]. split; [exact ST'|].
        exact (conj (srep_def_tw_hz m2 L HA pv _ y1 y2 S p2 gh2 DQ2 R42 RD2 SAt2) (conj CUR2 (conj OBUF2 (conj OLE2 (conj OBY2 HDP1))))).
      +  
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
        exact (conj (srep_def_tw_hz m2 L HA pv _ y1 y2 S p2 gh2 DQ2 R42 RD2 SAt2) (conj CUR2 (conj OBUF2 (conj OLE2 (conj OBY2 HDP1))))).
      +  
        intros N2 A0 SZ0 NL a3x a4x a5x.
        assert (SZ : ds_strstart y1 - ds_block_start y1 + ds_lookahead y1 = 0) by (rewrite <- EBS, <- ESS, <- ELA; exact SZ0).
        assert (CCy : ds_strstart y1 = ds_block_start y1 /\ ds_lookahead y1 = 0) by (clear - SZ BSS1 LA1; lia).
        replace (e1 =? Z_STREAM_ERROR) with false by (symmetry; apply Z.eqb_neq; exact N2).
        replace (negb (cs_avail_in (ds_strm y1) =? 0) || negb (ds_strstart y1 - ds_block_start y1 + ds_lookahead y1 =? 0))
          with false by (rewrite AI0, SZ; reflexivity).
        cbv beta iota.
        change (Z_to_bv 64 (ds_level y2)) with (Z_to_bv 64 (ds_level (twin16 y2))).
        eapply evt_mono.
        { eapply (dp_sw_srep_hz L HA m2) with (Y := twin16 y2);
            [exact SAtY2 | exact MI2 | exact ST2 | exact LOSP64 | exact FR2 | exact SS
            | rewrite twin16_len; exact PS2 | exact HS2 | exact CT2 | exact NLR | exact NL
            | change (ds_matches (twin16 y2)) with (ds_matches y2); rewrite EMT2; exact MTR1
            | exact (head16 _ _ DQY2) | intros i _; exact (twin16_range y2 i)]. }
        intros ms' H.
        eapply ok_to_ret; [exact H | exact MUA | exact WMA | intros x Hx; exact Hx | | exact FRM2 |].
        { apply (dpW_sub_hz L pv ds (twin16 y2) S p2 lo sp outp oc BLKY DBY EHLY EPLY). }
        intros m' MU' WM' SAt'.
        split; [exact (srep_def_sw_hz RDI_PSW m' L HA pv _ y1 (twin16 y2) S p2 gh2 _ strategy DQY2 SH1 R42 NLR STR RD2
                        (fun _ => conj (proj1 CCy) (conj (proj2 CCy) (SNF (proj1 CCy) (proj2 CCy)))) SAt')|].
        destruct OBUF2 as (jk & OB2).
        match type of OB2 with rw_cells _ _ _ ?cs => assert (SZ2 : Z.of_nat (cells_size cs) = oc) end.
        { cbn [cells_size csize]. rewrite Nat.add_0_r, Nat2Z.inj_add, Z2Nat.id by lia. unfold Prelim.zlength in *. lia. }
        destruct (sw_bufs_hz L HA m2 m' pv _ (twin16 y2) S p2 gh2 ds outp oc _ _ _ ni SAtY2 MU' WM' DBY
                    (fun a Ha => proj2 (OBA a ltac:(lia))) SZ2 CUR2 OB2) as (CUR' & OB').
        split; [exact CUR'|]. split; [exists jk; exact OB'|]. split; [exact OLE2|]. split; [exact OBY2|].
        apply (ZdHdrpU.HDRP_hpk _ _ y1); [apply ZdHdrpU.hp_params_switch | exact HDP1].
      +  
        intros N2 A0 SZ0 EL a3x a4x a5x.
        assert (SZ : ds_strstart y1 - ds_block_start y1 + ds_lookahead y1 = 0) by (rewrite <- EBS, <- ESS, <- ELA; exact SZ0).
        assert (CCy : ds_strstart y1 = ds_block_start y1 /\ ds_lookahead y1 = 0) by (clear - SZ BSS1 LA1; lia).
        replace (e1 =? Z_STREAM_ERROR) with false by (symmetry; apply Z.eqb_neq; exact N2).
        replace (negb (cs_avail_in (ds_strm y1) =? 0) || negb (ds_strstart y1 - ds_block_start y1 + ds_lookahead y1 =? 0))
          with false by (rewrite AI0, SZ; reflexivity).
        cbv beta iota.
        eapply evt_mono.
        { eapply dp_same_sw_hz; [exact SAtY2 | exact MI2 | exact ST2 | exact LOSP64 | exact FR2 | exact SS | exact EL]. }
        intros ms' H.
        eapply ok_to_ret; [exact H | exact MUA | exact WMA | intros x Hx; exact Hx | | exact FRM2 |].
        { apply (dpW_sub_hz L pv ds (twin16 y2) S p2 lo sp outp oc BLKY DBY EHLY EPLY). }
        intros m' MU' WM' SAt'.
        split; [exact (srep_def_sw_hz RDI_PSW m' L HA pv _ y1 (twin16 y2) S p2 gh2 _ strategy DQY2 SH1 R42 NLR STR RD2
                        (fun _ => conj (proj1 CCy) (conj (proj2 CCy) (SNF (proj1 CCy) (proj2 CCy)))) SAt')|].
        destruct OBUF2 as (jk & OB2).
        match type of OB2 with rw_cells _ _ _ ?cs => assert (SZ2 : Z.of_nat (cells_size cs) = oc) end.
        { cbn [cells_size csize]. rewrite Nat.add_0_r, Nat2Z.inj_add, Z2Nat.id by lia. unfold Prelim.zlength in *. lia. }
        destruct (sw_bufs_hz L HA m2 m' pv _ (twin16 y2) S p2 gh2 ds outp oc _ _ _ ni SAtY2 MU' WM' DBY
                    (fun a Ha => proj2 (OBA a ltac:(lia))) SZ2 CUR2 OB2) as (CUR' & OB').
        split; [exact CUR'|]. split; [exists jk; exact OB'|]. split; [exact OLE2|]. split; [exact OBY2|].
        apply (ZdHdrpU.HDRP_hpk _ _ y1); [apply ZdHdrpU.hp_params_switch | exact HDP1].
    -  
      intros NLR STR NF a3'' a4'' a5''.
      rewrite ESG, ELV, ELF in NF.
      rewrite (dpm_noflush _ ds _ level strategy _ CHK eq_refl NLR STR NF). cbv beta iota.
      pose proof ((srep_at_set_strm_hz za zf hdr) m0 L HA pv z (twin16 ds2) S p gh (cstrm_of_call (mkZCall [] oc z)) SAtY1) as SAtC.
      pose proof (deqs_set_strm ds (twin16 ds2) (cstrm_of_call (mkZCall [] oc z)) DQY) as DQC.
      pose proof (shape0_hz m0 L HA pv z _ _ S p gh DQC SAtC) as SHC.
      change (Z_to_bv 64 (ds_level ds2)) with (Z_to_bv 64 (ds_level (set_strm (twin16 ds2) (cstrm_of_call (mkZCall [] oc z))))).
      eapply evt_mono.
      { eapply (dp_sw110_hz L HA m0) with (Y := set_strm (twin16 ds2) (cstrm_of_call (mkZCall [] oc z)));
          [exact SAtC | exact MI0 | exact ST0 | exact LOSP64 | exact FR0 | exact SS
          | first [exact PS0 | rewrite twin16_len; exact PS0] | exact HS0 | exact CT0 | exact NLR
          | change (ds_matches (set_strm (twin16 ds2) (cstrm_of_call (mkZCall [] oc z)))) with (ds_matches ds2);
            rewrite EMT; exact MTR0
          | exact (head16 _ _ DQC) | intros i _; exact (twin16_range ds2 i)]. }
      intros ms' H.
      eapply ok_to_ret; [exact H | exact MU0 | exact WM0 | exact FS | | exact FRM |].
      { apply (dpW_sub_hz L pv ds _ S p lo sp outp oc); [exact BLK | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdTwinU.DEQs_def_blks _ _ DQ) | exact EHL
                                                     | first [exact EPL | rewrite twin16_len; exact EPL]]. }
      intros m' MU' WM' SAt'.
      cbn [zr_strm zr_output zret_of_cs]. rewrite zs_call_oc.
      replace (cs_output (cstrm_of_call (mkZCall [] oc z))) with (@nil Z) by reflexivity.
      change (Prelim.zlength (@nil Z)) with 0. rewrite ?Z.add_0_r, ?Z.sub_0_r.
      split; [exact (srep_def_sw_hz RDI_PSW m' L HA pv z _ _ S p gh _ strategy DQC SHC (R4_strm ds _ R4) NLR STR
                       (ZdRdiStrmU.rdi_set_strm ds z _ RD) (fun CH => let W := d2_window ds level strategy PD2 NLR STR NF CH in
                                  conj (proj1 W) (conj (proj2 W) (fun L0 => gsn_okU_hz _ L HA pv z ds level strategy SR0 PD2 PCP STR CH L0
                                                                          (proj1 W) (proj2 W)))) SAt')|].
      destruct (sw_bufs_hz L HA m0 m' pv z _ S p gh ds outp oc outp oc [CB (Z.to_nat oc) junk] ni SAtC MU' WM'
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdTwinU.DEQs_def_blks _ _ DQ) (fun a Ha => proj2 (OBA a ltac:(lia)))
                  ltac:(cbn [cells_size csize]; rewrite Nat.add_0_r; apply Z2Nat.id; lia) CUR0 OBUF0) as (CUR' & OB').
      split; [exact CUR'|]. split; [exists junk; apply dp_CB0_cons; exact OB'|].
      split; [lia|]. split; [constructor|].
      apply (ZdHdrpU.HDRP_hpk _ _ ds); [rewrite ZdHdrpU.hp_params_switch; reflexivity | exact HDP].
  Qed.
End Params.

End ParamsHz.



Lemma zc_za_nz : bv_unsigned (Z_to_bv 64 AddrUS.f_zcalloc) <> 0.
Proof. vm_compute; discriminate. Qed.
Lemma zc_zf_nz : bv_unsigned (Z_to_bv 64 AddrUS.f_zcfree) <> 0.
Proof. vm_compute; discriminate. Qed.
 
Definition deflateParams_stmtU_ok_zc_ni :=
  @deflateParams_stmtU_ni_ok_hz AddrUS.f_zcalloc AddrUS.f_zcfree 0 zc_za_nz zc_zf_nz (Z.le_refl 0).
