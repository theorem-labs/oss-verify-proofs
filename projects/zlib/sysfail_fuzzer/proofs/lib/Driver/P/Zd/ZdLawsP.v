(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState TreeModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg ZRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require DSLayout MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require DS6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZRepLawsP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require Import ZdRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdTwinU.   
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

 
 

Lemma sgrant_in : forall L ob ptr n x ids, sgrant_at L ob ptr n -> (forall b, ob = Some b -> In b ids) ->
  ptr <= x < ptr + n -> LibRepP.fp_blks L ids x.
Proof. intros L ob ptr n x ids (b & E & G) Hin Hx. exact (ZRepLawsP.grant_in L b ptr n x ids G (Hin b E) Hx). Qed.

 
Lemma in_def_self : forall ds, In (ds_self_blk ds) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds).
Proof. intros ds. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks. left. reflexivity. Qed.
Lemma in_def_win : forall ds b, ds_window_blk ds = Some b -> In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds).
Proof. intros ds b E. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks. rewrite E. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.oblk app]. right. left. reflexivity. Qed.
Lemma in_def_prev : forall ds b, ds_prev_blk ds = Some b -> In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds).
Proof.
  intros ds b E. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks. rewrite E. right. apply in_or_app. right. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.oblk app]. left. reflexivity.
Qed.
Lemma in_def_head : forall ds b, ds_head_blk ds = Some b -> In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds).
Proof.
  intros ds b E. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks. rewrite E. right. apply in_or_app. right. apply in_or_app. right.
  cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.oblk app]. left. reflexivity.
Qed.
Lemma in_def_pend : forall ds b, ds_pending_buf_blk ds = Some b -> In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds).
Proof.
  intros ds b E. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks. rewrite E. right. apply in_or_app. right. apply in_or_app. right. apply in_or_app. right.
  cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.oblk app]. left. reflexivity.
Qed.

 
 



Lemma wr_at_strm_cur : forall (m m' : mem) pv ni ai no ao, wr_at psegsS m pv 112 ->
  (forall x, pv <= x < pv + 112 -> ~ ZRepLawsP.cur_ivlP pv x -> m' (wa x) = m (wa x)) ->
  ZRepLawsP.zs_curwP m' pv ni ai no ao -> wr_at psegsS m' pv 112.
Proof.
  intros m m' pv ni ai no ao (H0 & H1 & H) AG (C1 & C2 & C3 & C4).
  destruct C1 as [_ (_ & _ & W1)]. destruct C2 as [_ (_ & _ & W2)].
  destruct C3 as [_ (_ & _ & W3)]. destruct C4 as [_ (_ & _ & W4)].
  cbn [cells_size csize Nat.add] in W1, W2, W3, W4.
  split; [exact H0|]. split; [exact H1|]. intros i Hi.
  assert (KEEP : ~ ZRepLawsP.cur_ivlP pv (pv + i) -> wview psegsS m' (wa (pv + i)) <> None).
  { intros Hc. pose proof (H i Hi) as W. unfold wview in *. rewrite (AG (pv + i)) by first [exact Hc | clear - Hi; lia]. exact W. }
  destruct (Z_lt_le_dec i 8) as [L1|L1].
  { specialize (W1 i ltac:(lia)). replace (pv + 0 + i) with (pv + i) in W1 by lia. exact W1. }
  destruct (Z_lt_le_dec i 12) as [L2|L2].
  { specialize (W2 (i - 8) ltac:(lia)). replace (pv + 8 + (i - 8)) with (pv + i) in W2 by lia. exact W2. }
  destruct (Z_lt_le_dec i 24) as [L3|L3]; [apply KEEP; unfold ZRepLawsP.cur_ivlP; clear - L2 L3; lia|].
  destruct (Z_lt_le_dec i 32) as [L4|L4].
  { specialize (W3 (i - 24) ltac:(lia)). replace (pv + 24 + (i - 24)) with (pv + i) in W3 by lia. exact W3. }
  destruct (Z_lt_le_dec i 36) as [L5|L5].
  { specialize (W4 (i - 32) ltac:(lia)). replace (pv + 32 + (i - 32)) with (pv + i) in W4 by lia. exact W4. }
  apply KEEP. unfold ZRepLawsP.cur_ivlP. clear - L5. lia.
Qed.

 
Lemma srep_at_frame_gen : forall (m m' : mem) L HA pv z ds S p gh,
  srep_at m L HA pv z ds S p gh ->
  (forall a, LibRepP.fp_blks L (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) a -> m' (wa a) = m (wa a)) ->
  zsrep m' pv S z ->
  wr_at psegsS m' pv 112 ->    
  srep_at m' L HA pv z ds S p gh.
Proof.
  intros m m' L HA pv z ds S p gh SAt AG ZSm WZm.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof BLK as (GS & GW & GP & GH & GB & _).
  assert (AGT : forall x, S <= x < S + DS6p.ds6p_SIZE -> m' (wa x) = m (wa x)).
  { intros x Hx. apply AG. apply (ZRepLawsP.grant_in L (ds_self_blk ds) S DS6p.ds6p_SIZE x); [exact GS| |exact Hx].
    apply in_def_self. }
  assert (AGA : forall ob ptr n, sgrant_at L ob ptr n -> (forall b, ob = Some b -> In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds)) ->
                forall x, ptr <= x < ptr + n -> m' (wa x) = m (wa x)).
  { intros ob ptr n G Hin x Hx. apply AG. exact (sgrant_in L ob ptr n x _ G Hin Hx). }
  assert (IW : forall b, ds_window_blk ds = Some b -> In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds))
    by (intros b E; exact (in_def_win ds b E)).
  assert (IP : forall b, ds_prev_blk ds = Some b -> In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds))
    by (intros b E; exact (in_def_prev ds b E)).
  assert (IH : forall b, ds_head_blk ds = Some b -> In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds))
    by (intros b E; exact (in_def_head ds b E)).
  assert (IB : forall b, ds_pending_buf_blk ds = Some b -> In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds))
    by (intros b E; exact (in_def_pend ds b E)).
  pose proof WRb as (WS & WW & WP & WH & WB & WZ).
  pose proof WS as (WS0 & WS1 & _). pose proof WW as (WW0 & WW1 & _). pose proof WP as (WP0 & WP1 & _).
  pose proof WH as (WH0 & WH1 & _). pose proof WB as (WB0 & WB1 & _).
  unfold srep_at, srep_at_hz. repeat match goal with |- _ /\ _ => split end.
  - exact ZSm.
  - exact PSTRM.
  - exact S0.
  - exact S8.
  - exact SH.
  - exact GZ.
  - unfold DS6p.ds6p_scalars in *.
    apply (ZRepLawsP.fields_agree_in m m' S _ _ DS6p.ds6p_SIZE SC);
      [exact DS6p.ds6p_layout_within | exact AGT | lia | unfold DS6p.ds6p_SIZE in *; lia].
  - unfold DS6p.ds6p_arrays, DSLayout.dsl_arrays in *.
    destruct AR as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9).
    repeat split; (eapply ZRepLawsP.cells_agree_in; [eassumption | exact AGT | lia | unfold DS6p.ds6p_SIZE in *; lia | lia | lia
                                          | right; cbn; unfold DS6p.ds6p_SIZE in *; lia]).
  - exact TL.
  - exact RG.
  - exact DZ.
  - exact DB8.
  - unfold DS6p.ds6p_windowA in *.
    eapply ZRepLawsP.cells_agree_in; [exact WA | exact (AGA _ _ _ GW IW) | lia | lia | lia | lia |].
    destruct (Z_le_gt_dec (arr_len (ds_window ds)) 0); [left; lia| right; lia].
  - unfold DS6p.ds6p_prevA in *.
    eapply ZRepLawsP.cells_agree_in; [exact PA | exact (AGA _ _ _ GP IP) | lia | lia | lia | lia |].
    destruct (Z_le_gt_dec (arr_len (ds_prev ds)) 0); [left; lia| right; cbn; lia].
  - unfold DS6p.ds6p_headA in *.
    eapply ZRepLawsP.cells_agree_in; [exact HD | exact (AGA _ _ _ GH IH) | lia | lia | lia | lia |].
    destruct (Z_le_gt_dec (arr_len (ds_head ds)) 0); [left; lia| right; cbn; lia].
  - unfold DS6p.ds6p_pendA in *.
    eapply ZRepLawsP.cells_agree_in; [exact PB | exact (AGA _ _ _ GB IB) | lia | lia | lia | lia |].
    destruct (Z_le_gt_dec (arr_len (ds_pending_buf ds)) 0); [left; lia| right; lia].
  - exact BLK.
  - unfold dsk_wr. repeat match goal with |- _ /\ _ => split end.
    + eapply ZRepLawsP.wr_at_agree; [exact WS | exact AGT].
    + eapply ZRepLawsP.wr_at_agree; [exact WW | exact (AGA _ _ _ GW IW)].
    + eapply ZRepLawsP.wr_at_agree; [exact WP | exact (AGA _ _ _ GP IP)].
    + eapply ZRepLawsP.wr_at_agree; [exact WH | exact (AGA _ _ _ GH IH)].
    + eapply ZRepLawsP.wr_at_agree; [exact WB | exact (AGA _ _ _ GB IB)].
    + rewrite PSTRM. exact WZm.
  - exact APt.
  - exact DIv.
Qed.

Theorem srep_def0_frame_ok : forall (m m' : mem) L HA pv z ds,
  srep_def0 m L HA pv z ds ->
  (forall a, LibRepP.fp_strm pv a \/ LibRepP.fp_blks L (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) a -> m' (wa a) = m (wa a)) ->
  srep_def0 m' L HA pv z ds.
Proof.
  intros m m' L HA pv z ds (S & p & gh & SAt) AG. exists S, p, gh.
  pose proof SAt as SA0. destruct SA0 as (_ & PSTRM & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & WZ) & _).
  apply (srep_at_frame_gen m m' L HA pv z ds S p gh SAt); [intros a Ha; apply AG; right; exact Ha| |].
  - destruct SAt as (ZS & _). apply (ZRepLawsP.zsrep_agree m m' pv S z ZS). intros x Hx. apply AG. left.
    unfold LibRepP.fp_strm, DslZlib.SIZEOF_z_stream. cbn. lia.
  - rewrite PSTRM in WZ. eapply ZRepLawsP.wr_at_agree; [exact WZ|]. intros x Hx. apply AG. left.
    unfold LibRepP.fp_strm, DslZlib.SIZEOF_z_stream. cbn. lia.
Qed.

Theorem srep_def0_cur_ok : forall (m : mem) L HA pv z ds,
  srep_def0 m L HA pv z ds -> exists ni ai no ao : word, ZRepLawsP.zs_curwP m pv ni ai no ao.
Proof.
  intros m L HA pv z ds (S & p & gh & ZS & _). unfold zsrep, zsrep_hz in ZS.
  destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & (ni & ai & no & ao & rs & D1 & D2 & D3 & D4 & D5) & _).
  exists ni, ai, no, ao. exact (conj D1 (conj D2 (conj D3 D4))).
Qed.

Theorem srep_def0_cur_frame_ok : forall (m m' : mem) L HA pv z ds,
  srep_def0 m L HA pv z ds ->
  (forall a, (LibRepP.fp_strm pv a /\ ~ ZRepLawsP.cur_ivlP pv a) \/ LibRepP.fp_blks L (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) a ->
             m' (wa a) = m (wa a)) ->
  (exists ni ai no ao : word, ZRepLawsP.zs_curwP m' pv ni ai no ao) ->
  srep_def0 m' L HA pv z ds.
Proof.
  intros m m' L HA pv z ds (S & p & gh & SAt) AG (ni & ai & no & ao & CUR). exists S, p, gh.
  pose proof SAt as SA0. destruct SA0 as (_ & PSTRM & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & WZ) & _).
  apply (srep_at_frame_gen m m' L HA pv z ds S p gh SAt); [intros a Ha; apply AG; right; exact Ha| |].
  - destruct SAt as (ZS & _). apply (ZRepLawsP.zsrep_cur m m' pv S z ni ai no ao ZS); [|exact CUR].
    intros x Hx Hc. apply AG. left. split; [|exact Hc]. unfold LibRepP.fp_strm, DslZlib.SIZEOF_z_stream. cbn. lia.
  - rewrite PSTRM in WZ. apply (wr_at_strm_cur m m' pv ni ai no ao WZ); [| exact CUR].
    intros x Hx Hc. apply AG. left. split; [|exact Hc]. unfold LibRepP.fp_strm, DslZlib.SIZEOF_z_stream. cbn. lia.
Qed.

 
 

Theorem srep_def0_map_ok : forall (m : mem) L L' HA pv z ds,
  srep_def0 m L HA pv z ds -> (forall b, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) -> L' b = L b) -> srep_def0 m L' HA pv z ds.
Proof.
  intros m L L' HA pv z ds (S & p & gh & SAt) EQ. exists S, p, gh.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  destruct BLK as ((blk & LB & E1 & R1) & (bw & EW & GW) & (bp & EP & GP) & (bh & EH & GH) & (bb & EB & GB) & BO).
  assert (MV : forall b ptr n, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) -> grant_at L b ptr n -> grant_at L' b ptr n).
  { intros b ptr n Hin (blk' & LB' & E' & R'). exists blk'. rewrite (EQ b Hin). exact (conj LB' (conj E' R')). }
  unfold srep_at, srep_at_hz. repeat match goal with |- _ /\ _ => split end; try assumption.
  unfold dsk_blocks, dsk_blocks_hz. repeat match goal with |- _ /\ _ => split end.
  - apply MV; [apply in_def_self|]. exists blk. exact (conj LB (conj E1 R1)).
  - exists bw. split; [exact EW|]. apply MV; [exact (in_def_win ds bw EW)| exact GW].
  - exists bp. split; [exact EP|]. apply MV; [exact (in_def_prev ds bp EP)| exact GP].
  - exists bh. split; [exact EH|]. apply MV; [exact (in_def_head ds bh EH)| exact GH].
  - exists bb. split; [exact EB|]. apply MV; [exact (in_def_pend ds bb EB)| exact GB].
  -   intros b blk' Hin Lb. rewrite (EQ b Hin) in Lb. exact (BO b blk' Hin Lb).
Qed.

 
 

 
Theorem srep_def_frame_ok : forall (m m' : mem) L HA pv z ds,
  srep_def m L HA pv z ds ->
  (forall a, LibRepP.fp_strm pv a \/ LibRepP.fp_blks L (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) a -> m' (wa a) = m (wa a)) ->
  srep_def m' L HA pv z ds.
Proof.
  intros m m' L HA pv z ds (ds2 & DQ & S0 & R4) AG. exists ds2. split; [exact DQ|]. split; [|exact R4].
  apply (srep_def0_frame_ok m m' L HA pv z ds2 S0). rewrite (ZdTwinU.DEQs_def_blks _ _ DQ). exact AG.
Qed.

Theorem srep_def_cur_ok : forall (m : mem) L HA pv z ds,
  srep_def m L HA pv z ds -> exists ni ai no ao : word, ZRepLawsP.zs_curwP m pv ni ai no ao.
Proof. intros m L HA pv z ds (ds2 & _ & S0 & _). exact (srep_def0_cur_ok m L HA pv z ds2 S0). Qed.

Theorem srep_def_cur_frame_ok : forall (m m' : mem) L HA pv z ds,
  srep_def m L HA pv z ds ->
  (forall a, (LibRepP.fp_strm pv a /\ ~ ZRepLawsP.cur_ivlP pv a) \/ LibRepP.fp_blks L (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) a ->
             m' (wa a) = m (wa a)) ->
  (exists ni ai no ao : word, ZRepLawsP.zs_curwP m' pv ni ai no ao) ->
  srep_def m' L HA pv z ds.
Proof.
  intros m m' L HA pv z ds (ds2 & DQ & S0 & R4) AG CUR. exists ds2. split; [exact DQ|]. split; [|exact R4].
  apply (srep_def0_cur_frame_ok m m' L HA pv z ds2 S0); [| exact CUR]. rewrite (ZdTwinU.DEQs_def_blks _ _ DQ). exact AG.
Qed.

 
Theorem srep_def_map_ok : forall (m : mem) L L' HA pv z ds,
  srep_def m L HA pv z ds -> (forall b, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) -> L' b = L b) -> srep_def m L' HA pv z ds.
Proof.
  intros m L L' HA pv z ds (ds2 & DQ & S0 & R4) EQ. exists ds2. split; [exact DQ|]. split; [|exact R4].
  apply (srep_def0_map_ok m L L' HA pv z ds2 S0). rewrite (ZdTwinU.DEQs_def_blks _ _ DQ). exact EQ.
Qed.

 
 

 
Theorem srep_def0_p13_ok : forall (m : mem) L HA pv z ds, srep_def0 m L HA pv z ds ->
    exists S, 0 < S /\ S mod 8 = 0 /\ S + 2^13 <= 2^64
      /\ ro_cells DPSImg.psegsS m (pv + AddrPS.o_z_stream__state) [C8 (Z_to_bv 64 S)]
      /\ ro_cells DPSImg.psegsS m (S + AddrPS.o_deflate_state__strstart) [C4 (Z_to_bv 64 (ds_strstart ds))]
      /\ ro_cells DPSImg.psegsS m (S + AddrPS.o_deflate_state__lookahead) [C4 (Z_to_bv 64 (ds_lookahead ds))]
      /\ ro_cells DPSImg.psegsS m (S + AddrPS.o_deflate_state__high_water) [C8 (Z_to_bv 64 (ds_high_water ds))]
      /\ 0 <= ds_strstart ds < 2^32 /\ 0 <= ds_lookahead ds < 2^32 /\ 0 <= ds_high_water ds < 2^64.
Proof.
  intros m L HA pv z ds (S & p & gh & SAt).
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof DIv as (_ & _ & _ & _ & _ & _ & ST0 & LA0 & SLW & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HW).
  pose proof DZ as (WB & _ & WS & _ & _ & _ & _ & _ & WSZ & _).
  unfold dsk_ranges in RG.
  pose proof (DS6p.ds6p_strstart _ _ _ _ SC) as CS. pose proof (DS6p.ds6p_lookahead _ _ _ _ SC) as CL.
  pose proof (DSLayout.dsl_high_water _ _ _ _ _ _ _ _ SC) as CH.
  cbn [ds_strstart ds_lookahead ds_high_water set_gzhead] in CS, CL, CH.
  assert (W15 : 2 ^ ds_w_bits ds <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia).
  exists S. split; [lia|]. split; [exact S8|]. split; [exact SH|].
  split; [exact (proj1 (proj1 ZS))|].
  split; [apply (CellBridge.cell_ro_cells_C4 psegsS m _ _ CS); lia|].
  split; [apply (CellBridge.cell_ro_cells_C4 psegsS m _ _ CL); lia|].
  split; [apply (CellBridge.cell_ro_cells_C8 psegsS m _ _ CH); lia|].
  lia.
Qed.

Theorem srep_def_p13_ok : forall (m : mem) L HA pv z ds, srep_def m L HA pv z ds ->
    exists S, 0 < S /\ S mod 8 = 0 /\ S + 2^13 <= 2^64
      /\ ro_cells DPSImg.psegsS m (pv + AddrPS.o_z_stream__state) [C8 (Z_to_bv 64 S)]
      /\ ro_cells DPSImg.psegsS m (S + AddrPS.o_deflate_state__strstart) [C4 (Z_to_bv 64 (ds_strstart ds))]
      /\ ro_cells DPSImg.psegsS m (S + AddrPS.o_deflate_state__lookahead) [C4 (Z_to_bv 64 (ds_lookahead ds))]
      /\ ro_cells DPSImg.psegsS m (S + AddrPS.o_deflate_state__high_water) [C8 (Z_to_bv 64 (ds_high_water ds))]
      /\ 0 <= ds_strstart ds < 2^32 /\ 0 <= ds_lookahead ds < 2^32 /\ 0 <= ds_high_water ds < 2^64.
Proof.
  intros m L HA pv z ds (ds2 & DQ & S0 & _).
  assert (E1 : ds_strstart ds2 = ds_strstart ds) by ZdTwinU.deq_eq DQ.
  assert (E2 : ds_lookahead ds2 = ds_lookahead ds) by ZdTwinU.deq_eq DQ.
  assert (E3 : ds_high_water ds2 = ds_high_water ds) by ZdTwinU.deq_eq DQ.
  pose proof (srep_def0_p13_ok m L HA pv z ds2 S0) as P. rewrite E1, E2, E3 in P. exact P.
Qed.



Theorem srep_def_p17_ok : forall (m : mem) L HA pv z ds, srep_def m L HA pv z ds ->
    exists S, 0 < S /\ S mod 8 = 0 /\ S + 2^13 <= 2^64
      /\ ro_cells DPSImg.psegsS m (pv + AddrPS.o_z_stream__state) [C8 (Z_to_bv 64 S)]
      /\ ro_cells DPSImg.psegsS m (S + AddrPS.o_deflate_state__lookahead) [C4 (Z_to_bv 64 (ds_lookahead ds))]
      /\ ro_cells DPSImg.psegsS m (S + AddrPS.o_deflate_state__lit_bufsize) [C4 (Z_to_bv 64 (ds_lit_bufsize ds))]
      /\ 0 <= ds_lookahead ds < 2^31 /\ 0 < ds_lit_bufsize ds < 2^31.
Proof.
  intros m L HA pv z ds (ds2 & DQ & SD0 & _).
  destruct SD0 as (S & p & gh & SAt).
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof DIv as (_ & _ & _ & _ & _ & _ & ST0 & LA0 & SLW & _).
  pose proof DZ as (WB & HB & WS & _ & _ & _ & _ & LBS & WSZ & _).
  pose proof (DS6p.ds6p_lookahead _ _ _ _ SC) as CLA.
  pose proof (MemRel.fields_nth DPSImg.psegsS m S _ _ 49 5896 4%nat _ SC eq_refl eq_refl) as CLB.
  cbn [ds_lookahead ds_lit_bufsize set_gzhead] in CLA, CLB.
  assert (E1 : ds_lookahead ds2 = ds_lookahead ds) by ZdTwinU.deq_eq DQ.
  assert (E2 : ds_lit_bufsize ds2 = ds_lit_bufsize ds) by ZdTwinU.deq_eq DQ.
  assert (W15 : 2 ^ ds_w_bits ds2 <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia).
  assert (H15 : 0 < 2 ^ (ds_hash_bits ds2 - 1) <= 2 ^ 15)
    by (split; [apply Z.pow_pos_nonneg; lia | apply Z.pow_le_mono_r; lia]).
  assert (RLA : 0 <= ds_lookahead ds < 2 ^ 31) by (rewrite <- E1; lia).
  assert (RLB : 0 < ds_lit_bufsize ds < 2 ^ 31) by (rewrite <- E2, LBS; lia).
  rewrite E1 in CLA. rewrite E2 in CLB.
  exists S. split; [lia|]. split; [exact S8|]. split; [exact SH|].
  split; [exact (proj1 (proj1 ZS))|].
  split; [apply (CellBridge.cell_ro_cells_C4 psegsS m _ _ CLA); lia|].
  split; [apply (CellBridge.cell_ro_cells_C4 psegsS m _ _ CLB); lia|].
  exact (conj RLA RLB).
Qed.

 
Theorem srep_def0_HA_ok : forall (m : mem) L HA HA' pv z ds, srep_def0 m L HA pv z ds ->
  (forall k a, HA k = Some a -> HA' k = Some a) -> srep_def0 m L HA' pv z ds.
Proof.
  intros m L HA HA' pv z ds (S & p & gh & SAt) EXT. exists S, p, gh.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & R).
  refine (conj ZS (conj PSTRM (conj S0 (conj S8 (conj SH (conj _ R)))))).
  unfold gzh_addr in *. destruct (ds_gzhead ds =? 0); [exact GZ|].
  destruct GZ as (P & H & B). exact (conj P (conj (EXT _ _ H) B)).
Qed.

Theorem srep_def_HA_ok : forall (m : mem) L HA HA' pv z ds, srep_def m L HA pv z ds ->
  (forall k a, HA k = Some a -> HA' k = Some a) -> srep_def m L HA' pv z ds.
Proof.
  intros m L HA HA' pv z ds (ds2 & DQ & S0 & R4) EXT. exists ds2. split; [exact DQ|]. split; [|exact R4].
  exact (srep_def0_HA_ok m L HA HA' pv z ds2 S0 EXT).
Qed.

 
Lemma srep_def0_HA_at : forall (m : mem) L HA HA' pv z ds, srep_def0 m L HA pv z ds ->
  HA' (ds_gzhead ds) = HA (ds_gzhead ds) -> srep_def0 m L HA' pv z ds.
Proof.
  intros m L HA HA' pv z ds (S & p & gh & SAt) EK. exists S, p, gh.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & R).
  refine (conj ZS (conj PSTRM (conj S0 (conj S8 (conj SH (conj _ R)))))).
  unfold gzh_addr in *. destruct (ds_gzhead ds =? 0); [exact GZ|].
  destruct GZ as (P & H & B). rewrite <- EK in H. exact (conj P (conj H B)).
Qed.

Theorem srep_def_HA_at_ok : forall (m : mem) L HA HA' pv z ds, srep_def m L HA pv z ds ->
  HA' (ds_gzhead ds) = HA (ds_gzhead ds) -> srep_def m L HA' pv z ds.
Proof.
  intros m L HA HA' pv z ds (ds2 & DQ & S0 & R4) EK. exists ds2. split; [exact DQ|]. split; [|exact R4].
  apply (srep_def0_HA_at m L HA HA' pv z ds2 S0).
  assert (E : ds_gzhead ds2 = ds_gzhead ds) by ZdTwinU.deq_eq DQ. rewrite E. exact EK.
Qed.

 
Theorem srep_def_zs_ok : forall (m : mem) L HA pv z ds, srep_def m L HA pv z ds -> exists S, zsrep m pv S z.
Proof. intros m L HA pv z ds (ds2 & _ & (S & p & gh & ZS & _) & _). exists S. exact ZS. Qed.

 
Theorem srep_def_adler_ok : forall (m : mem) L HA pv z ds, srep_def m L HA pv z ds ->
  rw_cells DPSImg.psegsS m (pv + 96) [C8 (Z_to_bv 64 (zs_adler z))] /\ 0 <= zs_adler z < 2^64.
Proof.
  intros m L HA pv z ds X. destruct (srep_def_zs_ok m L HA pv z ds X) as (S & ZS). unfold zsrep, zsrep_hz in ZS.
  destruct ZS as (_ & _ & _ & _ & _ & _ & _ & C8 & _ & _ & _ & _ & R & _). exact (conj C8 R).
Qed.
