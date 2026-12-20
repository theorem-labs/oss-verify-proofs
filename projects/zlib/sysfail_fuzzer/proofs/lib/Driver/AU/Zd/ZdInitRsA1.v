(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Tree Require Result.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Deflate Trees TreeModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CkP Require RegsFull.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel SymEx2Tac SymEx2Expr BitsLib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import DSLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DS6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require TrApi6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require TreesApi6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require TrInitApi6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require TreesApiF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require TrInit6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DeflKitA6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require AsanCalleeFk6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DKBase6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require AsanMemset6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21 Require Ck6aStmtF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepLawsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdDeflRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdStmtA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_ckitF. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdResetA2. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdInitRstA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import A_drkStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdLiftKitA.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdLiftKit2A.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd Require ZdResetRawU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd Require ZdResetU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdLiftKit4A.    
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA.
#[local] Abbreviation IBF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TrInitApi6a.IB_FRAME6a.
Module OP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.
Module RF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CkP.RegsFull.

 

Lemma rkI_fin_invA : forall ds z S p,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitRstA.dsk_rangesAI ds -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitRstA.dsizesAI ds -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.dsk_bytesA ds -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitRstA.dsk_invAI ds S p ->
  let d := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetU.rk_end ds z in
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitRstA.dsk_rangesAI d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitRstA.dsizesAI d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.dsk_bytesA d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitRstA.dsk_invAI d S p.
Proof.
  intros ds z S p RG DZ DB DI. cbv zeta.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetU.rk_fin ds z) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16
                                      & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & E25 & _).
  cbv zeta in *. pose proof DI as (WR & DIr). pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetU.rk_wrap_range _ WR) as RW.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitRstA.dsk_rangesAI, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitRstA.dsizesAI, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.dsk_bytesA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitRstA.dsk_invAI, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitRstA.dsk_placeA in *.
  rewrite E1, E2, E4, E6, E10, E11, E12, E13, E14, E15, E16, E17, E18, E19, E21, E22, E23, E24, E25.
  split; [destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetRawU.rk_wrap (ds_wrap ds) =? 2); lia|].
  split; [exact DZ|]. split; [exact DB|].
  split; [lia|]. exact DIr.
Qed.

 

Lemma scI_cells : forall (m : mem) S p ds, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitRstA.ds6a_scalarsI m S p ds ->
  MemRel.cell Segs6a.s6a_segs m (S + 0) 8 (p_strm p) /\ MemRel.cell Segs6a.s6a_segs m (S + 8) 4 (ds_status ds)
  /\ MemRel.cell Segs6a.s6a_segs m (S + 16) 8 (p_pending_buf p)
  /\ MemRel.cell Segs6a.s6a_segs m (S + 32) 8 (p_pending_buf p + ds_pending_out ds)
  /\ MemRel.cell Segs6a.s6a_segs m (S + 40) 8 (ds_pending ds) /\ MemRel.cell Segs6a.s6a_segs m (S + 48) 4 (ds_wrap ds)
  /\ MemRel.cell Segs6a.s6a_segs m (S + 76) 4 (ds_last_flush ds).
Proof.
  intros m S p ds ([[[[[d1 d2] d3] d4] d5] d6] & H).
  split; [exact (MemRel.fields_nth _ m S _ _ 0 0 8%nat _ H eq_refl eq_refl)|].
  split; [exact (MemRel.fields_nth _ m S _ _ 1 8 4%nat _ H eq_refl eq_refl)|].
  split; [exact (MemRel.fields_nth _ m S _ _ 2 16 8%nat _ H eq_refl eq_refl)|].
  split; [exact (MemRel.fields_nth _ m S _ _ 4 32 8%nat _ H eq_refl eq_refl)|].
  split; [exact (MemRel.fields_nth _ m S _ _ 5 40 8%nat _ H eq_refl eq_refl)|].
  split; [exact (MemRel.fields_nth _ m S _ _ 6 48 4%nat _ H eq_refl eq_refl)|].
  exact (MemRel.fields_nth _ m S _ _ 10 76 4%nat _ H eq_refl eq_refl).
Qed.

 

Lemma drk_entryI : forall RNG za zf hdr (m : mem) L HA pv z X S p gh lo sp,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitRstA.srep_defA_atI0 za zf hdr m L HA pv z X S p gh -> 0 <= hdr ->
  lo + 4160 <= sp -> AddrAUS.img_hi <= lo -> HIGHMEM_LO <= lo -> sp <= 2 ^ 47 -> sp mod 16 = 0 ->
  Forall (fun iv => fst iv >= sp \/ snd iv <= lo) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.strm_ivlsA L pv X) ->
  rng RNG Ck6aStmtF.IMG6A_RLO Ck6aStmtF.IMG6A_RLEN -> rng RNG (sp - 4160) 4160 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.slice_okA RNG m pv 112 ->
  (forall b blk, In b (LibRepA.def_blksA X) -> L b = Some blk -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.slice_okA RNG m (snd (fst blk)) (snd blk)) ->
  drkA_geo sp lo pv S /\ drkA_fp RNG sp pv S
  /\ (exists tin tom dt adl, drk_strm m pv S tin tom za zf dt adl)
  /\ drk_state m pv S (ds_status X) (p_pending_buf p) (Z_to_bv 64 (p_pending_buf p + ds_pending_out X))
       (Z_to_bv 64 (ds_pending X)) (ds_wrap X) (Z_to_bv 64 (ds_last_flush X))
  /\ shz0 psegsAUS m pv 112 /\ shz0 psegsAUS m S 5968 /\ Callee6a.asan_win m (pv + 40) 16
  /\ 0 <= p_pending_buf p < 2 ^ 64 /\ -2 ^ 31 < ds_wrap X < 2 ^ 31
  /\ drk_state14 m S (Z_to_bv 64 gh) (ds_level X) (ds_matches X) /\ -2 ^ 31 <= ds_level X < 2 ^ 31.
Proof.
  intros RNG za zf hdr m L HA pv z X S p gh lo sp SA H0 SPL LIH LHM SP47 SP16 SAP RI RF RV RB.
  pose proof SA as SA0.
  destruct SA0 as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & PB & BL & WR & AP & DI & SH).
  destruct ZS as (CST & CZA & CZF & _ & CTI & _ & CDT & CAD & _ & _ & _ & _ & _ & _ & PV0 & PV8 & PVH).
  pose proof DI as DI0.
  destruct DI0 as (WRR & _ & (S16 & SIH & S47 & SAM & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                   & _ & BIH & B47 & _ & STI & STA) & _).
  rewrite PS in STI, STA.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in S47, SAM.
  pose proof DZ as (_ & HBr & _ & _ & _ & _ & _ & ELB & _ & _ & _ & DLB & _).
  assert (LB0 : 0 < ds_lit_bufsize X) by (rewrite ELB; apply Z.pow_pos_nonneg; lia).
  destruct BL as (GS & _).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepLawsA.in_def_blks X) as (IS & _).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKit2A.grant_stkA hdr L pv X lo sp _ _ _ H0 SAP IS GS) as KS.
  change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.DS_SIZE_A with 5968 in KS.
  assert (KV : pv >= sp \/ pv + 112 <= lo).
  { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.strm_ivlsA in SAP. apply Forall_cons_iff in SAP as [SV _]. cbn [fst snd] in SV. exact SV. }
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.dsk_apartA in AP. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.all_apartA] in AP. destruct AP as (AV & _).
  apply Forall_cons_iff in AV as [AVS _]. cbn [fst snd] in AVS. change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.DS_SIZE_A with 5968 in AVS.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKit2A.grant_sliceA RNG m hdr L _ _ S _ H0 GS IS RB) as SLS.
  change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.DS_SIZE_A with 5968 in SLS.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKit2A.slice_atA RNG m S 5968 SLS ltac:(clear; lia)) as (_ & _ & RgS & WsS).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKit2A.slice_atA RNG m pv 112 RV ltac:(clear; lia)) as (_ & _ & RgV & WsV).
  destruct (RV (pv + 40) 16 ltac:(clear; lia) ltac:(clear; lia) ltac:(clear; lia)) as (_ & AW40 & _ & Ws40).
  destruct WR as (WRS & _ & _ & _ & _ & WRV).
  change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.DS_SIZE_A with 5968 in WRS. rewrite PS in WRV.
  assert (MS : MemRel.mapped m S 5968) by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdDeflRepA.mapped_of_wr_atA; [exact WRS | right; exact SIH]).
  assert (MV : MemRel.mapped m pv 112) by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdDeflRepA.mapped_of_wr_atA; [exact WRV | right; exact STI]).
  assert (SB0 : 0 <= S /\ S + 5968 <= 2 ^ 47) by (clear - SAM; unfold amem_rng, SHB, HIGHMEM_LO in SAM; lia).
  assert (VB0 : 0 <= pv /\ pv + 112 <= 2 ^ 47) by (clear - STA; unfold amem_rng, SHB, HIGHMEM_LO in STA; lia).
  split.
  { unfold drkA_geo, Callee6a.AM_STK. unfold amem_rng, SHB in SAM, STA |- *.
    split; [clear - SPL; lia|]. split; [exact SP16|]. split; [exact SP47|]. split; [clear - SPL LHM; lia|].
    split; [exact PV0|]. split; [exact PV8|]. split; [exact STA|]. split; [clear - KV; lia|].
    split; [exact S0|]. split; [exact S8|]. split; [clear - SAM; lia|]. split; [clear - KS; lia|].
    split; [clear - AVS; lia|]. split; [exact SIH|]. split; [exact STI | exact LIH]. }
  split.
  { unfold drkA_fp, Callee6a.AM_STK.
    split; [exact RI|].
    split; [apply (rng_sub RNG (sp - 4160) 4160); [exact RF | clear; lia | clear; lia]|].
    split; [exact RgV|].
    split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.wsr_shadowA RNG pv 112 WsV ltac:(clear - PV0; lia) PV8 ltac:(clear; lia) eq_refl)|].
    split; [exact RgS|].
    split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.wsr_shadowA RNG S 5968 WsS ltac:(clear - S0; lia) S8 ltac:(clear; lia) eq_refl)|].
    exact Ws40. }
  split.
  { destruct (AsanMemset6a.am_rwc_of_mapped m (pv + 40) 16
                ltac:(eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.mapped_sub'; [exact MV | clear; lia | clear; lia])
                ltac:(clear - VB0; lia) ltac:(clear; lia) ltac:(clear - VB0; lia)) as (tom & TOM).
    exists (Z_to_bv 64 (zs_total_in z)), tom, (Z_to_bv 64 (zs_data_type z)), (Z_to_bv 64 (zs_adler z)).
    unfold drk_strm.
    split; [exact CTI|]. split; [exact TOM|].
    split.
    { apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.rw_cons; [exact CST|]. cbn [csize].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.rw_cons; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.rw_at_eq; [| exact CZA]; clear; lia|]. cbn [csize].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.rw_at_eq; [| exact CZF]; clear; lia. }
    split; [exact CDT | exact CAD]. }
  destruct (scI_cells m S p _ SC) as (C0 & C8s & C16 & C32 & C40 & C48 & C76).
  rewrite PS in C0.
   
  destruct SC as ([[[[[d1 d2] d3] d4] d5] d6] & SCf).
  pose proof (MemRel.fields_nth Segs6a.s6a_segs m S _ _ 7 56 8%nat _ SCf eq_refl eq_refl) as C56.
  pose proof (MemRel.fields_nth Segs6a.s6a_segs m S _ _ 33 196 4%nat _ SCf eq_refl eq_refl) as C196.
  pose proof (MemRel.fields_nth Segs6a.s6a_segs m S _ _ 54 5928 4%nat _ SCf eq_refl eq_refl) as C5928.
  cbn [ds_gzhead ds_level ds_matches set_gzhead] in C56, C196, C5928.
  split.
  { unfold drk_state.
    split.
    { apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.rw_cons.
      - rewrite <- (Z.add_0_r S) at 1.
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.rw_of_cell8; [exact C0 | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.mapped_sub'; [exact MS | clear; lia | clear; lia]
                                  | clear - S0; lia | clear - SB0; lia].
      - cbn [csize]. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.rw_at_eq; [| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.rw_of_cell4;
          [exact C8s | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.mapped_sub'; [exact MS | clear; lia | clear; lia] | clear - S0; lia | clear - SB0; lia]];
          clear; lia. }
    split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.rw_of_cell8; [exact C16 | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.mapped_sub'; [exact MS | clear; lia | clear; lia]
                                     | clear - S0; lia | clear - SB0; lia]|].
    split.
    { apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.rw_cons;
        [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.rw_of_cell8; [exact C32 | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.mapped_sub'; [exact MS | clear; lia | clear; lia]
                                   | clear - S0; lia | clear - SB0; lia]|].
      cbn [csize]. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.rw_cons.
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.rw_at_eq; [| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.rw_of_cell8;
          [exact C40 | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.mapped_sub'; [exact MS | clear; lia | clear; lia] | clear - S0; lia | clear - SB0; lia]];
          clear; lia.
      - cbn [csize]. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.rw_at_eq; [| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.rw_of_cell4;
          [exact C48 | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.mapped_sub'; [exact MS | clear; lia | clear; lia] | clear - S0; lia | clear - SB0; lia]];
          clear; lia. }
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.rw_of_cell4; [exact C76 | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.mapped_sub'; [exact MS | clear; lia | clear; lia]
                              | clear - S0; lia | clear - SB0; lia]. }
  destruct SH as (SHZ & SHS & _). rewrite PS in SHZ. change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.DS_SIZE_A with 5968 in SHS.
  split; [exact SHZ|].
  split; [exact SHS|].
  split; [exact AW40|].
  split; [clear - BIH B47 DLB LB0; lia|]. split; [clear - WRR; lia|].
  split.
  { unfold drk_state14.
    split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.rw_of_cell8; [exact C56 | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.mapped_sub'; [exact MS | clear; lia | clear; lia]
                                     | clear - S0; lia | clear - SB0; lia]|].
    split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.rw_of_cell4; [exact C196 | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.mapped_sub'; [exact MS | clear; lia | clear; lia]
                                     | clear - S0; lia | clear - SB0; lia]|].
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.rw_of_cell4; [exact C5928 | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.mapped_sub'; [exact MS | clear; lia | clear; lia]
                              | clear - S0; lia | clear - SB0; lia]. }
  destruct RG as (_ & _ & _ & _ & _ & _ & LVR). exact LVR.
Qed.

 

Lemma dsl_rkI : forall (m m' : mem) S p Y z W d,
  MemRel.fields Segs6a.s6a_segs m S dsl_layout (TrInitApi6a.dvals6a Y p S d) -> munch W m m' ->
  disjoint_from W S 8 -> disjoint_from W (S + 12) 20 -> disjoint_from W (S + 64) 12 ->
  disjoint_from W (S + 80) 5888 -> 0 <= S -> S + 5968 <= 2 ^ 64 ->
  MemRel.cell Segs6a.s6a_segs m' (S + 8) 4 (if OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetRawU.rk_wrap (ds_wrap Y) =? 2 then 57 else 42) ->
  MemRel.cell Segs6a.s6a_segs m' (S + 32) 8 (p_pending_buf p) ->
  MemRel.cell Segs6a.s6a_segs m' (S + 40) 8 0 ->
  MemRel.cell Segs6a.s6a_segs m' (S + 48) 4 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetRawU.rk_wrap (ds_wrap Y)) ->
  MemRel.cell Segs6a.s6a_segs m' (S + 56) 8 0 ->
  MemRel.cell Segs6a.s6a_segs m' (S + 76) 4 (-2) ->
  MemRel.fields Segs6a.s6a_segs m' S dsl_layout (TrInitApi6a.dvals6a (set_gzhead (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetU.rk_mid Y z) 0) p S d).
Proof.
  intros m m' S p Y z W [[[[[d1 d2] d3] d4] d5] d6] H MU D1 D2 D3 D4 S0 SH C8 C32 C40 C48 C56 C76.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.fields_updA; [exact H | reflexivity |].
  intros k o wd v v' HL HV HV' C.
  

  cbn [TrInitApi6a.dvals6a Tree.Result.initial_values dsl_layout] in HL, HV, HV'.
  do 30 (destruct k as [|k];
         [ cbn [nth_error] in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ exact C8 | exact C32 | exact C40 | exact C48 | exact C56 | exact C76
                 | (lazymatch goal with |- MemRel.cell _ _ (_ + 8) _ _ => idtac end;
                    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.cell_eqmodA _ _ _ _ _ C8); reflexivity)
                 | (lazymatch goal with |- MemRel.cell _ _ (_ + 32) _ _ => idtac end;
                    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.cell_eqmodA _ _ _ _ _ C32); rewrite ?Z.add_0_r; reflexivity)
                 | (lazymatch goal with |- MemRel.cell _ _ (_ + 40) _ _ => idtac end;
                    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.cell_eqmodA _ _ _ _ _ C40); reflexivity)
                 | (lazymatch goal with |- MemRel.cell _ _ (_ + 48) _ _ => idtac end;
                    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.cell_eqmodA _ _ _ _ _ C48); reflexivity)
                 | (lazymatch goal with |- MemRel.cell _ _ (_ + 56) _ _ => idtac end;
                    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.cell_eqmodA _ _ _ _ _ C56); reflexivity)
                 | (lazymatch goal with |- MemRel.cell _ _ (_ + 76) _ _ => idtac end;
                    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.cell_eqmodA _ _ _ _ _ C76); reflexivity)
                 | apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.cell_munchA _ W m m' _ _ _ C MU);
                   [ first [ (apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.disj_subA W S 8 _ _ D1); cbn; clear; lia)
                           | (apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.disj_subA W (S + 12) 20 _ _ D2); cbn; clear; lia)
                           | (apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.disj_subA W (S + 64) 12 _ _ D3); cbn; clear; lia)
                           | (apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.disj_subA W (S + 80) 5888 _ _ D4); cbn; clear; lia) ]
                   | clear - S0; lia | clear - S0 SH; cbn; lia ] ]
         | ]).
  do 30 (destruct k as [|k];
         [ cbn [nth_error] in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ exact C8 | exact C32 | exact C40 | exact C48 | exact C56 | exact C76
                 | (lazymatch goal with |- MemRel.cell _ _ (_ + 8) _ _ => idtac end;
                    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.cell_eqmodA _ _ _ _ _ C8); reflexivity)
                 | (lazymatch goal with |- MemRel.cell _ _ (_ + 32) _ _ => idtac end;
                    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.cell_eqmodA _ _ _ _ _ C32); rewrite ?Z.add_0_r; reflexivity)
                 | (lazymatch goal with |- MemRel.cell _ _ (_ + 40) _ _ => idtac end;
                    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.cell_eqmodA _ _ _ _ _ C40); reflexivity)
                 | (lazymatch goal with |- MemRel.cell _ _ (_ + 48) _ _ => idtac end;
                    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.cell_eqmodA _ _ _ _ _ C48); reflexivity)
                 | (lazymatch goal with |- MemRel.cell _ _ (_ + 56) _ _ => idtac end;
                    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.cell_eqmodA _ _ _ _ _ C56); reflexivity)
                 | (lazymatch goal with |- MemRel.cell _ _ (_ + 76) _ _ => idtac end;
                    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.cell_eqmodA _ _ _ _ _ C76); reflexivity)
                 | apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.cell_munchA _ W m m' _ _ _ C MU);
                   [ first [ (apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.disj_subA W S 8 _ _ D1); cbn; clear; lia)
                           | (apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.disj_subA W (S + 12) 20 _ _ D2); cbn; clear; lia)
                           | (apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.disj_subA W (S + 64) 12 _ _ D3); cbn; clear; lia)
                           | (apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.disj_subA W (S + 80) 5888 _ _ D4); cbn; clear; lia) ]
                   | clear - S0; lia | clear - S0 SH; cbn; lia ] ]
         | ]).
  destruct k; cbn in HL; discriminate.
Qed.




Lemma srepAI_upd_gz0A : forall za zf hdr (m m' : mem) L HA pv z z' ds ds' S p gh W,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitRstA.srep_defA_atI0 za zf hdr m L HA pv z ds S p gh -> munch W m m' -> wmono psegsAUS m m' ->
  disjoint_from W (p_window p) (arr_len (ds_window ds)) ->
  disjoint_from W (p_prev p) (2 * arr_len (ds_prev ds)) ->
  disjoint_from W (p_head p) (2 * arr_len (ds_head ds)) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.dsk_shA m' ds' S p ->
  ZRepA.zsrepA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.zmsg_defA za zf m' pv S z' -> DS6a.ds6a_scalars m' S p (set_gzhead ds' 0) ->
  DS6a.ds6a_arrays m' S ds' -> DS6a.ds6a_pendA m' p ds' ->
  ds_gzhead ds' = 0 -> ds_window ds' = ds_window ds -> ds_prev ds' = ds_prev ds -> ds_head ds' = ds_head ds ->
  ds_pending_buf ds' = ds_pending_buf ds ->
  ds_self_blk ds' = ds_self_blk ds -> ds_window_blk ds' = ds_window_blk ds -> ds_prev_blk ds' = ds_prev_blk ds ->
  ds_head_blk ds' = ds_head_blk ds -> ds_pending_buf_blk ds' = ds_pending_buf_blk ds ->
  tree_lens ds' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitRstA.dsk_rangesAI ds' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitRstA.dsizesAI ds' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.dsk_bytesA ds' ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitRstA.dsk_invAI ds' S p ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitRstA.srep_defA_atI za zf hdr m' L HA pv z' ds' S p 0.
Proof.
  intros za zf hdr m m' L HA pv z z' ds ds' S p gh W SA MU WM DW DP DH SH' ZS' SC' AR' PB' EG EW EP EH EB
         ES EWB EPB EHB EBB TL' RG' DZ' BY' DI'.
  pose proof SA as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & PB & BL & WR & AP & DI & SH).
  pose proof DI as (_ & _ & (_ & SIH & S47 & _ & _ & WIH & W47 & _ & _ & PIH & P47 & _ & _ & HIH & H47 & _
                    & _ & BIH & B47 & _ & _ & _) & _).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitRstA.srep_defA_atI.
  split; [exact ZS'|]. split; [exact PS|]. split; [exact S0|]. split; [exact S8|]. split; [exact S13|].
  split; [unfold ZRepA.gzh_addrA; rewrite EG; reflexivity|].
  split; [exact SC'|]. split; [exact AR'|].
  split; [exact TL'|]. split; [exact RG'|]. split; [exact DZ'|]. split; [exact BY'|].
  split.
  { unfold DS6a.ds6a_windowA in *. rewrite EW.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.cells_munchA; [exact WA | exact MU | rewrite Z.mul_1_l; exact DW | clear; lia | clear - WIH; lia
                                     | clear - W47; lia]. }
  split.
  { unfold DS6a.ds6a_prevA in *. rewrite EP.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.cells_munchA; [exact PA | exact MU | exact DP | clear; lia | clear - PIH; lia | clear - P47; lia]. }
  split.
  { unfold DS6a.ds6a_headA in *. rewrite EH.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.cells_munchA; [exact HD | exact MU | exact DH | clear; lia | clear - HIH; lia | clear - H47; lia]. }
  split; [exact PB'|].
  split.
  { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.dsk_blocksA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.dsk_boutA, LibRepA.def_blksA in *.
    rewrite ES, EWB, EPB, EHB, EBB, EW, EP, EB, EH. exact BL. }
  split.
  { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.dsk_wrA in *. rewrite EW, EP, EB, EH. destruct WR as (W1 & W2 & W3 & W4 & W5 & W6).
    split; [exact (wr_at_transport psegsAUS m m' _ _ W1 WM)|]. split; [exact (wr_at_transport psegsAUS m m' _ _ W2 WM)|].
    split; [exact (wr_at_transport psegsAUS m m' _ _ W3 WM)|]. split; [exact (wr_at_transport psegsAUS m m' _ _ W4 WM)|].
    split; [exact (wr_at_transport psegsAUS m m' _ _ W5 WM)| exact (wr_at_transport psegsAUS m m' _ _ W6 WM)]. }
  split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.dsk_apartA in *; rewrite EW, EP, EB, EH; exact AP|].
  split; [exact DI' | exact SH'].
Qed.

 

Section TI.
Context {rc : runConstT}.

Lemma tr_init_siteI : forall RNG (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32) (ra : word)
    (spc S : Z) (p : ds_ptrs) (ds : deflate_state)
    (x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitRstA.ds6a_scalarsI m S p ds -> DS6a.ds6a_arrays m S ds -> tree_lens ds -> DS6a.ds6a_pendA m p ds ->
  MemRel.mapped m S 5968 -> MemRel.mapped m (p_pending_buf p) (arr_len (ds_pending_buf ds)) ->
  0 < S -> S mod 8 = 0 -> S + 5968 <= 2 ^ 47 -> 0 < p_pending_buf p ->
  p_pending_buf p + arr_len (ds_pending_buf ds) <= 2 ^ 47 ->
  (S + 5968 <= p_pending_buf p \/ p_pending_buf p + arr_len (ds_pending_buf ds) <= S) ->
  0 < p_window p -> 0 < p_strm p -> p_strm p mod 8 = 0 ->
  shz0 psegsAUS m S 5968 -> amem_rng S 5968 -> Callee6a.asan_win m S 5968 -> AddrAUS.img_hi <= S ->
  MemRel.mapped m (spc - IBF) IBF ->
  (S + 5968 <= spc - IBF \/ spc <= S) ->
  (p_pending_buf p + arr_len (ds_pending_buf ds) <= spc - IBF \/ spc <= p_pending_buf p) ->
  HIGHMEM_LO + IBF <= spc -> spc <= 2 ^ 47 ->
  rt_cellsA m -> mem_inv psegsAUS m -> stk_shz0 psegsAUS m (spc - 16) Callee6a.AM_STK -> bv_unsigned ra mod 2 = 0 ->
  rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG (spc - IBF) IBF -> rng RNG S 5968 ->
  rng RNG (shadow_of S) (Z.of_nat (nshz S 5968)) -> CalleeF6a.win_shad_rng RNG S 5968 ->
  (forall (m' : mem) (y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
     munch [(S, S + 5968); (p_pending_buf p, p_pending_buf p + arr_len (ds_pending_buf ds)); (spc - IBF, spc)] m m' ->
     (forall x, m x <> None -> m' x <> None) -> mem_inv psegsAUS m' ->
     DS6a.ds6a_scalars m' S p (tr_init ds) -> DS6a.ds6a_arrays m' S (tr_init ds) -> tree_lens (tr_init ds) ->
     DS6a.ds6a_pendA m' p (tr_init ds) -> arr_len (ds_pending_buf (tr_init ds)) = arr_len (ds_pending_buf ds) ->
     stk_shz0 psegsAUS m' (spc - 16) Callee6a.AM_STK ->
     evtF psegsAUS RNG Q (MS (mkR ra (Z_to_bv 64 spc) x3 x4 y5 y6 y7 x8 x9 y10 y11 y12 y13 y14 y15 y16 y17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
                          F ra fc None m' (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q
    (MS (mkR ra (Z_to_bv 64 spc) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 S) x11 x12 x13 x14 x15 x16 x17
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrAUS.f__tr_init) fc None m (seg_rom psegsAUS)).
Proof.
  intros RNG Q m F fc ra spc S p ds x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
         x27 x28 x29 x30 x31 SC AR TL PBA MSm MPm S0 S8 S47 PB0 PB47 SPB W0 PS0 PS8 SZ AM AW IH MF SFR PFR SPL SPH
         RTC MI STK RA2 RIMG RSTK RS RSS RWS K.
  set (PB := p_pending_buf p) in *. set (PBL := arr_len (ds_pending_buf ds)) in *.
  set (Fc := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdResetA2.ti_F S PB PBL spc).
  assert (HL : BitsLib.BRH Fc S p PBL).
  { unfold BitsLib.BRH, Fc, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdResetA2.ti_F, dsl_SIZE. unfold IBF, TrInitApi6a.IB_FRAME6a, Callee6a.AM_STK in *.
    split; [lia|]. split; [lia|]. split; [lia|].
    split; [apply MemRel.sub_franges_here; lia|]. split; [apply MemRel.sub_franges_here; lia|].
    split; [apply MemRel.sub_franges_here; lia|].
    apply MemRel.sub_franges_later. apply MemRel.sub_franges_here; lia. }
  assert (HFS : MemRel.sub_franges Fc S dsl_SIZE) by (unfold Fc, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdResetA2.ti_F; apply MemRel.sub_franges_here; lia).
  assert (BRI : TrInitApi6a.BRi6a Fc m S p PBL m ds).
  { refine (conj SC (conj AR (conj TL (conj PBA (conj eq_refl (conj (MemRel.agree_out_refl Fc m)
              (conj _ (conj MPm (fun x H => H))))))))).
    unfold dsl_SIZE. exact MSm. }
  assert (UB : TrApi6a.UBT S p) by (constructor; lia).
  assert (CF : TreesApi6a.call_frame Fc m S PB PBL spc IBF).
  { unfold TreesApi6a.call_frame, Fc, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdResetA2.ti_F, dsl_SIZE. unfold IBF, TrInitApi6a.IB_FRAME6a, Callee6a.AM_STK in *.
    split; [clear - SPL SPH; unfold HIGHMEM_LO in SPL; lia|]. split; [do 2 apply MemRel.sub_franges_later; apply MemRel.sub_franges_here; lia|].
    split; [exact MF|]. split; [unfold dsl_SIZE; lia | lia]. }
  assert (IMG : forall x, S <= x < S + dsl_SIZE -> ~ (DKBase6a.IMG6A_LO <= x < DKBase6a.IMG6A_HI)).
  { intros x Hx. clear - Hx IH. unfold DKBase6a.IMG6A_LO, DKBase6a.IMG6A_HI, dsl_SIZE in *. lia. }
  set (regs := mkR ra (Z_to_bv 64 spc) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 S) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31).
  pose proof (@TrInit6a.tr_init_run6aF_ok (OP.mkFP F fc)) as TI. unfold TreesApiF6a.tr_init_run6aF in TI.
  assert (RW : DeflKitA6a.rwin m S dsl_SIZE)
    by (unfold dsl_SIZE; exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKit4A.rwin_of_winA m S 5968 5968 AW ltac:(clear; lia) ltac:(clear; lia))).
  destruct (TI RNG Fc m m S p PBL ds ra regs spc AsanCalleeFk6a.asan_memset_run6aFk_ok HL HFS
              ltac:(apply Hoare.ret_ok_even; exact RA2) BRI UB (proj1 RTC) ltac:(unfold dsl_SIZE; exact SZ)
              ltac:(unfold dsl_SIZE; exact AM) RW
              IMG CF SPL SPH RTC MI STK eq_refl eq_refl eq_refl RIMG RSTK ltac:(unfold dsl_SIZE; exact RS)
              ltac:(unfold dsl_SIZE; exact RSS) ltac:(unfold dsl_SIZE; exact RWS))
    as (R' & m' & RUN & BR' & STK' & KEEP0).
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.evtF_of_mstepsF_mkR psegsAUS RNG Q regs F (Z_to_bv 64 AddrAUS.f__tr_init) ra fc m m' (seg_rom psegsAUS) R');
    [apply RF.rfull_mkR | exact RUN |].
  intros y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29
         y30 y31 ER.
  subst R'.
  assert (KEEP : forall r : reg, SymEx2Tac.reg_in r TreesApiF6a.IB_CLOB6a = false ->
                   OP.getr (mkR y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26
                              y27 y28 y29 y30 y31) r = OP.getr regs r) by exact KEEP0.
  pose proof (KEEP 1%bv eq_refl) as K1. pose proof (KEEP 2%bv eq_refl) as K2. pose proof (KEEP 3%bv eq_refl) as K3.
  pose proof (KEEP 4%bv eq_refl) as K4. pose proof (KEEP 8%bv eq_refl) as K8. pose proof (KEEP 9%bv eq_refl) as K9.
  pose proof (KEEP 18%bv eq_refl) as K18. pose proof (KEEP 19%bv eq_refl) as K19. pose proof (KEEP 20%bv eq_refl) as K20.
  pose proof (KEEP 21%bv eq_refl) as K21. pose proof (KEEP 22%bv eq_refl) as K22. pose proof (KEEP 23%bv eq_refl) as K23.
  pose proof (KEEP 24%bv eq_refl) as K24. pose proof (KEEP 25%bv eq_refl) as K25. pose proof (KEEP 26%bv eq_refl) as K26.
  pose proof (KEEP 27%bv eq_refl) as K27.
  change (y1 = ra) in K1. change (y2 = Z_to_bv 64 spc) in K2. change (y3 = x3) in K3. change (y4 = x4) in K4.
  change (y8 = x8) in K8. change (y9 = x9) in K9.
  change (y18 = x18) in K18. change (y19 = x19) in K19. change (y20 = x20) in K20. change (y21 = x21) in K21.
  change (y22 = x22) in K22. change (y23 = x23) in K23. change (y24 = x24) in K24. change (y25 = x25) in K25.
  change (y26 = x26) in K26. change (y27 = x27) in K27.
  subst y1 y2 y3 y4 y8 y9 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27.
  pose proof (Tree.Result.read (Tree.Result.frame_of BR')) as AG.
  destruct BR' as (SC' & AR' & TL' & PB' & EL & _ & MS' & MP' & GR).
  apply (K m' y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31).
  - intros x Hx. apply AG. cbn [outside] in Hx. destruct Hx as (H1 & H2 & H3 & _).
    unfold Fc, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdResetA2.ti_F, dsl_SIZE. cbn [MemRel.in_franges]. intros [Hy|[Hy|[Hy|[]]]]; [apply H1 | apply H2 | apply H3];
    clear - Hy; lia.
  - exact GR.
  - apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdResetA2.mem_inv_agreeA Fc m m' MI AG). intros x Hx. unfold Fc, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdResetA2.ti_F in Hx.
    cbn [MemRel.in_franges] in Hx.
    unfold dsl_SIZE in Hx. destruct Hx as [Hx|[Hx|[Hx|[]]]]; [apply MSm | apply MPm | apply MF]; clear - Hx; lia.
  - exact SC'.
  - exact AR'.
  - exact TL'.
  - unfold DS6a.ds6a_pendA. rewrite EL. exact PB'.
  - exact EL.
  - exact STK'.
Qed.

End TI.
