(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState DeflateLz FillWinModel Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import DSLayout ZSLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Segs6a DS6a RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21 Require Ck6aStmt Ck6aStmtF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdRepA ZdRepLawsA ZdDeflRepA ZdStmtA ZdSetDictBrA ZdSetDictA1 ZdSetDictA2 ZdSetDictA4 ZdSetDictA6 A_ckitF A_sdF A_sd2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require Import A_drkStmt A_sdStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdParamsModelU.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA.

 
Lemma srep_twin16A : forall za zf hdr (m : mem) L HA pv z X S p gh,
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z X S p gh ->
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z (ZdParamsModelU.twin16 X) S p gh.
Proof.
  intros za zf hdr m L HA pv z X S p gh SA.
  destruct SA as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & PB & BL & WR & AP & DI & SH).
  refine (conj ZS (conj PS (conj S0 (conj S8 (conj S13 (conj GZ (conj SC (conj AR (conj TL (conj RG (conj DZ
           (conj BY (conj WA (conj _ (conj HD (conj PB (conj BL (conj WR (conj AP (conj DI SH)))))))))))))))))))).
  unfold DS6a.ds6a_prevA, MemRel.cells in *. unfold ZdParamsModelU.twin16, ZdParamsModelU.norm16. cbn [ds_prev set_prev].
  rewrite arr_len_init. intros i Hi. rewrite arr_get_init.
  apply (ZdSetDictA1.cell_eqmodA m _ 2 (arr_get (ds_prev X) i)); [exact (PA i Hi)|].
  change (2 ^ (8 * Z.of_nat 2)) with 65536. rewrite Z.mod_mod by lia. reflexivity.
Qed.

 

Section PathB.
Context {rc : runConstT}.

Lemma sd_pathbA : forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) za zf hdr (m : mem) L HA pv z X S p gh
    (d : list Z) dp lo sp (Q : machine_state -> Prop)
    (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z X S p gh -> 0 <= hdr -> 0 < za < 2 ^ 64 -> 0 < zf < 2 ^ 64 ->
  mem_inv psegsAS m -> rt_cellsA m ->
  stk psegsAS m lo sp -> lo + 4704 <= sp -> AddrAS.img_hi <= lo -> HIGHMEM_LO <= lo -> sp <= 2 ^ 47 -> sp mod 16 = 0 ->
  Forall (fun iv => fst iv >= sp \/ snd iv <= lo) (ZdStmtA.strm_ivlsA L pv X) ->
  rng RNG Ck6aStmtF.IMG6A_RLO Ck6aStmtF.IMG6A_RLEN -> rng RNG (sp - 4704) 4704 -> ZdStmtA.slice_okA RNG m pv 112 ->
  (forall b blk, In b (LibRepA.def_blksA X) -> L b = Some blk -> ZdStmtA.slice_okA RNG m (snd (fst blk)) (snd blk)) ->
  zlength d < 2 ^ 31 -> 0 < dp -> dp + Z.max 1 (zlength d) + 8 <= 2 ^ 47 ->
  drk_status_ok (ds_status X) ->
  (ds_wrap X = 2 \/ (ds_wrap X = 1 /\ ds_status X <> 42) \/ ds_lookahead X <> 0) ->
  (forall (m' : mem) (t0 a1 a2 a4 a5 a6 a7 : word),
     munch (ZdStmtA.strm_ivlsA L pv X ++ [(lo, sp)]) m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> rt_cellsA m' ->
     stk psegsAS m' lo sp -> ZdRepA.srep_defA_at_hz za zf hdr m' L HA pv z X S p gh ->
     Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 t0 x6 x7 x8 x9 (Z_to_bv 64 (-2)) a1 a2 (Z_to_bv 64 (-2)) a4 a5 a6 a7
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m' (seg_rom psegsAS))) ->
  evtF psegsAS RNG Q
    (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 (zlength d)) x13 x14
             x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 A_SD) fc None m (seg_rom psegsAS)).
Proof.
  intros RNG F fc za zf hdr m L HA pv z X S p gh d dp lo sp Q x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20
         x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
         SA H0 ZA ZF MI RTC ST SPL LIH LHM SP47 SP16 SAP RI RF RV RB DL DP0 DPB SOK BAD K.
  destruct (ZdSetDictA4.sd_entryA RNG za zf hdr m L HA pv z X S p gh lo sp SA H0 SPL LIH LHM SP47 SP16 SAP RI RF RV RB)
    as (GEO & FP & C56 & CS0 & C48 & C80 & C180 & SZP & SZS & _).
  pose proof GEO as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11 & G12 & G13 & G14 & G15 & G16).
  pose proof SA as SA0.
  destruct SA0 as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & PBf & BL & WR & AP & DI & SH).
  pose proof RG as (_ & _ & _ & WRR & _ & _ & _ & _).
  pose proof DZ as (_ & _ & _ & _ & _ & _ & _ & _ & _ & LW & LP & LH & _ & _).
  pose proof DI as (_ & _ & _ & _ & _ & _ & _ & LAR & _).
  pose proof (zlength_nonneg d) as DL0.
   
  destruct BL as (GS & (bw & EBW & GW) & (bp & EBP & GP) & (bh & EBH & GH) & (bb & EBB & GB) & _).
  pose proof (ZdRepLawsA.in_def_blks X) as (IS & IW & IP & IH & IB).
  specialize (IW bw EBW). specialize (IP bp EBP). specialize (IH bh EBH). specialize (IB bb EBB).
  rewrite LW in GW. rewrite LP in GP. rewrite LH in GH.
  pose proof (ZdSetDictBrA.grant_stkA hdr L pv X lo sp _ _ _ H0 SAP IW GW) as KW.
  pose proof (ZdSetDictBrA.grant_stkA hdr L pv X lo sp _ _ _ H0 SAP IP GP) as KP.
  pose proof (ZdSetDictBrA.grant_stkA hdr L pv X lo sp _ _ _ H0 SAP IH GH) as KH.
  pose proof (ZdSetDictBrA.grant_stkA hdr L pv X lo sp _ _ _ H0 SAP IB GB) as KB.
   
  apply (A_sdF.asdA_bad_ok RNG F fc sp lo pv S Q m za zf (ds_status X) dp (zlength d) (ds_wrap X) (ds_lookahead X)
           x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           GEO FP ST MI RTC C56 CS0 C48 C180 SZP SZS ZA ZF SOK ltac:(clear - DP0 DPB; lia) ltac:(clear - DL DL0; lia)
           WRR ltac:(clear - LAR; lia) ltac:(right; exact BAD)).
  intros m' t0 a1 a2 a4 a5 a6 a7 MU WM MI' RT' ST'.
  set (W1 := [(sp - 304, sp)]) in *.    
  assert (BAND1 : forall x, SHB <= x < HIGHMEM_LO -> outside W1 x).
  { intros x Hx. unfold W1. cbn [outside]. clear - Hx G4. repeat split; try exact I; lia. }
  apply (K m' t0 a1 a2 a4 a5 a6 a7); [| exact WM | exact MI' | exact RT' | exact ST' |].
  - eapply munch_weaken; [| exact MU]. intros x Hx.
    apply ZdSetDictA2.outside_appA in Hx as [_ Hx2]. cbn [outside] in Hx2. destruct Hx2 as [Hst _].
    unfold W1. cbn [outside]. clear - Hst SPL. repeat split; try exact I; lia.
  - apply (ZdSetDictA6.srep_keepA za zf hdr m m' L HA pv z X S p gh W1 SA MU WM).
    + unfold W1. cbn [disjoint_from]. clear - G8 SPL. split; [lia | exact I].
    + unfold W1. cbn [disjoint_from]. clear - G12 SPL. split; [lia | exact I].
    + rewrite LW. unfold W1. cbn [disjoint_from]. clear - KW SPL. split; [lia | exact I].
    + rewrite LP. unfold W1. cbn [disjoint_from]. clear - KP SPL. split; [lia | exact I].
    + rewrite LH. unfold W1. cbn [disjoint_from]. clear - KH SPL. split; [lia | exact I].
    + unfold W1. cbn [disjoint_from]. clear - KB SPL. split; [lia | exact I].
    + exact (ZdSetDictA2.dsk_shA_munchA m m' W1 X X S p SH MU BAND1 DI DZ eq_refl eq_refl eq_refl eq_refl).
Qed.



Lemma sd_pathb0A : forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) za zf hdr (m : mem) L HA pv z X S p gh
    (d : list Z) dp lo sp (Q : machine_state -> Prop)
    (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z X S p gh -> 0 <= hdr -> 0 < za < 2 ^ 64 -> 0 < zf < 2 ^ 64 ->
  mem_inv psegsAS m -> rt_cellsA m ->
  stk psegsAS m lo sp -> lo + 4704 <= sp -> AddrAS.img_hi <= lo -> HIGHMEM_LO <= lo -> sp <= 2 ^ 47 -> sp mod 16 = 0 ->
  Forall (fun iv => fst iv >= sp \/ snd iv <= lo) (ZdStmtA.strm_ivlsA L pv X) ->
  rng RNG Ck6aStmtF.IMG6A_RLO Ck6aStmtF.IMG6A_RLEN -> rng RNG (sp - 4704) 4704 -> ZdStmtA.slice_okA RNG m pv 112 ->
  (forall b blk, In b (LibRepA.def_blksA X) -> L b = Some blk -> ZdStmtA.slice_okA RNG m (snd (fst blk)) (snd blk)) ->
  zlength d < 2 ^ 31 -> 0 < dp -> dp + Z.max 1 (zlength d) + 8 <= 2 ^ 47 ->
  drk_status_ok (ds_status X) ->
  ds_wrap X = 0 -> ds_lookahead X = 0 -> ds_block_start X <> ds_strstart X ->
  ds_block_start X <= ds_strstart X -> ds_strstart X - ds_block_start X <= 2 ^ 61 ->
  (forall (m' : mem) (t0 a1 a2 a4 a5 a6 a7 : word),
     munch (ZdStmtA.strm_ivlsA L pv X ++ [(lo, sp)]) m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> rt_cellsA m' ->
     stk psegsAS m' lo sp -> ZdRepA.srep_defA_at_hz za zf hdr m' L HA pv z X S p gh ->
     Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 t0 x6 x7 x8 x9 (Z_to_bv 64 (-2)) a1 a2 (Z_to_bv 64 (-2)) a4 a5 a6 a7
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m' (seg_rom psegsAS))) ->
  evtF psegsAS RNG Q
    (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 (zlength d)) x13 x14
             x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 A_SD) fc None m (seg_rom psegsAS)).
Proof.
  intros RNG F fc za zf hdr m L HA pv z X S p gh d dp lo sp Q x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20
         x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
         SA H0 ZA ZF MI RTC ST SPL LIH LHM SP47 SP16 SAP RI RF RV RB DL DP0 DPB SOK W0 L0 BNE BSS BSR K.
  destruct (ZdSetDictA4.sd_entryA RNG za zf hdr m L HA pv z X S p gh lo sp SA H0 SPL LIH LHM SP47 SP16 SAP RI RF RV RB)
    as (GEO & FP & C56 & CS0 & C48 & C80 & C180 & SZP & SZS & _).
  pose proof GEO as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11 & G12 & G13 & G14 & G15 & G16).
  pose proof SA as SA0.
  destruct SA0 as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & PBf & BL & WR & AP & DI & SH).
  pose proof RG as (_ & _ & _ & _ & SSR & _ & _ & _).
  pose proof DZ as (_ & _ & _ & _ & _ & _ & _ & _ & _ & LW & LP & LH & _ & _).
  pose proof (zlength_nonneg d) as DL0.
   
  pose proof DI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SIHs & _ & SAMs & _).
  unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in SAMs.
  assert (MSS : MemRel.mapped m S 5968).
  { destruct WR as (WRS & _). change ZdRepA.DS_SIZE_A with 5968 in WRS.
    apply ZdDeflRepA.mapped_of_wr_atA; [exact WRS | right; exact SIHs]. }
  assert (SB0 : 0 <= S /\ S + 5968 <= 2 ^ 47) by (clear - SAMs; unfold amem_rng, SHB, HIGHMEM_LO in SAMs; lia).
  assert (C152 : rw_cells psegsAS m (S + 152) [C8 (Z_to_bv 64 (ds_block_start X mod 2 ^ 64))]).
  { rewrite Z_to_bv_mod64.
    apply A_ckitF.rw_of_cell8; [exact (DS6a.ds6a_block_start _ _ _ _ SC)
                              | eapply A_ckitF.mapped_sub'; [exact MSS | clear; lia | clear; lia]
                              | clear - S0; lia | clear - SB0; lia]. }
  assert (C172 : rw_cells psegsAS m (S + 172) [C4 (Z_to_bv 64 (ds_strstart X))]).
  { apply A_ckitF.rw_of_cell4; [exact (DS6a.ds6a_strstart _ _ _ _ SC)
                              | eapply A_ckitF.mapped_sub'; [exact MSS | clear; lia | clear; lia]
                              | clear - S0; lia | clear - SB0; lia]. }
  assert (BNE' : ds_block_start X mod 2 ^ 64 <> ds_strstart X).
  { intros E. apply BNE. change (2 ^ 64) with 18446744073709551616 in E.
    clear - E BSS BSR SSR. Z.div_mod_to_equations. lia. }
  rewrite W0 in C48. rewrite L0 in C180.
   
  destruct BL as (GS & (bw & EBW & GW) & (bp & EBP & GP) & (bh & EBH & GH) & (bb & EBB & GB) & _).
  pose proof (ZdRepLawsA.in_def_blks X) as (IS & IW & IP & IH & IB).
  specialize (IW bw EBW). specialize (IP bp EBP). specialize (IH bh EBH). specialize (IB bb EBB).
  rewrite LW in GW. rewrite LP in GP. rewrite LH in GH.
  pose proof (ZdSetDictBrA.grant_stkA hdr L pv X lo sp _ _ _ H0 SAP IW GW) as KW.
  pose proof (ZdSetDictBrA.grant_stkA hdr L pv X lo sp _ _ _ H0 SAP IP GP) as KP.
  pose proof (ZdSetDictBrA.grant_stkA hdr L pv X lo sp _ _ _ H0 SAP IH GH) as KH.
  pose proof (ZdSetDictBrA.grant_stkA hdr L pv X lo sp _ _ _ H0 SAP IB GB) as KB.
   
  apply (A_sd2F.asdA_bad0_ok RNG F fc sp lo pv S Q m za zf (ds_status X) dp (zlength d)
           (ds_block_start X mod 2 ^ 64) (ds_strstart X)
           x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           GEO FP ST MI RTC C56 CS0 C48 C152 C172 C180 SZP SZS ZA ZF SOK ltac:(clear - DP0 DPB; lia)
           ltac:(clear - DL DL0; lia) ltac:(apply Z.mod_pos_bound; clear; lia) ltac:(clear - SSR; lia) BNE').
  intros m' t0 a1 a2 a4 a5 a6 a7 MU WM MI' RT' ST'.
  set (W1 := [(sp - 304, sp)]) in *.
  assert (BAND1 : forall x, SHB <= x < HIGHMEM_LO -> outside W1 x).
  { intros x Hx. unfold W1. cbn [outside]. clear - Hx G4. repeat split; try exact I; lia. }
  apply (K m' t0 a1 a2 a4 a5 a6 a7); [| exact WM | exact MI' | exact RT' | exact ST' |].
  - eapply munch_weaken; [| exact MU]. intros x Hx.
    apply ZdSetDictA2.outside_appA in Hx as [_ Hx2]. cbn [outside] in Hx2. destruct Hx2 as [Hst _].
    unfold W1. cbn [outside]. clear - Hst SPL. repeat split; try exact I; lia.
  - apply (ZdSetDictA6.srep_keepA za zf hdr m m' L HA pv z X S p gh W1 SA MU WM).
    + unfold W1. cbn [disjoint_from]. clear - G8 SPL. split; [lia | exact I].
    + unfold W1. cbn [disjoint_from]. clear - G12 SPL. split; [lia | exact I].
    + rewrite LW. unfold W1. cbn [disjoint_from]. clear - KW SPL. split; [lia | exact I].
    + rewrite LP. unfold W1. cbn [disjoint_from]. clear - KP SPL. split; [lia | exact I].
    + rewrite LH. unfold W1. cbn [disjoint_from]. clear - KH SPL. split; [lia | exact I].
    + unfold W1. cbn [disjoint_from]. clear - KB SPL. split; [lia | exact I].
    + exact (ZdSetDictA2.dsk_shA_munchA m m' W1 X X S p SH MU BAND1 DI DZ eq_refl eq_refl eq_refl eq_refl).
Qed.

End PathB.
