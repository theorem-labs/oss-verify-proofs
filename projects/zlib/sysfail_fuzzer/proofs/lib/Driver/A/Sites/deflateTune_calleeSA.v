(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Deflate DeflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require Import ZdDeqU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdTwinU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd Require ZdModelU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqSmallU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Zd Require ZdRs14A.   
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd Require ZdRdiPostTPU.   
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.   
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import DSLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require SymAux.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require DS6a RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA A_u32.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdRepA ZdRepLawsA ZdDeflRepA A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites Require deflateTune_calleeSA_contract deflateTune_calleeSA_helpers deflateTune_calleeSA_walk deflateTune_calleeSA_rep.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA.
Local Notation ablk3 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr * Z * Z)%type.

Lemma wrap32_mod4 : forall x, wrap32 x mod 2 ^ (8 * Z.of_nat 4) = x mod 2 ^ (8 * Z.of_nat 4).
Proof.
  intros x. unfold wrap32. change (Z.land x (Z.ones 32) mod 2 ^ (8 * Z.of_nat 4) = x mod 2 ^ (8 * Z.of_nat 4)). rewrite Z.land_ones by lia.
  change (2 ^ (8 * Z.of_nat 4)) with (2 ^ 32). apply Z.mod_mod. lia.
Qed.
Definition deflateTune_calleeSA_stmt : Prop := deflateTune_calleeSA_contract.deflateTune_calleeSA_stmt.
Section TN.
Context {rc : runConstT}.

Theorem atn_twinA : forall (RNG : footprint) (L : N -> option ablk3) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word)
    (fc : bv 32) (ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv good lazy nice chain : Z) (z : zstrm) (X : deflate_state) za zf hdr S p gh,
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z X S p gh -> 0 <= hdr -> 0 < za < 2 ^ 64 -> 0 < zf < 2 ^ 64 ->
  deflateTune_calleeSA_contract.zd_preA m lo sp ra fc deflateTune_calleeSA_contract.TUNE_STACK_A -> deflateTune_calleeSA_contract.stk_apartA L pv X lo sp ->
  deflateTune_calleeSA_contract.zd_fpA RNG m L pv X sp deflateTune_calleeSA_contract.TUNE_STACK_A -> deflateStateCheck X = false ->
  evtF psegsAS RNG
    (fun ms' => let '(ds', rcv) := deflateTune_m X good lazy nice chain in
       deflateTune_calleeSA_contract.zd_retA F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
         (ZdDeflRepA.blk_ivlsA L (LibRepA.def_blksA X)) deflateTune_calleeSA_contract.TUNE_STACK_A m rcv
         (fun m' => ZdRepA.srep_defA0_hz za zf hdr m' L HA pv z ds') ms')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 good) (Z_to_bv 64 lazy) (Z_to_bv 64 nice)
             (Z_to_bv 64 chain) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrAS.f_deflateTune) fc None m (seg_rom psegsAS)).
Proof.
  intros RNG L HA m F fc ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    lo pv good lazy nice chain z X za zf hdr S p gh SA H0 ZA ZF
    (MI & RTC & ST & SPL & LIH & LHM & SP47 & SP16 & SSH & RA2 & FRM) SAP (RI & RS & RF & RV & RB) CHK.
  unfold deflateTune_calleeSA_contract.stk_apartA in SAP.
  unfold deflateTune_calleeSA_contract.TUNE_STACK_A in SPL, SSH, RF.
  set (spz := bv_unsigned sp) in *.
  assert (ESP : sp = Z_to_bv 64 spz) by (unfold spz; symmetry; apply Z_to_bv_bv_unsigned).
  pose proof (proj1 (ZdModelU.deflateStateCheck_false X) CHK) as SOK.
  destruct (deflateTune_calleeSA_rep.atn_entryA RNG za zf hdr m L HA pv z X S p gh lo spz SA H0 SPL LIH LHM SP47 SP16 SAP RI RF RV RB)
    as (GEO & FP & ZSc & SCc & C188 & C192 & C204 & C208 & SZP & SZS).

  pose proof SA as SA0.
  destruct SA0 as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & PB & BL & WR & AP & DI & SH).
  pose proof DI as DI0.
  destruct DI0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SIH & S47 & SAM & _ & _ & _ & _ & _ & _ & _ & _
                   & _ & _ & _ & _ & _ & _ & _ & BAM & STI & STA & _ & _).
  rewrite PS in STI, STA.
  unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in S47, SAM.
  pose proof BL as BL0. destruct BL0 as (GS & (bw & EBW & GW) & (bp & EBP & GP) & (bh & EBH & GH) & (bb & EBB & GB) & _).
  pose proof (ZdRepLawsA.in_def_blks X) as (IS & IW & IP & IH & IB).
  specialize (IW bw EBW). specialize (IP bp EBP). specialize (IH bh EBH). specialize (IB bb EBB).
  pose proof AP as AP0. unfold ZdRepA.dsk_apartA in AP0.
  change ZdRepA.DS_SIZE_A with 5968 in GS, AP0.
  cbn [ZdRepA.all_apartA] in AP0. destruct AP0 as (AV & AS & _).
  apply Forall_cons_iff in AV as [AVS _].
  apply Forall_cons_iff in AS as [ASW AS]. apply Forall_cons_iff in AS as [ASP AS].
  apply Forall_cons_iff in AS as [ASH AS]. apply Forall_cons_iff in AS as [ASB _].
  cbn [fst snd] in AVS, ASW, ASP, ASH, ASB.
  pose proof (deflateTune_calleeSA_helpers.grant_stkA hdr L pv X lo spz _ _ _ H0 SAP IS GS) as KS.
  pose proof (deflateTune_calleeSA_helpers.grant_stkA hdr L pv X lo spz _ _ _ H0 SAP IW GW) as KW.
  pose proof (deflateTune_calleeSA_helpers.grant_stkA hdr L pv X lo spz _ _ _ H0 SAP IP GP) as KP.
  pose proof (deflateTune_calleeSA_helpers.grant_stkA hdr L pv X lo spz _ _ _ H0 SAP IH GH) as KH.
  pose proof (deflateTune_calleeSA_helpers.grant_stkA hdr L pv X lo spz _ _ _ H0 SAP IB GB) as KB.
  assert (KV : pv >= spz \/ pv + 112 <= lo).
  { unfold deflateTune_calleeSA_contract.strm_ivlsA in SAP. apply Forall_cons_iff in SAP as [SV _]. cbn [fst snd] in SV. exact SV. }
  destruct (ZdDeflRepA.grant_in_blkA hdr L _ _ S 5968 H0 IS GS) as (lS & hS & IBS & LS1 & LS2 & _).
  pose proof SAM as SAMu. pose proof STA as STAu. unfold amem_rng in SAMu, STAu.
  unfold stk_shz0 in SSH.
  assert (BAND : forall x, SHB <= x < HIGHMEM_LO ->
                 outside [(spz - 16, spz); (S + 188, S + 196); (S + 204, S + 212)] x).
  { intros x Hx. cbn [outside]. clear - Hx LHM SPL SAMu. repeat split; try exact I; lia. }

  unfold deflateTune_m. rewrite CHK. cbv beta iota zeta.
  match goal with |- evtF _ _ ?Q0 _ => set (QQ := Q0) end. rewrite ESP.
  apply (deflateTune_calleeSA_walk.atn_walkA RNG F fc spz lo pv S QQ m za zf (ds_status X) good lazy nice chain _ _ _ _
           ra gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           GEO FP ST MI RTC ZSc SCc C188 C192 C204 C208 SZP SZS ZA ZF SOK).
  intros m' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 MU WM MI' RT' ST' D188 D192 D204 D208.
  unfold QQ. rewrite <- ESP.
  unfold deflateTune_calleeSA_contract.zd_retA.
  exists y5, y6, y7, y11, y12, y13, y14, y15, y16, y17, t3, t4, t5, t6, fc, m'.
  change (bv_unsigned sp) with spz.
  split; [reflexivity|]. split; [exact FRM|]. split; [unfold Z_OK; clear; lia|].
  split.
  { eapply munch_weaken; [| exact MU]. intros x Hx. apply ZdLiftKitA.outside_appA in Hx as [Hx1 Hx2].
    pose proof (ZdLiftKitA.outside_inA _ _ _ _ Hx1 IBS) as NS.
    cbn [outside] in Hx2 |- *. destruct Hx2 as (Hl & _). clear - Hl NS LS1 LS2 SPL.
    repeat split; try exact I; lia. }
  split; [exact WM|]. split; [exact MI'|]. split; [exact RT'|]. split; [exact ST'|].
  split.
  { unfold stk_shz0, deflateTune_calleeSA_contract.TUNE_STACK_A.
    exact (A_u32.shz0_munch psegsAS _ m m' (spz - 16) 16 ltac:(clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia)
             ltac:(clear - SP47; lia) ltac:(clear; lia) BAND SSH MU). }
  exists S, p, gh.
  apply (deflateTune_calleeSA_rep.srep_tuneA za zf hdr m m' L HA pv z X S p gh _ _ _ _ _ SA MU WM).
  - cbn [disjoint_from]. clear - KV AVS SPL. repeat split; lia.
  - cbn [disjoint_from]. clear - KS SPL. repeat split; lia.
  - cbn [disjoint_from]. clear - KS SPL. repeat split; lia.
  - cbn [disjoint_from]. clear - KS SPL. repeat split; lia.
  - cbn [disjoint_from]. clear - KW ASW SPL. repeat split; lia.
  - cbn [disjoint_from]. clear - KP ASP SPL. repeat split; lia.
  - cbn [disjoint_from]. clear - KH ASH SPL. repeat split; lia.
  - cbn [disjoint_from]. clear - KB ASB SPL. repeat split; lia.
  - exact (deflateTune_calleeSA_helpers.dsk_shA_munchA m m' _ X X S p SH MU BAND DI DZ eq_refl eq_refl eq_refl eq_refl).
  - eapply SymAux.cell_mod; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdDeflRepA.rw4_cellA _ _ _ D188) | apply wrap32_mod4].
  - eapply SymAux.cell_mod; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdDeflRepA.rw4_cellA _ _ _ D192) | apply wrap32_mod4].
  - eapply SymAux.cell_mod; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdDeflRepA.rw4_cellA _ _ _ D204) | apply wrap32_mod4].
  - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdDeflRepA.rw4_cellA _ _ _ D208).
Qed.

Theorem deflateTune_calleeSA_ok : deflateTune_calleeSA_stmt.
Proof.
  unfold deflateTune_calleeSA_stmt, deflateTune_calleeSA_contract.deflateTune_calleeSA_stmt.
  intros RNG L HA m F fc ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    lo pv good lazy nice chain z ds SR ZP SAP FPA G1 G2 G3 G4 G5.
  destruct SR as (ds2 & DQ & (S & p & gh & SAt) & R4a & R4b & R4c & RDX).
  pose proof (conj R4a (conj R4b R4c)) as R4.
  pose proof R4 as (_ & (CHK & _) & _).
  destruct (ZdDeqSmallU.deq_tune_ok ds ds2 good lazy nice chain DQ) as (ERC & DQF).
  assert (EST : ds_status ds2 = ds_status ds) by ZdTwinU.deq_eq DQ.
  assert (EDB : LibRepA.def_blksA ds2 = LibRepA.def_blksA ds) by exact (deflateTune_calleeSA_helpers.def_blksA_deq _ _ DQ).
  assert (EIV : deflateTune_calleeSA_contract.strm_ivlsA L pv ds2 = deflateTune_calleeSA_contract.strm_ivlsA L pv ds)
    by (unfold deflateTune_calleeSA_contract.strm_ivlsA; rewrite EDB; reflexivity).
  assert (SAPX : deflateTune_calleeSA_contract.stk_apartA L pv ds2 lo sp) by (unfold deflateTune_calleeSA_contract.stk_apartA in *; rewrite EIV; exact SAP).
  assert (FPX : deflateTune_calleeSA_contract.zd_fpA RNG m L pv ds2 sp deflateTune_calleeSA_contract.TUNE_STACK_A)
    by (unfold deflateTune_calleeSA_contract.zd_fpA in *; rewrite EDB; exact FPA).
  assert (CHKX : deflateStateCheck ds2 = false) by (unfold deflateStateCheck; rewrite EST; exact CHK).
  assert (H0 : 0 <= ZRepA.hka_hdr ZRepA.HKA_FA) by (cbn; unfold A_hookStmt.HOOK_HDR_A; lia).
  assert (ZA : 0 < ZRepA.hka_za ZRepA.HKA_FA < 2 ^ 64) by (cbn; unfold A_hookStmt.A_FA_ZALLOC; lia).
  assert (ZF : 0 < ZRepA.hka_zf ZRepA.HKA_FA < 2 ^ 64) by (cbn; unfold A_hookStmt.A_FA_ZFREE; lia).
  eapply evtF_mono.
  { exact (atn_twinA RNG L HA m F fc ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6 lo pv good lazy nice chain z ds2 _ _ _ S p gh SAt H0 ZA ZF ZP SAPX FPX CHKX). }
  intros ms' H. cbv beta in H.
  rewrite (surjective_pairing (deflateTune_m ds2 good lazy nice chain)) in H.
  rewrite (surjective_pairing (deflateTune_m ds good lazy nice chain)).
  cbv beta iota in H |- *.
  rewrite EDB in H. rewrite ERC.
  pose proof (ZdRs14A.RS_tuneA ds good lazy nice chain R4 G3) as R4'. cbv zeta in R4'.
  pose proof (ZdRdiPostTPU.rdi_tune ds z good lazy nice chain R4 RDX G1 G2 G3 G4 G5) as RD'.
  eapply deflateTune_calleeSA_helpers.zd_retA_mono; [exact H |]. intros m' SAm.
  exists (fst (deflateTune_m ds2 good lazy nice chain)).
  split; [exact DQF|]. split; [exact SAm|].
  destruct R4' as (Q1 & Q2 & Q3). exact (conj Q1 (conj Q2 (conj Q3 RD'))).
Qed.
End TN.
