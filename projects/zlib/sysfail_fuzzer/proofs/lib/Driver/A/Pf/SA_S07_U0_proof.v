(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit RtCellsA Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Stdio_kit StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRepA DslPrimD DslRunD DslRunDFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require PenvA TrampSysStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS SegBaseSA DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_frame_hdr P_tr_U0_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASpPresSA ArmReadLemA A_minvA ASpKitSA ASpKitFSA ASpCloseSA ASpKitSSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_frame_hdrF SA_tr_J SA_tr_U0 A_fr_U0p A_runsiteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_zallocA A_nsiteS A_vsiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_fmts Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require FrameOccA FrameA CalleeSnp6a CalleeFw6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require FrameFlagA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require RelroLawsAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_vnote.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Seg Require Import SA_S07_U0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Module PL := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.

Section U0ProofSA.
Context {rc : runConstT}.
Variable RESV : list (Z * Z).
Variable zstepS    : N -> MD PStateA aptrA zt zobj Z.
Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
Variable zkill_gz  : GzStateS.gzst -> MD PStateA aptrA zt zobj unit.
Variable zser_def  : zt -> Z -> zstrm -> deflate_state -> list Z.
Variable zser_inf  : zt -> Z -> zstrm -> inflate_state -> list Z.
Variable zser_gz   : zt -> Z -> GzStateS.gzst -> list Z.
Variable zser_fd   : zt -> Z -> list Z.
Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
Variable hp : option zobj -> Z -> Prop.
Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.

  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       ((exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', ((exists b, In b LBL /\ ab3_addr b <= a' < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b)) /\ a = shadow_of a')) ->
       m' (wa a) = m (wa a) /\ (wview psegsAS m (wa a) <> None -> wview psegsAS m' (wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.

  Hypothesis GS_FRAME : forall m m', glob_shzSA m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegsAS m (wa (shadow_of a)) <> None -> wview psegsAS m' (wa (shadow_of a)) <> None)) ->
    glob_shzSA m'.

  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
   
  Hypothesis ACI_DSLC : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
                                    /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.RelroLawsAS.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.RelroLawsAS.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis GS_SHO : forall L RNG st LB m, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m ->
    u8ro psegsAS m (shadow_of AddrAS.d_stdout) [Z_to_bv 8 0].
  Hypothesis FREL : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameA.fake_release_a
                      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI).
  Hypothesis RTMS : forall L RNG st LB m, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.rt_real_memset m.
  Hypothesis HSM0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameOccA.stack_malloc_occ6a
                      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI) 0.
  Hypothesis HSM : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameOccA.stack_malloc_occ6a
                     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI) 3.
  Hypothesis VSN : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeSnp6a.vsnprintf_run6a.
  Hypothesis FWR : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeFw6a.fwrite_run6a psa_so set_so_psa.
  Hypothesis FFLAG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.FrameFlagA.fake_flag_a AI.

Lemma frag_U0_proofSA :
  frag_U0_stmtSA RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI.
Proof.
  unfold frag_U0_stmtSA.
  intros F K SPE RNG d st m k s sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31 FR fc
         SP FP MI SPR SINV DC PCLT ROOM FRM.
  destruct MI as (c & MC). apply MemInvAc_iff in MC. destruct MC as (LA & LBL & errv & MO).
  close_ctxSA F K SPE SP.
  pose proof (minv_wfcA librep hp AI _ _ _ _ _ c LA LBL errv AOK MO) as WFC.
  pose proof (al_top_speSA F K SPE SP) as ATS.
  pose proof SP as (_ & _ & _ & _ & _ & _ & BUF1 & BUF2 & BUF3 & BSZ & BM8 & PBY & CBY & _).
  pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC
                    & SZ0 & SW & SHZV & GLOB & VHU & PENA & ERRV & SYSC & SBUF & GZT).
   
  assert (GZB : forall i g, (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d) g)
    by (first [exact GZT | exact (proj1 GZT)]).
  pose proof FP as (FP1 & FP2 & FP3 & FP4 & FP5 & FP6 & FP7 & FP8 & FP9).
  pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & _).
  pose proof DC as (DP & DCF & DR & DT & DSM).
  pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog_len _ WF) as PLEN. pose proof (vw_n_chk _ WF) as RCHK.
  pose proof (vw_n_fail _ WF) as RFAIL. pose proof (vw_step_max _ WF) as RSM. pose proof (vw_out_bytes _ WF) as ROB.
  destruct ROOM as (RM1 & RM2 & RM3 & RM4 & RM5).
  pose proof PCLT as PCLTu.
   
  assert (HbL : In (ac_buf F) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact INB).
  pose proof (V_apart_blk AI F 0 RNG st LA LBL m HP (actx_okA_site F AOK) (ac_buf F) HbL) as VBUF.
  assert (BUFF : exists Ab nb, ab3_addr (ac_buf F) = Ab /\ ab3_size (ac_buf F) = nb
                 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk Ab (Ab + nb) /\ Ab + nb <= ATOP /\ Ab mod 16 = 0
                 /\ ExecF.rng RNG Ab nb
                 /\ ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad Ab) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen (nb + 7))
                 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock_shadow m Ab nb).
  { clear - HP HbL. destruct (ac_buf F) as [[pb Ab] nb] eqn:EB.
    assert (INH : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap pb) Ab nb) (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F)).
    { apply in_or_app. left. apply in_map_iff. exists (pb, Ab, nb). split; [reflexivity|]. exact HbL. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ pb Ab nb HP INH) as (NB & (ABK & N0 & ATP & AL16) & BRNG & BSRNG & ASH & _).
    exists Ab, nb. exact (conj eq_refl (conj eq_refl (conj ABK (conj ATP (conj AL16 (conj BRNG (conj BSRNG ASH))))))). }
  destruct BUFF as (Ab & nb & EAb & Enb & ABK & ATP & AL16 & BRNG & BSRNG & ASH).
  rewrite EAb in BUF1, BUF3, IB1, IB3, VBUF. rewrite Enb in BUF3, BSZ, BM8, IB3, VBUF.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in ABK.
  unfold Prelim.zlength in CUR, PLEN, PCLTu, BUF2, BUF3, IB2, IB3, E2.
   
  assert (PB : u8ro psegsAS m (mv_prog c) (to_bytes (d_prog d))) by (unfold u8ro; rewrite E1; exact PAY).
  assert (PRE : fetch_pre (V_A F) c (to_bytes (d_prog d))).
  { unfold fetch_pre. rewrite E1, E2, E3. unfold VSIZE, to_bytes. rewrite length_map.
    split; [exact WFC|]. split; [unfold V_A, SA_V_OFF; Z.div_mod_to_equations; lia|].
    unfold V_A, SA_V_OFF, SA_V_SIZE in *. repeat split.
    all: clear - ALO ALS VLO AL AH ATP ABK AL16 IB1 IB2 IB3 BUF1 BUF2 BUF3 BSZ BM8 CUR PLEN PCLTu FR32 F0 RV VIM VAB AAB AB47 FKF VBUF.
    all: unfold ARM_STACK_A in *; lia. }
  assert (SZP : shz0 psegsAS m (mv_prog c) (mv_prog_len c)).
  { rewrite E1, E2. eapply (shz0_of_ablock_full psegsAS m Ab nb).
    1: exact ASH.
    all: clear - ABK AL16 IB1 IB2 IB3 BUF1 BUF2 BUF3 BSZ BM8 CUR PCLTu PLEN AL AH ATP.
    1: lia. 1: lia. 1: Z.div_mod_to_equations; lia. 1: exact BM8. 1: lia. 1: lia. 1: lia. }
  assert (BSR : ExecF.rng RNG (shadow_of (mv_prog c)) (Z.of_nat (nshz (mv_prog c) (mv_prog_len c)))).
  { rewrite E1, E2. eapply ExecF.rng_sub'; [exact BSRNG|].
    rewrite nshz_val by (clear - ABK AL16 IB1 IB2 IB3 BUF1 BUF2 BUF3 CUR PCLTu PLEN AL AH; lia). rewrite shadow_of_div.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen, SHB.
    clear - ABK AL16 IB1 IB2 IB3 BUF1 BUF2 BUF3 BSZ BM8 CUR PCLTu PLEN AL AH ATP.
    rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
  assert (FSTK : ExecF.rng RNG (ac_lo F) (ac_sp F - ac_lo F)).
  { eapply ExecF.rng_sub'; [exact FP1|]. clear - ATS CS. lia. }
   
  unfold dsl_unreachedD.
  eapply (implMDA_bind_evalA RNG getD _ d d d st); [reflexivity|]. cbv beta.
  replace (zlength (d_prog d) <=? d_pc d) with false by (symmetry; apply Z.leb_gt; exact PCLT).
  pose proof (uloop_fun_total (length (d_prog d)) 0 d (vw_prog _ WF)) as ULT.
  specialize (ULT ltac:(clear - CUR; lia)). specialize (ULT ltac:(unfold Prelim.zlength; clear - CUR; lia)).
  destruct ULT as [[n' d'] UL].
  destruct (uloop_fun_frame _ _ _ _ _ (vw_prog _ WF) ltac:(clear - CUR; lia) UL) as ([UE UP UC] & NB & UPE).
  pose proof (uloop_simA hp (length (d_prog d)) 0 d c (ac_pay F) (ac_cfg F) n' d' REL WF) as USM.
  specialize (USM ltac:(unfold Prelim.zlength; clear - CUR PCLTu; lia)). specialize (USM (Z.le_refl 0)).
  destruct (USM UL) as (c' & UV & REL' & WF').
  pose proof (uloopv_facts (length (d_prog d)) c (to_bytes (d_prog d)) 0 WFC) as UF.
  specialize (UF ltac:(rewrite E2, E3; clear - CUR PCLTu; lia)). specialize (UF (Z.le_refl 0)).
  specialize (UF ltac:(rewrite E2, E3; clear - CUR; lia)).
  rewrite UV in UF. cbn [fst snd] in UF. destruct UF as (UF1 & WFC' & UF3 & UF4 & UF5 & UF6 & UF7 & UF8 & UF9 & UF10 & UF11).
  eapply (implMDA_bind_evalA RNG _ _ d n' d' st); [rewrite unreached_loopD_eq, UL; reflexivity|].
   
  assert (EQS : d_n_chk d' = d_n_chk d /\ d_n_fail d' = d_n_fail d /\ d_step_max d' = d_step_max d /\ d_out_bytes d' = d_out_bytes d
                /\ d_arena d' = d_arena d /\ d_h d' = d_h d /\ d_t d' = d_t d /\ d_blocks d' = d_blocks d /\ d_prog d' = d_prog d
                /\ d_cfg d' = d_cfg d /\ d_sched32 d' = d_sched32 d /\ d_alloc_n d' = d_alloc_n d /\ d_repeats d' = d_repeats d
                /\ d_terse d' = d_terse d /\ d_steps d' = d_steps d).
  { rewrite UE. dvcbnA. repeat split; reflexivity. }
  destruct EQS as (QE1 & QE2 & QE3 & QE4 & QE5 & QE6 & QE7 & QE8 & QE9 & QE10 & QE11 & QE12 & QE13 & QE14 & QE15).
  assert (GZ' : forall i g, (i < 16)%N -> h_p (nthN i (d_h d') h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d') g).
  { intros i g Hi Hg. rewrite QE15. rewrite QE6 in Hg. exact (GZB i g Hi Hg). }
   
  apply A_zallocA.implMDA_prefix.
  change (lregsSA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31)
    with (lregs0S (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F)
            x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31).
  apply SA_tr_U0_head.
  eapply (SA_tr_U0_loop (length (d_prog d)) RNG _ (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F) (ac_lo F) 0 c (to_bytes (d_prog d))
            m FR fc).
  all: try (first [exact V| exact PB| exact MEMI| exact PRE| exact STK| exact SZP| exact SHZV| exact RV| exact VIM
                  | exact FSTK| exact FP3| exact FP6| exact FP7| exact BSR| exact (proj1 RTC)]).
  all: try (lazymatch goal with |- ExecF.evtF _ _ _ _ => fail | |- forall _, _ => fail | |- _ => idtac end;
            first [ (unfold amem_rng, SHB, HIGHMEM_LO; rewrite E1, E2; clear - ABK IB1 IB2 IB3 AH; lia)
                  | (rewrite E1, E2; eapply ExecF.rng_sub'; [exact BRNG| clear - IB1 IB2 IB3; lia])
                  | (rewrite ?E1, ?E2, ?E3;
                     clear - ALO ALS VLO AL AH ATP ABK AL16 IB1 IB2 IB3 BUF1 BUF2 BUF3 CUR PCLTu PLEN RV VIM AAB AB47 VBUF;
                     unfold V_A, SA_V_OFF, VSIZE, SA_V_SIZE, ARM_STACK_A in *; lia) ]).
  intros m' y1 y5 y6 y10 y11 y12 y13 y14 y15 y16 y17. rewrite UV. intros V' ST' MU' WM' MI'.
  eapply (SA_tr_U0_tail RNG _ (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F) n' c' m' FR fc);
    [exact VIM| | | | | exact V'| exact WFC'| exact MI'| exact FP6| |].
  1: (clear - VLO ALS AAB AB47; unfold VSIZE, V_A, SA_V_OFF, SA_V_SIZE, ARM_STACK_A in *; lia).
  1: (clear - NB; lia).
  1: (rewrite UF7, E18; clear - RCHK NB PLEN; lia).
  1: (rewrite UF8, E19; clear - RFAIL NB PLEN; lia).
  -  
    intros N0. apply ExecF.evtF_done. rewrite N0. cbv beta. rewrite Z.eqb_refl. cbv iota.
    unfold DslPrimD.ret, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.retD. apply ImplAKit.implMDA_ret.
    apply ExecF.evtF_done. split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_refl|].
    assert (CL : MemInvA librep hp AI F RNG d' st m' /\ sprivSA F SPE k s sv m' /\ presFA AI F (winFSA F SPE) m m').
    { eapply (frag_closeSA librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F K SPE RNG d d' st m m' k s sv
                c c' LA LBL errv _ (ac_sp F - 16) SP MO SPR MU' WM' MI' ST').
      - constructor; [left; cbn; unfold SA_V_SIZE; lia|]. constructor; [right; cbn; lia| constructor].
      - unfold ARM_STACK_A in *. lia.
      - lia.
      - exact V'.
      - exact REL'.
      - exact WF'.
      - exact UF10.
      - exact UF6.
      - exact QE5.
      - exact QE6.
      - exact QE7.
      - exact QE8.
      - exact QE9.
      - exact QE10.
      - exact QE11.
      - exact QE12.
      - exact GZ'. }
    destruct CL as (CL1 & CL2 & CL3).
    exists y1, y5, y6, x7, y10, y11, y12, y13, y14, y15, y16, y17, x19, (Z_to_bv 64 0), x21, x28, x29, x30, x31, FR, fc, m'.
    split; [reflexivity|]. split; [exact FRM|]. split; [exact CL1|]. split; [exact CL2| exact CL3].
  -  
    intros m'' NZ V'' MU'' WM'' MI''. apply ExecF.evtF_done. cbv beta.
    replace (n' =? 0) with false by (symmetry; apply Z.eqb_neq; exact NZ). cbv iota.
    apply implMDA_modify_bindU0. cbv beta.
    eapply (implMDA_bind_evalA RNG getD); [reflexivity|]. cbv beta.
    set (d2 := sd_failed (sd_n_fail (sd_n_chk d' (d_n_chk d' + n')) (d_n_fail d' + n')) true).
    assert (MUall : munch [(V_A F + 16, V_A F + 40); (ac_sp F - 16, ac_sp F); (V_A F + 120, V_A F + 140)] m m'').
    { eapply munch_trans; [eapply munch_weaken; [| exact MU']| eapply munch_weaken; [| exact MU'']];
        unfold sub_fp; cbn [outside]; intros x Hx; clear - Hx; lia. }
    assert (WMall : wmono psegsAS m m'') by (eapply wmono_trans; [exact WM'| exact WM'']).
    assert (ST'' : stk psegsAS m'' (ac_lo F) (ac_sp F)).
    { eapply stk_transport_disjoint; [exact ST'| exact MU''| exact WM''|]. cbn [disjoint_from]. split; [| exact I].
      unfold V_A, SA_V_OFF, SA_V_SIZE in *. lia. }
    assert (REL2 : vm_rel hp (ac_pay F) (ac_cfg F) d2 (utail_vmc c' n')).
    { clear - REL'. subst d2. unfold utail_vmc. vm_rel_fromA REL'. }
    assert (WF2 : vm_wf d2).
    { assert (C1 : 0 <= d_n_chk d' + n' < 2^63) by (clear - RCHK RM1 NB QE1 PLEN; unfold Prelim.zlength in *; lia).
      assert (C2 : 0 <= d_n_fail d' + n' < 2^63) by (clear - RFAIL RM2 NB QE2 PLEN; unfold Prelim.zlength in *; lia).
      clear - WF' C1 C2. subst d2. destruct WF'; constructor; dvcbnA; try assumption; lia. }
    assert (CL : MemInvA librep hp AI F RNG d2 st m'' /\ sprivSA F SPE k s sv m'' /\ presFA AI F (winFSA F SPE) m m'').
    { eapply (frag_closeSA librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F K SPE RNG d d2 st m m'' k s sv
                c (utail_vmc c' n') LA LBL errv _ (ac_sp F - 16) SP MO SPR MUall WMall MI'' ST'').
      - constructor; [left; cbn; unfold SA_V_SIZE; lia|]. constructor; [right; cbn; lia|].
        constructor; [left; cbn; unfold SA_V_SIZE; lia| constructor].
      - unfold ARM_STACK_A in *. lia.
      - lia.
      - exact V''.
      - exact REL2.
      - exact WF2.
      - unfold utail_vmc; cbn [mv_arena]; exact UF10.
      - unfold utail_vmc; cbn [mv_h]; exact UF6.
      - subst d2; dvcbnA; exact QE5.
      - subst d2; dvcbnA; exact QE6.
      - subst d2; dvcbnA; exact QE7.
      - subst d2; dvcbnA; exact QE8.
      - subst d2; dvcbnA; exact QE9.
      - subst d2; dvcbnA; exact QE10.
      - subst d2; dvcbnA; exact QE11.
      - subst d2; dvcbnA; exact QE12.
      - subst d2; dvcbnA; exact GZ'. }
    destruct CL as ((c3 & MC3) & SPR2 & PR2).
    assert (SMX : d_step_max d2 = d_step_max d) by (subst d2; dvcbnA; exact QE3).
    assert (OB2 : d_out_bytes d2 + 239 < 2^63) by (subst d2; dvcbnA; rewrite QE4; clear - RM3; lia).
    pose proof (udecZ_lenU0 n') as LN1. pose proof (udecZ_lenU0 (d_step_max d2)) as LN2.
     
    pose proof (run_ctx_siteSA F K SPE SP) as RS.
    pose proof (fpA_runSA F K SPE RNG SP FP) as FPR.
    pose proof (minvc_to_runSA librep hp AI F K SPE k s sv RNG d2 st m'' c3 SP SPR2 MC3) as MCR.
    pose proof MC3 as MC3o. apply MemInvAc_iff in MC3o. destruct MC3o as (LA3 & LBL3 & errv3 & MO3).
    pose proof MO3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & STK3 & _ & _ & SZ03 & SW03 & _).
    assert (SM3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 3).
    { destruct SMF3 as (p1 & p2 & H1 & H2 & _ & N1 & _). exists p1. split; [exact H1| exact N1]. }
    unfold lregs0S.
    eapply ImplAKit.implMDA_mono.
    { eapply (A_vsiteA.vnote_siteA librep hp AI LR_FRAME LR_VM GS_FRAME ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV
                ACI_FILE ACI_BUF GS_SHO FREL RTMS HSM0 HSM VSN FWR FFLAG (run_ctxSA F) RNG d2 st m'' c3
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_fmts.FMT_expect_unreached _
                [PL.PA_lu n'; PL.PA_lu (d_step_max d2)] AddrAS.d___str__35 (ac_sp F) []).
      - exact RS.
      - exact FPR.
      - exact MCR.
      - exact SMF0.
      - exact SM3.
      - cbn [run_ctxSA ac_sp]. unfold ARM_STACK_A, A_nsiteS.NOTE_STACK_A. lia.
      - cbn [run_ctxSA ac_sp]. unfold zlength. cbn [length]. lia.
      - clear - Q1. Z.div_mod_to_equations. lia.
      - cbn [u64s]. split; [clear - ALO ALS AL; unfold ARM_STACK_A in *; lia|].
        split; [cbn [length]; clear - AAB AB47; lia|].
        intros i Hi. cbn [length] in Hi. lia.
      - vm_compute. reflexivity.
      - cbn [A_nsiteS.args_staticA A_nsiteS.arg_staticA app].
        rewrite !unsigned_lit by (pose proof (wf_step_max c' WFC') as R; unfold zu64 in R; unfold utail_vmc; cbn [mv_step_max];
                                  clear - R NB PLEN; unfold Prelim.zlength in *; lia).
        unfold utail_vmc. cbn [mv_step_max]. rewrite UF9, E10, SMX. clear - NB PLEN RSM. unfold Prelim.zlength in *.
        repeat split; try exact I; lia.
      - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_lines.line_expect_unreached;
          [clear - NB PLEN; unfold Prelim.zlength in *; lia|].
        rewrite SMX. clear - RSM. lia.
      - vm_compute. reflexivity.
      - unfold zlength. rewrite !length_app. cbn [length DslBytes.s String.length Ascii.N_of_ascii]. clear - LN1 LN2. lia.
      - repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [clear - LN1; lia|]| apply bytes_ok_nil].
      - exact OB2.
      - exact FRM. }
    cbv beta. intros [[] d3] st3 RNG3 ms3 (LE3 & PO).
    destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR3 & fc3 & m3 & EMS & FRM3 & ED3
                    & MI3 & PR3 & MUN3 & WMN3 & KP3).
    cbn [snd] in MI3, ED3.
    assert (RPC : ret_pc (Z_to_bv 64 SA_TD_HEAD) = Z_to_bv 64 SA_TD_HEAD).
    { apply ret_pc_even.
      - unfold SA_TD_HEAD. lia.
      - unfold SA_TD_HEAD. Z.div_mod_to_equations. lia. }
    split; [exact LE3|].
    exists (Z_to_bv 64 SA_TD_HEAD), t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, x19, (Z_to_bv 64 n'), x21, t3, t4, t5, t6, FR3, fc3, m3.
    split; [rewrite EMS; rewrite RPC; reflexivity|]. split; [exact FRM3|].
    split; [eexists; exact (minvc_from_runSA librep hp AI F K SPE RNG3 d3 st3 m'' m3 _ (ac_sp F) SP (Z.le_refl _)
                              STK3 SZ03 SW03 MUN3 WMN3 MI3)|].
    pose proof (presFA_from_runSA AI F K SPE m'' m3 (ac_sp F) SP (Z.le_refl _) PR3 MUN3 WMN3 KP3) as PRV.
    split; [exact (sprivSA_presFA AI F K SPE (winVA F) k s sv m'' m3 SP SPR2 PRV (win_privSA_winVA F K SPE SP))|].
    eapply (presFA_trans AI F (winFSA F SPE) m m'' m3 PR2).
    eapply presFA_weaken; [exact PRV|]. intros a Ha. exact (winVA_winFSA F SPE a Ha).
Qed.
End U0ProofSA.
