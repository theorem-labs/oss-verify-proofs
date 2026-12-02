(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Stdio_kit StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShzArithA.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require P_frame_hdr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SegBaseSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ASpPresSAU ArmReadLemA A_minvA ASpKitSAU ASpKitFSAU ASpCloseSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require dsl_frame_hdr_spec_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require Import A_frame_hdrF_spec_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require dsl_fetch_specA_r2_proof A_frame_hdrF_spec_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_tr_regs SAU_S03_L_walk SAU_S03_L0_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg Require Import SAU_S03_L.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation ablk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk.
#[local] Abbreviation ab_addr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr.
#[local] Abbreviation ab_size := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size.

Section L0Proof.
Context {rc : runConstT}.
Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
Variable hp : option zobj -> Z -> Prop.
Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.

 
Lemma frag_L0x_proofSAU : frag_L0x_stmtSAU librep hp AI.
Proof.
  unfold frag_L0x_stmtSAU.
  intros F K SPE RNG d st m s sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 FR fc
         SP FP MI DC BUD.
  destruct MI as (c & MC). apply MemInvAc_iff in MC. destruct MC as (LA & LBL & errv & MO).
  pose proof SP as (AOK & _).
  pose proof (minv_wfcA librep hp AI _ _ _ _ _ c LA LBL errv AOK MO) as WFC.
  pose proof AOK as (_ & _ & _ & AAB & ABT & _ & _ & _ & _ & _ & _ & _ & _ & _ & RV & VIM & VAB & _).
  pose proof MO as (V & REL & _).
  pose proof FP as (_ & _ & _ & _ & _ & FPV & _).
  pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & ESM & EBU & _).
  change (lregsSAU F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
    with (lregs0SAU (ac_sp F) (ac_gp F) SPE (V_A F) (ac_fr F)
            x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31).
  apply (SAU_tr_L0x RNG _ (ac_sp F) (ac_gp F) SPE (V_A F) (ac_fr F) c m FR fc
           x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31).
  - exact VIM.
  - unfold VSIZE, SAU_V_SIZE in *. lia.
  - exact V.
  - exact WFC.
  - exact FPV.
  - rewrite ESM, EBU. exact BUD.
  - cbv beta. rewrite ESM, EBU. reflexivity.
Qed.

  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       ((exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', ((exists b, In b LBL /\ ab3_addr b <= a' < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b)) /\ a = shadow_of a')) ->
       m' (wa a) = m (wa a) /\ (wview psegsAUS m (wa a) <> None -> wview psegsAUS m' (wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.

  Hypothesis GS_FRAME : forall m m', glob_shzSAU m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegsAUS m (wa (shadow_of a)) <> None -> wview psegsAUS m' (wa (shadow_of a)) <> None)) ->
    glob_shzSAU m'.

  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.

 
#[local] Ltac l0sideSAU E1 E2 ESM EBU L2 FP1 BRNG :=
  lazymatch goal with
  | |- amem_rng _ _ => unfold amem_rng, SHB, HIGHMEM_LO; rewrite E1, E2; lia
  | |- ExecF.rng _ _ _ => first [ eapply ExecF.rng_sub'; [exact FP1| unfold ARM_STACK_A in *; lia]
                                | rewrite E1, E2; eapply ExecF.rng_sub'; [exact BRNG| lia] ]
  | |- mv_budget _ < mv_step_max _ => rewrite ESM, EBU; exact L2
  | |- _ => rewrite ?E1, ?E2; unfold V_A, SAU_V_OFF, VSIZE, SAU_V_SIZE, ARM_STACK_A in *; lia
  end.



Lemma frag_L0_proofSAU : frag_L0_stmtSAU librep hp AI.
Proof.
  unfold frag_L0_stmtSAU.
  intros F K SPE RNG d st m s sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 FR fc
         SP FP MI SPR DC LIVE VR.
  destruct MI as (c & MC). apply MemInvAc_iff in MC. destruct MC as (LA & LBL & errv & MO).
  close_ctxSAU F K SPE SP.
  pose proof (minv_wfcA librep hp AI _ _ _ _ _ c LA LBL errv AOK MO) as WFC.
  pose proof (al_top_speSAU F K SPE SP) as ATS.
  pose proof SP as (_ & _ & _ & _ & _ & _ & BUF1 & BUF2 & BUF3 & BSZ & BM8 & PBY & CBY & _).
  pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC
                    & SZ0 & SW & SHZV & GLOB & VHU & PENA & ERRV & SYSC & SBUF & GZB).
  pose proof FP as (FP1 & FP2 & FP3 & FP4 & FP5 & FP6 & FP7 & FP8 & FP9).
  pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & ESM & EBU & _).
  pose proof DC as (DP & DCF & DR & DT & DSM).
  pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog_len _ WF) as PLEN.
  unfold loop_live in LIVE. apply andb_prop in LIVE. destruct LIVE as [L1 L2]. apply Z.ltb_lt in L1. apply Z.ltb_lt in L2.
   
  assert (HbL : In (ac_buf F) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact INB).
  pose proof (V_apart_blk AI F 0 RNG st LA LBL m HP (actx_okA_site F AOK) (ac_buf F) HbL) as VBUF.
  assert (BUFF : exists Ab nb, ab3_addr (ac_buf F) = Ab /\ ab3_size (ac_buf F) = nb
                 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk Ab (Ab + nb) /\ Ab + nb <= ATOP /\ Ab mod 16 = 0
                 /\ ExecF.rng RNG Ab nb
                 /\ ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad Ab) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen (nb + 7))
                 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock_shadow m Ab nb).
  { clear - HP HbL. destruct (ac_buf F) as [[pb Ab] nb] eqn:EB.
    assert (INH : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap pb) Ab nb) (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F)).
    { apply in_or_app. left. apply in_map_iff. exists (pb, Ab, nb). split; [reflexivity|]. exact HbL. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ pb Ab nb HP INH) as (NB & (ABK & N0 & ATP & AL16) & BRNG & BSRNG & ASH & _).
    exists Ab, nb. exact (conj eq_refl (conj eq_refl (conj ABK (conj ATP (conj AL16 (conj BRNG (conj BSRNG ASH))))))). }
  destruct BUFF as (Ab & nb & EAb & Enb & ABK & ATP & AL16 & BRNG & BSRNG & ASH).
  rewrite EAb in BUF1, BUF3, IB1, IB3, VBUF. rewrite Enb in BUF3, BSZ, BM8, IB3, VBUF.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in ABK.
  unfold Prelim.zlength in CUR, PLEN, L1, BUF2, BUF3, IB2, IB3, E2.
   
  assert (PB : u8ro psegsAUS m (mv_prog c) (to_bytes (d_prog d))) by (unfold u8ro; rewrite E1; exact PAY).
  assert (PRE : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_frame_hdr_spec_r2.fetch_pre_r2 (V_A F) c (to_bytes (d_prog d))).
  { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_frame_hdr_spec_r2.fetch_pre_r2. rewrite E1, E2, E3. unfold VSIZE, to_bytes. rewrite length_map.
    split; [exact WFC|]. split; [unfold V_A, SAU_V_OFF; Z.div_mod_to_equations; lia|].
    unfold V_A, SAU_V_OFF, SAU_V_SIZE in *. repeat split.
    1: lia.
    1: lia.
    1: lia.
    1: lia.
    1: lia. }
  assert (SZP : shz0 psegsAUS m (mv_prog c) (mv_prog_len c)).
  { rewrite E1, E2. eapply (shz0_of_ablock_full psegsAUS m Ab nb).
    1: exact ASH. 1: lia. 1: lia. 1: Z.div_mod_to_equations; lia. 1: exact BM8. 1: lia. 1: lia. 1: lia. }
  assert (BSR : ExecF.rng RNG (shadow_of (mv_prog c)) (Z.of_nat (nshz (mv_prog c) (mv_prog_len c)))).
  { rewrite E1, E2. eapply ExecF.rng_sub'; [exact BSRNG|]. rewrite nshz_val by lia. rewrite shadow_of_div.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen, SHB.
    rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
  assert (FSTK : ExecF.rng RNG (ac_lo F) (ac_sp F - ac_lo F)).
  { eapply ExecF.rng_sub'; [exact FP1|]. unfold ARM_STACK_A in *. lia. }
   
  pose proof (frame_hdr_fun_hdrZA (d_prog d) (d_pc d) ltac:(rewrite DP; exact PBY) ltac:(lia)) as HF.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.P_frame_hdr.frame_hdr_fun_bounds (zlength (d_prog d)) (to_bytes (d_prog d)) (d_pc d) ltac:(unfold Prelim.zlength; lia)) as HB.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SegBaseSA.l0_dA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SegBaseSA.hdr_dA.
  destruct (hdrZ (d_prog d) (d_pc d)) as [[raw pc'] fe'] eqn:EH.
  try rewrite EH in HF.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.P_frame_hdr.hdr_raw, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.P_frame_hdr.hdr_pc, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.P_frame_hdr.hdr_fe in HB. rewrite HF in HB. destruct HB as (HB1 & HB2 & HB3).
  assert (ER : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.P_frame_hdr.hdr_raw (mv_prog_len c) (to_bytes (d_prog d)) (mv_pc c) = raw) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.P_frame_hdr.hdr_raw; rewrite E2, E3, HF; reflexivity).
  assert (EPC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.P_frame_hdr.hdr_pc (mv_prog_len c) (to_bytes (d_prog d)) (mv_pc c) = pc') by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.P_frame_hdr.hdr_pc; rewrite E2, E3, HF; reflexivity).
  assert (EFE : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.P_frame_hdr.hdr_fe (mv_prog_len c) (to_bytes (d_prog d)) (mv_pc c) = fe') by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.P_frame_hdr.hdr_fe; rewrite E2, E3, HF; reflexivity).
  cbv beta iota zeta.
   
  change (lregsSAU F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
    with (lregs0SAU (ac_sp F) (ac_gp F) SPE (V_A F) (ac_fr F)
            x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31).
  apply (SAU_tr_L0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.A_frame_hdrF_spec_r2_proof.A_frame_hdrF_spec_r2_proof
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.dsl_fetch_specA_r2_proof.dsl_fetch_specA_r2_proof) RNG _ (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F) (ac_lo F) c (to_bytes (d_prog d))
           m FR fc x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31).
  all: try (first [exact V| exact PB| exact MEMI| exact PRE| exact STK| exact SZP| exact SHZV| exact RV| exact VIM
                  | exact FSTK| exact FP3| exact FP6| exact FP7| exact BSR| exact (proj1 RTC)]).
  all: try (lazymatch goal with |- ExecF.evtF _ _ _ _ => fail | |- forall _, _ => fail | |- _ => idtac end;
            first [ (unfold amem_rng, SHB, HIGHMEM_LO; rewrite E1, E2; clear - ABK IB1 IB2 IB3 AH; lia)
                  | (rewrite E1, E2; eapply ExecF.rng_sub'; [exact BRNG| clear - IB1 IB2 IB3; lia])
                  | l0sideSAU E1 E2 ESM EBU L2 FP1 BRNG ]).
  intros m' y12 y13 y14 y15 y16 y17 V' ST' MU WM MI'.
  change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_frame_hdr_spec_r2.hdr_raw_r2 with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.P_frame_hdr.hdr_raw.
  rewrite ER. apply ExecF.evtF_done.
  exists y12, y13, y14, y15, y16, y17, m'.
  split; [reflexivity|]. split; [lia|].
  eapply (frag_closeSAU librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F K SPE RNG d _ st m m' s sv
            c (l0_vmcSAU c (to_bytes (d_prog d))) LA LBL errv _ (ac_sp F - 80) SP MO SPR MU WM MI' ST').
  all: try reflexivity.
  - constructor; [left; cbn; unfold SAU_V_SIZE; lia|]. constructor; [right; cbn; lia|].
    constructor; [left; cbn; unfold SAU_V_SIZE; lia|]. constructor; [left; cbn; unfold SAU_V_SIZE; lia| constructor].
  - unfold ARM_STACK_A in *. lia.
  - lia.
  - exact V'.
  - unfold l0_vmcSAU. change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_frame_hdr_spec_r2.hdr_post_vmc_r2 with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.P_frame_hdr.hdr_post_vmc.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.P_frame_hdr.hdr_post_vmc. rewrite EPC, EFE. vm_rel_fromA REL.
  - destruct WF; constructor; dvcbnA; try assumption.
    1: clear - HB2 HB3 CUR; unfold Prelim.zlength in *; lia.
    1: lia.
    1: lia.
    1: lia.
    1: lia.
    1: lia.
    1: lia.
  - exact GZB.
Qed.
End L0Proof.
