(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState.
Import -(notations) DslZlibS.
From Stdlib Require Import String.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem
  Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFake_iface AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA ImplA ImplAKit FrameOccA CalleeR6a CalleeSnp6a CalleeFw6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame SASpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASpPresSA A_minvA ASpKitSA ASpKitBSA ASpKitSSA ASpKitFSA SA_tr_J
  SA_tr_RE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_zallocA SA_s0kit SA_snpkit SA_tr_S0 ShadowKitA SA_s0win.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_fmts Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SegBaseSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Seg Require Import SA_S10_SRE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import SA_fr_S0.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require AsanCalleeR6a CalleeSnp6aP AsanFwrite6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Seg Require Import SA_S10_SREK.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation mkABlockA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock.
#[local] Abbreviation ABFakeA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake.
#[local] Abbreviation fk_fsizeA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.

 
Local Ltac dvcbn :=
  cbn [d_prog d_pc d_op_off d_fe d_cfg d_repeats d_terse d_step_max d_budget d_steps d_n_ok d_n_liberr d_n_skip d_saw_liberr d_last_rc
       d_n_chk d_n_fail d_failed d_alloc_base d_out_bytes d_out_written d_digest d_out d_rng d_arena d_live d_arena_calls d_h d_blocks d_bits
       d_nbits d_sched32 d_alloc_n d_t
       sd_prog sd_pc sd_op_off sd_fe sd_cfg sd_repeats sd_terse sd_step_max sd_budget sd_steps sd_n_ok sd_n_liberr sd_n_skip sd_saw_liberr
       sd_last_rc sd_n_chk sd_n_fail sd_failed sd_alloc_base sd_out_bytes sd_out_written sd_digest sd_out sd_rng sd_arena sd_live sd_arena_calls
       sd_h sd_blocks sd_bits sd_nbits sd_sched32 sd_alloc_n sd_t hclr
       app mv_prog mv_prog_len mv_pc mv_op_off mv_frame_end mv_cfg mv_cfg_len mv_repeats mv_terse mv_step_max
       mv_budget mv_steps mv_n_ok mv_n_liberr mv_n_skip mv_saw_liberr mv_last_rc mv_n_chk mv_n_fail mv_failed mv_alloc_base mv_out_bytes
       mv_out_written mv_digest mv_rng mv_arena mv_live mv_h mv_bits mv_nbits mv_scratch
       set_pc set_op_off set_fe set_hdr set_bits set_h set_arena set_out set_rng fst snd].
Local Ltac dvcbn_in H :=
  cbn [d_prog d_pc d_op_off d_fe d_cfg d_repeats d_terse d_step_max d_budget d_steps d_n_ok d_n_liberr d_n_skip d_saw_liberr d_last_rc
       d_n_chk d_n_fail d_failed d_alloc_base d_out_bytes d_out_written d_digest d_out d_rng d_arena d_live d_arena_calls d_h d_blocks d_bits
       d_nbits d_sched32 d_alloc_n d_t
       sd_prog sd_pc sd_op_off sd_fe sd_cfg sd_repeats sd_terse sd_step_max sd_budget sd_steps sd_n_ok sd_n_liberr sd_n_skip sd_saw_liberr
       sd_last_rc sd_n_chk sd_n_fail sd_failed sd_alloc_base sd_out_bytes sd_out_written sd_digest sd_out sd_rng sd_arena sd_live sd_arena_calls
       sd_h sd_blocks sd_bits sd_nbits sd_sched32 sd_alloc_n sd_t hclr
       app mv_prog mv_prog_len mv_pc mv_op_off mv_frame_end mv_cfg mv_cfg_len mv_repeats mv_terse mv_step_max
       mv_budget mv_steps mv_n_ok mv_n_liberr mv_n_skip mv_saw_liberr mv_last_rc mv_n_chk mv_n_fail mv_failed mv_alloc_base mv_out_bytes
       mv_out_written mv_digest mv_rng mv_arena mv_live mv_h mv_bits mv_nbits mv_scratch
       set_pc set_op_off set_fe set_hdr set_bits set_h set_arena set_out set_rng fst snd] in H.

Section S0KProof.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepS : N -> MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_gz : GzStateS.gzst -> MD PStateA aptrA zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz : zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd : zt -> Z -> list Z.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI).
   
  Hypothesis MSETR : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeR6a.asan_memset_run6aR.
  Hypothesis SNPN : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeSnp6a.snprintf_run6a.
  Hypothesis FWR : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeFw6a.fwrite_run6a psa_so set_so_psa.
   
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis GS_SHO : forall L RNG st LB m, AHEAPa L RNG st LB m -> u8ro psegsAS m (shadow_of AddrAS.d_stdout) [Z_to_bv 8 0].
  #[local] Abbreviation TGT :=
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA RESV zstepS zkill_def zkill_inf zkill_gz
       zser_def zser_inf zser_gz zser_fd).

   
  Lemma frag_S0_keep_coreSA : frag_S0_keep_stmtSA RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd hp AI.
  Proof.
    unfold frag_S0_keep_stmtSA.
    intros F K SPE RNG d st m k s sv rep x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x28 x29 x30 x31 FR fc
      SP FP FRE SPR SLI DC DI REPB ERP FRM.
    destruct FRE as (c & V & REL & WF & ARB & HP & ST0 & SHZV & BASE & VHU).
    pose proof BASE as (_ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERRC & SOP & MEMI & STK & AUXV & RTC & SSZ & SSW
                        & GSZ & PENV & SYSC & SBUF).
     
    pose proof SP as (AOK & FK5 & NDS & ES1 & SPE16 & SAB & BUF1 & BUF2 & BUF3 & BSZ & BM8 & FB1 & FB2 & KR & SMX & SP0 & ESD).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF4 & ZTR & AMT & RV
                       & VIM & VAB & SMF0 & SMF3 & ATR).
    pose proof FP as (FP1 & FP2 & FP3 & FP4 & FP5 & FP6 & FP7 & FP8 & FP9).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (FKA _ FK5) as FKF.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size] in FKF.
    rewrite fk_fsize_trSA in FKF.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in FKF.
    destruct (spctx_s1SA F K SPE SP) as (TS & SP32).
    destruct (frame_ctxSA F K SPE RNG SP FP) as (S1L & S1H & RS1).
    assert (ESP' : ac_sp F + 512 <= SPE <= ac_sp F + 528) by (clear - TS; lia).
    pose proof (al_top_speSA F K SPE SP) as ATS.
    assert (VF : 0 <= ac_fr F /\ ac_fr F + 2048 <= ac_lo F /\ V_A F + 648 <= ac_lo F)
      by (clear - FKF ALO AL; unfold V_A, SA_V_OFF in *; lia).
     
    destruct SPR as ((X & sh & sn & st0 & pad & SLC) & PADC & FKP & SZF & SWF).
    pose proof (SA_s0kit.rw_cells_takeS _ _ _ 1 (SA_s0kit.rw_cells_skipS _ _ _ 41 SLC)) as W41.
    unfold sa_tr_slot_cells in W41. cbn [firstn skipn map cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in W41.
    pose proof (SA_s0kit.rw_cells_takeS _ _ _ 1 (SA_s0kit.rw_cells_skipS _ _ _ 32 SLC)) as W32.
    unfold sa_tr_slot_cells in W32. cbn [firstn skipn map cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in W32.
    pose proof (SA_s0kit.rw_cells_takeS _ _ _ 1 (SA_s0kit.rw_cells_skipS _ _ _ 40 SLC)) as W40.
    unfold sa_tr_slot_cells in W40. cbn [firstn skipn map cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in W40.
    rewrite ERP in W40.
    pose proof FKP as (FH & FJ1 & FJ2 & (line0 & LINE0) & FJ3 & FFL & FSH & FST).
    destruct (SA_s0kit.VAT_split_s0 _ _ _ V) as (VLO & VAR & VHI).
     
    assert (LY : SA_s0win.lay_S0 F).
    { first [solve [clear - FR32 FKF VF ALO ALS AAB AB47 A32 AH AL; unfold SA_s0win.lay_S0, ARM_STACK_A, SHB, HIGHMEM_LO in *;
                    repeat split; lia]]. }
    pose proof (blkA_range AI (ac_L F) RNG (psa_m st) F [] [] m (ac_buf F) ltac:(unfold LBa; rewrite !app_nil_r; exact HP)
                  ltac:(apply in_or_app; left; exact INB)) as (BK & _ & BB).
    assert (BBF : s0_bufA F).
    { split.
      - first [solve [clear - BK; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk,
                        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI,
                        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS, HIGHMEM_LO in *; lia]].
      - assert (INH : In (to_ablock (ac_buf F)) (map to_ablock (ac_lb F) ++ ac_fk F))
          by (apply in_or_app; left; apply in_map; exact INB).
        assert (NEB : to_ablock (ac_buf F) <> mkABlockA (ABFakeA SA_TR_FKC) (ac_fr F) (fk_fsizeA SA_TR_FKC))
          by (unfold to_ablock; discriminate).
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP INH
                      (in_or_app _ _ _ (or_intror FK5)) NEB) as DJ.
        unfold to_ablock in DJ.
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size] in DJ.
        rewrite fk_fsize_trSA in DJ. unfold ab3_addr, ab3_size. clear - DJ. lia. }
    clear BK.
     
    unfold summaryD. apply implMDA_modify_bindS. apply implMDA_getDS. unfold emit_raw. apply implMDA_modify_bindS.
    unfold emitD, liftP.
    set (d2 := sd_live (sd_arena d []) 0).
    set (bs := summary_lineD TGT rep d2).
    pose proof (SA_s0kit.penvA_rng_of_fpA F RNG FP) as PENR.
     
    eapply (SA_s0kit.implMDA_liftPA RNG (stdout_fwritex psa_so set_so_psa bs) (sd_out d2 (bs :: d_out d2)) st
              (s0_fwq F SPE x19 x20 (Z_to_bv 64 (pk_cfg_len k)) m st RNG)).
    - apply A_zallocA.implMDA_prefix.
      change (lregsSA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 (Z_to_bv 64 (pk_cfg_len k)) x28 x29 x30 x31)
        with (lregs0S (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F)
                x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 (Z_to_bv 64 (pk_cfg_len k)) x28 x29 x30 x31).
      replace (Z_to_bv 64 SA_S0) with (Z_to_bv 64 SA_tr_S0.SA_TR_SUM1) by (vm_compute; reflexivity).
      eapply (SA_tr_S0.SA_tr_S0_ms MSETR RNG _ (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F) (shadow_of (ac_fr F))).
       
        1: first [reflexivity].
        1: first [solve [clear - ESP' S1H; lia]].
        1: first [solve [eapply ExecF.rng_sub; [exact RS1| clear - ESP'; lia| clear - ESP'; lia]]].
        1: first [exact W41].
        1: first [exact VIM].
        1: first [solve [clear - VAB AB47; unfold SA_V_SIZE in *; lia]].
        1: first [exact VAR].
       
      1: first [solve [apply shz0_shz; [clear - VIM; lia| lia|]; eapply ShadowKitA.shz0_sub; [| | | | | exact SHZV];
                       clear - VIM VF AB47 VAB; unfold SA_V_SIZE in *; lia]].
       
      1: first [solve [destruct VHU as (VSW & _); unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win;
                 split; [clear - RV; unfold amem_rng, SA_V_SIZE, SHB, HIGHMEM_LO in *; lia|]; split; [lia|];
                 exists (vhullA_lo (V_A F)), (vhullA_hi (V_A F)); unfold vhullA_lo, vhullA_hi;
                 split; [rewrite Z.mul_comm; apply Z_mod_mult|]; split; [rewrite Z.mul_comm; apply Z_mod_mult|];
                 split; [clear - VIM; Z.div_mod_to_equations; lia|]; split; [clear - VIM; unfold VSIZE; Z.div_mod_to_equations; lia|];
                 change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Segs6a.s6a_segs with psegsAS; exact VSW]].
       
      1: first [solve [rewrite shadow_of_div; clear - VF ALS AAB AB47 VIM; unfold SHB, ARM_STACK_A, V_A, SA_V_OFF in *;
                       Z.div_mod_to_equations; lia]].
      1: first [solve [rewrite shadow_of_div; clear - VF ALS AAB AB47 VIM; unfold SHB, ARM_STACK_A in *; Z.div_mod_to_equations; lia]].
        1: first [solve [eapply ExecF.rng_sub; [exact FP9| clear - FP9; lia| clear - FP9; lia]]].
       
      1: first [solve [rewrite shl_cells_tlSA; exact FST]].
       
      1: first [solve [left; rewrite !shadow_of_div; clear - VF ALS ESP' AAB AB47; unfold SHB, ARM_STACK_A in *;
                       Z.div_mod_to_equations; lia]].
      1: first [solve [left; rewrite shadow_of_div; clear - VF ALS ESP' ALO AL AAB AB47;
                       unfold SHB, HIGHMEM_LO, ARM_STACK_A in *; Z.div_mod_to_equations; lia]].
       
      1: first [solve [clear - RV VIM; unfold amem_rng in RV; destruct RV as [[R1 R2]|[R1 R2]]; [right| left];
                       rewrite shadow_of_div; unfold V_A, SA_V_OFF, SA_V_SIZE, SHB, HIGHMEM_LO in *; Z.div_mod_to_equations; lia]].
      1: first [solve [left; clear - VF ALS ESP'; unfold ARM_STACK_A in *; lia]].
        1: first [exact RTC].
        1: first [exact MEMI].
        1: first [solve [clear - ALO AL ALS; unfold HIGHMEM_LO, ARM_STACK_A in *; lia]].
       
      1: first [solve [unfold stk_shz0 in SSZ |- *; eapply ShadowKitA.shz0_sub; [| | | | | exact SSZ];
                       clear - ALS ALO AL AAB AB47; unfold ARM_STACK_A in *; lia]].
        1: first [solve [eapply (A_hclearA.stk_mapped _ (ac_lo F) (ac_sp F)); [exact STK| | |];
                                clear - ALS ALO AL AAB AB47 AH; unfold ARM_STACK_A in *; lia]].
        1: first [exact FP3].
        1: first [solve [eapply ExecF.rng_sub; [exact FP1| |]; clear - ALS ATS ESP'; unfold ARM_STACK_A in *; lia]].
        1: first [solve [eapply ExecF.rng_sub; [exact FP6| |]; clear - FP6; unfold SA_V_SIZE; lia]].
       
      1: first [solve [pose proof FP9 as FP9'; rewrite shadow_of_div in FP9';
                 unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad,
                   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF;
                 rewrite !Z.shiftr_div_pow2 by (clear - FP9'; lia); change (2 ^ 3) with 8;
                 eapply ExecF.rng_sub; [exact FP9'| |]; clear - FR32 VIM; unfold V_A, SA_V_OFF, SHB in *; Z.div_mod_to_equations; lia]].
       
      intros m1 y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 VZ1 SHL1 MU1 WM1 MI1 SSZ1.
       
      pose proof (s0_boundsA d WF) as (N1 & N2 & N3 & N4 & N5 & N6 & N7 & N8).
      assert (N0 : 0 <= rep < 2^32) by (clear - REPB KR; lia).
      destruct (Printf_lines.line_summary (DslBytes.s "zlib-sysfail"%string) rep (d_steps d) (d_n_ok d) (d_n_liberr d) (d_n_skip d)
                  (d_n_chk d) (d_n_fail d) (d_out_bytes d) (d_digest d) ltac:(vm_compute; discriminate) N0 N1 N2 N3 N4 N5 N6 N7 N8)
        as (ps & PP & CAT).
      rewrite <- CAT in PP. set (o := concat ps) in *.
      assert (LNZ : 1 <= zlength o < 2^31).
      { first [solve [rewrite CAT; pose proof (udecZ_lengthA rep) as U0; pose proof (udecZ_lengthA (d_steps d)) as U1;
                      pose proof (udecZ_lengthA (d_n_ok d)) as U2; pose proof (udecZ_lengthA (d_n_liberr d)) as U3;
                      pose proof (udecZ_lengthA (d_n_skip d)) as U4; pose proof (udecZ_lengthA (d_n_chk d)) as U5;
                      pose proof (udecZ_lengthA (d_n_fail d)) as U6; pose proof (udecZ_lengthA (d_out_bytes d)) as U7;
                      pose proof (hex16_lengthA (d_digest d)) as U8; unfold zlength; rewrite !length_app; cbn [length DslBytes.s];
                      clear - U0 U1 U2 U3 U4 U5 U6 U7 U8; lia]]. }
      assert (BYc : Forall (fun c => 0 <= c < 256) o).
      { first [solve [rewrite CAT; repeat first [apply KitFacts.bytes_ok_app| apply KitFacts.bytes_ok_s| apply KitFacts.bytes_ok_udecZ
                                               | apply KitFacts.bytes_ok_hex16| apply KitFacts.bytes_ok_cons; [clear - CAT; lia|]
                                               | apply KitFacts.bytes_ok_nil]]]. }
      assert (SLD : bs = firstn 239 o).
      { first [solve [unfold bs, summary_lineD; rewrite KitFacts.ltakeN_firstn; rewrite CAT; reflexivity]]. }
      assert (FK : firstn (Z.to_nat (Z.min (zlength o) 239)) o = firstn 239 o).
      { destruct (Z.le_gt_cases (zlength o) 239) as [LE|GT].
        - rewrite Z.min_l by (clear - LE; lia). rewrite firstn_all2 by (clear - LE; unfold zlength in *; lia). symmetry.
          apply firstn_all2. clear - LE; unfold zlength in *; lia.
        - rewrite Z.min_r by (clear - GT; lia). reflexivity. }
      assert (BSE : bs = firstn (Z.to_nat (Z.min (zlength o) 239)) o) by (rewrite FK; exact SLD).
      assert (LBS : zlength bs = Z.min (zlength o) 239)
        by (rewrite BSE; clear - LNZ; unfold zlength in *; rewrite length_firstn; lia).
      assert (BYb : Forall (fun c => 0 <= c < 256) bs) by (rewrite SLD; apply KitFacts.bytes_ok_firstn; exact BYc).
      assert (EF : removelast Printf_fmts.FMT_summary ++ [0] = Printf_fmts.FMT_summary) by (vm_compute; reflexivity).
      clear FK SLD.
       
      assert (SZ1 : stk_shz0 psegsAS m1 (ac_sp F) ARM_STACK_A).
      { first [solve [eapply (SA_s0win.stk_shz0_joinS _ m m1 (ac_sp F) 4096);
                      [| | | | | exact SSZ| exact MU1| exact (dj_ms_stkshS F LY)| exact SSZ1];
                      clear - ALS ALO AL AAB AB47 A32; unfold ARM_STACK_A in *; Z.div_mod_to_equations; lia]]. }
      assert (SO1 : stdout_file m1 (psa_so st)).
      { first [solve [eapply stdout_file_munchA; [exact SO| exact MU1| apply dj_ms_imgS; [exact LY| lia| clear - LY; lia]..]]]. }
      assert (BA1 : BaseSA F RNG d st m1).
      { first [solve [exact (SA_s0win.BaseSA_munch_S0 F RNG d st st m m1 _ BASE MU1 WM1 MI1 (win_msS F LY) LY SZ1 SO1
                               BB (proj1 BBF) (proj2 BBF))]]. }
      assert (HP1 : AHEAPa (ac_L F) RNG (psa_m st) (map to_ablock (ac_lb F) ++ ac_fk F) m1).
      { first [solve [exact (SA_s0win.AHEAP_frame_S0 AI F (ac_L F) RNG (psa_m st) m m1 _ HP MU1 WM1 (win_msS F LY) LY FK5
                               ACI_FILE ACI_BUF)]]. }
      pose proof BA1 as (_ & _ & _ & _ & _ & _ & _ & _ & SOP1 & _ & STK1 & _ & _ & _ & SSW1 & _ & PENV1 & _ & _).
      pose proof PENV1 as ((ASH1 & (cn1 & SSP1) & RCL1 & STRS1) & PR1).
       
      assert (VLO1 : rw_cells psegsAS m1 (V_A F) (firstn 25 (vcells_lo c))).
      { first [solve [eapply rw_cells_transport; [exact VLO| exact MU1| exact WM1|];
                      apply dj_ms_vloS; [exact LY| clear - LY; lia| clear - LY; lia|
                                         cbn [cells_size csize firstn vcells_lo Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; clear - LY; lia]]]. }
      assert (LN1 : rw_cells psegsAS m1 (ac_fr F + SA_TR_LINE) [CB 240 line0]).
      { first [solve [eapply rw_cells_transport; [exact LINE0| exact MU1| exact WM1| exact (dj_ms_lineS F LY)]]]. }
      destruct (SA_s0kit.vlo_fields_s0 _ _ _ VLO1) as (C80 & C88 & C96 & C104 & C120 & C128 & C144 & C160).
      assert (W32' : rw_cells psegsAS m1 (ac_sp F + 256) [C8 (Z_to_bv 64 (ac_fr F + SA_TR_LINE))]).
      { first [solve [eapply rw_cells_transport; [exact W32| exact MU1| exact WM1| apply dj_ms_upS; [exact LY| clear - LY; lia| clear - LY; lia]]]]. }
      assert (W40' : rw_cells psegsAS m1 (ac_sp F + 320) [C8 (Z_to_bv 64 rep)]).
      { first [solve [eapply rw_cells_transport; [exact W40| exact MU1| exact WM1| apply dj_ms_upS; [exact LY| clear - LY; lia| clear - LY; lia]]]]. }
      pose proof LY as (LF32 & LF0 & LFL & LAL & LLS & LSA & LA47 & LS32 & LFA).
      assert (AWD1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win m1 (ac_fr F + SA_TR_LINE) 240).
      { first [solve [apply (SA_s0kit.line_win_s0 m1 (ac_fr F) (SA_tr_S0.shl_cells 0)); [exact LF32| unfold amem_rng; exact LFA| reflexivity| exact SHL1]]]. }
      eapply (SA_tr_S0.SA_tr_S0_snp SNPN RNG _ (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F) (ac_lo F) (ac_fr F + SA_TR_LINE) rep
                (Z_to_bv 64 (mv_steps c)) (Z_to_bv 64 (mv_n_ok c)) (Z_to_bv 64 (mv_n_liberr c)) (Z_to_bv 64 (mv_n_skip c))
                (Z_to_bv 64 (mv_n_chk c)) (Z_to_bv 64 (mv_n_fail c)) (Z_to_bv 64 (mv_out_bytes c)) (Z_to_bv 64 (mv_digest c))
                line0 (removelast Printf_fmts.FMT_summary) o (s0_argsA rep d) ps cn1).
       
        1: first [solve [clear - ALO AL; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.KHIGH; lia]].
        1: first [solve [clear - ALS; unfold SA_snpkit.SN.SNP6A_STK, SA_snpkit.SN.VSN6A_STK, ARM_STACK_A in *; lia]].
        1: first [solve [clear - ESP' S1H; lia]].
        1: first [exact STK1].
       
      1: first [solve [unfold stk_shz0 in SZ1 |- *; eapply ShadowKitA.shz0_sub; [| | | | | exact SZ1];
                       clear - ALS ALO AL AAB AB47; unfold SA_snpkit.SN.SNP6A_STK, SA_snpkit.SN.VSN6A_STK, ARM_STACK_A in *; lia]].
       
      1: first [solve [
           assert (R64 : ac_sp F mod 64 = 0 \/ ac_sp F mod 64 = 32) by (clear - A32; Z.div_mod_to_equations; lia);
           assert (M64 : (ac_sp F - ac_sp F mod 64) mod 64 = 0 /\ (ac_sp F - ac_sp F mod 64 - 16576) mod 64 = 0)
             by (clear; split; Z.div_mod_to_equations; lia);
           unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win; unfold stk_shw in SSW1;
           unfold SA_snpkit.SN.SNP6A_STK, SA_snpkit.SN.VSN6A_STK;
           split; [clear - ALS ALO AL AAB AB47; unfold amem_rng, HIGHMEM_LO, ARM_STACK_A in *; lia|];
           split; [lia|];
           exists (ac_sp F - ac_sp F mod 64 - 16576), (ac_sp F - ac_sp F mod 64);
           split; [exact (proj2 M64)|]; split; [exact (proj1 M64)|];
           set (r := ac_sp F mod 64) in *;
           split; [clear - R64; lia|]; split; [clear - R64; lia|];
           change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Segs6a.s6a_segs with psegsAS;
           eapply ShadowKitA.shw_sub; [| | | | | exact SSW1];
           clear - ALS ALO AL AAB AB47 R64; unfold ARM_STACK_A in *; lia]].
        1: first [exact W32']. 1: first [exact W40'].
       
      1: first [exact C80]. 1: first [exact C88]. 1: first [exact C96].
      1: first [exact C104]. 1: first [exact C120]. 1: first [exact C128].
      1: first [exact C144]. 1: first [exact C160].
        1: first [solve [clear - LF0; unfold SA_TR_LINE; lia]].
        1: first [exact LN1].
       
      1: first [solve [apply (SA_s0kit.line_shz_s0 m1 (ac_fr F)); [clear - LF0; lia| clear - LF32; Z.div_mod_to_equations; lia
                                                                  | clear - LFA; unfold SHB, HIGHMEM_LO in *; lia| exact SHL1]]].
        1: first [exact AWD1].
       
      1: first [solve [left; clear - LFL; unfold SA_TR_LINE; lia]].
      1: first [solve [left; clear - LFL LLS; unfold SA_TR_LINE, ARM_STACK_A in *; lia]].
       
      1: first [solve [apply (SA_s0kit.penvA_astr RNG m1 _ _ (proj1 PENV1) PENR);
                       unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.PenvA.A_SPINE_STRS; left; reflexivity]].
        1: first [solve [rewrite EF; vm_compute; reflexivity]].
        1: first [exact (SA_s0kit.pfx_of_penv RNG m1 (proj1 PENV1) PENR)].
        1: first [solve [rewrite EF; exact PP]].
        1: first [reflexivity].
        1: first [exact LNZ].
        1: first [solve [rewrite EF; vm_compute; reflexivity]].
       
      1: first [solve [pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16
                                          & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & _);
                       exact (s0_aargsA RNG m1 d c rep (proj1 PENV1) PENR N0 N1 N2 N3 N4 N5 N6 N7 N8 E12 E13 E14 E15 E18 E19 E22 E24)]].
       
      1: first [solve [replace AddrAS.a_target_run_7 with A_GOT_STDOUT by (vm_compute; reflexivity); exact (proj1 SOP1)]].
      1: first [exact (proj2 SOP1)].
        1: first [exact (GS_SHO _ _ _ _ _ HP1)].
        1: first [exact SSP1].
        1: first [exact MI1].
        1: first [exact ASH1].
        1: first [exact FRM].
       
      1: first [solve [eapply ExecF.rng_sub; [exact FP1| |]; clear - ALS ATS ESP'; unfold ARM_STACK_A in *; lia]].
      1: first [solve [eapply ExecF.rng_sub; [exact RS1| clear - ESP'; lia| clear - ESP'; lia]]].
      1: first [solve [eapply ExecF.rng_sub; [exact FP6| |]; clear - FP6; unfold SA_V_SIZE; lia]].
      1: first [exact FP3].
      1: first [solve [eapply ExecF.rng_sub; [exact FP8| |]; clear - FP8; unfold SA_TR_LINE; lia]].
      1: first [solve [pose proof FP9 as FP9'; rewrite shadow_of_div in FP9';
                       unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad,
                         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF;
                       rewrite !Z.shiftr_div_pow2 by (clear - FP9'; lia); change (2 ^ 3) with 8;
                       eapply ExecF.rng_sub; [exact FP9'| |]; clear - LF32 LF0; unfold SA_TR_LINE, SHB in *; Z.div_mod_to_equations; lia]].
      1: first [solve [pose proof FP2 as FP2'; rewrite !shadow_of_div in FP2';
                       unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad,
                         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF;
                       rewrite !Z.shiftr_div_pow2 by (unfold SA_snpkit.SN.SNP6A_STK, SA_snpkit.SN.VSN6A_STK in *; clear - ALS ALO AL; unfold ARM_STACK_A in *; lia);
                       change (2 ^ 3) with 8;
                       eapply ExecF.rng_sub; [exact FP2'| |];
                       clear - ALS ALO AL AAB AB47 A32 ATS ESP'; unfold SA_snpkit.SN.SNP6A_STK, SA_snpkit.SN.VSN6A_STK, SHB, ARM_STACK_A in *;
                       Z.div_mod_to_equations; lia]].
      1: first [solve [eapply ExecF.rng_sub; [exact FP4| apply Z.leb_le; vm_compute; reflexivity| apply Z.leb_le; vm_compute; reflexivity]]].
       
      intros m2 Ft fc2 junk2 z5 z6 z7 z14 z15 z16 z17 z28 z29 z30 z31 LN2 MU2 WM2 MI2 ST2 SSP2 FRM2.
      assert (SO2 : stdout_file m2 (psa_so st)).
      { first [solve [eapply stdout_file_munchA; [exact SO1| exact MU2| apply dj_snp_imgS; [exact LY| clear - LY; lia]..]]]. }
      assert (SZ2 : stk_shz0 psegsAS m2 (ac_sp F) ARM_STACK_A) by (exact (szk_snpS F m1 m2 LY SZ1 MU2)).
      assert (BA2 : BaseSA F RNG d st m2).
      { first [solve [exact (SA_s0win.BaseSA_munch_S0 F RNG d st st m1 m2 _ BA1 MU2 WM2 MI2 (win_snpS F) LY SZ2 SO2
                               BB (proj1 BBF) (proj2 BBF))]]. }
      pose proof BA2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PENV2 & _ & _).
      pose proof PENV2 as ((ASH2 & _ & RCL2 & _) & _).
      assert (SHL2 : rw_cells psegsAS m2 (shadow_of (ac_fr F) + 85) (SA_tr_S0.shl_cells 0)).
      { first [solve [eapply rw_cells_transport; [exact SHL1| exact MU2| exact WM2|]; apply dj_snp_bandS; [exact LY| |];
                      unfold SA_tr_S0.shl_cells; cbn [cells_size csize map repeat app Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];
                      rewrite shadow_of_div; clear - LF0 LFA; unfold SHB, HIGHMEM_LO in *; Z.div_mod_to_equations; lia]]. }
      assert (BAT2 : bytes_at psegsAS m2 (ac_fr F + SA_TR_LINE) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.F_fmt_fp_lib.zb bs)).
      { first [solve [pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.SysStep.rw_cells_bytes_at _ _ _ _ LN2) as BL;
                      cbn [cells_bytes cbytes] in BL; rewrite BSE; exact (proj1 (proj1 (bytes_at_app _ _ _ _ _) BL))]]. }
      assert (SZD2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.shz psegsAS m2 (ac_fr F + SA_TR_LINE) (zlength bs)).
      { first [solve [apply shz0_shz; [clear - LF0; unfold SA_TR_LINE; lia| clear - LBS LNZ; lia|];
                      eapply ShadowKitA.shz0_sub; [| | | | | exact (SA_s0kit.line_shz0_s0 m2 (ac_fr F) ltac:(clear - LF0; lia)
                        ltac:(clear - LF32; Z.div_mod_to_equations; lia) ltac:(clear - LFA; unfold SHB, HIGHMEM_LO in *; lia) SHL2)];
                      clear - LF0 LFA LBS LNZ; unfold SA_TR_LINE, SHB, HIGHMEM_LO in *; lia]]. }
      apply ExecF.evtF_done.
      eapply ImplAKit.implMDA_mono.
      { eapply SA_s0kit.implMDA_keepsA.
        - apply SA_s0kit.implMDA_of_implAM.
          eapply (FWR (fun s0 so => eq_refl) (fun s0 so so' => eq_refl) RNG).
            1: first [exact SO2].
            1: first [exact BAT2].
            1: first [exact BYb].
            1: first [solve [rewrite LBS; clear - LNZ; lia]].
            1: first [reflexivity]. 1: first [reflexivity].
          1: first [solve [rewrite LBS; reflexivity]]. 1: first [reflexivity].
            1: first [solve [rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit
                                     by (clear - ESP' S1H ALO AL ALS; unfold ARM_STACK_A in *; lia); exact ST2]].
            1: first [solve [rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit
                                      by (clear - ESP' S1H ALO AL ALS; unfold ARM_STACK_A in *; lia);
                                    clear - ALS; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeFw6a.FW_STK, ARM_STACK_A in *; lia]].
            1: first [solve [clear - ALO AL; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.KHIGH; lia]].
            1: first [solve [rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit
                                      by (clear - ESP' S1H ALO AL ALS; unfold ARM_STACK_A in *; lia); clear - ESP' S1H; lia]].
            1: first [exact SSP2]. 1: first [exact MI2]. 1: first [exact ASH2].
           
          1: first [solve [left; rewrite LBS; clear - LFL LNZ; unfold SA_TR_LINE; lia]].
          1: first [solve [right; clear - LF0; unfold SA_TR_LINE; lia]].
          1: first [solve [right; clear - LF0; unfold SA_TR_LINE; lia]].
            1: first [solve [change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Segs6a.s6a_segs with psegsAS; exact SZD2]].
            1: first [solve [eapply SA_s0kit.asan_win_shrink; [exact AWD1| rewrite LBS; clear - LNZ; lia| exact WM2]]].
            1: first [exact RCL2].
            1: first [solve [rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit
                                      by (clear - ESP' S1H ALO AL ALS; unfold ARM_STACK_A in *; lia);
                                    eapply ExecF.rng_sub; [exact FP1| |]; clear - ALS ATS ESP'; unfold ARM_STACK_A in *; lia]].
            1: first [exact FP3].
            1: first [solve [eapply ExecF.rng_sub; [exact FP8| |]; rewrite ?LBS; clear - LNZ; unfold SA_TR_LINE; lia]].
            1: first [solve [pose proof FP9 as FP9'; rewrite shadow_of_div in FP9'; rewrite LBS;
                       unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad,
                         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF;
                       rewrite !Z.shiftr_div_pow2 by (clear - LNZ; lia); change (2 ^ 3) with 8;
                       eapply ExecF.rng_sub; [exact FP9'| |]; clear - LF32 LF0 LNZ; unfold SA_TR_LINE, SHB in *; Z.div_mod_to_equations; lia]].
            1: first [exact (proj1 PENR)].
        - apply (SA_s0kit.stdout_fwritex_kA psa_m (fun v s => eq_refl)). }
       
      cbv beta. intros [] s3 RNG3 ms3 ((-> & PO) & HK).
      destruct PO as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m3 & -> & MU3 & WM3 & MI3 & ST3 & SO3 & SSP3).
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit in MU3, ST3
        by (clear - ESP' S1H ALO AL ALS; unfold ARM_STACK_A in *; lia).
      unfold s0_fwq. split; [reflexivity|]. split; [exact HK|].
      rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc_even SA_tr_S0.SA_TR_FWR)
        by (unfold SA_tr_S0.SA_TR_FWR; repeat split; vm_compute; first [reflexivity| discriminate]).
      exists t0, t1, t2, (Z_to_bv 64 (zlength bs)), a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, Ft, fc2, m3.
      split; [reflexivity|]. split; [exact FRM2|].
      split.
      { first [solve [eapply munch_trans; [eapply munch_trans; [eapply munch_weaken; [apply sub_fp_msS| exact MU1]
                                                              | eapply munch_weaken; [apply sub_fp_snpS| exact MU2]]
                                          | eapply munch_weaken; [apply sub_fp_fwS| exact MU3]]]]. }
      split; [first [solve [eapply wmono_trans; [exact WM1| eapply wmono_trans; [exact WM2| exact WM3]]]]|].
      split; [exact MI3|]. split; [exact SO3|].
      split.
      { first [solve [eapply rw_cells_transport; [| exact MU3| exact WM3|];
                      [eapply rw_cells_transport; [exact VZ1| exact MU2| exact WM2|
                        apply dj_snp_vS; [exact LY| clear - LY; lia| cbn; clear - LY; unfold SA_V_SIZE; lia]]
                      | apply dj_fw_frS; [exact LY| clear - LY; unfold V_A, SA_V_OFF; lia| cbn; clear - LY; unfold V_A, SA_V_OFF; lia]]]]. }
      split.
      { first [solve [eapply rw_cells_transport; [exact SHL2| exact MU3| exact WM3|]; apply dj_fw_bandS; [exact LY| |];
                      unfold SA_tr_S0.shl_cells; cbn [cells_size csize map repeat app Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];
                      rewrite shadow_of_div; clear - LF0 LFA; unfold SHB, HIGHMEM_LO in *; Z.div_mod_to_equations; lia]]. }
      split.
      { first [solve [
          lazymatch type of LN2 with rw_cells _ _ _ ?lc =>
            assert (LNm : rw_cells psegsAS m2 (ac_fr F + SA_TR_LINE) ([] ++ CB (cells_size lc) (cells_bytes lc) :: []))
              by (apply rw_cells_merge; cbn [app]; rewrite ?app_nil_r; exact LN2);
            replace (cells_size lc) with 240%nat in LNm by (cbn -[Z.to_nat Z.sub]; clear - LNZ; lia)
          end;
          cbn [app] in LNm; eexists; eapply rw_cells_transport; [exact LNm| exact MU3| exact WM3|];
          apply dj_fw_frS; [exact LY| clear - LY; unfold SA_TR_LINE; lia| cbn; clear - LY; unfold SA_TR_LINE; lia]]]. }
      first [exact (szk_fwS F m2 m3 LY SZ2 MU3)].
    -  
      intros [] s3 RNG3 ms3 HQ. unfold s0_fwq in HQ.
      destruct HQ as (-> & HK & u5 & u6 & u7 & u10 & u11 & u12 & u13 & u14 & u15 & u16 & u17 & u28 & u29 & u30 & u31 & Ft & fc3 & m3
                      & -> & FRM3 & MU3 & WM3 & MI3 & SO3 & VZ3 & SHL3 & (line3 & LN3) & SZ3).
      pose proof LY as (LF32 & LF0 & LFL & LAL & LLS & LSA & LA47 & LS32 & LFA).
      eapply (SA_tr_S0.SA_tr_S0_ps RNG _ (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F) (shadow_of (ac_fr F))).
      1: first [reflexivity].
      1: first [exact SHL3].
      1: first [solve [eapply ExecF.rng_sub; [exact FP9| clear - FP9; lia| clear - FP9; lia]]].
      1: first [exact MI3].
      intros m4 v10 SHL4 MU4 WM4 MI4.
      apply ExecF.evtF_done.
       
      assert (MUT : munch (s0_ws F) m m4) by (eapply munch_trans; [exact MU3| eapply munch_weaken; [apply sub_fp_psS| exact MU4]]).
      assert (WMT : wmono psegsAS m m4) by (eapply wmono_trans; [exact WM3| exact WM4]).
      pose proof (s0_ws_winS F LY) as WT.
      assert (SZ4 : stk_shz0 psegsAS m4 (ac_sp F) ARM_STACK_A) by (exact (szk_psS F m3 m4 LY SZ3 MU4)).
      assert (SO4 : stdout_file m4 (psa_so s3)).
      { first [solve [eapply stdout_file_munchA; [exact SO3| exact MU4| apply dj_ps_imgS; [exact LY| clear - LY; lia]..]]]. }
      split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_refl|].
      do 19 eexists.
      split; [first [reflexivity]|].
      split; [exact FRM3|].
      split.
      {  
        split; [| split; [first [reflexivity]| first [reflexivity]]].
        exists (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.set_arena c 0 0).
        split.
        { first [solve [apply SA_s0kit.VAT_join_s0;
            [ eapply rw_cells_munchD; [exact VLO| exact MUT|]; apply dj_ws_dataS; [exact LY| clear - LY; lia| | | | | |];
              cbn [cells_size csize firstn vcells_lo Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];
              clear - LFL LF0 LFA LAL LLS LSA LA47; unfold V_A, SA_V_OFF, SA_TR_LINE, SHB, HIGHMEM_LO in *; lia
            | eapply rw_cells_transport; [exact VZ3| exact MU4| exact WM4|];
              apply dj_ps_frS; [exact LY| clear - LY; unfold V_A, SA_V_OFF; lia| cbn; clear - LY; unfold V_A, SA_V_OFF; lia]
            | eapply rw_cells_munchD; [exact VHI| exact MUT|]; apply dj_ws_dataS; [exact LY| clear - LY; lia| | | | | |];
              cbn [cells_size csize vcells_hi Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];
              clear - LFL LF0 LFA LAL LLS LSA LA47; unfold V_A, SA_V_OFF, SA_TR_LINE, SHB, HIGHMEM_LO in *; lia]]]. }
        split.
        { first [solve [subst d2; pose proof REL as RL; unfold vm_rel in RL |- *; dvcbn_in RL; dvcbn;
            repeat match type of RL with _ /\ _ => destruct RL as [? RL] end; repeat split; try assumption; try reflexivity]]. }
        split.
        { first [solve [subst d2; destruct WF; constructor; dvcbn; first [assumption | lia]]]. }
        split; [first [solve [cbn [mv_arena OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.set_arena]; lia]]|].
        split.
        { first [solve [rewrite HK; exact (SA_s0win.AHEAP_frame_S0 AI F (ac_L F) RNG (psa_m st) m m4 _ HP MUT WMT WT LY FK5 ACI_FILE ACI_BUF)]]. }
        split.
        {  
          destruct ST0 as ((armed & AR & A1) & A2 & A3 & A4 & A5 & A6 & A7).
          refine (conj (ex_intro _ armed (conj AR _)) (conj _ (conj _ (conj _ (conj _ (conj _ _)))))).
          all: eapply rw_cells_munchD; [eassumption| exact MUT|].
          all: apply dj_ws_dataS; [exact LY| clear - LY; lia| | | | | |].
          all: cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
          all: first [solve [clear - LFL LF0 LFA LAL LLS LSA LA47 AL; unfold V_A, SA_V_OFF, SA_TR_LINE, SHB, HIGHMEM_LO, ARM_STACK_A in *;
                             lia]]. }
        split.
        { first [solve [eapply shz0_munchA; [exact SHZV| exact MUT|]; apply dj_ws_shS; [exact LY| clear - LY; lia| | | |];
            rewrite ?nshz_val by (clear - LF0; unfold V_A, SA_V_OFF, SA_V_SIZE; lia); rewrite ?shadow_of_div;
            clear - LF32 LFL LF0 LFA LAL LLS LSA LA47 AL;
            unfold V_A, SA_V_OFF, SA_V_SIZE, SHB, HIGHMEM_LO, ARM_STACK_A in *; Z.div_mod_to_equations; lia]]. }
        split.
        { first [solve [apply (BaseSA_d_eqA F RNG d); [reflexivity| reflexivity| reflexivity| reflexivity| reflexivity|];
            exact (SA_s0win.BaseSA_munch_S0 F RNG d st s3 m m4 _ BASE MUT WMT MI4 WT LY SZ4 SO4 BB (proj1 BBF) (proj2 BBF))]]. }
        first [solve [eapply vhull_okA_mono; [exact VHU| exact WMT| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le_refl]]]. }
      split.
      { first [solve [eapply (SA_s0win.sprivSA_munch_S0 F SPE k s sv m m4 _
                               (conj (ex_intro _ X (ex_intro _ sh (ex_intro _ sn (ex_intro _ st0 (ex_intro _ pad SLC)))))
                                 (conj PADC (conj FKP (conj SZF SWF))))
                               MUT WMT WT LY);
            [ clear - ESP'; lia
            | clear - S1H; lia
            | exists line3; eapply rw_cells_transport; [exact LN3| exact MU4| exact WM4|];
              apply dj_ps_frS; [exact LY| clear - LY; unfold SA_TR_LINE; lia| cbn; clear - LY; unfold SA_TR_LINE; lia]
            | change (shadow_of (ac_fr F) + SA_TR_SH_TL) with (shadow_of (ac_fr F) + 85); rewrite <- shl_cells_tlSA; exact SHL4]]]. }
      split; [first [solve [exact (SA_s0win.presFA_S0 AI F SPE m m4 _ RNG (psa_m st) HP MUT WMT WT LY FK5 FKA)]]|].
      

      intros (kas & KCK & KAOK). exists kas. split; [| exact KAOK].
      assert (KAIK : AddrAS.d_sc_astr + 40001 <= AddrAS.img_hi) by (apply Z.leb_le; vm_compute; reflexivity).
      assert (KISH : AddrAS.img_hi <= SHB) by (apply Z.leb_le; vm_compute; reflexivity).
      assert (KRS1 : AddrAS.d_sc_astr + 40001 <= RSTDOUT \/ RSTDOUT + 232 <= AddrAS.d_sc_astr)
        by (first [left; apply Z.leb_le; vm_compute; reflexivity| right; apply Z.leb_le; vm_compute; reflexivity]).
      assert (KRS2 : AddrAS.d_sc_astr + 40001 <= RSTDOUT_BUF \/ RSTDOUT_BUF + 1024 <= AddrAS.d_sc_astr)
        by (first [left; apply Z.leb_le; vm_compute; reflexivity| right; apply Z.leb_le; vm_compute; reflexivity]).
      assert (KSZ : Z.of_nat (cells_size [CB 40001 kas]) = 40001) by (vm_compute; reflexivity).
      eapply rw_cells_munchD; [exact KCK| exact MUT|]. rewrite KSZ.
      set (KSA := AddrAS.d_sc_astr) in *. clearbody KSA.
      apply dj_ws_dataS; [exact LY| lia| | | | | |];
        clear - KAIK KISH KRS1 KRS2 LF0 LFL; unfold V_A, SA_V_OFF, SA_TR_LINE in *; lia.
  Qed.
End S0KProof.

Section S0KRow.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepS : N -> MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_gz : GzStateS.gzst -> MD PStateA aptrA zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz : zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd : zt -> Z -> list Z.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI).
   
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis GS_SHO : forall L RNG st LB m, AHEAPa L RNG st LB m -> u8ro psegsAS m (shadow_of AddrAS.d_stdout) [Z_to_bv 8 0].

   
  Lemma frag_S0_keep_proofSA : frag_S0_keep_stmtSA RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd hp AI.
  Proof.
    exact (frag_S0_keep_coreSA RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd hp AI
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.AsanCalleeR6a.asan_memset_run6aR_ok
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeSnp6aP.snprintf_run6a_proof
             (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.AsanFwrite6a.fwrite_run6a_ok psa_so set_so_psa)
             ACI_FILE ACI_BUF GS_SHO).
  Qed.
End S0KRow.
