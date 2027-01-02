(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image Walk Arr RunConst Frame Mem ZBridge Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg StdioFilesA RTlsA ShadowA StackA ShadowWrA LayoutA SAUSpFrame ArmStmtSAU SAUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShzArithA ASpPresSAU ArmReadLemA A_minvA ASpKitSAU ASpKitFSAU ASpCloseSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require dsl_u8_specA_r2 dsl_u8_specA_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_tr_regs SAU_VOP_head SAU_VOP_checks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg Require Import SAU_V_stmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Section Read.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : AMalloc_iface.AMallocIface.

  Definition V_head_stmtSAU : Prop :=
    forall (F : actxA) (K : spconstSAU) (SPE : Z) (RNG : ExecF.footprint) (d : DS) (st : PStateA) (m : mem)
      (s : trslotsSAU) (sv : svregsSAU)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okSAU F K SPE -> fpA F RNG -> MemInvA librep hp AI F RNG d st m -> sprivSAU F SPE s sv m ->
    dconstSAU K d -> d_fe d <> d_pc d ->
    let sub := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.znth (d_prog d) (d_pc d) in
    ExecF.evtF psegsAUS RNG
      (fun ms' => exists (y1 y13 y14 y15 : word) (m' : mem),
         ms' = MS (lregsSAU F SPE y1 x5 x6 x7 (wz sub) (wz 8) (wz sub) y13 y14 y15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
                  FR (wz (if sub =? 8 then SAU_V_ALLOCS else if sub =? 0 then SAU_V_SNAP else SAU_V_CHK)) fc None m' (seg_rom psegsAUS)
         /\ MemInvA librep hp AI F RNG (sd_pc d (d_pc d + 1)) st m' /\ sprivSAU F SPE s sv m'
         /\ presFA AI F (winFSAU F SPE) m m' /\ 0 <= sub < 256)
      (MS (lregsSAU F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
          FR (wz SAU_VOP_HEAD) fc None m (seg_rom psegsAUS)).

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

  Lemma V_headSAU : V_head_stmtSAU.
  Proof.
    unfold V_head_stmtSAU.
    intros F K SPE RNG d st m s sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 FR fc
      SP FP MI SPR DC NE.
    set (sub := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.znth (d_prog d) (d_pc d)).
    destruct MI as (c & MC). apply MemInvAc_iff in MC. destruct MC as (LA & LBL & errv & MO).
    close_ctxSAU F K SPE SP.
    pose proof (minv_wfcA librep hp AI _ _ _ _ _ c LA LBL errv AOK MO) as WFC.
    pose proof (al_top_speSAU F K SPE SP) as ATS.
    pose proof SP as (_ & _ & _ & _ & _ & _ & BUF1 & BUF2 & BUF3 & BSZ & BM8 & _).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & CountCells & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC
                     & SZ0 & SW & SHZV & GLOB & VHU & PENA & ERRV & SYSC & SBUF & GZB).
    pose proof FP as (FP1 & _ & FP3 & _ & _ & FP6 & FP7 & _).
    pose proof REL as (E1 & E2 & E3 & _ & E5 & _).
    pose proof (vw_cur _ WF) as CUR.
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
    unfold Prelim.zlength in CUR, BUF2, BUF3, IB2, IB3, E2.
    assert (PB : u8ro psegsAUS m (mv_prog c) (to_bytes (d_prog d))) by (unfold u8ro; rewrite E1; exact PAY).
    assert (VB : V_A F + VSIZE <= 2^64) by (change (V_A F + SAU_V_SIZE <= 2^64); lia).
    assert (VAL : V_A F mod 8 = 0) by (clear - FR32; unfold V_A, SAU_V_OFF; Z.div_mod_to_equations; lia).
    assert (PP : 0 < mv_prog c) by (rewrite E1; clear - ABK IB1 IB2; lia).
    assert (PL : 0 < mv_prog_len c) by (rewrite E2; clear - CUR NE; lia).
    assert (PRE : U_u8.u8_pre (V_A F) c (to_bytes (d_prog d))).
    { split; [exact WFC|]. split; [exact VAL|]. split; [unfold V_A, SAU_V_OFF; lia|].
      split; [exact VB|]. split; [rewrite E2; unfold to_bytes; rewrite length_map; reflexivity|].
      split; [rewrite E3, E5; lia|]. split; [rewrite E5, E2; lia|]. split; [exact PP|].
      rewrite E1, E2. change VSIZE with SAU_V_SIZE. clear - VBUF IB1 IB2 IB3. lia. }
    assert (SZP : shz0 psegsAUS m (mv_prog c) (mv_prog_len c)).
    { rewrite E1, E2. eapply (shz0_of_ablock_full psegsAUS m Ab nb).
      1: exact ASH. 1: lia. 1: lia. 1: Z.div_mod_to_equations; lia. 1: exact BM8. 1: lia. 1: lia. 1: lia. }
    assert (BSR : ExecF.rng RNG (shadow_of (mv_prog c)) (Z.of_nat (nshz (mv_prog c) (mv_prog_len c)))).
    { rewrite E1, E2. eapply ExecF.rng_sub'; [exact BSRNG|]. rewrite nshz_val by lia. rewrite shadow_of_div.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen, SHB.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    assert (FSTK : ExecF.rng RNG (ac_lo F) (ac_sp F - ac_lo F)).
    { eapply ExecF.rng_sub'; [exact FP1|]. unfold ARM_STACK_A in *. lia. }
    assert (AMP : amem_rng (mv_prog c) (mv_prog_len c)).
    { unfold amem_rng, SHB, HIGHMEM_LO. rewrite E1, E2. clear - ABK IB1 IB2 IB3 AH. lia. }
    assert (RP : ExecF.rng RNG (mv_prog c) (mv_prog_len c)).
    { rewrite E1, E2. eapply ExecF.rng_sub'; [exact BRNG| clear - IB1 IB2 IB3; lia]. }
    assert (LT : (mv_pc c <? mv_frame_end c) = true) by (apply Z.ltb_lt; rewrite E3, E5; clear - CUR NE; lia).
    assert (BYTE : U_u8.u8_val c (to_bytes (d_prog d)) = sub).
    { unfold U_u8.u8_val, sub. rewrite LT, E3. apply zbyte_at_to_bytesA; [exact (vw_prog _ WF)| lia]. }
    assert (NEXT : U_u8.u8_pc c = mv_pc c + 1) by (unfold U_u8.u8_pc; rewrite LT; reflexivity).
    assert (SR : 0 <= sub < 256) by (rewrite <- BYTE; apply U_u8.u8_val_range).
    assert (REL1 : vm_rel hp (ac_pay F) (ac_cfg F) (sd_pc d (d_pc d + 1)) (set_pc c (mv_pc c + 1))).
    { clear - REL E3. rewrite E3. vm_rel_fromA REL. }
    assert (WF1 : vm_wf (sd_pc d (d_pc d + 1))).
    { clear - WF CUR NE. destruct WF; constructor; dvcbnA; try assumption; lia. }
    eapply (VOP_nonemptySAU RNG _ (ac_sp F) (ac_gp F) SPE (V_A F) (ac_fr F) c m FR fc
              x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31);
      [exact VIM|exact VB|rewrite E3, E5; exact NE|exact V|exact WFC|exact FP6|].
    eapply ExecF.evtF_cut.
    - eapply (dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof RNG (ac_sp F) (V_A F) c (to_bytes (d_prog d)) (ac_lo F)
                m FR fc (wz SAU_V_U8_RET) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 (wz SPE) (wz (ac_sp F))
                (wz (mv_frame_end c)) x12 x13 x14 x15 x16 x17 (wz (V_A F + 192)) (wz 16) x20 (wz SHB) x22
                (wz (shadow_of (ac_fr F))) x24 (wz (V_A F)) (wz 1) (wz (V_A F + 576)) x28 x29 x30 x31);
        [exact V|exact PB|exact MEMI|exact PRE|exact STK|unfold ARM_STACK_A in ALS; lia|lia
        |right; change VSIZE with SAU_V_SIZE; unfold ARM_STACK_A in ALS; lia
        |rewrite E1, E2; clear - IB3 ATP ALO; lia|exact PL|exact (proj1 RTC)|exact SHZV
        |apply shz0_shz; [lia|exact PL|exact SZP]|exact RV|exact AMP|exact VIM
        |exact FSTK|exact FP3|exact FP6|exact FP7|exact RP|exact BSR].
    - intros ms' (y1 & y11 & y12 & y13 & y14 & y15 & m' & -> & MU & WM & MI' & V' & _ & ST' & _).
      rewrite BYTE. rewrite NEXT in V'. rewrite (ret_pc_even SAU_V_U8_RET) by (unfold SAU_V_U8_RET; first [lia|reflexivity]).
      eapply (VOP_subreturnSAU RNG _ (ac_sp F) (ac_gp F) SPE (V_A F) (ac_fr F) sub m' FR fc
                y1 x5 x6 x7 y11 y12 y13 y14 y15 x16 x17 x20 x22 x24 x28 x29 x30 x31); [exact SR|].
      apply ExecF.evtF_done. exists y1, y13, y14, y15, m'. split; [reflexivity|].
      assert (CLOSE : MemInvA librep hp AI F RNG (sd_pc d (d_pc d + 1)) st m' /\
                      sprivSAU F SPE s sv m' /\ presFA AI F (winFSAU F SPE) m m').
      { eapply (frag_closeSAU librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F K SPE RNG d _ st m m' s sv
                  c (set_pc c (mv_pc c + 1)) LA LBL errv _ (ac_sp F - 16) SP MO SPR MU WM MI' ST');
          [constructor; [left; cbn; unfold SAU_V_SIZE; lia | constructor; [right; cbn; lia | constructor]]
          |unfold ARM_STACK_A in ALS; lia|lia|exact V'|exact REL1|exact WF1|reflexivity..|exact GZB]. }
      destruct CLOSE as (MI1 & SPR1 & PRES1). exact (conj MI1 (conj SPR1 (conj PRES1 SR))).
  Qed.
End Read.
