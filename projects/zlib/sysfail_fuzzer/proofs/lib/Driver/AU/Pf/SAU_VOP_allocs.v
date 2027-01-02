(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SegBaseSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame ArmStmtSAU SAUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SpinePureSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require SysStepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_fmts Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ASpPresSAU A_minvA ASpKitSAU ASpKitFSAU ASpCloseSAU ASpKitSSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpKitTDSAU A_zallocA A_aefF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg Require Import SAU_VNoteSite.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_tr_regs SAU_VOP_head SAU_VOP_read SAU_VOP_run_ctx SAU_VOP_note_budget SAU_VOP_note_walk SAU_VOP_slots.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg Require Import SAU_V_stmts.
Module PLm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.
Module PFm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_fmts.
Module PLNm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_lines.
Module KFm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.
Section VBranchesSAU.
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
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
  #[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
  #[local] Abbreviation fpk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk.

  #[local] Abbreviation TGT :=
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA RESV zstepS zkill_def zkill_inf zkill_gz
       zser_def zser_inf zser_gz zser_fd).

  #[local] Abbreviation MINV := (MemInvA librep hp AI).
  Definition V_allocs_stmtSAU : Prop :=
    forall (F : actxA) (K : spconstSAU) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem)
      (s : trslotsSAU) (sv : svregsSAU)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okSAU F K SPE -> fpA F RNG -> MINV F RNG d st m -> sprivSAU F SPE s sv m -> slots_invSAU F K s ->
    dconstSAU K d -> aroomSAU d -> frm0 fc -> d_fe d <> d_pc d ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.znth (d_prog d) (d_pc d) = 8 ->
    implMDA RNG (dsl_vopD psa_so set_so_psa TGT d) st (vpostSAU librep hp AI F SPE RNG s sv m)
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

  Hypothesis HVNOTE : VOP_note_callerSAU librep hp AI.

  Lemma V_allocsSAU : V_allocs_stmtSAU.
  Proof.
    unfold V_allocs_stmtSAU.
    intros F K SPE RNG d st m s sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 FR fc
      SP FP MI SPR SI DC ROOM FRM NE S8.
    assert (CUR0 : d_pc d <= d_fe d).
    { pose proof MI as (c0 & MC0). apply MemInvAc_iff in MC0. destruct MC0 as (LA0 & LBL0 & errv0 & MO0).
      destruct MO0 as (_ & _ & WF0 & _). exact (proj1 (proj2 (vw_cur _ WF0))). }
    set (d1 := sd_pc d (d_pc d + 1)).
     
    unfold dsl_vopD.
    lazymatch goal with |- implMDA _ (bindD ?MA _ _) _ _ ?M0 =>
      eapply (ASpKitTDSAU.implMDA_bindDA RNG MA _ d st
                (fun r s' RNG' ms' => r = (Z.to_N (d_fe d - d_pc d), d) /\ s' = st /\ RNG' = RNG /\ ms' = M0)) end.
    { unfold fr_avail, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.pureD.
      apply ImplAKit.implMDA_ret. apply ExecF.evtF_done. auto. }
    intros av d0 s0 RNG0 ms0 (E0 & -> & -> & ->). injection E0 as -> ->. cbv beta.
    replace (Z.to_N (d_fe d - d_pc d) =? 0)%N with false by (symmetry; apply N.eqb_neq; lia).
    lazymatch goal with |- implMDA _ (bindD ?MA _ _) _ _ ?M0 =>
      eapply (ASpKitTDSAU.implMDA_bindDA RNG MA _ d st
                (fun r s' RNG' ms' => r = (8, d1) /\ s' = st /\ RNG' = RNG /\ ms' = M0)) end.
    { unfold dsl_u8, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.pureD.
      replace (d_fe d <=? d_pc d) with false by (symmetry; apply Z.leb_gt; lia).
      apply ImplAKit.implMDA_ret. apply ExecF.evtF_done. rewrite S8. auto. }
    intros sb d0 s0 RNG0 ms0 (E0 & -> & -> & ->). injection E0 as -> ->. cbv beta.
    unfold DSL_VOP_SNAP, DSL_VOP_ALLOCS. cbn [Z.eqb Pos.eqb]. cbv iota.
    lazymatch goal with |- implMDA _ (bindD ?MA _ _) _ _ ?M0 =>
      eapply (ASpKitTDSAU.implMDA_bindDA RNG MA _ d1 st
                (fun r s' RNG' ms' => r = (d1, d1) /\ s' = st /\ RNG' = RNG /\ ms' = M0)) end.
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.getD.
      first [apply ImplAKit.implMDA_ret| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.pureD; apply ImplAKit.implMDA_ret].
      apply ExecF.evtF_done. auto. }
    intros d2 d0 s0 RNG0 ms0 (E0 & -> & -> & ->). injection E0 as -> ->. cbv beta.
    apply A_zallocA.implMDA_prefix.
    eapply ExecF.evtF_cut; [exact (V_headSAU librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF
      F K SPE RNG d st m s sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 FR fc
      SP FP MI SPR DC NE)|].
    cbv zeta. rewrite S8. cbn [Z.eqb Pos.eqb]. cbv iota.
    intros ms1 (y1 & y13 & y14 & y15 & m1 & -> & MI1 & SPR1 & PR1 & _). fold d1 in MI1.
    destruct MI1 as (c & MC). pose proof MC as MCc. apply MemInvAc_iff in MC. destruct MC as (LA & LBL & errv & MO).
    close_ctxSAU F K SPE SP.
    pose proof (minv_wfcA librep hp AI _ _ _ _ _ c LA LBL errv AOK MO) as WFC.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & CNT & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC
                    & SZ0 & SW & SHZV & GLOB & VHU & PENA & ERRV & SYSC & SBUF & GZB).
    pose proof FP as (_ & _ & RIMG & _ & _ & RVM & _).
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E21 & _).
    pose proof (vw_alloc_n _ WF) as RAN.
    destruct ROOM as (_ & OUT & _).
    destruct CNT as (_ & NC & _).
    destruct (frame_ctxSAU F K SPE RNG SP FP) as (_ & _ & FRNG).
    destruct (VOP_format_cellsSAU F K SPE s sv m1 SPR1 SI) as (_ & WA & _).
    eapply (VOP_allocs_callSAU RNG _ (ac_sp F) (ac_gp F) SPE (V_A F) (ac_fr F) m1 FR fc
      y1 x5 x6 x7 (wz 8) (wz 8) (wz 8) y13 y14 y15 x16 x17 x20 x22 x24 x28 x29 x30 x31).
    eapply ExecF.evtF_cut.
    { unfold lregs0SAU. eapply A_aefF.A_aef_count_spec; [exact NC|lia|exact RIMG]. }
    intros ms2 ->.
    rewrite (ret_pc_even (addr! (AddrAUS.f_target_run + 0x6a4))) by (vm_compute; first [split; congruence|reflexivity]).
    eapply (VOP_allocs_noteSAU RNG _ (ac_sp F) (ac_gp F) SPE (V_A F) (ac_fr F) SAU_FMT_ALLOCS (d_alloc_n d1) c m1 FR fc
      (wz (addr! (AddrAUS.f_target_run + 0x6a4))) x5 x6 x7 (wz 8) (wz 8) y13 y14 y15 x16 x17 x20 x22 x24 x28 x29 x30 x31);
      [ exact VIM | change (V_A F + SAU_V_SIZE <= 2^64); lia | unfold ARM_STACK_A in ALS; lia | lia | lia | exact V
      | exact WFC | exact MEMI | exact WA | exact RVM | eapply ExecF.rng_sub'; [exact FRNG|lia] | ].
    intros y12 Y12. apply ExecF.evtF_done.
    rewrite E21 in Y12.
    assert (ATR : 0 <= alloc_this_repeat d1 < 2^32 /\ bv_unsigned y12 mod 2^32 = alloc_this_repeat d1).
    { unfold alloc_this_repeat, m32, ones32. rewrite Y12. change 4294967295 with (Z.ones 32).
      rewrite Z.land_ones by lia. split; [apply Z.mod_pos_bound; lia| reflexivity]. }
    assert (OB1 : d_out_bytes d1 + 239 < 2^63) by (subst d1; dvcbnA; lia).
    assert (LN1 : (1 <= length (udecZ (alloc_this_repeat d1)) <= 24)%nat).
    { assert (UA : forall f v, (length (udigits_aux v f) <= f)%nat).
      { induction f as [|f IH]; intros v; cbn [udigits_aux length]; [lia|].
        destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia. }
      unfold udecZ, dec_fuel. destruct (alloc_this_repeat d1 =? 0) eqn:E; cbn [length]; [lia|].
      change (udigits_aux (alloc_this_repeat d1) 24)
        with (if alloc_this_repeat d1 =? 0 then [] else udigits_aux (alloc_this_repeat d1 / 10) 23 ++ [48 + alloc_this_repeat d1 mod 10]).
      rewrite E. rewrite length_app. cbn [length]. pose proof (UA 23%nat (alloc_this_repeat d1 / 10)). lia. }
    unfold lregs0SAU.
    unfold ImplA.implMDA.
    eapply SysStepF.implF_epost_evtF.
    { eapply (HVNOTE (run_ctxSAU F) RNG d1 st m1 c PFm.FMT_allocs _ [PLm.PA_u (alloc_this_repeat d1)] SAU_FMT_ALLOCS (ac_sp F) []).
      - exact (run_ctx_siteSAU F K SPE SP).
      - exact (fpA_runSAU F K SPE RNG SP FP).
      - exact (minvc_to_runSAU librep hp AI F K SPE s sv RNG d1 st m1 c SP SPR1 MCc).
      - exact SMF0.
      - destruct SMF3 as (p1 & p2 & R1 & _ & _ & N1 & _). exists p1. split; [exact R1| exact N1].
      - cbn [run_ctxSAU ac_sp]. lia.
      - cbn [run_ctxSAU ac_sp]. unfold zlength. cbn [length]. lia.
      - clear - Q1. Z.div_mod_to_equations. lia.
      - cbn [u64s]. split; [clear - ALS ALO; pose proof (@ATOP_lo _); unfold ARM_STACK_A in *; lia|].
        split; [cbn [length Z.of_nat]; clear - AAB AB47; lia|]. intros i Hi; cbn in Hi; clear - Hi; lia.
      - vm_compute. reflexivity.
      - cbn [vnote_argsSAU vnote_argSAU app]. split; [exact ATR| exact I].
      - apply PLNm.line_allocs. exact (proj1 ATR).
      - vm_compute. reflexivity.
      - unfold zlength. rewrite !length_app. cbn [length DslBytes.s]. clear - LN1. lia.
      - lazymatch goal with |- Forall _ ?l => change (KFm.bytes_ok l) end.
        repeat first [apply KFm.bytes_ok_app| apply KFm.bytes_ok_s| apply KFm.bytes_ok_udecZ| apply KFm.bytes_ok_cons; [lia|]| apply KFm.bytes_ok_nil].
      - exact OB1.
      - exact FRM. }
    intros [[[] d3] s3] RNG3 ms3 (LE3 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR3 & fc3 & m3
      & EMS & FRM3 & ED3 & MI3 & PR3 & MU3 & WM3 & KEEP3).
    cbn [fst snd] in MI3 |- *. subst ms3.
    rewrite (ret_pc_even SAU_V_ALLOCS_RET) by (vm_compute; first [split; congruence|reflexivity]).
    eapply (VOP_allocs_joinSAU RNG3 _ (ac_sp F) (ac_gp F) SPE (V_A F) (ac_fr F) m3 FR3 fc3
      (wz SAU_V_ALLOCS_RET) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x22 x24 t3 t4 t5 t6).
    split; [exact LE3|].
    exists (wz SAU_V_ALLOCS_RET), t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, x20, x22, x24, t3, t4, t5, t6, FR3, fc3, m3.
    split; [reflexivity|]. split; [exact FRM3|]. split; [| split].
    - eexists. eapply (minvc_from_runSAU librep hp AI F K SPE RNG3 d3 s3 m1 m3 _ (ac_sp F) SP ltac:(lia));
        [exact STK|exact SZ0|exact SW|exact MU3|exact WM3|exact MI3].
    - eapply (sprivSAU_presFA AI F K SPE (winVA F) s sv m1 m3 SP SPR1); [|exact (win_privSAU_winVA F K SPE SP)].
      exact (presFA_from_runSAU AI F K SPE m1 m3 (ac_sp F) SP ltac:(lia) PR3 MU3 WM3 KEEP3).
    - eapply presFA_trans; [exact PR1|]. eapply presFA_weaken;
        [exact (presFA_from_runSAU AI F K SPE m1 m3 (ac_sp F) SP ltac:(lia) PR3 MU3 WM3 KEEP3)|].
      intros a Ha. apply winVA_winFSAU. exact Ha.
  Qed.
End VBranchesSAU.
