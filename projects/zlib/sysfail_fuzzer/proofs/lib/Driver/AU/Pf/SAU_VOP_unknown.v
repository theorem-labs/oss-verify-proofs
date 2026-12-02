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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg Require Import SAU_V_stmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Cells Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_fmts Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShzArithA ASpPresSAU ArmReadLemA A_minvA ASpKitSAU ASpKitFSAU ASpCloseSAU ASpKitSSAU AFpZoneSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA ASpKitTDSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg Require SAU_VNoteSite.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_tr_regs SAU_VOP_run_ctx SAU_VOP_checks SAU_VOP_note_budget.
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

Module PLm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.
Module PFm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_fmts.
Module PLNm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_lines.
Module KFm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.
Section Unknown.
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
  #[local] Abbreviation PRES F SPE := (presFA AI F (winFSAU F SPE)).

  Definition V_unknown_stmtSAU : Prop :=
    forall (F : actxA) (K : spconstSAU) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem)
      (s : trslotsSAU) (sv : svregsSAU) (sub : Z)
      (x1 x5 x6 x7 x10 x11 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okSAU F K SPE -> fpA F RNG -> MINV F RNG d st m -> sprivSAU F SPE s sv m -> dconstSAU K d ->
    d_out_bytes d + 239 < 2^63 -> d_n_fail d + 2 < 2^63 -> frm0 fc -> 9 <= sub < 256 ->
    implMDA RNG (bindD (vop_checkD psa_so set_so_psa TGT sub) (fun ok => if ok then DslPrimD.ret tt else chk_fail) d) st
      (vpostSAU librep hp AI F SPE RNG s sv m)
      (MS (lregsSAU F SPE x1 x5 x6 x7 x10 x11 (wz sub) x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
          FR (wz SAU_V_UNKNOWN) fc None m (seg_rom psegsAUS)).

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

  Lemma V_unknownSAU : V_unknown_stmtSAU.
  Proof.
    intros F K SPE RNG d st m s sv sub x1 x5 x6 x7 x10 x11 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 FR fc
      SP FP (c & MCc) SPR DC OB NF FRM SB.
    pose proof MCc as MC. apply MemInvAc_iff in MC. destruct MC as (LA0 & LBL0 & errv0 & MO0).
    pose proof MO0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ST0 & _ & _ & SZ0 & SW0 & _).
    close_ctxSAU F K SPE SP.
    assert (LN1 : (1 <= length (udecZ sub) <= 24)%nat).
    { assert (UA : forall f v, (length (udigits_aux v f) <= f)%nat).
      { induction f as [|f IH]; intros v; cbn [udigits_aux length]; [lia|].
        destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia. }
      unfold udecZ, dec_fuel. destruct (sub =? 0) eqn:E; cbn [length]; [lia|].
      change (udigits_aux sub 24) with (if sub =? 0 then [] else udigits_aux (sub / 10) 23 ++ [48 + sub mod 10]).
      rewrite E. rewrite length_app. cbn [length]. pose proof (UA 23%nat (sub / 10)). lia. }
    eapply (ASpKitTDSAU.implMDA_bindDA RNG _ _ d st
      (fun r st' RNG' ms' => fst r = false /\ implMDA RNG' (chk_fail (snd r)) st' (vpostSAU librep hp AI F SPE RNG s sv m) ms')).
    2:{ intros ok d' st' R' ms' (E & FIN). cbn [fst] in E. subst ok. exact FIN. }
    unfold vop_checkD. unfold fr_avail. apply ASpKitTDSAU.implMDA_pure_bindA. cbv beta zeta. cbn [fst snd].
    unfold DSL_VOP_DIGEST, DSL_VOP_COUNT, DSL_VOP_LAST, DSL_VOP_LIVE, DSL_VOP_SLOT, DSL_VOP_OBJ, DSL_VOP_ALLOC.
    do 7 (replace (sub =? _) with false by (symmetry; apply Z.eqb_neq; lia)).
    apply A_zallocA.implMDA_prefix.
    eapply (VOP_unknown_noteSAU RNG _ (ac_sp F) (ac_gp F) SPE (V_A F) (ac_fr F) m FR fc).
    apply ExecF.evtF_done. unfold lregs0SAU.
    eapply ASpKitTDSAU.implMDA_bindDA.
    { eapply (HVNOTE (run_ctxSAU F) RNG d st m c PFm.FMT_expect_unknown _ [PLm.PA_u sub] (addr! (AddrAUS.p_target_run__760 - 1188)) (ac_sp F) []).
      - exact (run_ctx_siteSAU F K SPE SP).
      - exact (fpA_runSAU F K SPE RNG SP FP).
      - exact (minvc_to_runSAU librep hp AI F K SPE s sv RNG d st m c SP SPR MCc).
      - exact SMF0.
      - destruct SMF3 as (p1 & p2 & R1 & _ & _ & N1 & _). exists p1. split; [exact R1| exact N1].
      - cbn [run_ctxSAU ac_sp]. lia.
      - cbn [run_ctxSAU ac_sp]. unfold zlength. cbn [length]. lia.
      - pose proof (proj2 (spctx_s1SAU F K SPE SP)) as A32. clear - A32. Z.div_mod_to_equations. lia.
      - cbn [u64s]. split; [clear - ALS ALO; pose proof (@ATOP_lo _); unfold ARM_STACK_A in *; lia|].
        split; [cbn [length Z.of_nat]; clear - AAB AB47; lia|]. intros i Hi; cbn in Hi; clear - Hi; lia.
      - vm_compute. reflexivity.
      - cbn [SAU_VNoteSite.vnote_argsSAU SAU_VNoteSite.vnote_argSAU app]. split; [split; [lia| rewrite unsigned_lit by lia; apply Z.mod_small; lia]| exact I].
      - apply PLNm.line_expect_unknown; lia.
      - vm_compute. reflexivity.
      - unfold zlength. rewrite !length_app. cbn [length DslBytes.s]. lia.
      - lazymatch goal with |- Forall _ ?l => change (KFm.bytes_ok l) end.
        repeat first [apply KFm.bytes_ok_app| apply KFm.bytes_ok_s| apply KFm.bytes_ok_udecZ| apply KFm.bytes_ok_cons; [lia|]| apply KFm.bytes_ok_nil].
      - exact OB.
      - exact FRM. }
    cbv beta. intros [] d3 st3 RNG3 ms3 (FK & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR3 & fc3 & m3
                                         & EMS & FRM3 & ED & MI3 & PR3 & MU3 & WM3 & KEEP3).
    cbn [snd] in ED, MI3. subst ms3.
    apply ImplAKit.implMDA_ret. apply ExecF.evtF_done. split; [reflexivity|]. cbn [snd].
    assert (RP : ret_pc (wz SAU_FAIL_TAIL) = wz SAU_FAIL_TAIL).
    { apply ret_pc_even; unfold SAU_FAIL_TAIL; vm_compute; first [split; congruence | reflexivity]. }
    rewrite RP.
    assert (NF3 : d_n_fail d3 + 2 < 2^63).
    { rewrite ED. unfold SAU_VNoteSite.vnote_dSAU. cbv zeta.
      destruct (d_terse d); [| destruct (262144 <? _)]; dvcbnA; lia. }
    pose proof (minvc_from_runSAU librep hp AI F K SPE RNG3 d3 st3 m m3 _ (ac_sp F) SP ltac:(lia) ST0 SZ0 SW0 MU3 WM3 MI3) as MC3.
    pose proof (presFA_from_runSAU AI F K SPE m m3 (ac_sp F) SP ltac:(lia) PR3 MU3 WM3 KEEP3) as PV3.
    pose proof (sprivSAU_presFA AI F K SPE (winVA F) s sv m m3 SP SPR PV3 (win_privSAU_winVA F K SPE SP)) as SPR3.
    assert (FPR : fpA F RNG3).
    { eapply (fpA_fpk_minv AI librep hp); [exact AOK | eexists; exact MC3 | exact FK | exact FP]. }
    assert (INV3 : MemInvA librep hp AI F RNG3 d3 st3 m3) by (eexists; exact MC3).
    destruct INV3 as (c3 & Hc3). apply MemInvAc_iff in Hc3. destruct Hc3 as (LA & LBL & errv & MO).
    pose proof (minv_wfcA librep hp AI _ _ _ _ _ c3 LA LBL errv AOK MO) as WFC.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & CNT & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC
                       & SZ & SW & SHZV & GLOB & VHU & PENA & ERRV & SYSC & SBUF & GZB).
    pose proof FPR as (_ & _ & _ & _ & _ & FP6 & _).
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E19 & _).
    pose proof (vw_n_fail _ WF) as RFAIL.
    unfold chk_fail, DslPrimD.modify, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.modifyD.
    apply ImplAKit.implMDA_ret.
    eapply (VOP_failed_joinSAU RNG3 _ (ac_sp F) (ac_gp F) SPE (V_A F) (ac_fr F) c3 m3 FR3 fc3);
      [exact VIM | unfold VSIZE, SAU_V_SIZE in *; lia | rewrite E19; lia | exact V | exact WFC | exact MEMI | exact FP6 | ].
    intros m4 y10 V4 MU4 WM4 MI4. apply ExecF.evtF_done.
    set (d4 := sd_failed (sd_n_fail d3 (d_n_fail d3 + 1)) true).
    assert (REL4 : vm_rel hp (ac_pay F) (ac_cfg F) d4 (vop_failSAU c3)) by
        (clear - REL; subst d4; unfold vop_failSAU; vm_rel_fromA REL).
    assert (WF4 : vm_wf d4).
    { assert (C4 : 0 <= d_n_fail d3 + 1 < 2^63) by lia.
      clear - WF C4. subst d4. destruct WF; constructor; dvcbnA; try assumption; lia. }
    assert (WVS : win_vs F (ac_sp F - 16) [(V_A F + 128, V_A F + 140)]).
    { constructor; [left; cbn; unfold SAU_V_SIZE; lia | constructor]. }
    assert (CL : MemInvA librep hp AI F RNG3 d4 st3 m4 /\ sprivSAU F SPE s sv m4 /\ presFA AI F (winFSAU F SPE) m3 m4).
    { eapply (frag_closeSAU librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F K SPE RNG3 d3 d4 st3 m3 m4
                s sv _ _ LA LBL errv _ (ac_sp F - 16) SP MO SPR3 MU4 WM4 MI4).
      - eapply stk_munchA; [exact STK | exact MU4 | exact WM4 | cbn; unfold SAU_V_SIZE in VLO; split; [lia | exact I]].
      - exact WVS.
      - unfold ARM_STACK_A in ALS; lia.
      - lia.
      - exact V4.
      - exact REL4.
      - exact WF4.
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
      - exact GZB. }
    destruct CL as (CL1 & CL2 & CL3).
    split; [exact FK|]. exists (wz SAU_FAIL_TAIL), t0, t1, t2, y10, a1, a2, a3, a4, a5, a6, a7, x20, x22, x24, t3, t4, t5, t6, FR3, fc3, m4.
    split; [reflexivity|]. split; [exact FRM3|]. split; [exact CL1|]. split; [exact CL2|].
    eapply presFA_trans; [eapply presFA_weaken; [exact PV3| intros a Ha; apply winVA_winFSAU; exact Ha] | exact CL3].
  Qed.
End Unknown.
