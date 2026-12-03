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

Section Dispatch.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : AMalloc_iface.AMallocIface.

  Definition V_chk_prefix_stmtSAU : Prop :=
    forall (F : actxA) (K : spconstSAU) (SPE : Z) (RNG : ExecF.footprint) (d : DS) (st : PStateA) (m : mem)
      (s : trslotsSAU) (sv : svregsSAU) (sub : Z)
      (x1 x5 x6 x7 x11 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okSAU F K SPE -> fpA F RNG -> MemInvA librep hp AI F RNG d st m -> sprivSAU F SPE s sv m ->
    d_n_chk d + 1 < 2^63 -> 1 <= sub < 256 ->
    ExecF.evtF psegsAUS RNG
      (fun ms' => exists m' : mem,
         ms' = MS (lregsSAU F SPE x1 x5 x6 x7 (wz (if sub <=? 7 then SAU_V_ENTRY sub else sub - 1)) (wz (if sub <=? 7 then SAU_VOP_TABLE else 6)) (wz sub) x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
                  FR (wz (if sub <=? 7 then SAU_V_ENTRY sub else SAU_V_UNKNOWN)) fc None m' (seg_rom psegsAUS)
         /\ MemInvA librep hp AI F RNG (sd_n_chk d (d_n_chk d + 1)) st m' /\ sprivSAU F SPE s sv m'
         /\ presFA AI F (winFSAU F SPE) m m')
      (MS (lregsSAU F SPE x1 x5 x6 x7 (wz sub) x11 (wz sub) x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31) FR (wz SAU_V_CHK) fc None m (seg_rom psegsAUS)).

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

  Lemma V_chk_prefixSAU : V_chk_prefix_stmtSAU.
  Proof.
    unfold V_chk_prefix_stmtSAU. intros until fc. intros SP FP MI SPR ROOM SB.
    destruct MI as (c & MC). apply MemInvAc_iff in MC. destruct MC as (LA & LBL & errv & MO).
    close_ctxSAU F K SPE SP. pose proof (minv_wfcA librep hp AI F RNG d st m c LA LBL errv AOK MO) as WFC.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & CNT & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC & SZ0 & SW & SHZV & GLOB & VHU & PENA & ERRV & SYSC & SBUF & GZB).
    pose proof FP as (_ & _ & RI & _ & _ & RVM & _).
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E18 & _).
    pose proof (vw_n_chk _ WF) as RCHK. set (d2 := sd_n_chk d (d_n_chk d + 1)).
    assert (CL : forall m1, VAT psegsAUS m1 (V_A F) (vop_chkSAU c) -> munch [(V_A F + 120, V_A F + 128)] m m1 ->
       wmono psegsAUS m m1 -> mem_inv psegsAUS m1 -> MemInvA librep hp AI F RNG d2 st m1 /\ sprivSAU F SPE s sv m1 /\ presFA AI F (winFSAU F SPE) m m1).
    { intros m1 VV MU WM MM. assert (REL2 : vm_rel hp (ac_pay F) (ac_cfg F) d2 (vop_chkSAU c)).
      { clear - REL. subst d2. unfold vop_chkSAU. vm_rel_fromA REL. }
      assert (WF2 : vm_wf d2).
      { assert (C1 : 0 <= d_n_chk d + 1 < 2^63) by lia. clear - WF C1. subst d2. destruct WF; constructor; dvcbnA; try assumption; lia. }
      assert (WS : win_vs F (ac_sp F - 16) [(V_A F + 120, V_A F + 128)]).
      { constructor; [left; cbn; unfold SAU_V_SIZE; lia| constructor]. }
      eapply (frag_closeSAU librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F K SPE RNG d d2 st m m1 s sv c (vop_chkSAU c) LA LBL errv _ (ac_sp F - 16) SP MO SPR MU WM MM);
        [eapply stk_munchA; [exact STK| exact MU| exact WM| cbn; split; [unfold SAU_V_SIZE in VLO; lia| exact I]]
        | exact WS | unfold ARM_STACK_A in ALS; lia | lia | exact VV | exact REL2 | exact WF2 | reflexivity.. | exact GZB]. }
    eapply (VOP_dispatchSAU RNG _ (ac_sp F) (ac_gp F) SPE (V_A F) (ac_fr F) sub c m FR fc);
      [exact VIM | unfold VSIZE, SAU_V_SIZE in *; lia | lia | rewrite E18; lia | exact V | exact WFC | exact MEMI | exact RVM | exact RI | | ].
    - intros m1 GT VV MU WM MM. apply ExecF.evtF_done. exists m1.
      replace (sub <=? 7) with false by (symmetry; apply Z.leb_gt; lia). split; [reflexivity|]. exact (CL m1 VV MU WM MM).
    - intros m1 LE VV MU WM MM. apply ExecF.evtF_done. exists m1.
      replace (sub <=? 7) with true by (symmetry; apply Z.leb_le; lia). split; [reflexivity|]. exact (CL m1 VV MU WM MM).
  Qed.
End Dispatch.
