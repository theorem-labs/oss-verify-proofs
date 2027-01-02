(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateState. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Image. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Walk. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hclearA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAUx.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ASpPresSAU A_minvA ASpKitSAU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).

Section KitTD.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable librep : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       ((exists b, In b LBL /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size b) \/ (exists b, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.lib_arenaA LA) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size b) \/ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.A_DSLC_LO <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.A_DSLC_HI)
        \/ (exists a', ((exists b, In b LBL /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b <= a' < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size b) \/ (exists b, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.lib_arenaA LA) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b <= a' < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size b)) /\ a = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of a')) ->
       m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) /\ (wview OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) <> None -> wview OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) <> None)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis GS_FRAME : forall m m', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.glob_shzSAU m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) a ->
       m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of a)) = m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of a))
       /\ (wview OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of a)) <> None -> wview OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of a)) <> None)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.glob_shzSAU m'.
  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StdioFilesA.RSTDOUT /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StdioFilesA.RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StdioFilesA.RSTDOUT_BUF /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StdioFilesA.RSTDOUT_BUF + 1024 <= snd iv.

  #[local] Ltac rfpTD WA HP SI AOKs MU WM :=
    first [exact WA | exact HP | exact SI | exact AOKs | exact MU | exact WM | (intros X; discriminate X) | exact 0
          | eassumption].

  

  Lemma minvK_closeA : forall F RNG (d : DS) s m m' W (c c' : vmc) LA LBL errv i pv,
    MemInvAo librep hp AI F RNG d s m c LA LBL errv -> actx_siteA F ->
    munch W m m' -> wmono psegsAUS m m' -> warmA F W [] ->
    mem_inv psegsAUS m' -> stk psegsAUS m' (ac_lo F) (ac_sp F) -> stdout_file m' (psa_so s) ->
    stk_shz0 psegsAUS m' (ac_sp F) ARM_STACK_A -> scratch_okA m' d LA ->
    VAT psegsAUS m' (V_A F) c' -> vm_rel hp (ac_pay F) (ac_cfg F) (hclr i d) c' ->
    mv_arena c' = mv_arena c -> set_nthN i (pws c') pv = pws c ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells m' (zt_sys (d_t d)) -> sbufs_cellsA m' ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAUx.MemInvKcA librep hp AI F RNG i pv d s m' c' LA LBL.
  Proof.
    intros F RNG d s m m' W c c' LA LBL errv i pv MO AOKs MU WM WA MI' ST' SO' SZ' SCR' V' REL' EAR PWS SYS' SBUF'.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & (PENm & PENr) & ERRV & _ & _ & GZB).
    assert (SI : scr_ivsA LA []) by (intros iv []).
    fold (LBa F LA LBL) in HP.
    pose proof AOKs as (Q1 & ALO & ALS & AAB & Q5 & FR32 & INB & TOP & FKR & FKA & VLOC0 & UZ2 & UZ1 & RV & VIM & VAB & ATR).
    assert (INBr : In (ac_buf F) (ac_lb F ++ lib_arenaA LA ++ LBL)) by (apply in_or_app; left; exact INB).
    exists errv.
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF|].
    split. { rewrite EAR. eapply arena_chain_frame_armA; try (rfpTD WA HP SI AOKs MU WM). intros b Hb; exact Hb. }
    split; [exact SCR'|].
    split. { fold (LBa F LA LBL). eapply AHEAP_frame_armA; rfpTD WA HP SI AOKs MU WM. }
    split. { rewrite PWS. eapply librep_frame_armA; try (rfpTD WA HP SI AOKs MU WM). eapply arena_chain_blocks_ofA. exact CH. }
    split; [eapply aef_cells_frame_armA; rfpTD WA HP SI AOKs MU WM|].
    split; [exact SO'|].
    split. { eapply bytes_at_blk_frame_armA; try (rfpTD WA HP SI AOKs MU WM); unfold zlength, to_bytes in *; rewrite ?length_map; lia. }
    split. { eapply bytes_at_blk_frame_armA; try (rfpTD WA HP SI AOKs MU WM); unfold zlength, to_bytes in *; rewrite ?length_map; lia. }
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split; [eapply errno_frame_armA; rfpTD WA HP SI AOKs MU WM|].
    split; [eapply astdout_ptr_cells_frame_armA; rfpTD WA HP SI AOKs MU WM|].
    split; [exact MI'|]. split; [exact ST'|].
    split; [eapply rauxv_ok_frame_armA; rfpTD WA HP SI AOKs MU WM|].
    split; [eapply rt_cells_frame_armA; rfpTD WA HP SI AOKs MU WM|].
    split; [exact SZ'|].
    split. { unfold stk_shw, shw in *. eapply wr_at_transport; [exact SW| exact WM]. }
    split; [eapply shz0_V_frame_armA; rfpTD WA HP SI AOKs MU WM|].
    split; [eapply glob_shz_frame_armA; rfpTD WA HP SI AOKs MU WM|].
    split; [eapply vhull_okA_mono; [exact VHU| exact WM| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le_refl]|].
    split. { split; [eapply penvA_m_frame_armA; rfpTD WA HP SI AOKs MU WM| exact PENr]. }
    split; [exact ERRV|].
    split; [exact SYS'|]. split; [exact SBUF'| exact GZB].
  Qed.
End KitTD.
