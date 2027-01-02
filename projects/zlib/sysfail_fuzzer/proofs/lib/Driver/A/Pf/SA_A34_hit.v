(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA FrameOccA RtCellsA RtCellsHeapA FrameA Callee6a CalleeF6a CalleeSnp6a CalleeFw6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ArmSpecA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import PenvA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_vnote.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require FrameFlagA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import MonadF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_zallocA ArmKeepKitSA ArmFrameSA ArmFrameEntSA ArmReadLemA ShadowKitA EntryKitA A_vnvA A_dnoteA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_vnvA A_nsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_nsiteA ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A34_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require RelroLawsAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation in_ablk3 L a := (exists b, In b L /\ ab3_addr b <= a < ab3_addr b + ab3_size b).
Local Notation wz z := (Z_to_bv 64 z).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require KillKeepSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A34_reload SA_A34_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A34_note SA_A34_exit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A34_scan_close SA_A34_model_frame SA_A34_close SA_A34_close_env SA_A34_join SA_A34_icpt SA_A34_tail.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtSA D_DISPATCH_proofSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require MinvcSysSA LawsGlueA LibLawsFdSlotA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmIcptVuKitSA LibLawsSlotA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState.
Open Scope Z_scope.
Section Hit34.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI).

  Hypothesis LR_FRAMEc : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegsAS m (Mem.wa a) <> None -> wview psegsAS m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis GS_ACI : forall m m', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.glob_shzSA m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegsAS m (Mem.wa (shadow_of a)) <> None -> wview psegsAS m' (Mem.wa (shadow_of a)) <> None)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.glob_shzSA m'.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.RelroLawsAS.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.RelroLawsAS.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.

  Hypothesis GS_SHO : forall L RNG st LB m, AHEAPa L RNG st LB m -> u8ro psegsAS m (shadow_of AddrAS.d_stdout) [Z_to_bv 8 0].

  Hypothesis FREL : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameA.fake_release_a AHEAPa.
  Hypothesis RTMS : forall L RNG st LB m, AHEAPa L RNG st LB m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.rt_real_memset m.
  Hypothesis HSM0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 0.
  Hypothesis HSM : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 3.
  Hypothesis VSN : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeSnp6a.vsnprintf_run6a.
  Hypothesis FWR : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeFw6a.fwrite_run6a psa_so set_so_psa.
  Hypothesis FFLAG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.FrameFlagA.fake_flag_a AI.

    Hypothesis ARG_I34 : forall i, -2^31 <= i < 2^31 -> A_nsiteS.arg_staticA (Z_to_bv 64 i) (PA_i i).
  Hypothesis CLOSE34 : TrampSysStmtSA.tramp_sysm_closeSA_stmt.
  Hypothesis MINVC_SYS_G34 : MinvcSysSA.minvc_sysGA_stmt librep hp AI.
  Hypothesis LR_TSYS34 : SA_A34_close_env.close34_tsys_law librep.
  Hypothesis LR_FD_DROP : ArmIcptVuKitSA.LR_FD_DROP_lawA librep.
  Hypothesis LR_KINDS : LawsGlueA.LR_KINDS_lawA librep hp.
  Hypothesis LR_HP_NONE : LawsGlueA.LR_HP_NONE_lawA hp.
  Hypothesis LR_FD34 : LibLawsFdSlotA.LR_FD_SLOT_lawA librep.
  Hypothesis LR_FD_RANGE34 : LibLawsSlotA.LR_FD_RANGE_lawA librep.
  Lemma sa34_hit : SA_A34_join.sa34_hit_cont librep hp AI.
  Proof.
    intros F FB R0 R d d1 s c m0 m1 lo mid sv i e pfd r err sy y1 t0 t1 t2 y11 y12 y13 y14 y15 y16 y17 s7 s8 s9 s10 t3 t4 t5 t6 FR fc.
    cbv zeta. intros OK SP FBK FP0 FP FK DIN ROOM NB GZ SZ ABS ED IR EE KIND EP EE1 PW HP PV CL MC CELL LEN DF DK PF FC.
    pose proof MC as (LA & LBL & ev & V & VR & WF & _ & _ & _ & LR & _).
    assert (EP1 : h_p (nthN i (d_h d1) h_empty) = Some (ZO_fd pfd)) by (rewrite <- EE1; exact EP).
    destruct (LR_FD34 _ _ _ _ _ _ _ LR IR EP1) as [W H].
    pose proof (LR_FD_RANGE34 _ _ _ _ _ _ _ LR EP1) as RANGE.
    assert (FD : -2^31 <= pfd < 2^31) by (unfold SysState.FD_BASE, SysState.NFD in RANGE; lia).
    rewrite <- EE1 in H. rewrite PW in W. rewrite H in CELL, CL |- *. rewrite W in PV |- *.
    pose proof (SA_A34_close.close34_result _ _ _ _ _ CL) as CR.
    assert (RR : r=0 \/ r= -1) by tauto.
    assert (ER : -2^31 <= err < 2^31) by (destruct CR as [[_ ->]|[_ ->]]; unfold SysState.EBADF; lia).
    assert (ESEL : (if r =? 0 then 0 else err) = err) by (destruct CR as [[-> ->]|[-> ->]]; reflexivity).
    rewrite ESEL. unfold arm_regsSA.
    lazymatch goal with |- ImplA.implMDA _ ?cmd _ ?post _ => eapply D_DISPATCH_proofSA.implMDA_evtFSA with (P:=ImplA.implMDA R cmd s post); [|auto] end.
    eapply SA_A34_close.close34_hit_to_scan with (librep:=librep) (hp:=hp) (AI:=AI) (d:=d1) (c:=set_pc c (if d_pc d <? d_fe d then d_pc d+1 else d_pc d)) (lo:=lo) (mid:=mid) (sv:=sv) (fd:=pfd) (r:=r) (e:=err) (sy:=sy); try eassumption.
    intros mx u0 u1 u2 v1 v2 v3 v4 v5 v6 v7 u3 u4 u5 u6 MCX DFX DKX PFX CX.
    destruct (proj1 (A_minvA.MemInvAc_iff librep hp AI _ _ _ _ _ _) MCX) as (LX & BX & EX & MOX).
    eapply SA_A34_scan_close.sa34_scan_close with (librep:=librep) (hp:=hp) (AI:=AI) (LA:=LX) (LBL:=BX) (errv:=EX) (lo:=lo) (mid:=mid) (sv:=sv) (fd:=pfd); first [eassumption | (split; lia) | idtac].
    intros my cy ra' w0 w1 w2 b0 b1 b2 b3 b4 b5 b6 b7 w3 w4 w5 w6 MCY DFY DKY PY CY.
    assert (PALL : presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 my).
    { eapply ASpPresSA.presFA_trans; [exact PF|]. eapply ASpPresSA.presFA_trans; eassumption. }
    destruct ROOM as ((PC & AR & OB) & PL).
    assert (PC1 : d_pc d <= (if d_pc d <? d_fe d then d_pc d+1 else d_pc d) <= d_fe d) by (destruct (Z.ltb_spec (d_pc d) (d_fe d)); lia).
    eapply (SA_A34_tail.sa34_tail librep hp AI LR_FRAMEc LR_VM GS_ACI ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF GS_SHO FREL RTMS HSM0 HSM VSN FWR FFLAG ARG_I34) with (c:=cy) (lo:=lo) (mid:=mid) (fd:=pfd) (r:=r) (e:=err); try eassumption.
    - subst d1. apply SA_A34_model_frame.sa34_note_frame. exact PC1.
    - subst d1. change (d_out_bytes d + 239 < 2^63). unfold ArmSpecSA.ARM_OUT_MAX, ArmSpecSA.ARM_NOTES_MAX in OB. lia.
  Qed.
End Hit34.
