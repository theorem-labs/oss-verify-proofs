(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState GzBoundS SysAbsentOk AstrOk.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MState Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA ImplA FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU SchedRepSAU GzCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt GzLocaleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Stdio_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a FrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzArmCallSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzArmCallFsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA GzCallInstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation LR := LibRepFullA.librepFullA.
Local Notation HP := LibRepA.hpA.
Local Notation rt := RtCellsA.rt_cellsA.
Local Notation footprint := ExecF.footprint.
Local Notation ivl := Frame.ivl.
From Stdlib Require Import Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSRefileA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzRepsCAU ZtRepA GzStateAU GzCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GlobalShadowAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU LibRepAP LibLawsStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzSlotUpdatesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzHeapWriteAU GzRefileMachSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation rh := GzRhinvCAU.gz_rhinvCA.
Local Notation wh := (GzCallAU.gz_whinvA psegsAUS).
Local Notation emptyrep := (fun (_ : mem) (_ : DS) (_ : list Z) (_ _ : list ablk3) => True).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzHeapCloseAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LblNoDupA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqS GzqM GzqRun GzErrorS ZHooksS GzRunNoWf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSExitA ZliftSExitSoA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmBudLemSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzClearerrPfSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzSeekRun GzSeekM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A53_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.

Definition rewind_result g (q:Z*gzst) := q=(-1,g) \/ q=(0,gz_reset_m g).
Lemma rewind_run (d : DS) g : ZtInvU.ZT_ERRNO_RANGE d ->
  exists q gh, GzSeekM.gzrewind_m (ZHooksS.hooksS ZHooksD.G0) g (ZHooksS.gs0 d)=Prog.MRet (q,gh)
    /\ rewind_result g q /\ ZHooksS.gs_tick gh=d_alloc_n d /\ -2^31<=ZHooksS.gs_errno gh<2^31.
Proof.
  intros E0. unfold GzSeekM.gzrewind_m. destruct (GzSeekM.gzrewind_ok g);[|do 2 eexists;split;[reflexivity|];split;[now left|exact (conj eq_refl E0)]].
  unfold ZIface.sbind. cbn [ZHooksS.hooksS ZHooksS.gh_lseek].
  unfold ZHooksS.sys_step, ZHooksS.gs0. cbn [ZHooksS.gs_sys ZHooksS.gs_errno].
  pose proof (SU_A53_proof.sys_lseek_errno_rangeU (zt_sys (d_t d)) (zt_errno (d_t d)) (gz_fd g) (gz_start g) SysState.SEEK_SET E0) as ER.
  destruct (SysState.sys_lseek (zt_sys (d_t d)) (zt_errno (d_t d)) (gz_fd g) (gz_start g) SysState.SEEK_SET) as [[rr en] sy].
  cbn [Prog.mbind fst snd] in *. destruct (rr =? -1).
  - do 2 eexists;split;[reflexivity|];split;[now left|exact (conj eq_refl ER)].
  - unfold GzErrorS.gz_msg_free_h. destruct (gz_msg_freed g); do 2 eexists. all: split;[reflexivity|];split;[now right|exact (conj eq_refl ER)].
Qed.

Section Clear.
  Context {rc : runConstT}.
  Lemma facts resv RNG (d:DS) s i g (Q:(Z*gzst)*DS->PStateA->footprint->machine_state->Prop) ms :
    dinv d -> h_p (nthN i (d_h d) h_empty)=Some (ZO_gz g) ->
    Permutation (map fst (d_blocks d)) (LibInvD.slots_blks (d_h d)) ->
    d_alloc_n d<2^31 -> ZtInvU.ZT_ERRNO_RANGE d ->
    implMDA RNG (ZHooksS.zliftS (amallocD resv) afreeD ZHooksD.G0 (fun hk=>GzSeekM.gzrewind_m hk g) d) s Q ms ->
    implMDA RNG (ZHooksS.zliftS (amallocD resv) afreeD ZHooksD.G0 (fun hk=>GzSeekM.gzrewind_m hk g) d) s
      (fun r s' RNG' ms' => Q r s' RNG' ms' /\ rewind_result g (fst r)
        /\ GzArmCallSAU.zlift_exitA d (snd r) /\ d_alloc_n (snd r)=d_alloc_n d
        /\ ZtInvU.ZT_ERRNO_RANGE (snd r) /\ psa_so s'=psa_so s
        /\ ZliftSRefileA.gz_refile_facts d (snd r) i g (snd (fst r)) 0) ms.
  Proof.
    intros DI HG PB AC MSG H. destruct (rewind_run d g MSG) as (q & gh & RUN & RQ & TK & ER).
    pose proof (ArmBudLemSAU.implMDA_tall_and RNG _ s Q (fun p : ((Z*gzst)*DS)*PStateA => psa_so (snd p)=psa_so s) ms H
      (ZliftSExitSoA.zliftS_keeps psa_so (amallocD resv) afreeD (ZliftSExitSoA.amallocD_keeps_so resv)
        ZliftSExitSoA.afreeD_keeps_so (Z*gzst) ZHooksD.G0 (fun hk=>GzSeekM.gzrewind_m hk g) d s)) as H1.
    pose proof (ZliftSExitA.zliftS_exit_errnoF psegsAUS _ _ (amallocD resv) afreeD RNG _ ZHooksD.G0
      (fun hk=>GzSeekM.gzrewind_m hk g) d _ gh s _ ms RUN H1) as H2.
    pose proof (ZliftSRefileA.zliftS_refile_nowf psegsAUS _ _ (amallocD resv) afreeD RNG (Z*gzst) ZHooksD.G0
      (fun hk=>GzSeekM.gzrewind_m hk g) snd GzSeekRun.gzseek_rel 0 0 d i g s _ ms
      (GzSeekRun.gzrewind_run_nowf ZHooksD.G0 g _ (Permutation_refl _)) (fun a kept H=>H) HG PB
      (proj2 (di_ids _ DI)) (proj1 (di_ids _ DI)) (proj1 (vw_alloc_n _ (di_wf _ DI))) ltac:(lia) H2) as H3.
    eapply implMDA_mono;[exact H3|]. intros [g' d'] s' R' ms' (((POST & SO) & EQ & ZE & AT & ET) & RF).
    cbn [fst snd] in *. subst q. unfold ZtInvU.ZT_ERRNO_RANGE. rewrite ET. rewrite TK in AT. tauto.
  Qed.
End Clear.
