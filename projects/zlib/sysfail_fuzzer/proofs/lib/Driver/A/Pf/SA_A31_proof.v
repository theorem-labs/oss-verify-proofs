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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A31_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require RelroLawsAS.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation in_ablk3 L a := (exists b, In b L /\ ab3_addr b <= a < ab3_addr b + ab3_size b).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmt2SA TrampSysStmtSA D_DISPATCH_proofSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A31_walk SA_A31_calls SA_A31_model SA_A31_exit SA_A31_note.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require KillKeepSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS SysState SysAbsentOk DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
Local Notation wz := (Z_to_bv 64).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA MinvcSysSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A31_join SA_A31_pres SA_A31_minv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Seg Require SA_A31.
Section Op31.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepS : N -> MD PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj unit.
  Variable zkill_gz : GzStateS.gzst -> MD PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz : zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd : zt -> Z -> list Z.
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

    Hypothesis ARG_I31 : forall i, -2^31 <= i < 2^31 -> A_nsiteS.arg_staticA (Z_to_bv 64 i) (PA_i i).
  Hypothesis Z31SA : zstepS 31%N = @SysArmsS.op_file_unlink PStateA aptrA psa_so set_so_psa.
  Hypothesis UNLINK31 : TrampSysStmt2SA.tramp_sysm_unlinkSA_stmt.
  Hypothesis NFDS31 : TrampSysStmtSA.tramp_sysm_nfdsSA_stmt.
  Hypothesis MINVC_SYS_G31 : MinvcSysSA.minvc_sysGA_stmt librep hp AI.
  Hypothesis ERRNO31 : forall m d ps LA LBL, librep m d ps LA LBL -> -2^31 <= zt_errno (d_t d) < 2^31.
  Hypothesis LR_TSYS31 :
    forall (m m' : mem) (d d' : DS) (ps : list Z) (LA LBL : list ablk3)
           (s' : SysState.sysS) (e' : Z),
      librep m d ps LA LBL -> d_h d' = d_h d ->
      d_blocks d' = d_blocks d ->
      d_arena d' = d_arena d ->
      d_t d' = DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d) s') e' ->
      LibRepA.keepsA m m' (fun a => (exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (exists b, In b (A_minvA.lib_arenaA LA) /\ ab3_addr b <= a < ab3_addr b + ab3_size b)
                            \/ (LibRepA.statics_rngA a \/ LibRepA.ihdr_rangeA a)
                            \/ (exists a', ((exists b, In b LBL /\ ab3_addr b <= a' < ab3_addr b + ab3_size b) \/ (exists b, In b (A_minvA.lib_arenaA LA) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b)) /\ a = shadow_of a')) ->
      - 2 ^ 31 <= e' < 2 ^ 31 ->
      librep m' d' ps LA LBL.

  Local Lemma sa31_restore_proof : SA_A31_join.sa31_restore librep hp AI.
  Proof.
    intros F FB RNG d s c m m1 m2 lo mid sv st. cbv zeta.
    intros OK SP FBK FP MC LSV DF DK MU MU2 SH1 WM2 WM MI2 ST2 SYS.
    destruct (proj1 (A_minvA.MemInvAc_iff librep hp AI _ _ _ _ _ _) MC) as (LA & LBL & errv & MO).
    split; [|exact (SA_A31_pres.unlink_frames31SA librep hp AI F FB RNG d s m c LA LBL errv lo mid sv m1 m2 OK SP FBK MO LSV DF DK MU MU2 WM)].
    eapply (SA_A31_minv.unlink_minvc31SA librep hp AI MINVC_SYS_G31 (arm_ctxA F FB) RNG d s m c LA LBL errv m1 m2 st);
      [apply actx_site_pushA; assumption|exact SP|exact MO|exact MU|exact MU2|exact SH1|exact WM2|exact WM|exact MI2|exact ST2|exact SYS|].
    pose proof MO as (_ & _ & _ & _ & _ & _ & LR & _).
    eapply (LR_TSYS31 m m2 d _ (pws c) LA LBL st (zt_errno (d_t d)));
      [exact LR|reflexivity|reflexivity|reflexivity| | |exact (ERRNO31 _ _ _ _ _ LR)].
    - change (zt_set_sys (d_t d) st = zt_set_errno (zt_set_sys (d_t d) st) (zt_errno (d_t d))). destruct (d_t d); reflexivity.
    - exact (SA_A31_pres.unlink_lib_keeps31SA librep hp AI F FB RNG d s m c LA LBL errv m1 m2 OK SP MO MU MU2 WM).
  Qed.

  Theorem sa31_core : arm_stmtSA RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI 31%N.
  Proof. eapply SA_A31_join.sa31_join; first [eassumption | exact sa31_restore_proof]. Qed.

  Theorem sa31_proof (exit_kitA : mem -> Prop) : SA_A31.SA_A31_stmt RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI exit_kitA.
  Proof. apply arm_stmtSAx_of. exact sa31_core. Qed.
End Op31.
