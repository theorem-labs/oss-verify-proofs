(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA FrameOccA RtCellsA RtCellsHeapA FrameA Callee6a CalleeF6a CalleeSnp6a CalleeFw6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ArmSpecA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import PenvA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_vnote.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require FrameFlagA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import MonadF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA ArmKeepKitSAU ArmFrameSAU ArmFrameEntSA ArmReadLemA ShadowKitA A_vnvA A_dnoteA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_vnvA A_nsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_nsiteA ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A31_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require LiteralNoteAU LiteralDataAU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require RelroLawsAS.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation in_ablk3 L a := (exists b, In b L /\ ab3_addr b <= a < ab3_addr b + ab3_size b).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmt2SAU TrampSysStmtSAU D_DISPATCH_proofSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_A31_walk SAU_A31_calls SAU_A31_model SAU_A31_exit SAU_A31_note.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require KillKeepSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS SysState SysAbsentOk DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
Local Notation wz := (Z_to_bv 64).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA MinvcSysSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_A31_join SAU_A31_pres SAU_A31_minv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU.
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
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).

  Hypothesis NOTE31 : LiteralNoteAU.note_site_literal librep hp AI.
  Hypothesis ARG_I31 : forall i, -2^31 <= i < 2^31 -> A_nsiteS.arg_staticA (Z_to_bv 64 i) (PA_i i).
  Hypothesis Z31SA : zstepS 31%N = @SysArmsS.op_file_unlink PStateA aptrA psa_so set_so_psa.
  Hypothesis UNLINK31 : TrampSysStmt2SAU.tramp_sysm_unlinkSAU_stmt.
  Hypothesis NFDS31 : TrampSysStmtSAU.tramp_sysm_nfdsSAU_stmt.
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

  Local Lemma sa31_restore_proof : SAU_A31_join.sa31_restore librep hp AI.
  Proof.
    intros F FB RNG d s c m m1 m2 lo mid sv st. cbv zeta.
    intros OK SP FBK FP MC LSV DF DK MU MU2 SH1 WM2 WM MI2 ST2 SYS.
    destruct (proj1 (A_minvA.MemInvAc_iff librep hp AI _ _ _ _ _ _) MC) as (LA & LBL & errv & MO).
    split; [|exact (SAU_A31_pres.unlink_frames31SA librep hp AI F FB RNG d s m c LA LBL errv lo mid sv m1 m2 OK SP FBK MO LSV DF DK MU MU2 WM)].
    eapply (SAU_A31_minv.unlink_minvc31SA librep hp AI MINVC_SYS_G31 (arm_ctxA F FB) RNG d s m c LA LBL errv m1 m2 st);
      [apply actx_site_pushA; assumption|exact SP|exact MO|exact MU|exact MU2|exact SH1|exact WM2|exact WM|exact MI2|exact ST2|exact SYS|].
    pose proof MO as (_ & _ & _ & _ & _ & _ & LR & _).
    eapply (LR_TSYS31 m m2 d _ (pws c) LA LBL st (zt_errno (d_t d)));
      [exact LR|reflexivity|reflexivity|reflexivity| | |exact (ERRNO31 _ _ _ _ _ LR)].
    - change (zt_set_sys (d_t d) st = zt_set_errno (zt_set_sys (d_t d) st) (zt_errno (d_t d))). destruct (d_t d); reflexivity.
    - exact (SAU_A31_pres.unlink_lib_keeps31SA librep hp AI F FB RNG d s m c LA LBL errv m1 m2 OK SP MO MU MU2 WM).
  Qed.

  Theorem sa31_core : arm_stmtSAU RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI 31%N.
  Proof. eapply SAU_A31_join.sa31_join; first [eassumption | exact sa31_restore_proof]. Qed.

  Theorem sa31_proof (exit_kitA : mem -> Prop) : arm_stmtSAUx RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI exit_kitA 31%N.
  Proof. apply arm_stmtSAUx_of. exact sa31_core. Qed.
End Op31.
