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
  Definition sa31_restore : Prop :=
    forall F FB RNG (d : DS) s c m m1 m2 lo mid sv st,
    let C := arm_ctxA F FB in let sp := bv_unsigned (wz (ac_s1 F)) in
    let D := TrampSysStmt2SAU.UNLINK_DEPTH_A in let sys := (TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent, TrampSysStmt.SYS_END AddrAUS.d_fabsent) in
    actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME ->
    ABase.ablk FB (FB + AFake_iface.fk_fsize SAU_DS_FKC) -> fpA F RNG ->
    MemInvAc librep hp AI C RNG d s m c -> length sv = 13%nat -> dframeA F FB lo mid sv m -> dfkA FB m ->
    munch [(sp-D,sp); sys; TrampSysStmt2SAU.stk_shadow_ivlA (wz (ac_s1 F)) D] m m1 ->
    munch [(sp-0,sp); sys] m1 m2 -> stk_shz0 psegsAUS m1 sp D ->
    wmono psegsAUS m1 m2 -> wmono psegsAUS m m2 -> mem_inv psegsAUS m2 -> stk psegsAUS m2 (ac_lo F) sp ->
    TrampSysStmtSAU.sys_cells m2 st ->
    MemInvAc librep hp AI C RNG (sd_t d (zt_set_sys (d_t d) st)) s m2 c /\
    dframeA F FB lo mid sv m2 /\ dfkA FB m2 /\ presFA AI C (winArmSAU F FB) m m2.

  Lemma sa31_join : sa31_restore -> arm_stmtSAU RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI 31%N.
  Proof.
    intros REST F FB RNG d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 t3 t4 t5 t6 FR fc m
      OK SP FBK FP MI LSV DF DK _ ROOM _ _ -> -> FC CAP _.
    specialize (CAP ltac:(lia)). destruct MI as [c MC].
    pose proof (SAU_A31_calls.unlink_to_note_callSA UNLINK31 NFDS31 librep hp AI F FB RNG d s m (wz RATP_A) ra (wz (ac_gp F))
      t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 t3 t4 t5 t6 FR fc OK SP FP (ex_intro _ c MC) eq_refl) as WALK.
    pose proof (SAU_A31_model.unlink_note_cont31SA RESV zstepS zkill_def zkill_inf zkill_gz Z31SA d s CAP) as MODEL.
    cbv zeta in MODEL. destruct (SysState.sysm_unlink (zt_sys (d_t d))) as [r st] eqn:UN.
    try rewrite UN in MODEL. try rewrite UN in WALK.
    destruct MODEL as (RR & NR & RUN).
    cbn [dtD_step DslZlibDSA.zlib_targetSA zlib_targetS zlib_targetS_e].
    unfold ImplA.implMDA. rewrite RUN.
    eapply D_DISPATCH_proofSAU.implMDA_evtFSAU with (s := s)
      (Q := fun p s' R ms' => AFpZone.fpk (ac_L F) RNG R /\
        arm_postSAU librep hp AI F FB 31 d m sv (wz (ac_gp F)) (wz RATP_A) p s' R ms')
      (c := bindD (znote psa_so set_so_psa (S_A31_proof.unlink_lineS r (SysState.sysm_nfds st)))
             (fun _ => retD (if r =? 0 then DslState.DSL_OK else DslState.DSL_SKIP))
             (sd_t d (zt_set_sys (d_t d) st))); [exact WALK|].
    intros ms (m1 & m2 & u0 & u1 & u2 & v4 & v5 & v6 & v7 & u3 & u4 & u5 & u6 & -> & MU & MU2 & SH & WM2 & WM & MI2 & ST2 & SC).
    destruct (REST F FB RNG d s c m m1 m2 lo mid sv st OK SP FBK FP MC LSV DF DK
               MU MU2 SH WM2 WM MI2 ST2 SC) as (MNOTE & DF2 & DK2 & PF).
    destruct ROOM as ((PC & _ & OB) & _).
    pose proof (SAU_A31_note.sa31_noteA librep hp AI NOTE31 ARG_I31
      F FB RNG (sd_t d (zt_set_sys (d_t d) st)) s m2 c r (SysState.sysm_nfds st) FR fc
      (wz SAU_A31_walk.SA31_RET_NOTE) u0 u1 u2 (wz (ac_sp F)) (wz (ac_s1 F)) v4 v5 v6 v7
      (wz FB) (wz (shadow_of FB)) (wz FB) (wz r) (wz (if r =? 0 then 0 else 1))
      s7 s8 s9 (wz SHB) (wz (V_A F)) u3 u4 u5 u6 OK SP FBK FP MNOTE RR NR) as NOTE.
    assert (NROOM : d_out_bytes d + 239 < 2^63) by (unfold ARM_OUT_MAX, ARM_NOTES_MAX in OB; lia).
    specialize (NOTE NROOM FC). eapply KillKeepSA.implMDA_bindDS; [exact NOTE|].
    intros a d' s' R ms' [FK NP].
    exact (SAU_A31_exit.unlink_note_continuation31SA librep hp AI F FB d st s' c sv lo mid RNG R m m2
      s7 s8 s9 (wz SHB) (wz (V_A F)) ms' (a,d') r OK PC RR FK DF2 DK2 PF NP).
  Qed.
End Op31.
