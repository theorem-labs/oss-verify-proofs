(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA Callee6a ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Stdio_kit StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShzArithA.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASpPresSA ArmReadLemA A_minvA ASpKitSA ASpKitFSA ASpCloseSA AFpZoneSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import SA_tr_J SA_tr_V.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Seg Require Import SA_V_stmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_fmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_vnote.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_vop_libA A_nsiteS A_vsiteA A_runsiteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASpKitSSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_Vchk_lib SA_Vkit SA_Vnote.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA.
From Stdlib Require Import Strings.String.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.
#[local] Abbreviation MDA := (DslMonad.MD PStateA aptrA zt zobj).
Local Notation wz z := (Z_to_bv 64 z).
Module PLm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZSerDI ZSerS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.

Section Entry.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  Definition check := SA_V_stmts.V_check_stmtSA resv (ZArmsModelSA.ZSTEPSA resv AddrAS.d_sc_io)
    (ZArmsModelSA.ZKDA resv) (ZArmsModelSA.ZKIA resv) (ZArmsModelSA.ZKGA resv)
    ZSerDI.zser_defS ZSerDI.zser_infS ZSerS.ser_gzS ZSerS.ser_fdS
    LibRepFullA.librepFullA LibRepA.hpA AInstanceFSA.AI_SA.

End Entry.

Section Cursor.
  Context {rc : runConstT}.
  Local Notation LR := LibRepFullA.librepFullA.
  Local Notation HP := LibRepA.hpA.
  Local Notation AI := AInstanceFSA.AI_SA.
  Lemma note : vnote_siteA_stmt LR HP AI.
  Proof. apply vnote_siteA; first [CoreCallsA.operation_runtime |CoreCallsA.operation_cell]. Qed.
  Local Ltac frame := CoreCallsA.operation_frame.

  Lemma advance F K SPE RNG (d : DS) st m mn k slots sv c next :
    spctx_okSA F K SPE -> sprivSA F SPE k slots sv m -> dconstSA K d -> MemInvAc LR HP AI F RNG d st m c ->
    d_pc d <= next <= d_fe d -> VAT psegsAS mn (V_A F) (set_pc c next) ->
    munch [(V_A F+16,V_A F+24)] m mn -> wmono psegsAS m mn -> mem_inv psegsAS mn ->
    stk psegsAS m (ac_lo F) (ac_sp F) ->
    MemInvA LR HP AI F RNG (sd_pc d next) st mn /\ sprivSA F SPE k slots sv mn /\ presFA AI F (winFSA F SPE) m mn /\
    dconstSA K (sd_pc d next) /\ vm_wf (sd_pc d next).
  Proof.
    intros SP SPR DC MC pc V MU WM MI ST. close_ctxSA F K SPE SP.
    eapply (minv_advanceSA LR HP AI ltac:(frame) ltac:(frame) ltac:(frame) ltac:(frame) ltac:(frame)
      F K SPE RNG d st m mn k slots sv c next [(V_A F+16,V_A F+24)] (ac_sp F)); try eassumption.
    - constructor; [left; cbn; unfold SA_V_SIZE; lia|constructor].
    - unfold ARM_STACK_A in *; lia.
    - lia.
    - eapply stk_transport_disjoint; [exact ST|exact MU|exact WM|cbn; unfold SA_V_SIZE in *; lia].
  Qed.
End Cursor.
Ltac note_side :=
    first [assumption |apply presFA_refl
      |lazymatch goal with
       | |- fmt_staticA _ _ = true => vm_compute; reflexivity
       | |- PLm.fp_calls _ _ _ = [] => vm_compute; reflexivity
       | |- args_staticA _ [] => exact I
       | |- Forall _ _ => repeat first [apply bytes_ok_app|apply bytes_ok_s|apply bytes_ok_udecZ|apply bytes_ok_sdecZ
         |apply bytes_ok_cons; [lia|]|apply bytes_ok_nil
         |lazymatch goal with |- context [pass_fail ?b] => unfold pass_fail; destruct b end]
       | |- _ mod 2 = 0 => vm_compute; reflexivity
       | |- 0 <= _ < 2^64 => vm_compute; split; congruence
       | |- d_out_bytes _ + _ < _ => cbn [d_out_bytes sd_pc]; lia
       | |- d_n_fail _ + _ < _ => cbn [d_n_fail sd_pc]; lia
       end].
