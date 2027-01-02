(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Bytes Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import PutsDriverWalkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require PutsDriverA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Tactic Notation "dbgF" string(tag) := idtac tag; match goal with |- ?G => idtac G end.

Section FB47cl.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).

  Theorem FB47_cl :
    ltac:(first [ exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.PutsDriverA.FB47_stmt RESV)
                | exact (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.PutsDriverA.FB47_stmt rc RESV)
                | exact (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.PutsDriverA.FB47_stmt RESV) ]).
  Proof.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.PutsDriverA.FB47_stmt,
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.PutsDriverA.ctx47.
    intros F FB sv (AOK & ESP & BK & FB64 & LSV & RSV).

    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk_lin _ _ BK) as (_ & FB0 & _ & FBT).
    assert (FS : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC).
    { first [ (vm_compute; intro X; discriminate X) | dbgF "FB47_FS"; fail 1 ]. }
    assert (SH : 0 <= SHB /\ SHB < 2^60).
    { first [ (vm_compute; split; [intro X; discriminate X| reflexivity]) | dbgF "FB47_SHB"; fail 1 ]. }
    assert (FBR : 0 <= FB < 2^47) by (first [ lia | dbgF "FB47_RNG"; fail 1 ]).
    split; [exact FBR|].
    split; [first [ (Z.div_mod_to_equations; lia) | dbgF "FB47_MOD8"; fail 1 ]|].
    unfold shadow_of.
    first [ rewrite Z.shiftr_div_pow2 by lia | dbgF "FB47_SHR"; fail 1 ].
    change (2 ^ 3) with 8.
    assert (Q : 0 <= FB / 8 < 2^44).
    { first [ (split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]) | dbgF "FB47_DIV"; fail 1 ]. }
    first [ lia | dbgF "FB47_END"; fail 1 ].
  Qed.
End FB47cl.
