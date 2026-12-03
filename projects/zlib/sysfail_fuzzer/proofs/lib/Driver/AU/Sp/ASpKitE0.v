(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import list.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation rd_keep := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rd_keep psegsAUS).

Section KitE0.
  Context {rc : runConstT}.

  Lemma shz0_keepA : forall (m m' : mem) P len, shz0 psegsAUS m P len -> 0 <= P -> 0 < len ->
    (forall a', P <= a' < P + len -> rd_keep m m' (shadow_of a')) -> shz0 psegsAUS m' P len.
  Proof.
    intros m m' P len H P0 L0 K. unfold shz0, u8ro in *.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.bytes_at_keep; [exact H|]. intros i Hi.
    rewrite repeat_length in Hi. pose proof (nshz_val P len P0 L0) as NV.
    assert (IB : Z.of_nat i < (P + len - 1) / 8 - P / 8 + 1) by lia.
    assert (E : shadow_of P + Z.of_nat i = shadow_of (Z.max P (8 * (P / 8 + Z.of_nat i)))).
    { rewrite !shadow_of_div. Z.div_mod_to_equations. lia. }
    assert (R : P <= Z.max P (8 * (P / 8 + Z.of_nat i)) < P + len) by (Z.div_mod_to_equations; lia).
    rewrite E. apply (proj1 (K _ R)).
  Qed.

  Lemma shw_keepA : forall (m m' : mem) P len, shw psegsAUS m P len -> 0 <= P -> 0 < len ->
    (forall a', P <= a' < P + len -> rd_keep m m' (shadow_of a')) -> shw psegsAUS m' P len.
  Proof.
    intros m m' P len (W0 & W1 & W) P0 L0 K. split; [exact W0|]. split; [exact W1|]. intros i Hi.
    pose proof (nshz_val P len P0 L0) as NV.
    assert (IB : i < (P + len - 1) / 8 - P / 8 + 1) by lia.
    assert (E : shadow_of P + i = shadow_of (Z.max P (8 * (P / 8 + i)))).
    { rewrite !shadow_of_div. Z.div_mod_to_equations. lia. }
    assert (R : P <= Z.max P (8 * (P / 8 + i)) < P + len) by (Z.div_mod_to_equations; lia).
    rewrite E. apply (proj2 (K _ R)). rewrite <- E. apply W. exact Hi.
  Qed.

  Lemma cells_keepA : forall (m m' : mem) A cs, rw_cells psegsAUS m A cs ->
    (forall x, A <= x < A + Z.of_nat (cells_size cs) -> rd_keep m m' x) -> rw_cells psegsAUS m' A cs.
  Proof. intros. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; eassumption. Qed.
End KitE0.

Section KeepE0.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Local Notation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).
  Local Notation apres := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aheap_pres CI).

  Lemma kpA : forall LB SP (m m' : mem) a, apres LB SP m m' -> 0 <= a < 2^64 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI LB SP a -> rd_keep m m' a.
  Proof. intros LB SP m m' a P Ha HC. destruct (P a Ha HC) as [E W]. split; [unfold mrd; rewrite E; reflexivity| exact W]. Qed.
End KeepE0.
