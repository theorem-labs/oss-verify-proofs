(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState DeflateApi2.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BlkDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require kill_stmtSA DispatchSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_vop_libA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.
#[local] Abbreviation MDA := (DslMonad.MD PStateA aptrA zt zobj).
#[local] Abbreviation fpk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk.
#[local] Abbreviation mfSA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA.
Local Notation wz z := (Z_to_bv 64 z).

Lemma bind_once05 {A B} (ma : MDA A) (k : A -> MDA B) d s a d' :
  ma d s = mret (a, d') s -> bindD ma k d s = k a d' s.
Proof. intro E. unfold bindD, Monad.mbind. cbv beta. rewrite E. reflexivity. Qed.

Lemma bounded258_eval05 : forall d s g d', u16DSA d = (g,d') ->
  @dsl_bounded PStateA aptrA zt zobj DslZlib.Lz 258%N d s = mret ((Z.to_N g mod 259)%N,d') s.
Proof.
  intros d s g d' E. unfold dsl_bounded.
  rewrite (bind_once05 _ _ d s g d') by (rewrite dsl_u16_evalSA; exact (f_equal (fun p => mret p s) E)).
  reflexivity.
Qed.
Lemma choice128_eval05 : forall d s b d', u8DSA d = (b,d') ->
  @dsl_choice PStateA aptrA zt zobj 128%N d s = mret ((Z.to_N b mod 128)%N,d') s.
Proof.
  intros d s b d' E. unfold dsl_choice.
  rewrite (bind_once05 _ _ d s b d') by (rewrite dsl_u8_evalSA; exact (f_equal (fun p => mret p s) E)).
  reflexivity.
Qed.

Definition reads05 {B} (k : N -> N -> N -> N -> MDA B) : MDA B :=
  bindD (dsl_bounded DslZlib.Lz 258%N) (fun g =>
  bindD (dsl_bounded DslZlib.Lz 258%N) (fun l =>
  bindD (dsl_bounded DslZlib.Lz 258%N) (fun n => bindD (dsl_choice 128%N) (k g l n)))).

Lemma eval_reads05 {B} (k : N -> N -> N -> N -> MDA B) d s g d1 l d2 n d3 b d4 :
  u16DSA d = (g,d1) -> u16DSA d1 = (l,d2) -> u16DSA d2 = (n,d3) -> u8DSA d3 = (b,d4) ->
  reads05 k d s = k (Z.to_N g mod 259)%N (Z.to_N l mod 259)%N (Z.to_N n mod 259)%N (Z.to_N b mod 128)%N d4 s.
Proof.
  intros G L Nn Bb. unfold reads05.
  rewrite (bind_once05 _ _ _ _ _ _ (bounded258_eval05 _ s _ _ G)).
  rewrite (bind_once05 _ _ _ _ _ _ (bounded258_eval05 _ s _ _ L)).
  rewrite (bind_once05 _ _ _ _ _ _ (bounded258_eval05 _ s _ _ Nn)).
  apply bind_once05. now apply choice128_eval05.
Qed.
