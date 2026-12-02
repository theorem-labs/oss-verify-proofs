(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From Stdlib Require Import ZArith NArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require InflateBackStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
Section InflateBackWinA.
  Context {rc : runConstT}.
  Variable trepA : mem -> zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.
  Definition TREP_WIN_GET_A : Prop :=
    forall m t LA HA LA0 (p4 : aptrA) A4 (b3 b2 b1 : ablk3),
      trepA m t LA HA -> LA = LA0 ++ [(p4, A4, 32784); b3; b2; b1] ->
      rw_cells psegsAUS m (A4 + 16)
        [CB (Z.to_nat InflateBackStmtA.WIN_A) (to_bytes (arr_slice (zt_win t) 0 InflateBackStmtA.WIN_A))].
  Definition TREP_WIN_SET_A : Prop :=
    forall (m m' : mem) t LA HA LA0 (p4 : aptrA) A4 (b3 b2 b1 : ablk3) (w : arr),
      trepA m t LA HA -> LA = LA0 ++ [(p4, A4, 32784); b3; b2; b1] -> AddrAUS.img_hi <= A4 ->
      arr_len w = InflateBackStmtA.WIN_A -> (forall j, 0 <= arr_get w j < 256) ->
      rw_cells psegsAUS m' (A4 + 16) [CB (Z.to_nat InflateBackStmtA.WIN_A) (to_bytes (arr_slice w 0 InflateBackStmtA.WIN_A))] ->
      LibRepA.keepsA m m' (fun a => tfpA t LA HA a /\ ~ (A4 + 16 <= a < A4 + 16 + InflateBackStmtA.WIN_A)) ->
      trepA m' (zt_set_win t w) LA HA.
  Definition TREP_WIN_TFP_A : Prop :=
    forall t (w : arr) LA HA a, tfpA (zt_set_win t w) LA HA a <-> tfpA t LA HA a.
End InflateBackWinA.
