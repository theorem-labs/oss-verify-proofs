(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
Open Scope Z_scope.
Import ListNotations.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
Definition def_slot_set (d : DS) (slot : N) (z : zstrm) (ds : deflate_state) (n : Z) : DS :=
  sd_h d (set_nthN slot (d_h d) {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := n |}).

Section LibRepDef.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.

  Definition LR_DEF_UNUSED_stmt : Prop :=
    forall m d ps LA LBL (slot : N) z ds n, librep m d ps LA LBL -> (slot < 16)%N ->
      nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := n |} ->
      Z.land n DEF_USED = 0 -> ds_status ds = INIT_STATE \/ ds_status ds = GZIP_STATE.

  Definition LR_DEF_HN_CLEAR_stmt : Prop :=
    forall m d ps LA LBL (slot : N) z ds n, librep m d ps LA LBL -> (slot < 16)%N ->
      nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := n |} -> 0 <= n < 2^64 ->
      (ds_status ds = INIT_STATE \/ ds_status ds = GZIP_STATE) ->
      librep m (def_slot_set d slot z ds (Z.land n (Z.lnot DEF_USED))) ps LA LBL.

  Definition LR_WORDS_APART_stmt : Prop :=
    forall m d ps LA LBL (i j : N), librep m d ps LA LBL -> (i < 16)%N -> (j < 16)%N -> i <> j ->
      h_p (nthN i (d_h d) h_empty) <> None -> h_p (nthN j (d_h d) h_empty) <> None ->
      ~ ((exists fd, h_p (nthN i (d_h d) h_empty) = Some (ZO_fd fd)) /\ (exists fd, h_p (nthN j (d_h d) h_empty) = Some (ZO_fd fd))) ->
      nthN i ps 0 <> nthN j ps 0.
End LibRepDef.
