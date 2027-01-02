(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA DslPrimD DslRunD.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlibS.zt DslZlibS.zobj).



Definition hdr_dA (d : DS) : Z * DS :=
  let '(raw, pc', fe') := hdrZ (d_prog d) (d_pc d) in (raw, sd_fe (sd_pc (sd_op_off d (d_pc d)) pc') fe').
 
Definition l0_dA (d : DS) : Z * DS := let '(raw, d1) := hdr_dA d in (raw, sd_budget (sd_nbits d1 0) (d_budget d1 + 1)).

Lemma frame_hdrD_eqA : @frame_hdrD PStateA aptrA DslZlibS.zt DslZlibS.zobj = pureD hdr_dA.
Proof. reflexivity. Qed.

 
Definition vroomA (d : DS) : Prop :=
  d_n_chk d + 2^28 < 2^63 /\ d_n_fail d + 2^28 < 2^63 /\ d_out_bytes d + 2^28 < 2^63 /\ d_budget d < 2^62 /\ d_steps d < 2^62.
