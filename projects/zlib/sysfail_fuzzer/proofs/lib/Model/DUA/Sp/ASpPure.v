(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslRunD ArmSpecA.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).

 
Definition hdr_dA (d : DS) : Z * DS :=
  let '(raw, pc', fe') := hdrZ (d_prog d) (d_pc d) in (raw, sd_fe (sd_pc (sd_op_off d (d_pc d)) pc') fe').
 
Definition l0_dA (d : DS) : Z * DS := let '(raw, d1) := hdr_dA d in (raw, sd_budget (sd_nbits d1 0) (d_budget d1 + 1)).

 
Definition vroomA (d : DS) : Prop :=
  d_n_chk d + 2^28 < 2^63 /\ d_n_fail d + 2^28 < 2^63 /\ d_out_bytes d + 2^28 < 2^63 /\ d_budget d < 2^62 /\ d_steps d < 2^62.

 
Definition account_funA (opn r : Z) (d : DS) : DS :=
  let last := norm_rc r in
  let d := sd_digest (sd_last_rc d last) (fnv_fold (d_digest d) [opn; last]) in
  if last =? DSL_OK then sd_n_ok d (d_n_ok d + 1)
  else if last =? DSL_LIBERR then sd_saw_liberr (sd_n_liberr d (d_n_liberr d + 1)) true
  else sd_n_skip d (d_n_skip d + 1).

 
Definition fl_relA (opn : Z) (d3 d' : DS) : Prop :=
  exists rc d4, 0 <= rc <= 2 /\ dinv d4 /\ arm_frame d3 d4 /\ d' = account_funA opn rc d4.

 
Definition hclear_relA (slot : N) (d0 d' : DS) : Prop :=
  (nthN slot (d_h d0) h_empty = h_empty /\ d' = d0)
  \/ (h_kind (nthN slot (d_h d0) h_empty) <> 0 /\ kill_frame (hclr slot d0) d').

 
Definition td1_relA (k : Z) (i : N) (d d' : DS) : Prop :=
  if h_kind (nthN i (d_h d) h_empty) =? k then hclear_relA i d d' else d' = d.
