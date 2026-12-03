(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
Open Scope Z_scope.

Local Notation ablk3 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr * Z * Z)%type.

Definition SREP_DEF_MONO_A (srep_defA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.mem -> (N -> option ablk3) -> (Z -> option Z) -> Z ->
                              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state -> Prop) : Prop :=
  forall m L HA HA' pv z ds, srep_defA m L HA pv z ds -> (forall a h, 0 < a -> HA a = Some h -> HA' a = Some h) -> srep_defA m L HA' pv z ds.

Definition SREP_INF_MONO_A (srep_infA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.mem -> (N -> option ablk3) -> (Z -> option Z) -> Z ->
                              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state -> Prop) : Prop :=
  forall m L HA HA' pv z st, srep_infA m L HA pv z st -> (forall a h, 0 < a -> HA a = Some h -> HA' a = Some h) -> srep_infA m L HA' pv z st.

Definition HFP_TFP_A (tfpA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop)
  (hfpA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt -> list ablk3 -> (Z -> option Z) -> Z -> Z -> Prop) : Prop :=
  forall t LA HA h a, hfpA t LA HA h a -> tfpA t LA HA a.
