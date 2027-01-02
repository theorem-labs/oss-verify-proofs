(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRepU.
Import ListNotations.
Open Scope Z_scope.

 
Theorem srep_def_adler_ok : forall (m : word -> option byte) L HA pv z ds,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdRepU.srep_def m L HA pv z ds ->
  rw_cells DUSImg.psegsUS m (pv + 96) [C8 (Z_to_bv 64 (zs_adler z))] /\ 0 <= zs_adler z < 2^64.
Proof.
  intros m L HA pv z ds (ds' & _ & (S & p & gh & ZS & _) & _).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZRepU.zsrep_hz in ZS.
  destruct ZS as (_ & _ & _ & _ & _ & _ & _ & ADC & _ & _ & _ & _ & ADR & _). exact (conj ADC ADR).
Qed.
