(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Total.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Copy Require Spec Model Combined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Api14.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_icwA A_icL2A A_icwStmt A_icStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
Import ListNotations.
Open Scope Z_scope.

Section Link.
Context {rc : runConstT}.
Variable AI : AMalloc_iface.AMallocIface.
Variable reserved : list (Z * Z).

Definition keeps (s next : inflate_state) :=
  is_head next = is_head s /\ (LibRepA.CARS s -> LibRepA.CARS next).
Definition traces := [[ABase.AFREE_PC; A_icStmt.A_IC_RA_ZF]].
Definition image := Copy.Combined.image AI reserved A_icL2A.srep_infTA LibRepA.inf_blksA keeps
  2 AddrAUS.f_inflateCopy A_icwStmt.ICOPY_STK_A traces.

Theorem verified : Copy.Spec.contract image.
Proof. exact (Copy.Combined.lift _ _ _ _ _ Api14.inflateCopy14_m _ _ _ _
    (A_icL2A.icopy_okA AI reserved (A_icwA.copy_walkA_ok AI reserved))). Qed.

Definition provider : Copy.Model.implementation :=
  Total.link Copy.Spec.model image verified
    (Copy.Combined.semantics AI reserved A_icL2A.srep_infTA LibRepA.inf_blksA keeps
    2 AddrAUS.f_inflateCopy A_icwStmt.ICOPY_STK_A traces).

Definition copy := Copy.Combined.lower AI reserved A_icL2A.srep_infTA LibRepA.inf_blksA keeps
  Api14.inflateCopy14_m 2 AddrAUS.f_inflateCopy A_icwStmt.ICOPY_STK_A traces (Total.verified provider).
End Link.
