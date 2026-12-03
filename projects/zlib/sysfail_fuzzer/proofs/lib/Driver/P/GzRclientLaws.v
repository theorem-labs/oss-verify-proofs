(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Section GzRclientLaws.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.

  Definition GZ_RPRES_NONCLIENT : Prop :=
    forall (LB : list block) (sp : Z) (X X' : Z -> Prop) (m m' : mem),
      rpresS LB sp X m m' -> (forall a, X a -> X' a \/ ~ rclientS LB sp a) -> rpresS LB sp X' m m'.

  Definition GZ_RCLIENT_HEAP : Prop :=
    forall (st : PState) (LB LB' : list block) (m : mem) (sp a : Z),
      RHEAP st LB' m -> GzCallP.gz_in_blks LB' a -> rclientS LB sp a -> sp <= a \/ GzCallP.gz_in_blks LB a.
End GzRclientLaws.
