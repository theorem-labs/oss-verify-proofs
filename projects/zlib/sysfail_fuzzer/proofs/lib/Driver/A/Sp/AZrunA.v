(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Export FpKitA.

 
Ltac zat_branchA :=
  lazymatch goal with
  | |- evtF _ _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => idtac
  end.

 
Ltac zat_pcA K :=
  lazymatch type of K with
  | evtF _ _ _ (MS _ _ ?pk _ _ _ _) =>
      lazymatch goal with
      | |- evtF _ _ _ (MS _ _ ?pg _ _ _ _) =>
          assert_succeeds (assert (bv_unsigned pg = bv_unsigned pk) by (vm_compute; reflexivity))
      end
  end.

 
Ltac zrun_toA K :=
  do 64 (tryif first [zat_pcA K | zat_branchA] then idtac else zstep);
  exact K.



Ltac zrun_toA_fix K fixtac :=
  do 64 (tryif first [zat_pcA K | zat_branchA] then idtac else zstep);
  fixtac; exact K.

 
Ltac zrun_brA :=
  do 64 (tryif zat_branchA then idtac else zstep);
  zat_branchA.
