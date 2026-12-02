(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells RunConst Mem Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW Require Import AImg ABase AHeapP AInstance.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section CANSEC1. Context {rc : runConstT}.

Definition thread_hnrA (L : alayout) (m : amem) (fs : Z) : Prop :=
  rw_cells asegs m (al_t L + 72) [C8 (Z_to_bv 64 fs)] /\ (fs = 0 \/ fs = al_fake L).

Definition AHEAP_P_ngc (L : alayout) (RNG : footprint) (st : astate) (LB : list ablock) (m : amem) : Prop :=
  exists m0, AHEAP_P AHI L RNG st LB m0
    /\ (forall x, x <> wa (al_fake L + 96) -> m x = m0 x) /\ m (wa (al_fake L + 96)) = Some (Z_to_bv 8 1).

End CANSEC1.
