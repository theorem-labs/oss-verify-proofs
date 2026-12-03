(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzWriteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zr Require GzZrC0U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

Lemma bmap_key9 : forall bl (LBL : list block) x k, LibBlkMap.bmap bl LBL x = Some k -> In x (map fst bl).
Proof.
  induction bl as [|[b' e] bl IH]; intros LBL x k H; [discriminate|].
  cbn [LibBlkMap.bmap] in H. destruct LBL as [|blk LBL']; [discriminate|].
  destruct (N.eqb_spec b' x) as [E|E]; [left; exact E| right; exact (IH LBL' x k H)].
Qed.

Section ZwhBlks.
  Context {rc : runConstT}.

  Lemma zwh_blks : forall (m : mem) (d : DS) (LBL : list block) (p : Z) (g : gzst),
    GzZrC0U.ZWH m d LBL p g ->
    List.NoDup (gz_blks g) /\ incl (gz_blks g) (map fst (DState.d_blocks d)).
  Proof.
    intros m d LBL p g HW.
    destruct HW as (_ & _ & _ & _ & HIH). destruct HIH as (ND & HIN & _).
    split; [exact (proj1 (NoDup_ListNoDup _) ND)|].
    intros b Hb. destruct (HIN b Hb) as (k & Ek & _). exact (bmap_key9 _ _ _ _ Ek).
  Qed.
End ZwhBlks.
