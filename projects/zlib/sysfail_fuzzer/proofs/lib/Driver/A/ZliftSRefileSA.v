(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
Import -(notations) ZIface.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Exec ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS SysState GzRunS GzRunFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunNoWf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2 NodesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSRefileA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.

Section ZliftSRefileSA.
  Context {rc : runConstT}.
  Variable dmalloc : Z -> Monad.M PStateA (option aptrA).
  Variable dfree : aptrA -> Monad.M PStateA unit.
  #[local] Abbreviation DS := (dstate aptrA zt zobj).
  #[local] Abbreviation GH := (gzhooks zgS).

   
  Lemma zliftS_refileSA : forall (RNG : footprint) A garb (m : GH -> SM zgS A) (gres : A -> GzStateS.gzst)
      (R : A -> list N -> Prop) (n j : Z) (d : DS) (i : N) (g : GzStateS.gzst) (s : PStateA)
      (Q : A * DS -> PStateA -> footprint -> machine_state -> Prop) (ms : machine_state),
    GzRunFacts.gz_runL n j garb m (GzStateS.gz_blks g) R ->
    (forall a kept, R a kept -> Permutation (GzStateS.gz_blks (gres a)) kept) ->
    SysState.sys_wf (zt_sys (d_t d)) ->
    h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) ->
    Permutation (map fst (d_blocks d)) (LibInvD.slots_blks (d_h d)) ->
    List.NoDup (map fst (d_blocks d)) ->
    Forall (fun x => Z.of_N (fst x) < d_alloc_n d) (d_blocks d) ->
    0 <= d_alloc_n d -> d_alloc_n d + n <= 2^32 ->
    implMDA RNG (zliftS dmalloc dfree garb m d) s Q ms ->
    implMDA RNG (zliftS dmalloc dfree garb m d) s
      (fun r s' RNG' ms' => Q r s' RNG' ms' /\ ZliftSRefileA.gz_refile_facts d (snd r) i g (gres (fst r)) n) ms.
  Proof. exact (ZliftSRefileA.zliftS_refile psegsAS (at_nodeA psegsAS) fstepS dmalloc dfree). Qed.

   
  Lemma zliftS_refile_nowfSA : forall (RNG : footprint) A garb (m : GH -> SM zgS A) (gres : A -> GzStateS.gzst)
      (R : A -> list N -> Prop) (n j : Z) (d : DS) (i : N) (g : GzStateS.gzst) (s : PStateA)
      (Q : A * DS -> PStateA -> footprint -> machine_state -> Prop) (ms : machine_state),
    GzRunNoWf.gz_runL_nowf n j garb m (GzStateS.gz_blks g) R ->
    (forall a kept, R a kept -> Permutation (GzStateS.gz_blks (gres a)) kept) ->
    h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) ->
    Permutation (map fst (d_blocks d)) (LibInvD.slots_blks (d_h d)) ->
    List.NoDup (map fst (d_blocks d)) ->
    Forall (fun x => Z.of_N (fst x) < d_alloc_n d) (d_blocks d) ->
    0 <= d_alloc_n d -> d_alloc_n d + n <= 2^32 ->
    implMDA RNG (zliftS dmalloc dfree garb m d) s Q ms ->
    implMDA RNG (zliftS dmalloc dfree garb m d) s
      (fun r s' RNG' ms' => Q r s' RNG' ms' /\ ZliftSRefileA.gz_refile_facts d (snd r) i g (gres (fst r)) n) ms.
  Proof. exact (ZliftSRefileA.zliftS_refile_nowf psegsAS (at_nodeA psegsAS) fstepS dmalloc dfree). Qed.
End ZliftSRefileSA.
