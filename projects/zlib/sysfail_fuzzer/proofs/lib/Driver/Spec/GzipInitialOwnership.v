(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWriteRun GzZeroModelL GzCompRunNoWf GzipInitialCompressedModel.
Local Open Scope Z_scope.

Lemma first g gh h post : GzWriteRun.gz_wokw g -> gz_size g = 0 ->
  0 <= gs_tick gh -> gs_tick gh + 8 < 2^31 ->
  GzipInitialCompressedModel.initialize g (hooksS ZHooksD.G0) gh = Prog.MRet ((0,h),post) ->
  gz_self h = gz_self g /\ (forall b, In b (gz_blks h) -> In b (gz_blks g) \/ gs_tick gh <= Z.of_N b).
Proof.
  intros well zero nonneg room run.
  destruct (GzCompRunNoWf.init_runL6_nowf g well zero gh) as
    (value & final & events & actual & _ & _ & _ & ok & _ & limit & _ & _ & (_ & perm & same & _) & _).
  unfold GzipInitialCompressedModel.initialize in run. rewrite run in actual. injection actual as <- <-.
  split; [exact same|]. intros b member. apply (Permutation_in _ perm) in member.
  exact (GzZeroModelL.kept_fresh events (gs_tick gh) (gz_blks g) b nonneg ltac:(lia) ok member).
Qed.
