(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzRunS GzRunNoWf GzOpenRunNoWf GzDopenM GzDopenRun.
Import ListNotations.
Open Scope Z_scope.

 
Definition gzdopen_run_o_stmt : Prop :=
  forall garb fd mode,
    GzRunNoWf.gz_runL_nowf GzDopenRun.GZDOPEN_TICKS GzDopenRun.GZDOPEN_TICKS garb
      (fun hk => GzDopenM.gzdopen_m hk fd mode) [] (GzOpenRunNoWf.open_Ro []).

 
Theorem gzdopen_run_o : gzdopen_run_o_stmt.
Proof.
  intros garb fd mode. unfold GzDopenM.gzdopen_m, GzDopenRun.GZDOPEN_TICKS.
  destruct (fd <? 0); cbv beta iota.
  { apply GzRunNoWf.gz_runL_ret_nowf; [lia| lia|].
    split; [intros _; apply Permutation_refl| intros g E; discriminate E]. }
  eapply (GzRunNoWf.gz_runL_bindN_nowf 1 1 2 2 3 3 garb _ _ []
            (fun r kept => match r with None => kept = [] | Some (b, _) => kept = [b] end)); [lia| lia| lia| |].
  { apply GzOpenRunNoWf.gz_runL_malloc_nowf;
      [intros b; apply GzOpenRunNoWf.req_ok_le; unfold GzDopenM.GZDOPEN_PATH_SIZE; lia| reflexivity| intros t; reflexivity]. }
  intros [[pb f]|] kept HK; cbv beta iota in HK |- *; subst kept.
  2: { apply GzRunNoWf.gz_runL_ret_nowf; [lia| lia|].
       split; [intros _; apply Permutation_refl| intros g E; discriminate E]. }
  eapply (GzRunNoWf.gz_runL_bindN_nowf 2 2 0 0 2 2 garb _ _ [pb] (GzOpenRunNoWf.open_Ro [pb])); [lia| lia| lia| |].
  { apply GzOpenRunNoWf.gz_open_runL. apply GzDopenRun.gzdopen_path_len. }
  intros [g|] kept [HN HS].
  - destruct (HS g eq_refl) as [Ek Hok]. subst kept.
    apply (GzRunNoWf.gz_runL_bind00_nowf garb _ _ _ (fun _ k => k = gz_blks g)).
    { apply GzRunNoWf.gz_runL_free_nowf; [left; reflexivity|]. cbn [app GzRunS.gz_rem1]. rewrite N.eqb_refl. reflexivity. }
    intros [] k ->. apply GzRunNoWf.gz_runL_ret_nowf; [lia| lia|].
    split; [intros E; discriminate E|]. intros g' E. injection E as <-. split; [reflexivity| exact Hok].
  - pose proof (HN eq_refl) as HP. apply Permutation_sym, Permutation_length_1_inv in HP. subst kept.
    apply (GzRunNoWf.gz_runL_bind00_nowf garb _ _ _ (fun _ k => k = [])).
    { apply GzRunNoWf.gz_runL_free_nowf; [left; reflexivity|]. cbn [GzRunS.gz_rem1]. rewrite N.eqb_refl. reflexivity. }
    intros [] k ->. apply GzRunNoWf.gz_runL_ret_nowf; [lia| lia|].
    split; [intros _; apply Permutation_refl| intros g E; discriminate E].
Qed.
