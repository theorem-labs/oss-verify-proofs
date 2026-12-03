(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import Strings.String.    
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzRunS GzRunNoWf GzOpenM GzPathS GzOpenRunNoWf GzDopenM.
Import ListNotations.
Open Scope Z_scope.

 
Definition GZDOPEN_TICKS : Z := 3.

 
Definition gzdopen_run_stmt : Prop :=
  forall garb fd mode,
    GzRunNoWf.gz_runL_nowf GZDOPEN_TICKS GZDOPEN_TICKS garb (fun hk => GzDopenM.gzdopen_m hk fd mode) [] GzOpenRunNoWf.open_R.

 
Lemma dopen_udigits_len : forall f v, (length (DslBytes.udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [DslBytes.udigits_aux]; [cbn [length]; lia|].
  destruct (v =? 0); [cbn [length]; lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
Qed.

Lemma dopen_sdec_len : forall v, (length (DslBytes.sdecZ v) <= 25)%nat.
Proof.
  assert (U : forall v, (length (DslBytes.udecZ v) <= 24)%nat).
  { intros v. unfold DslBytes.udecZ, DslBytes.dec_fuel. destruct (v =? 0); [cbn [length]; lia| apply dopen_udigits_len]. }
  intros v. unfold DslBytes.sdecZ. destruct (v <? 0); cbn [length]; [specialize (U (- v)); lia| specialize (U v); lia].
Qed.

Lemma gzdopen_path_len : forall fd, Z.of_nat (length (GzDopenM.gzdopen_path fd)) <= GzPathS.GZ_PATH_MAX.
Proof.
  intros fd. unfold GzDopenM.gzdopen_path. rewrite !length_app. pose proof (dopen_sdec_len fd) as L.
  change (length (DslBytes.s "<fd:"%string)) with 4%nat. change (length (DslBytes.s ">"%string)) with 1%nat.
  unfold GzPathS.GZ_PATH_MAX. lia.
Qed.

 
Theorem gzdopen_run : gzdopen_run_stmt.
Proof.
  intros garb fd mode. unfold GzDopenM.gzdopen_m, GZDOPEN_TICKS.
  destruct (fd <? 0); cbv beta iota.
  { apply GzRunNoWf.gz_runL_ret_nowf; [lia| lia| intros g E; discriminate E]. }
  eapply (GzRunNoWf.gz_runL_bindN_nowf 1 1 2 2 3 3 garb _ _ []
            (fun r kept => match r with None => kept = [] | Some (b, _) => kept = [b] end)); [lia| lia| lia| |].
  { apply GzOpenRunNoWf.gz_runL_malloc_nowf;
      [intros b; apply GzOpenRunNoWf.req_ok_le; unfold GzDopenM.GZDOPEN_PATH_SIZE; lia| reflexivity| intros t; reflexivity]. }
  intros [[pb f]|] kept HK; cbv beta iota in HK |- *; subst kept.
  2: { apply GzRunNoWf.gz_runL_ret_nowf; [lia| lia| intros g E; discriminate E]. }
  eapply (GzRunNoWf.gz_runL_bindN_nowf 2 2 0 0 2 2 garb _ _ [pb] (GzOpenRunNoWf.open_Ro [pb])); [lia| lia| lia| |].
  { apply GzOpenRunNoWf.gz_open_runL. apply gzdopen_path_len. }
  intros [g|] kept [HN HS].
  - destruct (HS g eq_refl) as [Ek Hok]. subst kept.
    apply (GzRunNoWf.gz_runL_bind00_nowf garb _ _ _ (fun _ k => k = gz_blks g)).
    { apply GzRunNoWf.gz_runL_free_nowf; [left; reflexivity|]. cbn [app GzRunS.gz_rem1]. rewrite N.eqb_refl. reflexivity. }
    intros [] k ->. apply GzRunNoWf.gz_runL_ret_nowf; [lia| lia|]. intros g' E. injection E as <-. split; [reflexivity| exact Hok].
  - pose proof (HN eq_refl) as HP. apply Permutation_sym, Permutation_length_1_inv in HP. subst kept.
    apply (GzRunNoWf.gz_runL_bind00_nowf garb _ _ _ (fun _ _ => True)).
    { apply GzRunNoWf.gz_runL_free_nowf; [left; reflexivity| exact I]. }
    intros [] k _. apply GzRunNoWf.gz_runL_ret_nowf; [lia| lia| intros g E; discriminate E].
Qed.
