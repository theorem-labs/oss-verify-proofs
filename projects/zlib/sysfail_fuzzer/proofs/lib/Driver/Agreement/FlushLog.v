(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzFlushM GzWrite_m GzErrorS GzErrorRun StrError GzWriteRun
  GzRunNoWf GzCompRunNoWf GzWriteRunNoWf GzOIPre.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ArmsGzRR.
Open Scope Z_scope.



Lemma flush_run g fl : (gz_mode g = GZ_WRITE -> GzWriteRun.gz_wokw g) ->
  GzRunNoWf.gz_runL_nowf 9 9 ZHooksD.G0 (fun hk => GzFlushM.gzflush_m hk g fl)
    (gz_blks g) (fun _ _ => True).
Proof.
  intros HW. unfold GzFlushM.gzflush_m. destruct (_ || _)%bool eqn:Guard.
  { apply GzRunNoWf.gz_runL_ret_nowf; [lia|lia|exact I]. }
  apply orb_false_iff in Guard as [M _]. apply negb_false_iff in M. apply Z.eqb_eq in M.
  pose proof (HW M) as W. pose proof W as (_ & HA & _).
  eapply (GzRunNoWf.gz_runL_bind_nowf 0 0 9 9);
    [lia|apply GzWriteRunNoWf.gz_error_none_runL_nowf; [exact HA|apply Permutation_refl]|].
  intros g1 kept [P1 ->]. pose proof (GzErrorRun.gz_error_m_wokw g Z_OK None None W) as W1.
  set (g0 := gz_error_m g Z_OK None None) in *.
  destruct ((fl <? 0) || (GzWrite_m.ZW_FINISH <? fl)) eqn:F.
  { apply GzRunNoWf.gz_runL_ret_nowf; [lia|lia|exact I]. }
  apply orb_false_iff in F as [L H]. apply Z.ltb_ge in L, H.
  assert (HF : 0 <= fl <= 5) by (unfold GzWrite_m.ZW_FINISH in H; lia).
  destruct (gz_skip g0 =? 0) eqn:S.
  - eapply (GzRunNoWf.gz_runL_weaken_nowf 8 8 9 9) with (R:=fun _ _ => True);
      [lia|lia|intros; exact I|].
    eapply (GzRunNoWf.gz_runL_bind_nowf 0 0 8 8) with (R1:=fun r k => r = (0,g0) /\ k = kept);
      [lia|apply GzRunNoWf.gz_runL_ret_nowf; [lia|lia|split; reflexivity]|].
    intros r k [-> ->]. cbn beta iota. eapply (GzRunNoWf.gz_runL_bind_nowf 8 8 0 0);
      [lia| |intros [] k' _; apply GzRunNoWf.gz_runL_ret_nowf; [lia|lia|exact I]].
    eapply GzRunNoWf.gz_runL_perm_nowf; [exact P1|intros; exact I|].
    eapply (GzRunNoWf.gz_runL_weaken_nowf 8 8 8 8);
      [lia|lia|intros; exact I|exact (GzCompRunNoWf.gz_comp_run_L_nowf g0 fl W1 HF)].
  - eapply (GzRunNoWf.gz_runL_bind_nowf 8 8 1 1); [lia| |].
    + eapply GzRunNoWf.gz_runL_perm_nowf; [exact P1| |exact (ArmsGzRR.zero_ready g0 W1)].
      intros r k k' P (Wr & Pr & D). exact (conj Wr (conj (perm_trans Pr P) D)).
    + intros [r g2] k (W2 & P2 & D). cbn in W2, P2, D. cbn beta iota.
      destruct (r =? -1) eqn:R; [apply GzRunNoWf.gz_runL_ret_nowf; [lia|lia|exact I]|].
      apply Z.eqb_neq in R. eapply (GzRunNoWf.gz_runL_bind_nowf 1 1 0 0);
        [lia| |intros [] k' _; apply GzRunNoWf.gz_runL_ret_nowf; [lia|lia|exact I]].
      eapply GzRunNoWf.gz_runL_perm_nowf; [exact P2|intros; exact I|].
      eapply (GzRunNoWf.gz_runL_weaken_nowf 1 1 1 1);
        [lia|lia|intros; exact I|exact (GzCompRunNoWf.gz_comp_run_bufs_nowf g2 fl W2 HF ltac:(tauto))].
Qed.
