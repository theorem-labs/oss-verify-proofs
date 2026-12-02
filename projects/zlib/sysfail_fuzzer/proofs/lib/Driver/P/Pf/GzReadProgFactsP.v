(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState ZHooksS StrError GzErrorS GzReadM GzReadFuel GzReadRun
  GzReadRunL GzReadRunPd GzReadDecompB GzRunFacts GzReadLfrS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadSkipW GzReadReadW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzReadLoopInvP.
Import ListNotations.
Open Scope Z_scope.

 
Lemma rp_prog_lfr : forall (f fuel : nat) (lenl : Z) (acc : list Z) (n : Z) (bytes : list Z) (er : bool) (g1 : gzst),
  GzRunFacts.gz_lfr ZHooksD.G0 (GzReadLoopInvP.PROG f fuel lenl acc n bytes er g1).
Proof.
  intros f fuel lenl acc n bytes er g1. unfold GzReadLoopInvP.PROG. cbv zeta.
  destruct ((lenl - n =? 0) || er); cbv beta iota.
  - apply GzRunFacts.gz_lfr_ret.
  - exact (GzReadLfrS.gz_read_loop_lfr_rd StrError.strerror_m f ZHooksD.G0 fuel f (lenl - n) (acc ++ bytes) _).
Qed.

Section ProgRun.
   
  Hypothesis DUL : GzReadDecompB.gz_decomp_user_runPdL_stmtB.
  Hypothesis DUS : GzReadDecompB.gz_decomp_user_runPdS_stmtB.

   
  Lemma rp_prog_run : forall (f fuel : nat) (lenl : Z) (acc : list Z) (n : Z) (bytes : list Z) (er : bool) (g1 : gzst),
    0 <= n <= lenl -> GzReadRun.gz_rhinvE g1 -> GzReadRun.gz_rdW g1 ->
    GzRunFacts.gz_runL 8 8 ZHooksD.G0 (GzReadLoopInvP.PROG f fuel lenl acc n bytes er g1) (gz_blks g1)
      (fun r kept => GzReadRun.rrelW g1 r kept).
  Proof using DUL DUS.
    intros f fuel lenl acc n bytes er g1 Hn RH RW.
    assert (HI : GzReadSkipW.INVW g1) by exact (conj RH RW).
    unfold GzReadLoopInvP.PROG. cbv zeta.
    set (g2 := GzReadM.gz_set_xfer (gz_have g1) (gz_next g1) (SysState.s64 (gz_pos g1 + n)) (gz_skip g1) g1).
    assert (HI2 : GzReadSkipW.INVW g2) by exact (GzReadReadW.rdl_INVW_pos g1 (SysState.s64 (gz_pos g1 + n)) HI).
    assert (EB : gz_blks g2 = gz_blks g1) by exact (GzReadReadW.rdl_blks_xfer _ _ _ _ g1).
    assert (ES : gz_self g2 = gz_self g1) by reflexivity.
    destruct ((lenl - n =? 0) || er) eqn:Ec; cbv beta iota.
    -  
      apply GzRunFacts.gz_runL_ret; [lia | lia |].
      destruct HI2 as (RH2 & RW2). unfold GzReadRun.rrelW, GzReadRun.rrel, GzReadRun.rrelI. cbn [snd].
      split; [split; [exact RH2 | split; [rewrite EB; apply Permutation_refl | exact ES]] | exact RW2].
    -  
      assert (HL : 0 < lenl - n).
      { apply orb_false_iff in Ec. destruct Ec as (Ec & _). apply Z.eqb_neq in Ec. clear - Ec Hn. lia. }
      pose proof (GzReadReadW.rdl_Lr_le7 g2) as L7.
      rewrite <- EB.
      apply (GzRunFacts.gz_runL_weaken (GzReadReadW.Lr g2) (GzReadReadW.Lr g2) 8 8 ZHooksD.G0 _ (gz_blks g2)
               (GzReadRun.rrelI GzReadSkipW.INVW g2) _).
      + clear - L7. lia.
      + clear - L7. lia.
      + intros r kept ((RHr & RWr) & HP & HS). unfold GzReadRun.rrelW, GzReadRun.rrel, GzReadRun.rrelI.
        split; [split; [exact RHr | split; [exact HP | rewrite HS; exact ES]] | exact RWr].
      + exact (GzReadReadW.gz_read_loop_runW GzReadRunPd.gz_fetch_runPdL GzReadRunPd.gz_fetch_runPdS DUL DUS fuel f
                 (lenl - n) (acc ++ bytes) g2 HL HI2).
  Qed.
End ProgRun.
