                                                                                                                     
                                                                
                                                                                                               
                                                                                               
                                                                                                                      
                                                                                                                     
                                                                                                                         
                                                             
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import AsanCtrl AsanQTot.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require RSim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import AcctCore ExecF ITreeAU2 NodesA TsafeQA TsafeQG.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokA MokInvA.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section MokTopA.
  Context {rc : runConstT}.
  Variable NMAX : nat.
  Local Notation TSQ := (tsafeQ node nstepA (D17b.ASU.MokA.MokA.PhiA NMAX) D17b.ASU.MokA.MokA.fstepS2 D17b.ASU.MokA.MokA.alw_stepA (acct_ok NMAX)).

  Lemma tsafeA2_of_walk : forall {R} RNG A (t : itree node (exc R)) mo Q,
    TSQ RNG A t mo (eQ Q) -> D17b.ASU.MokA.MokA.tsafeA2 NMAX RNG A t mo.
  Proof.
    intros R RNG A t mo Q H. unfold D17b.ASU.MokA.MokA.tsafeA2.
    eapply (tsafeQ_mono node nstepA (nsafeA NMAX) D17b.ASU.MokA.MokA.fstepS2 D17b.ASU.MokA.MokA.alw_stepA (acct_ok NMAX)).
    - eapply tsafeQ_nsafe_mono; [| exact H]. intros n mo0 (_ & _ & Hs & _). exact Hs.
    - intros r RNG' A' mo' _ _. exact I.
  Qed.

  Lemma tglob_of_walk : forall {R} RNG A (t : itree node R) mo Q,
    TSQ RNG A t mo Q -> RSim.tglob nstepA (D17b.ASU.MokA.MokA.PhiA NMAX) t mo.
  Proof. intros R RNG A t mo Q H. exact (tsafeQ_tglob _ _ _ _ _ _ _ _ _ _ H). Qed.

                                                                  
  Definition RNG_E : footprint := fun _ _ => False.
  Definition A_E : alw := fun _ => False.

  Lemma fp_empty_finvy : forall NA0 st mo, 0 <= NA0 -> D17b.ASU.MokA.MokInvA.secs st [] = [] -> 0 <= D17b.ASU.MokA.MokInvA.carved_total st ->
    0 <= a_nres st -> D17b.ASU.MokA.MokInvA.mok_finvy NA0 0 st [] mo RNG_E A_E.
  Proof.
    intros NA0 st mo H0 Hs Hc Hn. constructor.
    - intros b j k Hb. destruct Hb.
    - exists []. split; [constructor|]. split; [intros p []|]. rewrite Hs. cbn [length Z.of_nat].
      assert (Hp : 0 < page_size) by (unfold page_size; lia).
      assert (Hk : 0 < K_CHUNKS_BLOCK) by (unfold K_CHUNKS_BLOCK; lia).
      assert (D1 : 0 <= (D17b.ASU.MokA.MokInvA.carved_total st + 8 * a_nres st) / 8) by (apply Z.div_pos; lia).
      assert (D2 : 0 <= (D17b.ASU.MokA.MokInvA.carved_total st + 8 * a_nres st) / 8 / page_size) by (apply Z.div_pos; lia).
      assert (D3 : 0 <= a_nres st / K_CHUNKS_BLOCK) by (apply Z.div_pos; lia).
      lia.
    - intros b j Hb. destruct Hb.
  Qed.

  Lemma fp_empty_acct : forall mo, nonlazy_bytes mo + Z.of_nat NMAX * page_size <= vm_limit (m_vmmaps mo) ->
    acct_ok NMAX RNG_E A_E mo.
  Proof.
    intros mo H. split; [intros b j k Hb; destruct Hb|]. split; [| exact H].
    exists []. split; [constructor|]. split; [cbn; lia| intros p []].
  Qed.
End MokTopA.
