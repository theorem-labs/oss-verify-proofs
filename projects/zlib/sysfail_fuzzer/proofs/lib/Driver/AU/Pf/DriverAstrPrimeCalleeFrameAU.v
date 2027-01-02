(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrPrimeScopeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrPrimeScopeAU PairCellsA DeflatePrimeBodyA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmLocalKitSA ArmSiteBridgeKitSA ASpPresSAU A_hinsPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FrameAlignment.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
Module Q := DeflatePrimeBodyA.
Module P := PairCellsA.
Module K := ArmSiteBridgeKitSA.

Definition cells_win FB a := FB+464 <= a < FB+468 \/ FB+480 <= a < FB+484.

Section Frame.
Context {rc:runConstT}.

Lemma fake_cells F FB m m' W off cs :
  0<=off -> off+Z.of_nat (cells_size cs)<=1024 ->
  rw_cells psegsAUS m (FB+off) cs -> presFA AI (arm_ctxA F FB) W m m' ->
  (forall a,FB+off<=a<FB+off+Z.of_nat (cells_size cs) -> ~ W a) ->
  rw_cells psegsAUS m' (FB+off) cs.
Proof.
  intros lo hi c pr apart. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.rw_cells_presFA;[exact pr|exact c|].
  intros a bounds. right;right;left. exists (ds_fkblkA FB);split;[left;reflexivity|].
  split;[change (FB<=a<FB+1024);lia|apply apart;exact bounds].
Qed.

Lemma after resv b F FB R R' d d' s s' m m' c c' sv hw p q p' q' W :
  Q.ctx09 resv F FB sv -> DriverAstrPrimeScopeAU.state b F FB R d s m c sv hw p q ->
  fpA F R' -> MemInvAc LR HP AI (arm_ctxA F FB) R' d' s' m' c' ->
  presFA AI (arm_ctxA F FB) W m m' ->
  (forall a,FB<=a<FB+1024 -> W a -> cells_win FB a) ->
  (forall a,ac_s1 F <= a < 2^64 -> m' (Mem.wa a) = m (Mem.wa a)) ->
  rw_cells psegsAUS m' (FB+464) [C4 p'] -> rw_cells psegsAUS m' (FB+480) [C4 q'] ->
  DriverAstrPrimeScopeAU.state b F FB R' d' s' m' c' sv hw p' q'.
Proof.
  intros (ok & top & fake & len & reserve) (fp & inv & ((lo & mid & realframe) & hn) & rest & (gap & _ & g & _) & sh)
     fp' inv' pr changes stack xp xq.
  pose proof (FrameAlignment.AU.arm_frame_aligned LR HP F FB R d s m c inv) as aligned.
  assert (infk:In (ds_fkblkA FB) (ac_fk (arm_ctxA F FB))) by (left;reflexivity).
  assert (realframe':dframeA F FB lo mid sv m').
  { unfold dframeA in *. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hinsPfA.rw_cells_agreeA;[exact realframe|].
    pose proof (rw_cells_bound _ _ _ _ realframe). intros a ha;apply stack;lia. }
  assert (hn':rw_cells psegsAUS m' (ac_s1 F+112) [C8 hw]).
  { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hinsPfA.rw_cells_agreeA;[exact hn|].
    pose proof (rw_cells_bound _ _ _ _ hn). intros a ha;apply stack;lia. }
  refine (conj fp' (conj inv' (conj (conj (ex_intro _ lo (ex_intro _ mid realframe')) hn') (conj _ (conj _ _))))).
  - eapply (K.dfk_rest2A_presA AI (arm_ctxA F FB) FB 464 20 58 3 m m' W);
      [exact rest|exact pr|exact infk|exact fake|exact aligned|exact P.span_ok|lia|lia|].
    unfold SAU_DS_FKN. intros a ha outside hit. specialize (changes a ltac:(lia) hit);unfold cells_win in changes;lia.
  - exists gap;split;[exact xp|]. split;[|exact xq].
    eapply fake_cells;[lia|cbn;lia|exact g|exact pr|]. cbn. intros a ha hit;specialize (changes a ltac:(lia) hit);unfold cells_win in changes;lia.
  - apply P.sh_cells. apply P.sh_cells in sh.
    eapply (K.slot_shpresA AI (arm_ctxA F FB) FB 58 (P.shadow b) m m' W);
      [exact sh|exact pr|exact infk|exact fake|exact aligned|lia|cbn;lia|].
    cbn. intros i hi. exists (FB+8*(58+i)+7);split;[lia|]. intro hit.
    change (0<=i<3) in hi; specialize (changes (FB+8*(58+i)+7) ltac:(lia) hit); unfold cells_win in changes;lia.
Qed.

Lemma disjoint_vm resv F FB R d s m c sv :
  Q.ctx09 resv F FB sv -> MemInvAc LR HP AI (arm_ctxA F FB) R d s m c ->
  FB+1024 <= V_A F \/ V_A F+SAU_V_SIZE <= FB.
Proof.
  intros (ok & top & fake & len & reserve) inv.
  destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff LR HP AI _ _ _ _ _ _) inv) as (la & lbl & er & opened).
  exact (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_fb_apartSA LR HP AI F FB R d s m c la lbl er ok opened)).
Qed.
Lemma vm_after resv b F FB R R' d d' s s' m m' c c' sv hw p q :
  Q.ctx09 resv F FB sv -> DriverAstrPrimeScopeAU.state b F FB R d s m c sv hw p q ->
  fpA F R' -> MemInvAc LR HP AI (arm_ctxA F FB) R' d' s' m' c' ->
  presFA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) m m' ->
  (forall a,ac_s1 F <= a < 2^64 -> m' (Mem.wa a) = m (Mem.wa a)) ->
  DriverAstrPrimeScopeAU.state b F FB R' d' s' m' c' sv hw p q.
Proof.
  intros ctx old fp' inv' pr same. pose proof old as (fp & inv & realframe & rest & (gap & xp & xg & xq) & sh).
  pose proof (disjoint_vm resv F FB R d s m c sv ctx inv) as apart.
  assert (clear: forall a,FB<=a<FB+1024 -> ~ winVA (arm_ctxA F FB) a).
  { intros a ha. change (~(V_A F<=a<V_A F+SAU_V_SIZE));lia. }
  eapply (after resv);[exact ctx|exact old|exact fp'|exact inv'|exact pr| |exact same| | ].
  - intros a ha hit;contradiction (clear a ha).
  - eapply fake_cells;[lia|cbn;lia|exact xp|exact pr|]. cbn. intros a ha;apply clear;lia.
  - eapply fake_cells;[lia|cbn;lia|exact xq|exact pr|]. cbn. intros a ha;apply clear;lia.
Qed.
End Frame.
