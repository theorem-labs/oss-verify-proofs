(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmSiteBridgeKitSA ArmLocalKitSA A_minvA ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require PrimeCalleeFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU DictionaryWalk17A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DictionaryBody17A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Module Q := DictionaryBody17A.
Section Bind.
Context {rc:runConstT}.
Variable resv:list (Z*Z).
Definition data (F:actxA) (FB:Z) (R:footprint) (d:DS) (s:PStateA) (m:mem) (p:Z) (bs:list Z) :=
  bytes_at psegsAUS m p (to_bytes bs) /\ Forall (fun b=>0<=b<256) bs.
Lemma shadow FB m w :
  FB mod 64=0 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.dfk_rest2A FB 528 4 66 1 m ->
  rw_cells psegsAUS m (shadow_of FB+66) [C1 w] ->
  shw psegsAUS m FB SAU_DS_FKN.
Proof.
  intros aligned (_ & _ & _ & (_ & before) & (_ & after)) (_ & here).
  change (Mem.wr_at psegsAUS m (shadow_of FB) 66) in before.
  change (Mem.wr_at psegsAUS m (shadow_of FB+66+1) 41) in after.
  change (Mem.wr_at psegsAUS m (shadow_of FB+66) 1) in here.
  unfold shw,nshz,SAU_DS_FKN. rewrite !Z.shiftr_div_pow2 by lia.
  change (2^3) with 8. replace (Z.of_nat (Z.to_nat ((FB+864-1)/8-FB/8+1))) with 108 by (rewrite Z2Nat.id;Z.div_mod_to_equations;lia).
  destruct before as (lo & _ & left). destruct after as (_ & hi & right). destruct here as (_ & _ & mid).
  split;[exact lo|]. split;[lia|]. intros i bound. destruct (Z.lt_ge_cases i 66) as [L|L];[apply left;lia|].
  destruct (Z.eq_dec i 66) as [->|N].
  - replace (shadow_of FB+66) with (shadow_of FB+66+0) by lia. apply mid;lia.
  - replace (shadow_of FB+i) with (shadow_of FB+66+1+(i-66-1)) by lia. apply right;lia.
Qed.

Lemma slot_after F FB R R' d d' s s' m m' c c' sv v v' lo mid W :
  Q.ctx7 resv F FB sv -> Q.E7 LR HP AI F FB R d s m c sv (Z_to_bv 8 4) (wz v) ->
  fpA F R' -> MemInvAc LR HP AI (arm_ctxA F FB) R' d' s' m' c' ->
  dframeA F FB lo mid sv m' -> rw_cells psegsAUS m' (FB+528) [C4 (wz v')] ->
  presFA AI (arm_ctxA F FB) W m m' ->
  (forall a, FB<=a<FB+1024 -> W a -> FB+528<=a<FB+532) ->
  Q.E7 LR HP AI F FB R' d' s' m' c' sv (Z_to_bv 8 4) (wz v').
Proof.
  intros (ok & top & fake & aligned & len & reserved) old fp inv frame cell kept changed.
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmSiteBridgeKitSA.arm_slot_calleeA LR HP AI F FB R R' d d' s s' m m' c c' sv 528 66
    [C4 (wz v)] [C4 (wz v')] [Z_to_bv 8 4] lo mid W);
    [exact old|exact fake|exact aligned|unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.slot_okA,SAU_DS_LOC,SAU_DS_FKN;cbn;lia|lia|cbn;lia|
     exact fp|exact inv|exact frame|exact cell|reflexivity|exact kept| | ].
  - intros a bounds outside h. apply outside. cbn [cells_size csize] in *.
    unfold SAU_DS_LOC,SAU_DS_FKN in bounds;specialize (changed a ltac:(lia) h);lia.
  - intros i bounds. change (0<=i<1) in bounds. exists (FB+532);split;[lia|]. intro h. specialize (changed (FB+532) ltac:(lia) h);lia.
Qed.

Lemma vm_after F FB R R' d d' s s' m m' c c' sv v lo mid :
  Q.ctx7 resv F FB sv -> Q.E7 LR HP AI F FB R d s m c sv (Z_to_bv 8 4) (wz v) ->
  fpA F R' -> MemInvAc LR HP AI (arm_ctxA F FB) R' d' s' m' c' -> dframeA F FB lo mid sv m' ->
  presFA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) m m' ->
  Q.E7 LR HP AI F FB R' d' s' m' c' sv (Z_to_bv 8 4) (wz v).
Proof.
  intros ctx old fp' inv' frame kept. pose proof old as (_ & inv & _ & _ & cell & _).
  destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff _ _ _ _ _ _ _ _ _) inv) as (la & lbl & er & opened).
  pose proof (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_fb_apartSA LR HP AI F FB R d s m c la lbl er (proj1 ctx) opened)) as apart.
  assert (no_write:forall a,FB<=a<FB+1024 -> ~ winVA (arm_ctxA F FB) a).
  { intros a bounds. change (~(V_A F<=a<V_A F+SAU_V_SIZE));lia. }
  eapply slot_after;[exact ctx|exact old|exact fp'|exact inv'|exact frame| |exact kept|].
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PrimeCalleeFrameA.fake_cells;[lia|cbn;lia|exact cell|exact kept|]. cbn;intros a bounds;apply no_write;lia.
  - intros a bounds h;contradiction (no_write a bounds).
Qed.
End Bind.
