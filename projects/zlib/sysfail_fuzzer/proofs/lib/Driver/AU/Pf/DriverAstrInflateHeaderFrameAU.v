(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrWantSlotAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require WantSlotA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require HeaderSpecAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require FreeFrameBand.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module O := HeaderSpecAU.
Section Frame.
 Context {rc:runConstT}.
 Lemma word_slot F FB R (d:DS) s m c off :
   actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> MemInvAc LR HP AI (arm_ctxA F FB) R d s m c ->
   0<=off<=112 -> exists w, rw_cells psegsAUS m (ac_s1 F+off) [C8 w].
 Proof.
   intros ctx top inv bound. destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff LR HP AI _ _ _ _ _ _) inv) as (LA & LBL & er & opened).
   pose proof opened as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & stk & _).
   change (Frame.stk psegsAUS m (ac_lo F) (ac_sp F)) in stk.
   pose proof ctx as (_ & floor & depth & _). unfold ARM_STACK_A,SAU_DS_FRAME in *.
   destruct (FreeFrameBand.stack_bytes psegsAUS m _ _ (ac_s1 F+off) 8 stk ltac:(lia) ltac:(lia)) as (bs & cell).
   destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABytes.c8_of_CB _ _ _ cell) as (w & value & _);eauto.
 Qed.
 Lemma complete F FB R (d:DS) s m c sv hw :
   actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> fpA F R -> MemInvAc LR HP AI (arm_ctxA F FB) R d s m c ->
   (exists lo mid,dframeA F FB lo mid sv m) -> rw_cells psegsAUS m (ac_s1 F+112) [C8 hw] -> dfkA FB m ->
   exists w72 w80,O.st18c LR HP AI F FB R d s m c sv w72 w80 hw.
 Proof.
   intros ctx top fp inv df hn fk.
   destruct (word_slot F FB R d s m c 72 ctx top inv ltac:(lia)) as (a & w72).
   destruct (word_slot F FB R d s m c 80 ctx top inv ltac:(lia)) as (b & w80).
   destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff LR HP AI _ _ _ _ _ _) inv) as (LA & LBL & er & opened).
   pose proof opened as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & mi & _ & _ & _ & _ & _ & _ & global & _).
   exists a,b. exact (conj fp (conj inv (conj (conj df (conj w72 (conj w80 hn))) (conj fk (conj mi global))))).
 Qed.
 Variable resv:list(Z*Z).
 Local Notation ctx18 := (O.ctx18 resv).
 Local Notation st18 := (O.st18 LR HP AI).
 Lemma store : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem)
      (lo mid : list byte) (sv : list word),
    ctx18 F FB sv -> fpA F RNG -> MemInvA LR HP AI (arm_ctxA F FB) RNG d s m -> dframeA F FB lo mid sv m -> dfkA FB m ->
    exists w0 : word,
      mem_inv psegsAUS m /\ rw_cells psegsAUS m (ac_s1 F + 112) [C8 w0] /\ rng RNG (ac_s1 F + 112) 8
      /\ forall m1 : mem, munch [(ac_s1 F + 112, ac_s1 F + 120)] m m1 -> wmono psegsAUS m m1 -> mem_inv psegsAUS m1 ->
           rw_cells psegsAUS m1 (ac_s1 F + 112) [C8 (wz 0)] ->
           st18 F FB RNG d s m1 sv (wz 0) /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m1.

 Proof.
   intros F FB R d s m lo mid sv (ok & top & bk & len & reserve) fp (c & inv) df fk.
   destruct (DriverAstrWantSlotAU.cell F FB R d s m c lo mid sv ok top fp inv df) as (w & _ & old & _ & range & _).
   destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff LR HP AI _ _ _ _ _ _) inv) as (LA & LBL & er & opened).
   pose proof opened as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & mi & _).
   exists w. split;[exact mi|]. split;[exact old|]. split;[exact range|]. intros m1 mu mono valid fresh.
   replace (ac_s1 F+120) with (ac_s1 F+112+8) in mu by lia.
   destruct (DriverAstrWantSlotAU.write F FB R d s m c lo mid sv 0 m1 ok top bk len fp inv df fk mu mono valid fresh)
     as (inv1 & (df1 & hw1) & fk1 & pres).
   split;[exists c;eapply complete;eassumption|exact pres].
 Qed.
End Frame.
