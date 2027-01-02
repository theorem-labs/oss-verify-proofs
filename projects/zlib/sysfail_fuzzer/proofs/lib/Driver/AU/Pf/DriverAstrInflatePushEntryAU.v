(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateCopyAcquireAU DriverAstrInflatePushAcquireAU DriverAstrOperationsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflatePushHeadA DriverAstrInflatePushAcquireAU DriverAstrInflateCopyAcquireAU InflateCopyBodyA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverCloseSiteA DriverRuntimeKitA DriverOperationsA DriverDispatchA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad.
Import ListNotations.
Open Scope Z_scope.

Module Model := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.
Module Stack := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.
Module Head := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushHeadA.
Module Acquire := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInflatePushAcquireAU.
Module Zone := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.

Section Entry.
Context {rc : runConstT}.
Variable resv : list (Z*Z).

Definition after_lookup (w : option Model.infh) : DS -> Monad.M PStateA (Z * DS) :=
  ltac:(let body := eval cbv beta zeta delta [Model.op_inf_push] in
          (Model.op_inf_push (amallocD resv) afreeD psa_so set_so_psa) in
        lazymatch body with DslMonad.bindD _ ?after => exact (after w) end).

Definition final F FB R d m sv r sx Rx msx :=
  Zone.fpk (ac_L F) R Rx /\ arm_postSAU LR HP AI F FB 20 d m sv (wz (ac_gp F)) (wz RATP_A) r sx Rx msx.

Definition found : Prop :=
  forall F FB R d m sv Rx dx sx mx cx hw pv slot hn z ist
         ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 t3 t4 t5 t6 fr fc,
    Stack.ctx23 resv F FB sv -> Zone.fpk (ac_L F) R Rx ->
    Stack.st23c LR HP AI F FB Rx dx sx mx cx sv hw ->
    presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx ->
    Stack.room23 d 21 dx -> frm0 fc -> DriverRuntimeKitA.kit mx ->
    Stack.src23 dx cx slot hn z ist pv hw ->
    implMDA Rx (after_lookup (Some (slot,hn,z,ist)) dx) sx (final F FB R d m sv)
      (MS (arm_regsSAU F FB (wz 2) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz pv)
           a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 (wz SHB) (wz (V_A F)) t3 t4 t5 t6)
          fr (wz Head.handle_found) fc None mx (seg_rom psegsAUS)).

Lemma start : DriverCloseSiteA.close_spec resv -> found -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrOperationsAU.operation resv 20%N.
Proof.
  intros close live. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrOperationsAU.operation, arm_stmtSAUx.
  intros F FB R d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 t3 t4 t5 t6 fr fc m
         ctx top block fp inv len stack fake valid room bits reserve -> -> round files gz kit.
  lazymatch goal with |- _ _ _ _ _ ?ms =>
    change (implMDA R (DslMonad.bindD (Stack.mWI23 resv) after_lookup d) s (final F FB R d m sv) ms)
  end.
  rewrite <- Head.arm_entry.
  assert (context : Stack.ctx23 resv F FB sv) by exact (conj ctx (conj top (conj block (conj len reserve)))).
  pose proof (Stack.hn_num23 resv F FB sv context) as (low & high & aligned).
  pose proof (Stack.rng_hn23 resv F FB sv R context fp) as footprint.
  assert (mem_ok : mem_inv psegsAUS m).
  { destruct inv as (c & inv). exact (Stack.minvc_meminv23 LR HP AI _ _ _ _ _ _ inv). }
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInflateCopyAcquireAU.store resv F FB R d s m lo mid sv context fp inv stack fake) as (old & cell & stored).
  assert (room0 : Stack.room23 d 0 d).
  { pose proof room as ((bound & _) & _).
    exact (conj room (conj gz (conj (ArmKitPA.mf_reflA 0 d ltac:(lia) bound) valid))). }
  apply Stack.implMDA_prefix23. unfold arm_regsSAU.
  eapply (Head.enter _ R (ac_s1 F) old m fr fc);
    [exact low|exact high|exact aligned|exact mem_ok|exact cell|exact footprint|].
  intros m1 written mono mi slotcell. apply ExecF.evtF_done.
  destruct (stored m1 written mono mi slotcell) as [state1 keep1].
  pose proof state1 as (c1 & _ & inv1 & _).
  pose proof (DriverDispatchA.exit_kit_keep (arm_ctxA F FB) (winArmSAU F FB) m m1 kit keep1
             (Stack.minvc_glob23 LR HP AI _ _ _ _ _ _ inv1)) as kit1.
  eapply Stack.implMDA_bindD23.
  { eapply Acquire.want;[exact close|exact context|exact state1|exact room0|exact kit1|exact round]. }
  intros w dx sx Rx msx post. cbn [fst snd] in post.
  destruct post as (grow & pv & hw & fc' & mx & cx & ret & f0 & state & keep & budget & got).
  destruct ret as (link & y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & fr' & ->).
  pose proof (Stack.presFA_trans23 AI _ _ _ _ _ keep1 keep) as all_kept.
  assert (range : 0 <= pv < 2^64).
  { destruct w as [[[[i n] z] st]|];[destruct got as (pos & _);lia|rewrite got;lia]. }
  apply Stack.implMDA_prefix23. unfold arm_regsSAU.
  eapply Head.after_want;[exact range| |].
  - intro miss. destruct w as [[[[i n] z] st]|];[destruct got as (pos & _);lia|].
    apply ExecF.evtF_done.
    apply (Stack.implMDA_run23 Rx _ (fun d' : DS => (DSL_SKIP,d')));[intros;reflexivity|].
    apply ExecF.evtF_done. unfold final.
    eapply (Stack.post23 LR HP AI F FB R Rx d dx sx m mx sv hw _ _ DSL_SKIP 21);
     [exact grow|exists cx;exact state|exact f0|unfold DSL_SKIP;lia|exact all_kept|exact budget|lia].
  - intro nonzero. destruct w as [[[[i n] z] st]|];[|exfalso;exact (nonzero got)].
    apply ExecF.evtF_done.
    pose proof state as (_ & invx & _).
    eapply live;[exact context|exact grow|exact state|exact all_kept|exact budget|exact f0| |exact got].
    eapply DriverDispatchA.exit_kit_keep;[exact kit1|exact keep|].
    exact (Stack.minvc_glob23 LR HP AI _ _ _ _ _ _ invx).
Qed.
End Entry.
