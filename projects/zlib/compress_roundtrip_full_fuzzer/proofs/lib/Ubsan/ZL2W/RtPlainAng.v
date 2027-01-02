(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtPlainAng (unit-d,           ;           s1: the proof of A4 r5's ANGELIC plain law). NEW.
    Generic: the angelic twin of       's LB_Embed2.membedL2.
           proves DEMONICALLY (every lps answer) that mallocng's event tree, embedded by Prog.membed, keeps the
    ledger (KL / LI / LN2) and ends in the tree's Post, under [qtree2]'s per-event premise. Here, from a per-event
    WITNESS hypothesis [EVW] (at every event the premise allows, SOME granted lps answer exists that keeps a
    placement invariant [PL]), SOME granted path of the embedded tree ends Ok, with NO events, in Post, the ledger
    and PL: [membedA]. ZL2W/RtPlainAngV.EVW_all proves EVW at PL := RtPlainAngV.PLA (every map ends at or
    below the break or starts at or above FLOOR2). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes ubsan_halts.Lib.Decode ubsan_halts.Lib.Ceiling
  Core.Lib.NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.Monad ubsan_halts.Spec.MSafe ubsan_halts.Spec.STree ubsan_halts.Spec.Malloc ubsan_halts.Spec.Prog
  ubsan_halts.Spec.KInv Core.Spec.KStep Core.Spec.Relim Core.Spec.LB_Logic Core.Spec.LB_Kernel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.Unforced Core.Spec.LB_Embed.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.LBC.Unforced2
  Core.Spec.LBC.LB_KCount2 Core.Spec.LBC.LB_Embed2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtPairSim
  UbsanAgrees.ZL2.RtPairA.
Import ListNotations.
Import ubsan_halts.Lib.ITree.Exc.
Local Open Scope Z_scope.

(** a demonic twl fact holds at the end of every lps path *)
Lemma twl_tpath : forall {R} B (t : itree node R) mo P tr r mo',
  twl B t mo P -> tpath nstep t mo tr r mo' -> P r mo'.
Proof.
  intros R B t. induction t as [r0|n k IH|k IH]; intros mo P tr r mo' H Hp; cbn [twl tpath] in *.
  - destruct Hp as (<- & -> & _). exact H.
  - destruct H as [_ H]. destruct Hp as (rsp & mo1 & evs & tr' & Hst & Hp & _).
    destruct (H rsp mo1 evs Hst) as [_ Hk]. exact (IH rsp mo1 P tr' r mo' Hk Hp).
  - destruct Hp as [bs Hp]. exact (IH bs mo P tr r mo' (H bs) Hp).
Qed.

Lemma mspecL_tpath : forall {St A} B (P : assn St) (m : @Monad.M St A) (Q : A -> assn St) s mo tr a s' mo',
  mspecL B P m Q -> P s mo -> tpath nstep (m s) mo tr (Ok (a, s')) mo' -> Q a s' mo'.
Proof.
  intros St A B P m Q s mo tr a s' mo' H HP Hp.
  exact (twl_tpath B _ _ _ tr (Ok (a, s')) mo' (H s mo HP) Hp).
Qed.

Section Ang.
Context {CE__ : Ceiling}.
Variable B : Z.
(** the placement invariant, over the ledger AND the model *)
Variable PL : mled -> Model -> Prop.

(** the per-event witness: at an event the ledger premise allows, SOME answer that lps gives AND that is granted
    leads ev_step to Ok with no events; PL holds after it, at the ledger the answer gives, if the answer is one the
    ledger accepts *)
Hypothesis EVW : forall L e s0 mo, event_pre L e -> BOUND L e B -> QB2 L e ->
  KL L (ps_brk s0) mo -> LI L mo -> LN2 L mo -> PL L mo ->
  exists z s' mo', tpath nstep (ev_step e s0) mo [] (Ok (z, s')) mo'
                   /\ tpath nstep_ok (ev_step e s0) mo [] (Ok (z, s')) mo'
                   /\ (answer_ok L e z = true -> PL (event_post L e z) mo').

Theorem membedA {R} (t : stree ev Z R) : forall (Post : mled -> R -> Prop) (G : PState -> Model -> Prop) L s0 mo,
  B <= KLIM2 -> frame_ok G -> qtree2 B L t Post ->
  KL L (ps_brk s0) mo -> LI L mo -> LN2 L mo -> G s0 mo -> PL L mo ->
  exists r s mo', tpath nstep (membed t s0) mo [] (Ok (r, s)) mo'
    /\ tpath nstep_ok (membed t s0) mo [] (Ok (r, s)) mo'
    /\ exists L', cpath L t L' r /\ Post L' r /\ KL L' (ps_brk s) mo' /\ LI L' mo' /\ LN2 L' mo' /\ G s mo'
                  /\ PL L' mo' /\ ps_m s = ps_m s0 /\ ps_fa s = ps_fa s0 /\ ps_so s = ps_so s0.
Proof.
  induction t as [r|e k IH]; intros Post G L s0 mo HBK HG Hq HK HL HN HGs HPL.
  - exists r, s0, mo. split; [|split].
    + cbn [membed]. unfold mret. cbn [tpath]. split; [reflexivity| split; reflexivity].
    + cbn [membed]. unfold mret. cbn [tpath]. split; [reflexivity| split; reflexivity].
    + exists L. cbn [qtree2] in Hq. split; [constructor|].
      exact (conj Hq (conj HK (conj HL (conj HN (conj HGs (conj HPL (conj eq_refl (conj eq_refl eq_refl)))))))).
  - cbn [qtree2] in Hq. destruct Hq as (Hpre & HB & HQ & Hk).
    destruct (EVW L e s0 mo Hpre HB HQ HK HL HN HPL) as (z & s1 & mo1 & Hp & Hpok & HPL1).
    pose proof (mspecL_tpath B _ (ev_step e) _ s0 mo [] z s1 mo1 (ev_step_L2 B L e G s0 HG Hpre HBK)
                  (conj eq_refl (conj HK (conj HL (conj HN (conj HGs (conj HB HQ)))))) Hp)
      as ((Hans & HK1 & HG1 & Hm & Hfa & Hso) & HL1 & HN1).
    destruct (IH z Post G (event_post L e z) s1 mo1 HBK HG (Hk z Hans) HK1 HL1 HN1 HG1 (HPL1 Hans))
      as (r & s & mo' & Hp2 & Hp2ok & L' & HC' & HP' & HK' & HL' & HN' & HG' & HPL' & Hm' & Hfa' & Hso').
    exists r, s, mo'. split; [|split].
    + cbn [membed]. unfold mbind. apply tpath_ebind. right. exists [], (z, s1), mo1, []. split; [exact Hp|].
      split; [exact Hp2| reflexivity].
    + cbn [membed]. unfold mbind. apply tpath_ebind. right. exists [], (z, s1), mo1, []. split; [exact Hpok|].
      split; [exact Hp2ok| reflexivity].
    + exists L'. split; [econstructor; [exact Hans| exact HC']|].
      refine (conj HP' (conj HK' (conj HL' (conj HN' (conj HG' (conj HPL' (conj _ (conj _ _)))))))); congruence.
Qed.

End Ang.
