(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtPlainAngC (        ,           R6-iv,           ). NEW.
    RtPlainAng.membedA with the angelic side's own request cap: [membedA3] takes Spec/LBC/LB_MapCap.mcapL beside
    qtree2, and its per-event witness [EVW3] also gets LB_MapCap.QC3 (at a map-creating mmap: lcnt + 1 <= NMAX2 and
    mmap_len <= RCAP3). RtPlainAng is not edited; the proof is membedA's, with the cap carried along.
    [mcapL_mmc0]: a tree with no map-creating mmap (Spec/LBC/LB_Mmc.mmc 0, e.g. LB_Mmc.mmc_cfree) meets mcapL at
    every ledger. [BOUND_mono]: LB_Embed.BOUND is monotone in the budget. *)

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
  Core.Spec.LBC.LB_KCount2 Core.Spec.LBC.LB_Embed2 Core.Spec.LBC.LB_Mmc Core.Spec.LBC.LB_MapCap.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtPairSim
  UbsanAgrees.ZL2.RtPairA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2W.RtPlainAng.
Import ListNotations.
Import ubsan_halts.Lib.ITree.Exc.
Local Open Scope Z_scope.


Section Ang3.
Context {CE__ : Ceiling}.

(** a tree with no map-creating mmap meets the cap at every ledger *)
Lemma mcapL_mmc0 {R} (t : stree ev Z R) : forall L, mmc 0 t -> mcapL L t.
Proof.
  induction t as [r|e k IH]; intros L H; cbn [mmc mcapL] in *; [exact I|].
  destruct H as [H1 H2].
  case_eq (is_mapnf e); intros E; rewrite E in H1, H2; [lia|].
  split.
  - destruct e; cbn [QC3]; try exact I. cbn [is_mapnf] in E. intros Hf. rewrite Hf in E. discriminate.
  - intros z _. apply IH. exact (H2 z).
Qed.

(** BOUND is monotone in the budget *)
Lemma BOUND_mono : forall L e B B', B <= B' -> BOUND L e B -> BOUND L e B'.
Proof.
  intros L e B B' Hle [H0 HR]. split.
  - intros z Hz. specialize (H0 z Hz). lia.
  - destruct e as [| ? ? ? flags | | | | ]; cbn [REQ] in *; try exact I.
    destruct (Z.land flags MAP_FIXED =? 0); [| exact I]. destruct HR as [HR|HR]; [left; exact HR| right; lia].
Qed.

Variable B : Z.
(** the placement invariant, over the ledger AND the model *)
Variable PL : mled -> Model -> Prop.

(** RtPlainAng.EVW with the cap QC3 as one more premise *)
Hypothesis EVW3 : forall L e s0 mo, event_pre L e -> BOUND L e B -> QB2 L e -> QC3 L e ->
  KL L (ps_brk s0) mo -> LI L mo -> LN2 L mo -> PL L mo ->
  exists z s' mo', tpath nstep (ev_step e s0) mo [] (Ok (z, s')) mo'
                   /\ tpath nstep_ok (ev_step e s0) mo [] (Ok (z, s')) mo'
                   /\ (answer_ok L e z = true -> PL (event_post L e z) mo').

Theorem membedA3 {R} (t : stree ev Z R) : forall (Post : mled -> R -> Prop) (G : PState -> Model -> Prop) L s0 mo,
  B <= KLIM2 -> frame_ok G -> qtree2 B L t Post -> mcapL L t ->
  KL L (ps_brk s0) mo -> LI L mo -> LN2 L mo -> G s0 mo -> PL L mo ->
  exists r s mo', tpath nstep (membed t s0) mo [] (Ok (r, s)) mo'
    /\ tpath nstep_ok (membed t s0) mo [] (Ok (r, s)) mo'
    /\ exists L', cpath L t L' r /\ Post L' r /\ KL L' (ps_brk s) mo' /\ LI L' mo' /\ LN2 L' mo' /\ G s mo'
                  /\ PL L' mo' /\ ps_m s = ps_m s0 /\ ps_fa s = ps_fa s0 /\ ps_so s = ps_so s0.
Proof using CE__ B PL EVW3.
  induction t as [r|e k IH]; intros Post G L s0 mo HBK HG Hq Hc HK HL HN HGs HPL.
  - exists r, s0, mo. split; [|split].
    + cbn [membed]. unfold mret. cbn [tpath]. split; [reflexivity| split; reflexivity].
    + cbn [membed]. unfold mret. cbn [tpath]. split; [reflexivity| split; reflexivity].
    + exists L. cbn [qtree2] in Hq. split; [constructor|].
      exact (conj Hq (conj HK (conj HL (conj HN (conj HGs (conj HPL (conj eq_refl (conj eq_refl eq_refl)))))))).
  - cbn [qtree2] in Hq. destruct Hq as (Hpre & HB & HQ & Hk).
    cbn [mcapL] in Hc. destruct Hc as (HC3 & Hck).
    destruct (EVW3 L e s0 mo Hpre HB HQ HC3 HK HL HN HPL) as (z & s1 & mo1 & Hp & Hpok & HPL1).
    pose proof (Ubsan.ZL2W.RtPlainAng.mspecL_tpath B _ (ev_step e) _ s0 mo [] z s1 mo1 (ev_step_L2 B L e G s0 HG Hpre
      HBK)
                  (conj eq_refl (conj HK (conj HL (conj HN (conj HGs (conj HB HQ)))))) Hp)
      as ((Hans & HK1 & HG1 & Hm & Hfa & Hso) & HL1 & HN1).
    destruct (IH z Post G (event_post L e z) s1 mo1 HBK HG (Hk z Hans) (Hck z Hans) HK1 HL1 HN1 HG1 (HPL1 Hans))
      as (r & s & mo' & Hp2 & Hp2ok & L' & HC' & HP' & HK' & HL' & HN' & HG' & HPL' & Hm' & Hfa' & Hso').
    exists r, s, mo'. split; [|split].
    + cbn [membed]. unfold mbind. apply tpath_ebind. right. exists [], (z, s1), mo1, []. split; [exact Hp|].
      split; [exact Hp2| reflexivity].
    + cbn [membed]. unfold mbind. apply tpath_ebind. right. exists [], (z, s1), mo1, []. split; [exact Hpok|].
      split; [exact Hp2ok| reflexivity].
    + exists L'. split; [econstructor; [exact Hans| exact HC']|].
      refine (conj HP' (conj HK' (conj HL' (conj HN' (conj HG' (conj HPL' (conj _ (conj _ _)))))))); congruence.
Qed.

End Ang3.
