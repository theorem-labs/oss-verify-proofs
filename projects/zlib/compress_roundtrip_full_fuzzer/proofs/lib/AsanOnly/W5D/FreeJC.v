(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5D.FreeJC — FREEC CLOSED at MRS r6 (            ,           ;           "             takes FREEC's J step").
      NEW.  Builds against       's JInstS r6 (73496513,        ): MRS = the 17 base conjuncts + SH1 + SH2 + Z0.
    - [mrs_f] / [f_mrs]: MRS r6 is FreeJMP's MRSf, clause for clause (shadow_map r6 = positive size /\ FreeJMP.shw;
      entries_nonzero = the Forall form);
    - [fmp_r6]: FreeJA's FMP hypothesis at MRS r6, from FreeJMP.fm_path, given the layout link of RtbArA r4's
      lay_link (l_SB = a_rb, l_PAB = a_pab);
    - [freec_closed]: free_coreJ at RTB_LD L from the free contract alone (FreeJA.freec_rtbld + fmp_r6). *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes ubsan_halts.Lib.Ceiling Core.Lib.NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_freeKdef.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AB.RTB_carry.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.JInstS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.MallocCoreJ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.FreeJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.FreeJMP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.FreeJMPp.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_freeKdefP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.JInstSP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtPairSim Asan.ZL2.RtPairA
  Asan.ZL2.RtPairMem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2.RtMSpecA.
Local Notation St := Prog.PState.
Import ListNotations.
Import ubsan_halts.Lib.ITree.Exc.
Open Scope Z_scope.

Lemma mrs_f : forall mm mo, MRS mm mo -> MRSf mm mo.
Proof.
  intros mm mo (F1 & F2 & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & I & C & M & SH1 & SH2 & Z0).
  split; [unfold MRSb; tauto|]. split; [|split].
  - intros e He Hp Hs. apply SH1; [exact He|]. unfold shadow_map. unfold shw in Hs. cbv zeta in Hs |- *.
    split; [exact Hp| exact Hs].
  - intros a n Hn Hs Hr. apply (SH2 a n); [|exact Hr]. unfold shadow_map. unfold shw in Hs. cbv zeta in Hs |- *.
    cbn [fst snd] in *. split; [exact Hn| exact Hs].
  - apply Forall_forall. intros [a n] H. exact (Z0 a n H).
Qed.

Lemma f_mrs : forall mm mo, MRSf mm mo -> MRS mm mo.
Proof.
  intros mm mo (HB & SH1 & SH2 & Z0). unfold MRSb in HB.
  destruct HB as (F1 & F2 & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & I & C & M).
  unfold MRS. do 17 (split; [assumption|]). split; [|split].
  - intros e He Hs. unfold shadow_map in Hs. cbv zeta in Hs. destruct Hs as (Hp & Hs).
    apply (SH1 e He Hp). unfold shw. cbv zeta. exact Hs.
  - intros a n Hs Hr. unfold shadow_map in Hs. cbv zeta in Hs. cbn [fst snd] in Hs. destruct Hs as (Hn & Hs).
    apply (SH2 a n Hn); [|exact Hr]. unfold shw. cbv zeta. cbn [fst snd]. exact Hs.
  - intros a n H. rewrite Forall_forall in Z0. exact (Z0 (a, n) H).
Qed.

Section Closed.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.AsanRes}.
Variable L : layoutA -> Prop.
Hypothesis LR : forall l, L l -> l_SB l =
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.a_rb /\ l_PAB l =
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.a_pab.
(** (K) between two runtime states of one layout: their configs have the same kb_thp *)
Hypothesis KB : forall (S S' : rtsA) (mo mo' : Model), ARTM_A S mo -> ARTM_A S' mo' -> lay S' = lay S ->
    kb_thp (m_kernel mo') = kb_thp (m_kernel mo).

Theorem fmp_r6 : forall (S S' : rtsA) (mo0 mo' mm : Model) (st : St) (a : Z),
  L (lay S) -> MRSp mm mo0 -> ARTM_A S mo0 -> ARTM_A S' mo' -> lay S' = lay S -> vm_keep_star mo0 mo' -> rt_wf S ->
  rt_wf S' -> incl (rt_maps S') (rt_maps S) ->
  exists mm', tpath nstep_ok (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.a_free_k a st)
    mm [] (Ok (tt, st)) mm' /\ MRSp mm' mo'.
Proof using LR KB.
  intros S S' mo0 mo' mm st a HL HMp HA0 HA' EL VK W0 W1 INC.
  pose proof (mrs_f _ _ (MRSp_MRS _ _ HMp)) as HMf.
  destruct (fm_path_rel L LR S S' mo0 mo' mm st a HL HMf HA0 HA' EL VK W0 W1) as (HP & HM').
  eexists. split; [exact HP|]. apply MRSp_intro; [exact (f_mrs _ _ HM')| |].
  - rewrite rel_all_kernel, (MRSp_K _ _ HMp). symmetry. exact (KB S S' mo0 mo' HA0 HA' EL).
  - pose proof (fm_MC S mo0 mm HA0 W0 HMf) as (_ & _ & _ & _ & MS).
    exact (fm_pos_in S S' mo0 mo' mm HA0 HA' INC (MRSp_M _ _ HMp) MS).
Qed.

Theorem freec_closed : free_contractKAP ->
  free_coreJ nstep_ok nexit mem_node MRSp (RTB_LD L) Prog.ps_so
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.a_free_k.
Proof using LR KB.
  intros FKAP. exact (freec_rtbld FKAP L fmp_r6).
Qed.
End Closed.
