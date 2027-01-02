(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): W5E/A4EA.v from W5D/A4EA.v, stage md5                                  *)
(** * W5E.A4EA — R1 piece 3b (      ,           ;           s5): the DISCHARGE of AsmTopRtJ's [A4E] (the ASan
      model's continued trace set at main's config is the target's T) from A4's trace statement, named parts.  NEW.

    [A4E] (W5D/AsmTopRtJ r3 l.275) asks, at every config [c] main sees,
      t_eq (tsem step nexit (Wm fuel argv s0) (cfg_model c) (kexc (fun _ _ _ => t_nil))) (T argv fs),
    at the instance step := A4's [nstep_ok], nexit := Lib/Nodes' [nexit].  This file proves it in two steps.

    1. [a4e_core] (GENERIC in both allocators): from ZL2/RtPairA's [rt_pairA_traces_stmt] (A4: the whole programs
       have the same complete traces up to a REFUSAL stop of the other side, [tcut]) at two related start states, and
       NO refusal stop on EITHER side ([~ tstuck], the no-refusal theorem's two halves,           s2), the ASan side's
       tsem with the empty continuation EQUALS the plain side's.  Proof: W5D/ImplJAProofs' [tsem_ttrace] (r1: no
       premise) turns each tsem into the prefix closure of its complete traces; A4 plus the two no-stop facts make the
       complete trace sets equal.
    2. [a4e_wm] (W5D/A4EAw, split off so the core does not wait on the ASan model texts): the same at the ASan
       program AS A5 STATES IT, with T's meaning as a premise: T argv fs is the plain side's tsem at the PARTNER state.

    What [a4e_wm] takes, by owner (the R1 table's row 3b):
    - [rt_pairA_traces_stmt]: A4's theorem (         , RtPairADrv.rt_pairA_traces, A4 r4 GATE PASS       );
    - [alloc_laws PhiP HP alP']: the plain allocator's laws (         's plain bridge);
      [alloc_laws PhiA HA alA]: the ASan allocator's (              's asan_laws);
    - the ASan start: HA [] s0 mo2 (HA_init) and tglob PhiA (              's tglob_PhiA);
    - the PARTNER (s1, mo1): HP [] s1 mo1, OBS s1 mo1 s0 mo2, tglob PhiP of the plain whole program, and T argv fs =
      the plain tsem there; its existence for every config main sees is the A5 top's (with the plain top's start);
    - NO REFUSAL STOP on both sides: the TL's conditional no-refusal THEOREM at the graded limits (row NR).
    Nothing here is a hypothesis of the top: each is a theorem of its owner or the top's own composition. *)

From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes Core.Lib.NodesRt ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtMSpec Core.ZL2.RtPairSim
  Asan.ZL2.RtPairA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.ImplJAProofs.
Import ListNotations.
Import ubsan_halts.Lib.ITree.Exc.

(** the empty continuation on a whole program's leaves *)
Local Notation knil := (kexc (fun (_ : Empty_set) (_ : PState) (_ : Model) => t_nil)).

(** ** 1. Two trees with A4's trace relation and no refusal stop on either side have the same complete traces *)
Lemma ttrace_eq_of_pair : forall {A B} (t1 : itree node A) mo1 (t2 : itree node B) mo2,
  (forall tr, (ttrace nstep_ok nexit t1 mo1 tr -> ttrace nstep_ok nexit t2 mo2 tr \/ tcut nstep_ok t2 mo2 tr)
              /\ (ttrace nstep_ok nexit t2 mo2 tr -> ttrace nstep_ok nexit t1 mo1 tr \/ tcut nstep_ok t1 mo1 tr)) ->
  (forall tr, ~ tstuck nstep_ok t1 mo1 tr) -> (forall tr, ~ tstuck nstep_ok t2 mo2 tr) ->
  forall tr, ttrace nstep_ok nexit t1 mo1 tr <-> ttrace nstep_ok nexit t2 mo2 tr.
Proof.
  intros A B t1 mo1 t2 mo2 HP N1 N2 tr. destruct (HP tr) as [H12 H21]. split.
  - intros H. destruct (H12 H) as [H'|(tr0 & tr1 & _ & Hs)]; [exact H'|]. exfalso. exact (N2 tr0 Hs).
  - intros H. destruct (H21 H) as [H'|(tr0 & tr1 & _ & Hs)]; [exact H'|]. exfalso. exact (N1 tr0 Hs).
Qed.

(** ** 2. A whole program's tsem with the empty continuation is the prefix closure of its complete traces *)
Lemma tsem_whole : forall (t : itree node (exc (Empty_set * PState))) mo,
  t_eq (tsem nstep_ok nexit t mo knil) (fun tr => exists full, ttrace nstep_ok nexit t mo full /\ is_prefix tr full).
Proof.
  intros t mo. eapply t_eq_trans; [| exact (tsem_ttrace nstep_ok nexit _ t mo)].
  apply tsem_ext. intros [|[e s]] mo'; [| destruct e]. cbn. apply t_eq_refl.
Qed.

(** two whole programs with the same complete traces have the same tsem (empty continuation) *)
Lemma tsem_whole_eq : forall (t1 t2 : itree node (exc (Empty_set * PState))) mo1 mo2,
  (forall tr, ttrace nstep_ok nexit t1 mo1 tr <-> ttrace nstep_ok nexit t2 mo2 tr) ->
  t_eq (tsem nstep_ok nexit t1 mo1 knil) (tsem nstep_ok nexit t2 mo2 knil).
Proof.
  intros t1 t2 mo1 mo2 E. eapply t_eq_trans; [exact (tsem_whole t1 mo1)|].
  eapply t_eq_trans; [| apply t_eq_sym; exact (tsem_whole t2 mo2)].
  intros tr. split; intros (full & Hf & Hp); exists full; (split; [apply E; exact Hf| exact Hp]).
Qed.

Section A4E.
Context {CE__ : Ceiling}.

(** ** 3. THE CORE: at two allocators with A4's laws, from related start states with no refusal stop on either side,
    the second (ASan) program's tsem is the first (plain) program's *)
Theorem a4e_core : rt_pairA_traces_stmt ->
  forall (PhiP PhiA : node -> Model -> Prop) (HP HA : list (bptr * Z) -> PState -> Model -> Prop)
         (alP' alA' : rt_alloc),
    alloc_laws PhiP HP alP' -> alloc_laws PhiA HA alA' ->
    forall cu u2win (stP stA : Z) (fuel : nat) (argv : list (list Z)) (s1 s2 : PState) (mo1 mo2 : Model),
      HP [] s1 mo1 -> HA [] s2 mo2 -> OBS s1 mo1 s2 mo2 ->
      tglob nstep_ok PhiP (rt_whole_g alP' cu u2win stP fuel argv s1) mo1 ->
      tglob nstep_ok PhiA (rt_whole_g alA' cu u2win stA fuel argv s2) mo2 ->
      (forall tr, ~ tstuck nstep_ok (rt_whole_g alP' cu u2win stP fuel argv s1) mo1 tr) ->
      (forall tr, ~ tstuck nstep_ok (rt_whole_g alA' cu u2win stA fuel argv s2) mo2 tr) ->
      t_eq (tsem nstep_ok nexit (rt_whole_g alA' cu u2win stA fuel argv s2) mo2 knil)
           (tsem nstep_ok nexit (rt_whole_g alP' cu u2win stP fuel argv s1) mo1 knil).
Proof.
  intros PAIR PhiP PhiA HP HA alP' alA' LP LA cu u2win stP stA fuel argv s1 s2 mo1 mo2 H1 H2 HO G1 G2 N1 N2.
  apply tsem_whole_eq. intros tr. apply iff_sym.
  apply (ttrace_eq_of_pair _ mo1 _ mo2); [| exact N1 | exact N2].
  exact (PAIR PhiP PhiA HP HA alP' alA' LP LA cu u2win stP stA fuel argv s1 s2 mo1 mo2 H1 H2 HO G1 G2).
Qed.

End A4E.
