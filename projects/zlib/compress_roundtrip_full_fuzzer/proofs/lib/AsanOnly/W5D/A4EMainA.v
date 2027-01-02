(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5D.A4EMainA — A5 (      ,           ): the ASan side's NO-STOP premise of A4E, discharged at the hole.  NEW.
    W5D/A4EInstA.a4e_inst takes "no refusal stop of the ASan main program at the hole's model clear_mat mo" as a
    premise.  Here it is a THEOREM:               's asan_nr (through W5D/InvMainA.nr_main) from main's facts, which
    W5D/InvMainGlueA.main_facts_glue proves from the start-up layout at AR_main.
    - [mainfacts_clear]: main_facts_glue at clear_mat mo (clear_mat keeps the address space and the lazy ranges and
      empties the materialized list, all by reflexivity);
    - [nr_wm]: no stop of A5's program WmA at any model with main's facts;
    - [a4e_main]: a4e_inst with that premise discharged.
    At a1spec-r10d (field 10 <= alloc_top, carried by MainFacts.mf_top), with no extra premise. *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct
  Asan.AS.AsanPlacement.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes Core.Lib.NodesRt ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtMSpec Core.ZL2.RtPairSim
  Asan.ZL2.RtPairA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2.RtMSpecAPair.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2.RtMSpecASpendH.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.AS.AsanCeil.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5P.P.Driver_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.JInstS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.A4EA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.A4EAw.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.A5PartnerA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.A4EInstA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.InvMainA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.InvMainGlueA.
 Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Import ListNotations.
Import ubsan_halts.Lib.ITree.Exc.

Local Notation knil := (kexc (fun (_ : Empty_set) (_ : PState) (_ : Model) => t_nil)).

(** ** 1. main_facts_glue at the top's hole model clear_mat mo *)
Lemma mainfacts_clear : forall (Σ :
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_state.rtsA) (mo : Model)
    (HL : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_state.layout_ok
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_state.lay Σ)) (HA :
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_rep.ARTM_A Σ mo),
  eager_used mo <= 16519168 ->
  gw_sizes (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo)) <= 17729664598016 + 81920 ->
  (length (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo)) <= 24)%nat ->
  vm_limit (m_vmmaps mo) = 2 ^ 39 ->
  MainFacts (AR__ := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.InvMainGlueA.AR_main Σ HL)
    (clear_mat mo) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_state.l_PRB
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_state.lay Σ))
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.SEGTOP_A.
Proof.
  intros Σ mo HL HA He Ht Hl Hv.
  exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.InvMainGlueA.main_facts_glue Σ mo
    (clear_mat mo) HL HA eq_refl eq_refl eq_refl He Ht Hl Hv).
Qed.

Section A4EMain.
Context {CE__ : Ceiling} {RN__ : RunRnd} {AR__ :
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.AsanRes}.

(** ** 2. no refusal stop of A5's program at a model with main's facts *)
Lemma nr_wm : forall m PRB RTOP, MainFacts m PRB RTOP ->
  forall cu u2win fuel argv s0 tr, ~ tstuck nstep_ok (WmA cu u2win fuel argv s0) m tr.
Proof.
  intros m PRB RTOP HF cu u2win fuel argv s0 tr.
  rewrite (WmA_whole cu u2win fuel argv).
  exact (nr_main m PRB RTOP HF cu u2win
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5P.P.Driver_ifaceA.pstageA fuel (argv_Z argv) s0
    tr).
Qed.

(** ** 3. A4E at the hole, with the ASan no-stop premise discharged *)
Theorem a4e_main : rt_pairA_traces_stmt ->
  forall (PhiP PhiA : node -> Model -> Prop) (HP HA : list (bptr * Z) -> PState -> Model -> Prop) (alP' : rt_alloc),
    alloc_laws PhiP HP alP' -> alloc_laws PhiA HA
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2.RtMSpecAPair.alA ->
    forall cu u2win (stP : Z) (fuel : nat) (argv : list (list byte))
           (rP : list (word * word)) (bP mbP spP : word) (limP : Z)
           (rA : list (word * word)) (bA mbA spA : word) (limA : Z)
           (sP s0 : PState) (inp : ProcInput) (t : word) (mo : Model) (T : TSet) (PRB RTOP : Z),
      strip_eq mo (with_tid t (init_model rA bA mbA spA limA inp)) ->
      ps_so sP = ps_so s0 ->
      HP [] sP (with_tid t (init_model rP bP mbP spP limP inp)) -> HA [] s0 (clear_mat mo) ->
      tglob nstep_ok PhiP (rt_whole_g alP' cu u2win stP fuel (argv_Z argv) sP)
        (with_tid t (init_model rP bP mbP spP limP inp)) ->
      tglob nstep_ok PhiA (WmA cu u2win fuel argv s0) (clear_mat mo) ->
      (forall tr, ~ tstuck nstep_ok (rt_whole_g alP' cu u2win stP fuel (argv_Z argv) sP)
                         (with_tid t (init_model rP bP mbP spP limP inp)) tr) ->
      MainFacts (clear_mat mo) PRB RTOP ->
      t_eq T (tsem nstep_ok nexit (rt_whole_g alP' cu u2win stP fuel (argv_Z argv) sP)
                (with_tid t (init_model rP bP mbP spP limP inp)) knil) ->
      t_eq (tsem nstep_ok nexit (WmA cu u2win fuel argv s0) (clear_mat mo) knil) T.
Proof.
  intros PAIR PhiP PhiA HP HA alP' LP LA cu u2win stP fuel argv rP bP mbP spP limP rA bA mbA spA limA sP s0 inp t mo T
    PRB RTOP HF Hso H1 H2 G1 G2 N1 HMF HT.
  exact (a4e_inst PAIR PhiP PhiA HP HA alP' LP LA cu u2win stP fuel argv rP bP mbP spP limP rA bA mbA spA limA sP s0
           inp t mo T HF Hso H1 H2 G1 G2 N1 (nr_wm (clear_mat mo) PRB RTOP HMF cu u2win fuel argv s0) HT).
Qed.
End A4EMain.
