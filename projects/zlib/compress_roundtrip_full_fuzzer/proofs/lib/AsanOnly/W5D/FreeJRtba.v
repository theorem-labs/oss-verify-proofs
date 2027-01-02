(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5D.FreeJRtba — the FREEC slot CLOSED at       's RTBA r4 (            ,           ).  NEW.
    A5InstA's [FREEC : free_coreJ step nexit silent MR RT ps_so RtMSpecA.a_free_k] at its instance (step := nstep_ok,
    nexit := Lib/Nodes' nexit, silent := mem_node, MR := JInstS.MRS (r6), RT := RTBA) is [freec_RTBA] below:
    W5D/FreeJC.freec_closed at the layout predicate [lay_pred], with which RTB_LD lay_pred IS RtbArA r4's RTBA by
    conversion (lay_pred (lay (fst B)) is lay_link B; every other field of mkRTS is the same text), and LR its two
    reservation fields.  The one premise is the free's K contract, [free_contractKA] (RT_freeKA.free_KA_of_pass from
                's free_pass_stmt, itself from drain_stmt_p).  The MALLC twin is             's                  *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Mem ubsan_halts.Lib.Frame
  Asan.Lib.RzCPS ubsan_halts.Lib.Nodes ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_freeKdef.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_freeKdefP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.JInstSP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AB.RTB_carry.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.JInstS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.MallocCoreJ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.FreeJC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.RtbArA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtPairSim Asan.ZL2.RtPairA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2.RtMSpecA.
Import ListNotations.
Open Scope Z_scope.

Section Inst.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.AsanRes}
  {LAY : layoutA}.

(** lay_link's layout part, as a predicate on the layout *)
Definition lay_pred (l : layoutA) : Prop :=
  l = LAY /\ l_SB LAY = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.a_rb /\ l_PAB LAY =
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.a_pab /\ l_ACEIL LAY <= alloc_ceiling /\
    l_vsh LAY = [].

Lemma lay_pred_LR : forall l, lay_pred l -> l_SB l =
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.a_rb /\ l_PAB l =
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.a_pab.
Proof. intros l (-> & H1 & H2 & _). split; assumption. Qed.

Theorem freec_RTBA : free_contractKAP -> (forall (S S' : rtsA) (mo mo' : Model), ARTM_A S mo -> ARTM_A S' mo' -> lay S' = lay S ->
    kb_thp (m_kernel mo') = kb_thp (m_kernel mo)) ->
  free_coreJ nstep_ok nexit mem_node MRSp (@RTBA CE__ AR__ LAY) Prog.ps_so
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.a_free_k.
Proof. intros FKAP KB. exact (freec_closed lay_pred lay_pred_LR KB FKAP). Qed.
End Inst.
