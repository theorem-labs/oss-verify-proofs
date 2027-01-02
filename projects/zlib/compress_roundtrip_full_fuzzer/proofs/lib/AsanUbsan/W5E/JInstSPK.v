(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5E.JInstSPK — (K) and the package [mr_pcl] at MRSp at the two runtime signatures of the instance.  NEW.
    [artm_kbl_ok]: MallocJA.artm_kbl holds: ARTM_A's system conjunct records the kernel's THP flag in the layout
    ([kb_thp (m_kernel mo) = l_thp (lay Σ)]), so two models whose ARTM_A states have one layout have the same flag.
    At RTBA and RTCA, ARTM is ARTM_A at the first projection of the state (by conversion), so (K) at the signature
    ([JInstSPJ.artm_kb]) follows, and [JInstSPJ.mr_pcl_MRSp] gives the package. *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5D.JInstSP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.JInstSPJ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtJMcpsPB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5E.MallocJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5E.RtbArA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5E.RtcArA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2.RtMSpecA.

Lemma artm_kbl_ok : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.MallocJA.artm_kbl.
Proof.
  intros S S' mo mo' A A' E.
  destruct A as (_ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & _ & _ & _ & K)).
  destruct A' as (_ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & _ & _ & _ & K')).
  rewrite K', K, E; reflexivity.
Qed.

Section KInst.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.AsanRes}.
Context {LAY : layoutA}.
Local Notation RTBA := (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.RtbArA.RTBA CE__ AR__
  LAY).
Local Notation RTCA := (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.RtcArA.RTCA CE__ AR__
  LAY).

Lemma artm_kb_RTBA : artm_kb RTBA.
Proof. intros B mo mo' H H'. exact (artm_kbl_ok (fst B) (fst B) mo mo' H H' eq_refl). Qed.

Lemma artm_kb_RTCA : artm_kb RTCA.
Proof. intros B mo mo' H H'. exact (artm_kbl_ok (fst B) (fst B) mo mo' H H' eq_refl). Qed.

Theorem mr_pcl_RTBA : mr_pcl vmgrow_stable MRSp RTBA.
Proof. exact (mr_pcl_MRSp RTBA fst (fun B mo H => H) artm_kb_RTBA). Qed.

Theorem mr_pcl_RTCA : mr_pcl vmgrow_stable MRSp RTCA.
Proof. exact (mr_pcl_MRSp RTCA fst (fun B mo H => H) artm_kb_RTCA). Qed.
End KInst.
