(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5D.MallocJRtba — the MALLC slot CLOSED at       's RTBA r3 (            ,           ).  NEW.
    A5InstA's [MALLC : malloc_coreJ step nexit silent MR RT ps_so RtMSpecA.a_malloc_k] at its instance (step :=
    nstep_ok, nexit := Lib/Nodes' nexit, silent := mem_node, MR := JInstS.MRS, RT := RTBA) is [mallc_RTBA] below:
    W5D/MallocJA.mallc_rtbld at the A side's closed V contract (RT_malloc.rta_mallocV over core_prim / mal_core_sec,
    MALLOC_NMAX = 2^30) and at RtbArA r3's layout link, whose third conjunct is the ceiling link
    `l_ACEIL (lay (fst B)) <= alloc_ceiling` (      's r3,             's        finding).  [mallj_RTBA] is the HTOP's
    MALLJ at raw_mallocA from it (MallocCoreJ.mallj_raw_of_core). *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Mem ubsan_halts.Lib.Frame
  Asan.Lib.RzCPS ubsan_halts.Lib.Nodes ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_malloc.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.RT_refill.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.RT_sys_nodesV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.RT_malcore_m.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.RT_malsec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.JInstS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.DrvContractsJ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.MallocCoreJ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.MallocJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_placeP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.JInstSP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.JInstSPA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.MallocJPlace.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.RtbArA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtPairSim Asan.ZL2.RtPairA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2.RtMSpecA.
Open Scope Z_scope.

(** the A side's V contract, closed (at MALLOC_NMAX = 2^30) *)
Definition mallocV_closed : malloc_contractV :=
  rta_mallocV
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_malcore_m.core_prim
       (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_refill.refill_ok
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_sys_nodesV.fixed_commit_okV))
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_malsec.mal_core_sec
       OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_sys_nodesV.grant_node_okV
       OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_sys_nodesV.fixed_commit_pab_okV).

(** the A side's VP contract, closed: rta_mallocVP over the P cores (finite and wide) *)
Definition mallocVP_closed : malloc_contractVP :=
  rta_mallocVP
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_malcore_m.core_primP
       (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_refill.refill_ok
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_sys_nodesV.fixed_commit_okV))
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_malsec.mal_core_secP
       OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_sys_nodesV.grant_node_okV
       OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_sys_nodesV.fixed_commit_pab_okV
       OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_sys_nodesV.grant_node_okVP).

Definition mallocVP_closed_w : malloc_contractVP_w :=
  rta_mallocVP_w
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_malcore_m.core_primP
       (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_refill.refill_ok
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_sys_nodesV.fixed_commit_okV))
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_malsec.mal_core_secP
       OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_sys_nodesV.grant_node_okV
       OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_sys_nodesV.fixed_commit_pab_okV
       OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_sys_nodesV.grant_node_okVP).

Section Inst.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.AsanRes}.
(* r4 (              s3, RtbArA r4): the whole layout pinned to the run constant LAY *)
Context {LAY : layoutA}.
(** (K) between two runtime states of one layout (ARTM2's kb conjunct gives it) *)
Hypothesis KB : artm_kbl.

Theorem mallc_RTBA : malloc_coreJ nstep_ok nexit mem_node MRSp (@RTBA CE__ AR__ LAY) Prog.ps_so
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.a_malloc_k.
Proof.
  exact (mallc_rtbld mallocVP_closed
           (fun l => l = LAY /\ l_SB LAY =
             OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.a_rb /\ l_PAB LAY =
             OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.a_pab /\ l_ACEIL LAY <=
             alloc_ceiling /\ l_vsh LAY = nil)
           (fun l H => match H with conj E (conj _ (conj _ (conj HA _))) => eq_ind_r (fun x => l_ACEIL x <= alloc_ceiling) HA E end) KB).
Qed.

Theorem mallj_RTBA : malloc_implJ nstep_ok nexit mem_node MRSp (@RTBA CE__ AR__ LAY) Prog.ps_so
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.raw_mallocA
  (fun q : Prog.bptr => snd (fst q)).
Proof. exact (mallj_raw_of_core nstep_ok nexit mem_node MRSp (@RTBA CE__ AR__ LAY) mallc_RTBA). Qed.
End Inst.
