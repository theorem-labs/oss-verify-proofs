(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5b-carry (          ): A/RT_sys_stmtV.v, from W5A md5                                  *)
(*                        , MALLOC (B) of the RT frame: V copies of the three allocation node statements,
   identical to RT_sys_stmt's but for the model-predicate class (RT_vmgrow.vmgrow_stable for fdfs_only). *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Exec ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes
  Asan.Lib.RzCPS Asan.Lib.ImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_sys_stmt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
Local Notation asegs := RtImageB.rtb_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition fixed_commit_nodeV : Prop :=
  forall (Σ Σ' : rtsA) (PMc : Model -> Prop) (Pm K : machine_state -> Prop) (addr len : Z),
  vmgrow_stable PMc -> mat_stable PMc -> lay Σ' = lay Σ -> sec Σ' = sec Σ -> sec_nres Σ' = sec_nres Σ -> aw Σ' = aw Σ ->
  rt_eager Σ + len <= rt_eager Σ' -> A_bytes (aw Σ) + rt_eager Σ' <= EAGER_MAX -> layout_ok (lay Σ) -> A_bytes (aw Σ) <= CREDIT0 ->
  0 < len -> len mod 4096 = 0 -> addr mod 4096 = 0 -> l_SB (lay Σ) <= addr -> addr + len <= l_SB (lay Σ) + 2 ^ 37 ->
  (forall ms, Pm ms -> ms_svc_pending ms = Some (Z_to_bv 64 222) /\ areg ms 10 = Z_to_bv 64 addr /\ areg ms 11 = Z_to_bv 64 len
      /\ areg ms 12 = Z_to_bv 64 3 /\ areg ms 13 = Z_to_bv 64 50 /\ areg ms 15 = Z_to_bv 64 0
      /\ K (nretA ms (mkEffect (Z_to_bv 64 addr) [] [(Z_to_bv 64 addr, Z_to_bv 64 len)]))) ->
  cps asegs (ASTA RTA Σ PMc Pm) (ASTA RTA Σ' PMc K).

Definition fixed_commit_pab_nodeV : Prop :=
  forall (Σ Σ' : rtsA) (PMc : Model -> Prop) (Pm K : machine_state -> Prop) (addr len : Z),
  vmgrow_stable PMc -> mat_stable PMc -> lay Σ' = lay Σ -> sec Σ' = sec Σ -> aw Σ' = aw Σ ->
  rt_eager Σ + len <= rt_eager Σ' -> A_bytes (aw Σ) + rt_eager Σ' <= EAGER_MAX -> layout_ok (lay Σ) -> A_bytes (aw Σ) <= CREDIT0 ->
  0 < len -> len mod 4096 = 0 -> addr mod 4096 = 0 -> l_PAB (lay Σ) <= addr -> addr + len <= l_PAB (lay Σ) + 0x800000 ->
  (forall ms, Pm ms -> ms_svc_pending ms = Some (Z_to_bv 64 222) /\ areg ms 10 = Z_to_bv 64 addr /\ areg ms 11 = Z_to_bv 64 len
      /\ areg ms 12 = Z_to_bv 64 3 /\ areg ms 13 = Z_to_bv 64 50 /\ areg ms 15 = Z_to_bv 64 0
      /\ K (nretA ms (mkEffect (Z_to_bv 64 addr) [] [(Z_to_bv 64 addr, Z_to_bv 64 len)]))) ->
  cps asegs (ASTA RTA Σ PMc Pm) (ASTA RTA Σ' PMc K).

Definition grant_nodeV : Prop :=
  forall (Σ : rtsA) (Σ' : Z -> rtsA) (PMc : Model -> Prop) (Pm : machine_state -> Prop) (K : Z -> machine_state -> Prop) (len : Z),
  vmgrow_stable PMc -> mat_stable PMc -> rt_wf Σ ->
  0 < len -> len mod 4096 = 0 -> len <= 2 ^ 32 -> A_bytes (aw Σ) + rt_eager Σ + len <= EAGER_MAX ->
  (forall P, lay (Σ' P) = lay Σ /\ aw (Σ' P) = aw Σ /\ Permutation (rt_maps (Σ' P)) ((Z_to_bv 64 P, Z_to_bv 64 len) :: rt_maps Σ)
     /\ rt_eager Σ + len <= rt_eager (Σ' P) /\ A_bytes (aw Σ) + rt_eager (Σ' P) <= EAGER_MAX) ->
  (forall ms, Pm ms -> ms_svc_pending ms = Some (Z_to_bv 64 222) /\ areg ms 10 = Z_to_bv 64 0 /\ areg ms 11 = Z_to_bv 64 len
      /\ areg ms 12 = Z_to_bv 64 3 /\ areg ms 13 = Z_to_bv 64 34 /\ areg ms 15 = Z_to_bv 64 0
      /\ forall P, sgrant_ok Σ P len -> K P (nretA ms (mkEffect (Z_to_bv 64 P) [] [(Z_to_bv 64 P, Z_to_bv 64 len)]))) ->
  cps asegs (ASTA RTA Σ PMc Pm) (fun c => exists P, sgrant_ok Σ P len /\ ASTA RTA (Σ' P) PMc (K P) c).

