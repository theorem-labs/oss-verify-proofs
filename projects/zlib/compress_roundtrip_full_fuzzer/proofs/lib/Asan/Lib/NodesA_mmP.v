(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* The anonymous read-write mmap node with the placement rule's answer at the grant-time model handed to the
   caller's per-model obligation: one more premise there, so the theorem is stronger than ast_mmap_anon_rw. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import FunctionalExtensionality.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.FO.P04.Mmap Core.FO.P04.Mprotect.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.GzW.S1.CatSim
  Asan.AS.ShapeAlg Asan.AS.AsanAcct Asan.AS.AsanAcctShape Asan.AS.AsanCeil Asan.AS.BackingAlgebra.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Exec ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes
  Asan.Lib.RzCPS Asan.Lib.NodesA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.FO.FOCore Core.FO.FOStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.FO.RzCfg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.FO.P04.MmapComplete.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.NodesAmmFO.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.Lib.RomBlind.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Placement.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.NodesA_mm.

Section Rule1.
Variable segs : list Segment.
Variable segtop : Z.
Hypothesis Hwx : wx_segs_nowrap segs.
Hypothesis Hsegs : segs_below_b segs segtop = true.

Theorem ast_mmap_anon_rwP : forall A Pm PM (G : word -> Prop) (K : word -> machine_state -> Prop) (KM : word -> Model -> Prop) len,
  0 < len < 2^64 ->
  (forall ms, Pm ms -> ms_svc_pending ms = Some (Z_to_bv 64 222) /\ areg ms 11 = Z_to_bv 64 len
       /\ areg ms 12 = Z_to_bv 64 3 /\ areg ms 13 = Z_to_bv 64 34 /\ areg ms 15 = Z_to_bv 64 0
       /\ forall a, G a -> K a (nretA ms (mkEffect a [] [(a, Z_to_bv 64 (page_round_up_Z len))]))) ->
  (forall mo, PM mo -> model_ivs_wf mo /\ lazy_in_maps mo
       /\ vm_gap_available (m_vmmaps mo) (page_round_up_Z len) = true
       /\ eager_used mo + page_round_up_Z len + A_bytes A <= vm_limit (m_vmmaps mo)
       /\ forall a, grant_ok34 mo (page_round_up_Z len) a ->
            Placement.linux_place_is (m_vmmaps mo) (kb_thp (m_kernel mo)) (Z_to_bv 64 0) (page_round_up_Z len) a = true ->
            G a /\ KM a (mdl_mmap_rw mo a (Z_to_bv 64 (page_round_up_Z len)))) ->
  (forall mo, PM mo -> alloc_top (m_vmmaps mo) <= 2^47) ->
  (forall ms, Pm ms -> areg ms 10 = Z_to_bv 64 0) ->
  (forall mo, PM mo -> MInv A mo -> exists a, grant_ok34 mo (page_round_up_Z len) a
                          /\ LinuxProcessSemantics.LinuxProcessSem.Sys.Mm.Mmap.task_unmapped_base <= bv_unsigned a) ->
  cps segs (AST segtop A Pm PM) (fun c => exists a, G a /\ AST segtop A (K a) (KM a) c).
Proof using Hwx Hsegs.
  intros A Pm PM G K KM len Hlen Hm HM HAT Hhint Hwin T [ms mo] Hc Hk.
  pose proof Hc as (Hmc & HPm & HPMmo & _). cbn [cfg_ms cfg_model] in *.
  pose proof Hmc as (HAwf & HMInv & Hh & Hr & Ht).
  destruct (Hm _ HPm) as (Hsvc & H11 & H12 & H13 & H15 & HKa). rewrite restrict_svc in Hsvc. rewrite restrict_areg in H11, H12, H13, H15.
  pose proof (Hhint _ HPm) as H10. rewrite restrict_areg in H10.
  destruct (HM _ HPMmo) as (Hwf & Hlim & Hgap & Hbud & HKM).
  set (nZ := page_round_up_Z len) in *. set (n := Z_to_bv 64 nZ) in *.
  assert (HnZ : 0 <= nZ) by (unfold nZ; pose proof (page_round_up_Z_ge_all len); lia).
  destruct (page_round_up_pos_al len ltac:(lia)) as [HnZpos HnZal]. fold nZ in HnZpos, HnZal.
  destruct (proj1 (vm_gap_available_iff _ _) Hgap) as (a0 & G1 & G2 & G3 & G4).
  pose proof (alloc_top_room (m_vmmaps mo)) as Hroom. unfold two_pow_64, stack_max_size in Hroom.
  assert (Hnsmall : nZ < 2^64) by (pose proof (u64_range a0); lia).
  assert (Hbacked : mmap_noreserve_backed_ok (Z_to_bv 64 34) mo nZ = true).
  { unfold mmap_noreserve_backed_ok. rewrite noreserve34. apply Z.leb_le.
    pose proof (vm_backing_used_le' A mo HAwf HMInv). pose proof (A_bytes_nonneg A HAwf). lia. }
  assert (Hnd : LinuxProcessSemantics.LinuxProcessSem.Sys.Mm.Mmap.place_declined_b (m_kernel mo) (m_vmmaps mo)
                  (ms_gpr ms 0) (page_round_up_Z len) = false).
  { change (ms_gpr ms 0) with (areg ms 10). rewrite H10.
    unfold LinuxProcessSemantics.LinuxProcessSem.Sys.Mm.Mmap.place_declined_b. vm_compute. reflexivity. }
  destruct (Hwin _ HPMmo HMInv) as (aw & Hgw & Hlow).
  destruct (place_exists34 mo (ms_gpr ms 0) nZ aw HnZpos HnZal Hgw Hlow) as (p0 & Hp0).
  assert (Hpg0 : grant_ok34 mo nZ p0) by exact (place_g34 mo _ nZ p0 HnZpos HnZal Hp0 Hbacked).
  assert (H0g : ms_gpr ms 0 = Z_to_bv 64 0) by (change (ms_gpr ms 0) with (areg ms 10); exact H10).
  pose (I := {a : word | Placement.linux_place_is (m_vmmaps mo) (kb_thp (m_kernel mo)) (ms_gpr ms 0) nZ a = true
                         /\ grant_ok34 mo nZ a}).
  apply (ast_node_mm segs segtop A A Pm PM I (exist _ p0 (conj Hp0 Hpg0)) (fun i => K (proj1_sig i)) (fun i => KM (proj1_sig i))
           ms mo (Z_to_bv 64 222) (fun i => proj1_sig i) (fun i => [(proj1_sig i, n)]) (fun _ => [])
           (fun i => mdl_mmap_rw mo (proj1_sig i) n) T Hc Hsvc
           (fun r' _ => blind_lit segs ms mo r' 222%Z ltac:(lia))).
  - intros [a [Hp Ha]]. cbn [proj1_sig]. exact (rw34_grant segs ms mo len Hlen H11 H12 H13 H15 Hnd a Hp Ha).
  - intros o Ho. destruct (rw34_cases segs ms mo len Hlen H11 H12 H13 H15 Hnd o Ho) as [(r & Er & ->) | (a & Ha & Hp & ->)].
    + right. exists (mkEffectU r [] [] [] [] []), mo. split; [reflexivity|]. split; [exact Hh|].
      exact (rw34_spurious segs ms mo len Hlen H11 H12 H13 H15 Hnd p0 r Hp0 Hpg0 Er).
    + left. exists (exist _ a (conj Hp Ha)). reflexivity.
  - intros [a [Hp Ha]]. exact (rw34_grant_ns segs ms mo len Hlen H11 H12 H13 H15 a Ha).
  - intros [a [Hp Ha]]. cbn [proj1_sig]. destruct Ha as (A1 & A2 & A3 & A4 & A5).
    split; [exact HAwf|]. split; [|split; [rewrite mdl_mmap_rw_halted; exact Hh| split; [rewrite mdl_mmap_rw_lazy; exact Hr| exact Ht]]].
    apply (MInv_transport A mo _ HMInv); [reflexivity| reflexivity|].
    pose proof (u64_range a). assert (Hn : bv_unsigned n = nZ) by (unfold n; apply unsigned_lit; lia).
    pose proof (eager_used_mmap_rw_le mo a n (proj1 Hwf) ltac:(lia)) as Hle. rewrite mdl_mmap_rw_vmmaps. cbn [vm_limit]. lia.
  - intros [a [Hp Ha]] x Hx. cbn [proj1_sig] in *. destruct Ha as (A1 & A2 & A3 & A4 & A5).
    rewrite zeros_cover_one in Hx. apply andb_prop in Hx as [X1 X2]. apply Z.leb_le in X1. apply Z.ltb_lt in X2.
    pose proof (u64_range a). assert (Hn : bv_unsigned n = nZ) by (unfold n; apply unsigned_lit; lia).
    unfold HID, mkH. rewrite mdl_mmap_rw_lazy, (lazy_off_free mo a n x Hlim A4 A1 ltac:(lia)). cbn [andb orb].
    apply Z.leb_gt. pose proof (HAT mo HPMmo). lia.
  - intros i x Hx. discriminate Hx.
  - intros i x _ _. reflexivity.
  - intros i x _. reflexivity.
  - intros [a [Hp Ha]]. cbn [proj1_sig]. rewrite H0g in Hp. apply HKa. exact (proj1 (HKM a Ha Hp)).
  - intros [a [Hp Ha]]. cbn [proj1_sig]. rewrite H0g in Hp. exact (proj2 (HKM a Ha Hp)).
  - intros [a [Hp Ha]] c' Hc'. cbn [proj1_sig] in Hc'. rewrite H0g in Hp. apply Hk. exists a.
    split; [exact (proj1 (HKM a Ha Hp))| exact Hc'].
Qed.

End Rule1.
