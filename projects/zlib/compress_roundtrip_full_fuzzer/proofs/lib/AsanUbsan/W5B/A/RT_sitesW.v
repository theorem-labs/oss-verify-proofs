(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* B14 combined 1.4 edition (            ,           , DEV;                   ): NEW: a17's W5A/A/RT_sitesW.v with the tree names (it holds no image literal) *)
(** * W5B.A.RT_sitesW — DEV (            ,           ; ASan 1.4,                  option (a)): RT_sites.site_trace_main
      for the wide unwind premise RT_iface.unwind_chw, at malloc's pc.  The finite case is site_trace_main itself; the
      wild case is R_unwind_wild.site_unwind_open over WILD_SITES.  Either way the trace is a T_MAIN_P trace of at
      most 30 words (RT_state). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Mem
  ubsan_halts.Lib.Frame ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr Asan.Lib.ImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_depot_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_unwind_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_unwind_chain.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_unwind_wild.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_sites.
Import ListNotations.
Open Scope Z_scope.

Lemma disjoint_above_sp : forall sp a, sp <= a -> disjoint_from [(0, sp)] a 16.
Proof. intros sp a H. cbn [disjoint_from]. split; [right; exact H | exact I]. Qed.

Lemma wild_in_sites : forall s, In s WILD_SITES -> In s SITE_TRACES.
Proof.
  intros s H. unfold WILD_SITES in H. cbn [In] in H.
  destruct H as [E|[E|[]]]; subst s; unfold SITE_TRACES; apply in_or_app; right; cbn; tauto.
Qed.

Lemma wild_sites_len : forall s, In s WILD_SITES -> length s = 3%nat.
Proof. intros s H. unfold WILD_SITES in H. cbn [In] in H. destruct H as [E|[E|[]]]; subst s; reflexivity. Qed.

Lemma wild_sites_ok : sites_okb 4096 [PC_MALLOC] 3 WILD_SITES = true.
Proof. vm_compute. reflexivity. Qed.

Theorem site_trace_main_w : forall (m : mem) bot top (ra s0 sp : word) rtop,
  unwind_chw m rtop ra s0 sp -> top - 16 <= rtop -> rtop <= 2 ^ 63 ->
  exists ch tr, chain_cells [(0, bv_unsigned sp)] m (bv_unsigned s0) ch
    /\ unwind_trace PC_MALLOC 4096 bot top 30 (bv_unsigned sp) ((bv_unsigned ra, bv_unsigned s0) :: ch) = Some tr
    /\ T_MAIN_P tr /\ (1 <= length tr <= 30)%nat.
Proof.
  intros m bot top ra s0 sp rtop [UW | (ras & IW & UO)] Htop Hr.
  - destruct (site_trace_main m PC_MALLOC bot top ra s0 sp ltac:(left; reflexivity) UW ltac:(lia))
      as (ch & tr & CC & UT & IT & LT).
    exists ch, tr. split; [exact CC|]. split; [exact UT|]. split; [left; exact IT | lia].
  - pose proof (word_range sp) as Rsp.
    destruct (site_unwind_open USTACK_TOP [(0, bv_unsigned sp)] m [PC_MALLOC] WILD_SITES 3 PC_MALLOC bot top 30
                (bv_unsigned sp) (bv_unsigned ra) (bv_unsigned s0) ras rtop wild_sites_ok ltac:(left; reflexivity) IW
                ltac:(unfold USTACK_TOP; lia) Htop Hr ltac:(lia) ltac:(lia) UO)
      as (ch & tr & CC & UT & DJ & L1 & L2).
    { intros a Ha _. apply disjoint_above_sp. exact Ha. }
    { intros a Ha _. apply disjoint_above_sp. exact Ha. }
    exists ch, tr. split; [exact CC|]. split; [exact UT|]. split; [| lia].
    destruct DJ as [(k & Hk & E) | (ws & E & FW)].
    + left. rewrite E. unfold T_MAIN. apply in_traces_of; [left; reflexivity | apply wild_in_sites; exact IW | exact Hk].
    + right. exists (bv_unsigned ra :: ras), ws. split; [exact E|]. split; [exact IW|]. split; [exact FW|].
      pose proof (wild_sites_len _ IW) as LS. rewrite E in L2. cbn [length] in L2, LS. rewrite length_app in L2.
      cbn [length] in L2. lia.
Qed.
