(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* For each allocator (W5AC/ZAllocator.v). *)
(*                    (          ): NEW. The header arms the A loop leaves open, proved: HEAD's gzip branch
   (       's OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_a_headgzA.headA_gz), the
     gzip header arms FLAGS .. HCRC and BAD at PATGz, and the header window
   0's HEAD / BAD at PATG0 (            's N6 arms). The conjunction is pc-inflate's hdr_arms_ok (its (B) top,
   gd/rtv/wt8 W5A/A/Zg_zlib_infl_closed_flA l.44), in the same order, so that top's one named hypothesis HDR is this
   lemma at (RT, rc_facts RT RC). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceVI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_a_headA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_defsLA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.InflateState ubsan_halts.Z.InflateArms ubsan_halts.Z.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5AC.AI.Zg_infl_a_headgzA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5AC.AI.Zg_infl_a_flagsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5AC.AI.Zg_infl_a_timeA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5AC.AI.Zg_infl_a_osA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5AC.AI.Zg_infl_a_exlenA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5AC.AI.Zg_infl_a_extraA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5AC.AI.Zg_infl_a_nameA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5AC.AI.Zg_infl_a_commentA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5AC.AI.Zg_infl_a_hcrcA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5AC.AI.Zg_infl_a_badA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5AC.AI.Zg_infl_a_head0A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Section HDR.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma hdr_arms_okA :
  headA_gz_stmt RT
  /\ (forall fl, arm_stmtzA RT fl FLAGS PC_FLAGS arm_FLAGS)
  /\ (forall fl, arm_stmtzA RT fl TIME PC_TIME arm_TIME)
  /\ (forall fl, arm_stmtzA RT fl OS PC_OS arm_OS)
  /\ (forall fl, arm_stmtzA RT fl EXLEN PC_EXLEN arm_EXLEN)
  /\ (forall fl, arm_stmtzA RT fl EXTRA PC_EXTRA arm_EXTRA)
  /\ (forall fl, arm_stmtzA RT fl NAME PC_NAME arm_NAME)
  /\ (forall fl, arm_stmtzA RT fl COMMENT PC_COMMENT arm_COMMENT)
  /\ (forall fl, arm_stmtzA RT fl HCRC PC_HCRC arm_HCRC)
  /\ (forall fl, arm_stmtzA RT fl BAD PC_BAD arm_BAD)
  /\ (forall fl, arm_stmt0A RT fl HEAD PC_HEAD (arm_HEAD ivar_ref))
  /\ (forall fl, arm_stmt0A RT fl BAD PC_BAD arm_BAD).
Proof.
  split; [exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_a_headgzA.headA_gz RT
    AF)|].
  split; [exact
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_a_flagsA.arm_FLAGS_okzA RT AF)|].
  split; [exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_a_timeA.arm_TIME_okzA
    RT AF)|].
  split; [exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_a_osA.arm_OS_okzA RT
    AF)|].
  split; [exact
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_a_exlenA.arm_EXLEN_okzA RT AF)|].
  split; [exact
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_a_extraA.arm_EXTRA_okzA RT AF)|].
  split; [exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_a_nameA.arm_NAME_okzA
    RT AF)|].
  split; [exact
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_a_commentA.arm_COMMENT_okzA RT
    AF)|].
  split; [exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_a_hcrcA.arm_HCRC_okzA
    RT AF)|].
  split; [exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_a_badA.arm_BAD_okzA
    RT)|].   (* the BAD arms do not use AF, so they do not take it *)
  split; [exact
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_a_head0A.arm_HEAD_ok0A RT AF)|].
  exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_a_badA.arm_BAD_ok0A RT).
Qed.
End HDR.
