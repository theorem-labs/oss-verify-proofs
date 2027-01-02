(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                    (B 1.4,           s1): the wide malloc core MALLCHW_CA and the wild V contract
   rtca_mallocV_gen_w, as RtInflJdB's 1.4 inflate_JdC_c14 takes them (A's RtU2JAX form). *)
(** * ZL2W.RtInflJWCB — INFLJW at B's RTCA (pc-inflate,           ;           s6 row 2). NEW, DEV.
    The statement is         RtU2JBX's premise INFLJW_CA, word for word:
      RtU2Twin0SB.inflate_JdMstmtWI step nexit silent MR RTCA R  (RTCA = W5E.RtcArA.RTCA).
    The proof is A's (       's RtU2JAX.HU2J_AXC, its INFLJW arm) at B: RtU2InflBrB.inflate_JdMstmtWI_of_RWE
    (ib-jd-r1) over RtInflJdB.inflate_JdC_c14 (ij-b-r1) at RTCA, with B's RTCA records:
    - AF := W5E.RtcArtA.rtca_art_facts;
    - RCV := W5E.RtcaClosedV.rtca_contractsV (          's                );
    - SMVF0 / SMVF2 := W5E.RtcSmAF.rtca_stack_malloc_0VF / 2VF;
    - MALLOCV := W5E.RtcaMallocV.rtca_mallocV_gen (      ).
    Left named, as RtU2JBX names them: MR_mat, MR_clV, MALLCH_CA, the rep R / RD. Also named: the gzip-header walks
    that mmap-port's closed_flA still names at the header edition in use. They are stated here by the same names and
    types, at RT := RTCA, and reach closed_flA through RtInflJdB by `eassumption`; each one that lands drops out of
    INFLJW_CA_B's signature with no edit here. *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.W5B.SliaPin.S_P_Z_dkit.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim Asan.Spec.Canon
  ubsan_halts.Spec.Stdio ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.InflateState ubsan_halts.Z.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.MallocCoreJch.
(* [        B 1.4] the wide malloc core (finite or wild chain), as RtInflJdB's inflate_JdC_c14 takes it *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.MallocCoreJchw.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_vmgrow
  AsanUbsan.W5B.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.Z_zriA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5E.RtcArA AsanUbsan.W5E.RtcArtA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5E.RtcSmAF AsanUbsan.W5E.RtcaClosedV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5E.RtcaMallocV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5BC.AI.Zg_infl_a_headA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5BC.AI.Zg_infl_defsLA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5BC.AI.Z_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtU2Twin0SB
  AsanUbsan.ZL2W.RtU2InflBrB AsanUbsan.ZL2W.RtInflJdB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtJMcpsPB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.ZAllocator.
#[local] Existing Instance default_allocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.W5B.SliaPin.S_P_Z_dkit.slia_P_Z_dkit. (* slia pin (
  applier): winner P/Z_dkit.v *)
Local Open Scope Z_scope.


Section INFLJWCB.
Context {CE__ : Ceiling} {AR__ : RtMSpecA.AsanRes} {LAY : layoutA}.
Local Notation RTCA := (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.RtcArA.RTCA CE__ AR__
  LAY).
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> same_but_materialized mo mo' -> MR mm mo'.
Hypothesis MR_P : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtJMcpsPB.mr_pcl vmgrow_stable
  MR RTCA.
Hypothesis MALLCHW_CA : malloc_coreJchw step nexit silent MR RTCA ps_so RtMSpecA.a_malloc_k.
(** the header walks still out at B, at RTCA (closed_flA's names; unused ones drop out) *)
Hypothesis HGZ :
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_infl_a_headA.headA_gz_stmt RTCA.
Hypothesis Z_FLAGS : forall fl,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_infl_defsLA.arm_stmtzA RTCA fl FLAGS
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_infl_defsLA.PC_FLAGS arm_FLAGS.
Hypothesis Z_TIME : forall fl,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_infl_defsLA.arm_stmtzA RTCA fl TIME
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_infl_defsLA.PC_TIME arm_TIME.
Hypothesis Z_OS : forall fl,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_infl_defsLA.arm_stmtzA RTCA fl OS
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_infl_defsLA.PC_OS arm_OS.
Hypothesis Z_EXLEN : forall fl,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_infl_defsLA.arm_stmtzA RTCA fl EXLEN
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_infl_defsLA.PC_EXLEN arm_EXLEN.
Hypothesis Z_EXTRA : forall fl,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_infl_defsLA.arm_stmtzA RTCA fl EXTRA
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_infl_defsLA.PC_EXTRA arm_EXTRA.
Hypothesis Z_NAME : forall fl,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_infl_defsLA.arm_stmtzA RTCA fl NAME
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_infl_defsLA.PC_NAME arm_NAME.
Hypothesis Z_COMMENT : forall fl,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_infl_defsLA.arm_stmtzA RTCA fl COMMENT
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_infl_defsLA.PC_COMMENT arm_COMMENT.
Hypothesis Z_HCRC : forall fl,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_infl_defsLA.arm_stmtzA RTCA fl HCRC
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_infl_defsLA.PC_HCRC arm_HCRC.
Hypothesis O_HEAD : forall fl,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_infl_defsLA.arm_stmt0A RTCA fl HEAD
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Z_infl_defsA.PC_HEAD (arm_HEAD ivar_ref).
Variable R : zrepsA.
Hypothesis RD : Zlib_iface.zr_iA R =
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.Z_zriA.zr_iA.

Theorem INFLJW_CA_B :
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtU2Twin0SB.inflate_JdMstmtWI step nexit
  silent MR RTCA R.
Proof.
  pose proof (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.RtcArtA.rtca_art_facts CE__ AR__
    LAY) as AFC.
  pose proof (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.RtcaClosedV.rtca_contractsV CE__
    AR__ LAY) as RCVC.
  pose proof (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.RtcSmAF.rtca_stack_malloc_0VF CE__
    AR__ LAY) as SM0C.
  pose proof (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.RtcSmAF.rtca_stack_malloc_2VF CE__
    AR__ LAY) as SM2C.
  pose proof (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.RtcaMallocV.rtca_mallocV_gen_w
    CE__ AR__ LAY) as MVC.
  apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtU2InflBrB.inflate_JdMstmtWI_of_RWE
    step nexit silent MR RTCA AFC R).
  eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtInflJdB.inflate_JdC_c14; eassumption.
Qed.
End INFLJWCB.
