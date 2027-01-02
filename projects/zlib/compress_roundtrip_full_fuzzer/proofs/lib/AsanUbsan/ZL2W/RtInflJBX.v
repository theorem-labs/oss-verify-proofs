(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtInflJBX — inflate's J statement at the B (RT-both) AX instance over W5E's RTBA, through the RTCA bridge
      (       ,           ;           s3 /        s1: the B twin of        's RtInflJAX.INFJ_AXC).  NEW.
    [INFJ_BXC]: the INFJ premise of B's INFLATEK (            's RtInflBXJK.rta_inflate_AXJK: RtInflJSB.inflate_JMstmtA
    at RT := W5E's RTBA), by RtBridgeCIB.inflate_J_CA_BA from the same statement at W5E's RTCA.
    Left NAMED, unlike A's INFJ_AXC: [INFJ_CA], B's inflate J proof at RTCA (the B twins of RtInflJA.inflate_JMA and of
    its machine half RtInflJG do not exist yet;         note-0072 (a)); and the inflate rep / charge [isr] / [isown] /
    [icost] / [ichg] (A fixes them to RtIRepAX.isrA / isownA and RtInflJA.ichgA, which have no B twins yet).  When
    the B inflate_JMA exists, INFJ_CA closes by it at W5E's RTCA over the records live already proves there
    (W5E/RtcArtA.rtca_art_facts, W5E/RtcSmAF.rtca_stack_malloc_0VF / 2VF, W5E/RtcaLiftV.rtca_asan_memcpyV) and those
    still owed ((b) rt_contractsV, (c) MALLOCV / MALLCH, (d) the closed loop), as A's INFJ_AXC closes it at W5D's. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMSpec Asan.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5E.RtbArA AsanUbsan.W5E.RtcArA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtInflJSB
  AsanUbsan.ZL2W.RtBridgeCIB.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BR.A.ZG_dioG.slia_W5BR_A_ZG_dioG. (* slia pin (
  applier): winner W5BR/A/ZG_dioG.v *)
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Section InflJBXC.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.AsanRes}
  {LAY : layoutA}.
Local Notation RTCA := (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.RtcArA.RTCA CE__ AR__
  LAY).
Local Notation RTBA := (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.RtbArA.RTBA CE__ AR__
  LAY).
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Local Notation zA := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.rzc_specA cu u2win).
(** the inflate rep, its blocks, the call's credit bound and charge (the B AX rep's, when it exists) *)
Variable isr : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMProg.zIS zA -> mem -> Z -> Prop.
Variable isown : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMProg.zIS zA -> list
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr * Z).
Variable icost : Z -> Z -> Z.
Variable ichg : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMProg.zIS zA -> list Z -> Z -> Z ->
  Z * OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMProg.zIS zA * Z * list Z -> Z.
(** B's inflate J proof at W5E's RTCA (note-0072 (a)), NAMED until it exists *)
Hypothesis INFJ_CA : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtInflJSB.inflate_JMstmtA
  step nexit silent MR RTCA cu u2win
  isr isown icost ichg.

Theorem INFJ_BXC : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtInflJSB.inflate_JMstmtA
  step nexit silent MR RTBA cu u2win
  isr isown icost ichg.
Proof using CE__ AR__ LAY step nexit silent MR cu u2win isr isown icost ichg INFJ_CA. exact
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtBridgeCIB.inflate_J_CA_BA step nexit silent
  MR cu u2win isr isown icost ichg INFJ_CA). Qed.
End InflJBXC.
