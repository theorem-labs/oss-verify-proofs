(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtC2JBX — compress2's J statement at the BX instance over W5E's RTBA, from compress2_JA at W5E's RTCA
      (            ,           ;           s2 /         HC2J_BXC follows        ).  NEW.
    The B twin of        's                       (A's J route,           s1).
    [HC2J_BXC]: RtC2JSB.compress2_JStmt at RTBA (B text 3's HC2J) := my RtBridgeC2B.compress2_J_CA_BA of
                  's RtC2JB.compress2_JA (       , route (W) W1) at RT := W5E's RTCA, where every runtime record is
    proved: AF := W5E/RtcArtA.rtca_art_facts, AXF := W5E/RtcGlueA.AXF_RTCA, SM2 := W5E/RtcSmA.rtca_stack_malloc_2V,
    MSET := W5E/RtcaLiftV.rtca_asan_memsetV AF, RESETR := my W5BC/A/Zr_dresetAR4V.dresetAR_proofV_closed (      ),
    DONOR := mmap-port's W2 haI clone W5BC/G/DAA_Stmt4FB.deflate_in_closedG4FB at memcpyV / memsetV (W5E/RtcaLiftV,
    under AF), W5E/RtcSmAF.rtca_stack_malloc_1VF and AF.
    Left NAMED, as at A: the malloc / free cores at RTCA (MALLC_CA / FREEC_CA;               's          closes FREEC
    at the instance), MR_mat / MR_clV, and DPATHG (runtime-free: route (W)'s haI path fact, as         states it).
    No Module alias of a big library. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.SliaPin.S_W5N_P_Z_infl_defs.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim Asan.Spec.Canon
  ubsan_halts.Spec.Stdio ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.MallocCoreJ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_vmgrow
  AsanUbsan.W5B.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.ZIface ubsan_halts.Z.DeflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.Deflate ubsan_halts.Z.DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.Dinv6G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5BC.G.DAA_Stmt4FB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5BC.G.Zg_defl_path4B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5BC.A.Zr_dresetAR4V.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5E.RtbArA AsanUbsan.W5E.RtcArA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5E.RtcArtA AsanUbsan.W5E.RtcGlueA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5E.RtcaLiftV AsanUbsan.W5E.RtcSmA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5E.RtcSmAF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtC2JSB AsanUbsan.ZL2W.RtC2JB
  AsanUbsan.ZL2W.RtBridgeC2B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtJMcpsPB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.ZAllocator.
#[local] Existing Instance default_allocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.SliaPin.S_W5N_P_Z_infl_defs.slia_W5N_P_Z_infl_defs.
  (* slia pin (        applier): winner W5N/P/Z_infl_defs.v *)
Local Open Scope Z_scope.

Section C2JBXC.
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
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> same_but_materialized mo mo' -> MR mm mo'.
Hypothesis MR_P : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtJMcpsPB.mr_pcl vmgrow_stable
  MR RTCA.
(** the malloc / free cores at RTCA *)
Hypothesis MALLC_CA : malloc_coreJ step nexit silent MR RTCA ps_so
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.a_malloc_k.
Hypothesis FREEC_CA : free_coreJ step nexit silent MR RTCA ps_so
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.a_free_k.
(** the deflate path fact, runtime-free, word for word as RtC2JB.compress2_JA (       ) takes it *)
Hypothesis DPATHG : forall (x :
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateState.deflate_state)
    (zc : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.ZIface.ZCall) (flush : Z),
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.Dinv6G.dinvq6G x ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateSafe.dcall_wf zc ->
  0 <= flush <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.ZIface.Z_BLOCK ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.ZIface.zlength
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.ZIface.zc_input zc) < 2 ^ 31 ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.ZIface.zc_avail_out zc < 2 ^ 31 ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.G.Zg_defl_path4B.defl_pathgB4
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.ZIface.zc_input zc) flush
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateState.ds_w_size x)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateState.ds_hash_size x)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateState.ds_lit_bufsize x)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.Deflate.deflate_core
       (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateState.set_strm x
          (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateState.cstrm_of_call zc)) flush)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateState.set_strm x
       (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateState.cstrm_of_call zc)).
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.

Theorem HC2J_BXC : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtC2JSB.compress2_JStmt step
  nexit silent MR RTBA cu u2win.
Proof.
  apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtBridgeC2B.compress2_J_CA_BA.
  pose proof (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.RtcArtA.rtca_art_facts CE__ AR__
    LAY) as AFC.
  pose proof (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.RtcGlueA.AXF_RTCA CE__ AR__ LAY)
    as AXFC.
  pose proof (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.RtcaLiftV.rtca_asan_memsetV CE__
    AR__ LAY AFC) as MSC.
  pose proof (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.RtcaLiftV.rtca_asan_memcpyV CE__
    AR__ LAY AFC) as MCC.
  pose proof
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.A.Zr_dresetAR4V.dresetAR_proofV_closed RTCA
    AFC AXFC MSC) as RSC.
  pose proof
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.G.DAA_Stmt4FB.deflate_in_closedG4FB RTCA
    MCC MSC
                (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.RtcSmAF.rtca_stack_malloc_1VF
                  CE__ AR__ LAY) AFC) as DNC.
  eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtC2JB.compress2_JA.
  all: first
    [ exact AFC | exact AXFC | exact MSC | exact RSC | exact DNC | exact MALLC_CA | exact FREEC_CA | exact MR_mat
    | exact MR_P | exact DPATHG
    | exact (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.RtcSmA.rtca_stack_malloc_2V CE__
      AR__ LAY) ].
Qed.
End C2JBXC.
