(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtC2JAX — compress2's J statement at the AX instance over RTBA, from compress2_JA at RTCA (       ,
                ;           route (ii),        's        witness list: HC2J's discharger needs SM2 : stack_malloc_contractV
      2, false at RTBA).  NEW.
    [HC2J_AXC]: RtC2JS.compress2_JStmt at RTBA (text 3's HC2J) := RtBridgeCA.compress2_J_CA_BA (              's
    RtC2J.compress2_JA at RT := RTCA). At RTCA every runtime record is proved in live:
      AF := RtcArtA.rtca_art_facts, AXF := RtcGlueA.AXF_RTCA, SM2 := RtcSmA.rtca_stack_malloc_2V,
      MSET := RtcaLiftV.rtca_asan_memsetV, RESETR := Zr_dresetAR4V.dresetAR_proofV (its TRINITG := Zr_trinitARV
      .tr_init_proofARV), DONOR := W5AD DAA_Closed4.deflate_in_closedG4 at RtcaClosedV.rtca_contractsV.
    Left NAMED: the malloc / free cores at RTCA (MALLC_CA:           's RtcaMallocJ.mallc_RTCA at the instance;
    FREEC_CA:               's), MR_mat / MR_clV, and DPATHG (runtime-free: the deflate path fact, as compress2_JA
    states it). No Module alias of a big library.
    pkg-m3ax r3: compress2 takes this J route (          s1), so live's RtC2AXJK and text 3 stay as gated; the FUZZJ
    assembly sets HC2J := HC2J_AXC (RtM3AXAll.m3AX_allJ). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim Asan.Spec.Canon
  ubsan_halts.Spec.Stdio ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.MallocCoreJ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_vmgrow
  AsanOnly.W5A.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.ZIface ubsan_halts.Z.DeflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.Deflate ubsan_halts.Z.DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.Dinv6G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5AC.G.DAA_Stmt4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5AC.G.DAA_Closed4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5AC.A.Zr_dresetAR4V.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5AC.A.Zr_trinitARV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.RtbArA AsanOnly.W5D.RtcArA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.RtcArtA AsanOnly.W5D.RtcGlueA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.RtcaLiftV AsanOnly.W5D.RtcSmA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.RtcaClosedV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtC2JS AsanOnly.ZL2W.RtC2J
  AsanOnly.ZL2W.RtBridgeCA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtJMcpsP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5P.P.Z_dkit_tac.
#[local] Existing Instance default_allocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5P.P.Z_dkit_tac.slia_W5P_P_Z_dkit. (* slia pin (
  applier): winner W5P/P/Z_dkit.v *)
Local Open Scope Z_scope.


Section C2JAXC.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.AsanRes}
  {LAY : layoutA}.
Local Notation RTCA := (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcArA.RTCA CE__ AR__
  LAY).
Local Notation RTBA := (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtbArA.RTBA CE__ AR__
  LAY).
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> same_but_materialized mo mo' -> MR mm mo'.
Hypothesis MR_P : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtJMcpsP.mr_pcl vmgrow_stable
  MR RTCA.
(** the malloc / free cores at RTCA (route (i)) *)
Hypothesis MALLC_CA : malloc_coreJ step nexit silent MR RTCA ps_so
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.a_malloc_k.
Hypothesis FREEC_CA : free_coreJ step nexit silent MR RTCA ps_so
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.a_free_k.
(** the deflate path fact, runtime-free, word for word as RtC2J.compress2_JA takes it *)
Hypothesis DPATHG : forall (x :
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateState.deflate_state)
    (zc : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.ZIface.ZCall) (flush : Z),
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.Dinv6G.dinvq6G x ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateSafe.dcall_wf zc ->
  0 <= flush <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.ZIface.Z_BLOCK ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.ZIface.zlength
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.ZIface.zc_input zc) < 2 ^ 31 ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.ZIface.zc_avail_out zc < 2 ^ 31 ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.G.DAA_Stmt4.defl_pathgA4
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.ZIface.zc_input zc) flush
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateState.ds_w_size x)
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateState.ds_hash_size x)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateState.ds_lit_bufsize x)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.Deflate.deflate_core
       (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateState.set_strm x
         (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateState.cstrm_of_call zc))
       flush)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateState.set_strm x
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateState.cstrm_of_call zc)).
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.

Theorem HC2J_AXC : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtC2JS.compress2_JStmt step
  nexit silent MR RTBA cu u2win.
Proof.
  apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtBridgeCA.compress2_J_CA_BA.
  pose proof (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcArtA.rtca_art_facts CE__ AR__
    LAY) as AFC.
  pose proof (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcGlueA.AXF_RTCA CE__ AR__ LAY) as
    AXFC.
  pose proof (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcaLiftV.rtca_asan_memsetV CE__
    AR__ LAY AFC) as MSC.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.A.Zr_trinitARV.tr_init_proofARV
    RTCA AFC MSC) as TRC.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.A.Zr_dresetAR4V.dresetAR_proofV
    RTCA AFC AXFC MSC TRC) as RSC.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.G.DAA_Closed4.deflate_in_closedG4
    RTCA
                (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcaClosedV.rtca_contractsV CE__
                  AR__ LAY)) as DNC.
  eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtC2J.compress2_JA.
  all: first
    [ exact AFC | exact AXFC | exact MSC | exact RSC | exact DNC | exact MALLC_CA | exact FREEC_CA | exact MR_mat
    | exact MR_P | exact DPATHG
    | exact (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcSmA.rtca_stack_malloc_2V CE__
      AR__ LAY) ].
Qed.
End C2JAXC.
