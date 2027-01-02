(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5E.RtcaDeflTop — the B twin of               's                 (            ,           ;           note-rtcf s2:
      F5, the B deflate K's DONOR at RTBA is false-premised; build it as the B twins of RtcaDeflTop / deflate_CA_BA /
      RtcaRCVF).  NEW.
    [rtba_deflate_AXJK_viaC] / [rtba_deflate_file_AXJK_viaC]: RtM2ZDefsJKB.rta_deflate_specJK / rta_deflate_spec_fileJK
    at W5E's RTBA with exactly the AX instance of             's ZL2W/RtDeflBXJK (bx-r4: envAX, frameAX, clientAX,
    dsrA / dsownA of RtM0DRepB, RtEnvBXLawsJK2.glk2, ffrAX / ffheldAX, cin := RtDeflInpBX.cinpAX), from:
    - ZL2W/RtDeflBXJK.rta_deflate_AXJK / rta_deflate_file_AXJK at RT := W5E's RTCA, whose DONOR is my
      ZL2W/RtcaDonorFB.rtca_deflate_donorFB_of AF (      's deflate_in_closedG4FB at live W5E's RTCA records);
    -       's W5E/RtcSpecA.deflate_CA_BA / deflate_file_CA_BA (          the K spec at RTCA gives it at RTBA).
    Section hypotheses = what is left, word for word RtDeflBXJK's premises at RT := RTCA, without DONOR:
    - at RTCA (closed by W5E/RtcGlueA and W5E/RtcArtA in W5E/RtcaDeflTopI): AF, ART_fr_held, GKS, GKC, GK5, GKSH;
    - runtime-free (the same witnesses as at RTBA): MR_clV, MR_mat, ZSTK, DPATHG, GKCS.
    A's text with the B module map (W5A.A -> W5B.A, W5D -> W5E, RtImageA -> RtImageB, RtM2ZDefsA ->
    RtM2ZDefsB, GzCallJ -> GzCallJB, RtEnvAX* -> RtEnvBX*, RtShome -> RtShomeB, RtGlueJ -> RtGlueJB, RtM2ZDefsJK ->
    RtM2ZDefsJKB, RtM0DRepA -> RtM0DRepB, RtDeflKitC -> RtDeflKitCB, RtM2ShA -> RtM2ShB, RtDeflInpAX -> RtDeflInpBX,
    RtDeflAXJK -> RtDeflBXJK, RtcaRCVF -> ZL2W/RtcaDonorFB) and route (W)'s path predicate (W5BC/G/Zg_defl_path4B). *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.SliaPin.S_W5N_P_Z_infl_defs.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Exec ubsan_halts.Lib.Step
  ubsan_halts.Lib.Arr ubsan_halts.Lib.FP ubsan_halts.Lib.Frame ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes
  Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMSpec Asan.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB Asan.ZL2W.RtKitA
  Core.ZL2W.RtM2Defs Core.ZL2W.RtM2MemDefs Core.ZL2W.RtM2Run Core.ZL2W.RtM2ZDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.GzCallJB
  AsanUbsan.ZL2W.RtM2ZDefsB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtEnvBX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtEnvBXLawsJK
  AsanUbsan.ZL2W.RtEnvBXLawsJK2 AsanUbsan.ZL2W.RtShomeB AsanUbsan.ZL2W.RtGlueJB AsanUbsan.ZL2W.RtM2ZDefsJKB
  AsanUbsan.ZL2W.RtM0DRepB AsanUbsan.ZL2W.RtDeflKitCB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateSafe ubsan_halts.Z.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5BC.G.Zg_defl_path4B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5BC.G.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.Dinv6G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtM2ShB
  AsanUbsan.ZL2W.RtDeflInpBX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5E.RtbArA AsanUbsan.W5E.RtcArA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5E.RtcSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtcaDonorFB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtDeflBXJK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtJMcpsPB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.ZAllocator.
#[local] Existing Instance harness_allocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.SliaPin.S_W5N_P_Z_infl_defs.slia_W5N_P_Z_infl_defs.
  (* slia pin (        applier): winner W5N/P/Z_infl_defs.v *)
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Section RtcaDeflTop.
Context {CE__ : Ceiling} {AR__ : RtMSpecA.AsanRes} {LAY : layoutA}.
Local Notation RT := (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.RtcArA.RTCA CE__ AR__
  LAY).
Local Notation RTB := (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.RtbArA.RTBA CE__ AR__
  LAY).
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable rt_slot5 : rts RT -> Z -> Prop.
Variable rt_cstatic : Z -> Prop.
Variable rt_flag5 : rts RT -> Z -> Z.
Variable rt_allowB : rts RT -> Prop.
Local Notation St := Prog.PState.
Variables (cu : list Z -> Z -> Z * list Z * Z) (u2win : list Z -> Z -> bool).
Local Notation z := (RtMSpecA.rzc_specA cu u2win).
Variable zstk : rt_zcallee -> Z.

(** RtDeflBXJK l.110-142 word for word at RT := RTCA, without DONOR *)
Hypothesis MR_P : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtJMcpsPB.mr_pcl vmgrow_stable
  MR RT.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> same_but_materialized mo mo' -> MR mm mo'.
Hypothesis AF : art_facts RT.
Hypothesis ART_fr_held : forall (Σ Σ' : rts RT) (m : mem) (f : Z), ART RT Σ m -> ART RT Σ' m ->
  rt_frames RT Σ' = [(f, 5%nat)] -> rt_frames RT Σ = [(f, 5%nat)].
Hypothesis ZSTK : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.G.Z_defl_iface.ZA_DEFL_STACK
  <= zstk ZDeflate.
Hypothesis DPATHG : forall (x :
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateState.deflate_state) (zc :
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.ZIface.ZCall) (flush : Z),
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
Hypothesis GKCS : forall a, rt_cstatic a ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_iface.client_static a.
Hypothesis GKS : forall (Σ Σ' : rts RT) (m m' : mem) x,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_iface.ART RT Σ m ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_iface.ART RT Σ' m' -> mem_inv rtb_psegs
    m -> mem_inv rtb_psegs m' ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_iface.rt_frames RT Σ' =
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_iface.rt_frames RT Σ ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_iface.rt_sp0 RT Σ' =
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_iface.rt_sp0 RT Σ ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_iface.rt_vsh RT Σ' =
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_iface.rt_vsh RT Σ ->
  ((OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_iface.rt_sp0 RT Σ -
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_iface.STACK_WIN <= x <
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_iface.USTACK_TOP)
   \/ (exists p n, In (p, n) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_iface.rt_live
     RT Σ) /\ In (p, n) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_iface.rt_live RT
     Σ') /\ p <= x < p + n)) ->
  m' (wa (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.A.Shadow.shad x)) = m (wa
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.A.Shadow.shad x))
  /\ (wview rtb_psegs m (wa (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.A.Shadow.shad x)) <> None ->
      wview rtb_psegs m' (wa (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.A.Shadow.shad x)) <> None).
Hypothesis GKC : forall (Σ Σ' : rts RT) (m m' : mem) f a,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_iface.ART RT Σ m ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_iface.ART RT Σ' m' -> mem_inv rtb_psegs
    m -> mem_inv rtb_psegs m' ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_iface.rt_frames RT Σ = [(f, 5%nat)] ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_iface.rt_frames RT Σ' =
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_iface.rt_frames RT Σ ->
  (f + 2040 <= a < f + 2048 \/ a = rt_flag5 Σ f) ->
  m' (wa a) = m (wa a) /\ (wview rtb_psegs m (wa a) <> None -> wview rtb_psegs m' (wa a) <> None).
Hypothesis GK5 : forall (Σ Σ' : rts RT) (m m' : mem),
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_iface.ART RT Σ m ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_iface.ART RT Σ' m' ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_iface.rt_frames RT Σ' =
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_iface.rt_frames RT Σ ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_iface.rt_sp0 RT Σ' =
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_iface.rt_sp0 RT Σ ->
  (forall f, rt_slot5 Σ f -> rt_slot5 Σ' f) /\ (forall f, rt_flag5 Σ' f = rt_flag5 Σ f) /\ (rt_allowB Σ -> rt_allowB Σ').
Hypothesis GKSH : forall (Σ : rts RT) (m : mem),
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_iface.ART RT Σ m ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtM2ShB.sha_consts m.

Local Notation envB := (envAX (St := St) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr
  (rts RTB) (ART RTB) (rt_live RTB) (rt_frames RTB) (rt_sp0 RTB)
                         (rt_ceil RTB) rt_slot5 rt_cstatic rt_flag5 rt_allowB).
Local Notation glkB := (RtEnvBXLawsJK2.glk2 (St := St) RTB
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr (ART RTB) (rt_live RTB) (rt_frames
  RTB)
                         (rt_sp0 RTB) (rt_ceil RTB) rt_slot5 rt_cstatic rt_flag5 rt_allowB).
Local Notation heldB := (ffheldAX (St := St) (rts RTB) (ART RTB) (rt_frames RTB) rt_flag5).

Local Ltac close_twin := first [ exact
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtcaDonorFB.rtca_deflate_donorFB_of AF) |
  assumption ].

Theorem rtba_deflate_AXJK_viaC :
  @RtM2ZDefsJKB.rta_deflate_specJK step nexit silent MR RTB St
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr rcX z
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr envB (frameAX (St := St))
    (clientAX (St := St)) zstk (RtM0DRepB.dsrA
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr) (RtM0DRepB.dsownA
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr) glkB
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtDeflBXJK.costF
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtDeflBXJK.needF
    (ffrAX (St := St)) heldB OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtDeflInpBX.cinpAX
    (fun ds : zDS z => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtDeflBXJK.dpotF (snd
      ds)).
Proof.
  apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.RtcSpecA.deflate_CA_BA.
  apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtDeflBXJK.rta_deflate_AXJK; close_twin.
Qed.

Theorem rtba_deflate_file_AXJK_viaC :
  @RtM2ZDefsJKB.rta_deflate_spec_fileJK step nexit silent MR RTB St
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr rcX z
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr envB (frameAX (St := St))
    (clientAX (St := St)) zstk (RtM0DRepB.dsrA
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr) (RtM0DRepB.dsownA
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr) glkB
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtDeflBXJK.costF
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtDeflBXJK.needF
    (ffrAX (St := St)) heldB OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtDeflInpBX.cinpAX
    (fun ds : zDS z => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtDeflBXJK.dpotF (snd
      ds)).
Proof.
  apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.RtcSpecA.deflate_file_CA_BA.
  apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtDeflBXJK.rta_deflate_file_AXJK;
    close_twin.
Qed.
End RtcaDeflTop.
