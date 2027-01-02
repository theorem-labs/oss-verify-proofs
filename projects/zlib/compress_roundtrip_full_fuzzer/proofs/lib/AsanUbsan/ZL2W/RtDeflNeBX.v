(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtDeflNeBX — the B deflate K tops at the KFIX statics client_static_ne (       ,           ;           s2:
      the DEFLATEK part of the B A5EndA, as its own text with its own name;         carries the B A5EndA file).  NEW.
    The B twin of       's            section 6 (DeflNe):                's generic tops (        ) at the instance
    step / nexit / silent / MR := ZL2.RtPairA.nstep_ok / Lib.Nodes.nexit / ZL2.RtPairSim.mem_node / W5D.JInstS.MRS, RT :=
    W5E's RTBA, rt_slot5 := slot5_B, rt_cstatic := W5E.CstaticNeA.client_static_ne, rt_flag5 := flag5_B, rt_allowB :=
    W5E.RtbaSlotsA.allowBA, cu / u2win := ZL2W.RtCuSpec.cu_spec / u2win_spec, zstk := W5E.RtStkA.zstkA, with
    GKCS := CstaticNeA.KCS_ne and every other premise as W5E/RtcaDeflTopI discharges it:
      MR_clV := W5E.MrsVmgrowA.MR_clV_MRS; MR_mat := W5D.JInstS.MRS_mat; AF := W5E.RtcArtA.rtca_art_facts;
      ART_fr_held := W5E.RtcGlueA.ART_fr_held_RTCA; ZSTK := W5E.RtStkA.ZSTK_deflA;
      DPATHG := mmap-port's         W5BC/G/Zg_defl_pathBrB6.defl_pathgB4_dinvq6G; GKS / GKC / GK5 / GKSH :=
      W5E.RtcGlueA.KS_RTCA / KC_RTCA / K5_RTCA / KSH_RTCA.
    (        's own W5E/RtcaDeflTopI tops are at client_static, which is not this rt_cstatic.)
    - [rtba_deflate_B5ne]: RtM2ZDefsJKB.rta_deflate_specJK at that instance (cost / need := bx-r4 RtDeflBXJK.costF /
      needF, potential := dpotF o snd, cin := RtDeflInpBX.cinpAX);
    - [rtba_deflate_file_B5ne]: RtM2ZDefsJKB.rta_deflate_spec_fileJK at the same instance.
    No premise; no Module alias: every name is a full path. *)

From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Lib.Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMSpec Asan.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2.RtPairA Core.ZL2.RtPairSim.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5BB.RT_B AsanUbsan.W5BB.RTB_flag.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5D.JInstS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5E.RtbArA AsanUbsan.W5E.RtbaSlotsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5E.RtcGlueA AsanUbsan.W5E.RtcArtA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5E.RtStkA AsanUbsan.W5E.MrsVmgrowA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5E.CstaticNeA
  AsanUbsan.W5E.RtcaDeflTop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5BC.G.Zg_defl_pathBrB6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtEnvBX
  AsanUbsan.ZL2W.RtEnvBXLawsJK2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtM2ZDefsJKB
  AsanUbsan.ZL2W.RtM0DRepB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtDeflBXJK
  AsanUbsan.ZL2W.RtDeflInpBX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.RtCuSpec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5D.JInstSP AsanUbsan.W5E.JInstSPK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.ZAllocator.
#[local] Existing Instance harness_allocator.

Section DeflNeB.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.AsanRes}
  {LAY : layoutA}.
Local Notation RTBA := (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.RtbArA.RTBA CE__ AR__
  LAY).
Local Notation St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Prog.PState.
Local Notation gptr := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr.
Local Notation gaddr := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr.
Local Notation CNE :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.CstaticNeA.client_static_ne.
Local Notation zA := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.rzc_specA
                        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtCuSpec.cu_spec
                        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtCuSpec.u2win_spec).
Local Notation envBne := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtEnvBX.envAX (St :=
  St) gaddr (rts RTBA) (ART RTBA)
  (rt_live RTBA) (rt_frames RTBA) (rt_sp0 RTBA) (rt_ceil RTBA)
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BB.RT_B.slot5_B CNE
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BB.RTB_flag.flag5_B
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.RtbaSlotsA.allowBA).
Local Notation glkBne := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtEnvBXLawsJK2.glk2
  (St := St) RTBA gaddr (ART RTBA)
  (rt_live RTBA) (rt_frames RTBA) (rt_sp0 RTBA) (rt_ceil RTBA)
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BB.RT_B.slot5_B CNE
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BB.RTB_flag.flag5_B
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.RtbaSlotsA.allowBA).
Local Notation heldB := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtEnvBX.ffheldAX (St :=
  St) (rts RTBA) (ART RTBA)
  (rt_frames RTBA) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BB.RTB_flag.flag5_B).

Local Ltac close_neB :=
  first [ exact (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.JInstSPK.mr_pcl_RTCA CE__ AR__
    LAY)
        | exact (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.JInstSPK.mr_pcl_RTBA CE__ AR__
          LAY)
        | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5D.JInstSP.MRSp_mat
        | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.RtcArtA.rtca_art_facts
        | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.RtcGlueA.ART_fr_held_RTCA
        | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.RtStkA.ZSTK_deflA
        | exact
         OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.G.Zg_defl_pathBrB6.defl_pathgB4_dinvq6G
        | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.CstaticNeA.KCS_ne
        | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.RtcGlueA.KS_RTCA
        | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.RtcGlueA.KC_RTCA
        | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.RtcGlueA.K5_RTCA
        | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.RtcGlueA.KSH_RTCA ].

Theorem rtba_deflate_B5ne :
  @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtM2ZDefsJKB.rta_deflate_specJK
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtPairA.nstep_ok
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Nodes.nexit
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtPairSim.mem_node
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5D.JInstSP.MRSp
    RTBA St gptr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtEnvBX.rcX zA gaddr envBne
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtEnvBX.frameAX (St := St))
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtEnvBX.clientAX (St := St))
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.RtStkA.zstkA
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtM0DRepB.dsrA gptr gaddr)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtM0DRepB.dsownA gptr) glkBne
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtDeflBXJK.costF
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtDeflBXJK.needF
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtEnvBX.ffrAX (St := St)) heldB
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtDeflInpBX.cinpAX
    (fun ds : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMProg.zDS zA =>
       OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtDeflBXJK.dpotF (snd ds)).
Proof. apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.RtcaDeflTop.rtba_deflate_AXJK_viaC;
  close_neB. Qed.

Theorem rtba_deflate_file_B5ne :
  @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtM2ZDefsJKB.rta_deflate_spec_fileJK
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtPairA.nstep_ok
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Nodes.nexit
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtPairSim.mem_node
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5D.JInstSP.MRSp
    RTBA St gptr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtEnvBX.rcX zA gaddr envBne
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtEnvBX.frameAX (St := St))
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtEnvBX.clientAX (St := St))
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.RtStkA.zstkA
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtM0DRepB.dsrA gptr gaddr)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtM0DRepB.dsownA gptr) glkBne
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtDeflBXJK.costF
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtDeflBXJK.needF
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtEnvBX.ffrAX (St := St)) heldB
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtDeflInpBX.cinpAX
    (fun ds : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMProg.zDS zA =>
       OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtDeflBXJK.dpotF (snd ds)).
Proof. apply
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.RtcaDeflTop.rtba_deflate_file_AXJK_viaC;
  close_neB. Qed.
End DeflNeB.
