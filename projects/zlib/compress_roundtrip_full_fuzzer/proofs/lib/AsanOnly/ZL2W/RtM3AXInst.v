(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                           (date -u read          ), ASan 1.4 r4w1 (          s3;                       s4: "the 4
   instance sites pass mallc_RTCA_chw where they pass mallc_RTCA_ch today"): the uncompress2 slots (HU2J_A5, and
   m3AX_A5's MALLCH_CA / MALLOCV_CA, which reach only RtU2JAX.HU2J_AXC) take the WIDE instances of               's
   depot package: RtcaMallocJw.mallc_RTCA_chw (        ) and RtcaMallocV.rtca_mallocV_gen_w (        ). INFJ_A5 is
   unchanged here: RtInflJAX moves with g-residue's RtInflJA at 1.4. Edit table                                   
   over the w14a17rw copy. *)
(** * ZL2W.RtM3AXInst — r3 of pkg-m3ax: the three J bridges and the wired M3 at the A5 instance, every RTCA slot
      filled by [exact] (       ,           ;            MALLOCV_CA / MALLCH_CA by exact; FREEC at RTCA cut by
                     as         at       , so FREEC_CA is filled too).  NEW.
    The instance is A5InstA's: step / nexit / silent / MR := ZL2.RtPairA.nstep_ok / Lib.Nodes.nexit /
    ZL2.RtPairSim.mem_node / W5D.JInstS.MRS, MR_mat := JInstS.MRS_mat, MR_clV := W5D.MrsVmgrowA.MR_clV_MRS. The slots:
      MALLCH_CA := W5D.RtcaMallocJ.mallc_RTCA_ch, MALLC_CA := RtcaMallocJ.mallc_RTCA (                 ),
      MALLOCV_CA := W5D.RtcaMallocV.rtca_mallocV_gen (                 ),
      FREEC_CA := W5D.RtcaFreeJ.freec_RTCA_closed (                      ),
      DPATHG := W5AC.G.DAA_DPathG.defl_pathgA4_dinvq6G (              's W5AD clone of             's live W5AR prover,
                the form RtC2J.compress2_JA states DPATHG in),
      ZFACTS := M0J.IBrFacts.zfacts_proof.
    - [HU2J_A5]: text 3's HU2J (RtU2JAX.HU2J_AXC); left: the rep R / RD and HCU / HUW (instance parameters / equations).
    - [HC2J_A5]: text 3's HC2J (RtC2JAX.HC2J_AXC); left: nothing but cu / u2win.
    - [INFJ_A5]: RtInflAXJK.rta_inflate_AXJK's INFJ (RtInflJAX.INFJ_AXC); left: icost / ICOST_OK (the inflate cost row).
    - [m3AX_A5]: RtM3AXAll.m3AX_allJ with the slots above; its other binders are texts 3-5's, as in m3AX_all.
    Each is a term (no tactic), so a slot whose type differs fails here, at the build. No Module alias. *)

From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Ceiling
  ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.JInstS AsanOnly.W5D.MrsVmgrowA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.JInstSP AsanOnly.W5D.JInstSPK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2.RtPairA Core.ZL2.RtPairSim.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.RtcaMallocJ
  AsanOnly.W5D.RtcaMallocV.
(* [        ASan 1.4,           s3] the wide malloc core at RTCA (              's depot RtcaMallocJw         ) *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.RtcaMallocJw.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.RtcaFreeJ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5AC.G.DAA_DPathG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.IBrFacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtU2JAX AsanOnly.ZL2W.RtC2JAX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtInflJAX AsanOnly.ZL2W.RtM3AXAll.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
#[local] Existing Instance default_allocator.

Section A5.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.AsanRes}
  {LAY : layoutA}.

(** uncompress2 (text 3's HU2J) *)
Definition HU2J_A5 :=
  @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtU2JAX.HU2J_AXC CE__ AR__ LAY
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtPairA.nstep_ok
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Nodes.nexit
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtPairSim.mem_node
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.JInstSP.MRSp
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.JInstSP.MRSp_mat
      (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.JInstSPK.mr_pcl_RTCA CE__ AR__ LAY)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcaMallocJw.mallc_RTCA_chw
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.JInstSPK.artm_kbl_ok)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcaFreeJ.freec_RTCA_closed
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.JInstSPK.artm_kbl_ok)
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcaMallocV.rtca_mallocV_gen_w.

(** compress2 (text 3's HC2J, the J route) *)
Definition HC2J_A5 :=
  @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtC2JAX.HC2J_AXC CE__ AR__ LAY
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtPairA.nstep_ok
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Nodes.nexit
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtPairSim.mem_node
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.JInstSP.MRSp
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.JInstSP.MRSp_mat
      (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.JInstSPK.mr_pcl_RTCA CE__ AR__ LAY)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcaMallocJ.mallc_RTCA
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.JInstSPK.artm_kbl_ok)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcaFreeJ.freec_RTCA_closed
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.JInstSPK.artm_kbl_ok)
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.G.DAA_DPathG.defl_pathgA4_dinvq6G.

(** inflate (RtInflAXJK's INFJ, behind texts 4 / 5's ICK / ICKF) *)
Definition INFJ_A5 := fun cu u2win =>
  @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtInflJAX.INFJ_AXC CE__ AR__ LAY
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtPairA.nstep_ok
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Nodes.nexit
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtPairSim.mem_node
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.JInstSP.MRSp
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.JInstSP.MRSp_mat
      (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.JInstSPK.mr_pcl_RTCA CE__ AR__ LAY)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcaMallocJ.mallc_RTCA_ch
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.JInstSPK.artm_kbl_ok)
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcaMallocV.rtca_mallocV_gen cu u2win
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.IBrFacts.zfacts_proof.

(** the wired M3 (RtM3AXAll.m3AX_allJ) with every RTCA slot filled *)
Definition m3AX_A5 := fun rt_cstatic cu u2win KCS MALLCH FREECH R RD HCU HUW =>
  @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM3AXAll.m3AX_allJ CE__ AR__ LAY rt_cstatic
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtPairA.nstep_ok
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Nodes.nexit
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtPairSim.mem_node
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.JInstSP.MRSp
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.JInstSP.MRSp_mat cu u2win KCS MALLCH FREECH R
      RD
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcaMallocJw.mallc_RTCA_chw
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.JInstSPK.artm_kbl_ok)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcaMallocJ.mallc_RTCA
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.JInstSPK.artm_kbl_ok)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcaFreeJ.freec_RTCA_closed
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.JInstSPK.artm_kbl_ok)
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcaMallocV.rtca_mallocV_gen_w
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.G.DAA_DPathG.defl_pathgA4_dinvq6G HCU HUW
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.JInstSPK.mr_pcl_RTBA CE__ AR__ LAY)
      (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.JInstSPK.mr_pcl_RTCA CE__ AR__ LAY).
End A5.
