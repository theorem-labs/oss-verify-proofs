(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtInflJCB — INFJ_CA CLOSED at the B instance (       ,           ;           s1 (a), step 3).  NEW.
           's ZL2W/RtInflJBX takes INFJ_CA : RtInflJSB.inflate_JMstmtA step nexit silent MR RTCA cu u2win isr isown icost
    ichg as its one named premise.  At the B instance (step := nstep_ok, nexit := nexit, silent := mem_node, MR := MRS,
    isr / isown :=             's RtIRepBX.isrA / isownA, ichg := RtInflJAB.ichgA) it is         's RtInflJAB.inflate_JMA
    at W5E's RTCA, every runtime record by name:
      AF := W5E/RtcArtA.rtca_art_facts;  MR_mat := W5D/JInstS.MRS_mat;  MR_clV :=        's W5E/MrsVmgrowA.MR_clV_MRS;
      MALLC :=       's W5E/RtcaMallocJ.mallc_RTCA;  SM0 := W5E/RtcSmAF.rtca_stack_malloc_0VF;
      MALLOCV :=       's W5E/RtcaMallocV.rtca_mallocV_gen;  MCPY := W5E/RtcaLiftV.rtca_asan_memcpyV;
      ADLER32 := W5B/A/Zg_adler32A.adler32_gA;  ZFACTS := M0J/IBrFacts.zfacts_proof;
      LOOPF := W5BR/AI/Zg_zlib_infl_closed_flA.loopL_closed_all RTCA RCV SMVF2, with RCV :=       's
               W5E/RtcaClosedV.rtca_contractsV and SMVF2 := W5E/RtcSmAF.rtca_stack_malloc_2VF.
    Left as premises: ICOST_OK (the B cost row) and the instance's cu / u2win / icost. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes ubsan_halts.Lib.Ceiling Core.Lib.NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.MallocCoreJ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_ifaceV
  AsanUbsan.W5B.A.RT_ifaceVI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_ifaceVF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zg_infl_iface_flA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5D.JInstS.
(* nstep_ok (RtPairA) and mem_node (RtPairSim), imported as       's RtcaMallocJ imports them *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtPairSim Asan.ZL2.RtPairA
  Asan.ZL2.RtPairMem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMSpec Asan.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMProg Core.ZL2.RtLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.Tr Core.M0J.TrLeave
  Core.M0J.IStepE.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.IBrFacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5E.RtcArA AsanUbsan.W5E.RtcArtA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5E.RtcSmAF AsanUbsan.W5E.RtcaLiftV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5E.RtcaMallocJ
  AsanUbsan.W5E.RtcaMallocV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5E.RtcaClosedV
  AsanUbsan.W5E.MrsVmgrowA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.Zg_adler32A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5BR.AI.Zg_zlib_infl_closed_flA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtInflJSB
  AsanUbsan.ZL2W.RtInflJAB AsanUbsan.ZL2W.RtIRepBX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5D.JInstSP AsanUbsan.W5E.JInstSPK.
Open Scope Z_scope.

Section InflJCB.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.AsanRes}
  {LAY : layoutA}.
Local Notation RTCA := (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.RtcArA.RTCA CE__ AR__
  LAY).
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Variable icost : Z -> Z -> Z.
(** the B cost row (            ): the call's window fits [icost], as RtInflJAB states it *)
Hypothesis ICOST_OK : forall (i : IRealS.istate
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr) x s_z inp room fl,
  IREL2 i x s_z -> mcost (i_wszPA fl inp x room) <= icost
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtLoop.rlen inp) room.

Theorem INFJ_CA_B : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtInflJSB.inflate_JMstmtA
  nstep_ok nexit mem_node OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5D.JInstSP.MRSp RTCA cu
  u2win
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtIRepBX.isrA
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtIRepBX.isownA icost
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtInflJAB.ichgA.
Proof using CE__ AR__ LAY cu u2win icost ICOST_OK.
  exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtInflJAB.inflate_JMA nstep_ok nexit
    mem_node OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5D.JInstSP.MRSp RTCA
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.RtcArtA.rtca_art_facts
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5D.JInstSP.MRSp_mat
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.JInstSPK.mr_pcl_RTCA CE__ AR__ LAY)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.RtcaMallocJ.mallc_RTCA
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.JInstSPK.artm_kbl_ok)
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.RtcSmAF.rtca_stack_malloc_0VF
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.RtcaMallocV.rtca_mallocV_gen
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.RtcaLiftV.rtca_asan_memcpyV
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.RtcArtA.rtca_art_facts)
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.Zg_adler32A.adler32_gA
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BR.AI.Zg_zlib_infl_closed_flA.loopL_closed_all
      RTCA
       OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.RtcaClosedV.rtca_contractsV
       OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.RtcSmAF.rtca_stack_malloc_2VF)
    cu u2win OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.IBrFacts.zfacts_proof icost ICOST_OK).
Qed.
End InflJCB.
