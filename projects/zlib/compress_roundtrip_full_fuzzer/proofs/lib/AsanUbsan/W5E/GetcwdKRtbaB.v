(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5E.GetcwdKRtbaB: the getcwd callee's K spec at the concrete runtime, closed.
    [getcwdK_RTBAP]: GetcwdKRtbaB0.getcwdK_RTBAP_of with its one hypothesis discharged.  The cell of getcwd's stored
    real-function pointer is a read-only row of the runtime's io cells ([gcw_cell_RTBA], by DrvRtaGcwB.rtaD_gcw at
    the runtime half of the concrete state).  The theorem has no hypothesis beyond the three instance contexts. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes Core.Lib.NodesRt Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim Asan.Spec.Canon
  ubsan_halts.Spec.Stdio ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Lib.Step.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Lib.Cells.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_facts0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMSpec Asan.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtPairSim Asan.ZL2.RtPairA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5D.JInstSP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5BB.RT_B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5BB.RTB_flag.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5E.RtbArA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5E.RtStkA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5E.RtbaSlotsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5E.RtbaLiftV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5E.CstaticNeA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB AsanUbsan.ZL2W.RtSymsB
  AsanUbsan.ZL2W.RtEnvBX AsanUbsan.ZL2W.RtEnvBXLawsJK2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.RtM2FileDefs
  AsanUbsan.ZL2W.RtM2FileDefsJKB AsanUbsan.ZL2W.RtM2FileBX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.DrvRtaGcwB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5E.GetcwdKRtbaB0.
Local Notation symaddr x := ltac:(let v := eval vm_compute in (x)%Z in exact v) (only parsing).
Import ListNotations.
Open Scope Z_scope.

Section GetcwdKRtbaB.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.AsanRes}
  {LAY : layoutA}.
Local Notation RTBA := (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.RtbArA.RTBA CE__ AR__
  LAY).
Local Notation gaddr := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr.
Local Notation CNE :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.CstaticNeA.client_static_ne.
Local Notation slot5_B := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BB.RT_B.slot5_B.
Local Notation flag5_B := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BB.RTB_flag.flag5_B.
Local Notation allowBA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.RtbaSlotsA.allowBA.
Local Notation St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Prog.PState.

(** the cell of getcwd's stored real-function pointer holds musl's getcwd, at every runtime state: the read-only
    io row, read at the runtime half of the concrete state *)
Lemma gcw_cell_RTBA : forall (B : rts RTBA) (m : word -> option byte), ART RTBA B m ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.ro_cells
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtImageB.rtb_psegs m
    (symaddr
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtSymsB.s__ZN14__interception11real_getcwdE
      + 0x0))
    [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.C8
       (Z_to_bv 64 (symaddr (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtSymsB.s_getcwd +
         0x0)))].
Proof.
  intros B m H.
  exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.DrvRtaGcwB.rtaD_gcw (fst B) m
           (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.RtbaLiftV.rtba_ART_A CE__ AR__ LAY B
             m H)).
Qed.

Theorem getcwdK_RTBAP :
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtM2FileDefsJKB.rta_getcwd_specJK
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtPairA.nstep_ok
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Nodes.nexit
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtPairSim.mem_node
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5D.JInstSP.MRSp
    RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.reffA gaddr
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtEnvBX.envAX (St := St) gaddr (rts RTBA)
      (ART RTBA) (rt_live RTBA)
       (rt_frames RTBA) (rt_sp0 RTBA) (rt_ceil RTBA) slot5_B CNE flag5_B allowBA)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtEnvBX.frameAX (St := St))
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtEnvBX.clientAX (St := St))
    (fun _ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtM2FileDefs.rt_fcallee =>
       OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.RtStkA.fcstkA)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtEnvBXLawsJK2.glk2 (St := St) RTBA gaddr
      (ART RTBA) (rt_live RTBA)
       (rt_frames RTBA) (rt_sp0 RTBA) (rt_ceil RTBA) slot5_B CNE flag5_B allowBA)
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtM2FileBX.cost_gcF
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtEnvBX.ffrAX (St := St))
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtEnvBX.ffheldAX (St := St) (rts RTBA) (ART
      RTBA) (rt_frames RTBA) flag5_B)
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.D_defs.ERRNO_A.
Proof.
  exact (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.GetcwdKRtbaB0.getcwdK_RTBAP_of CE__
    AR__ LAY gcw_cell_RTBA).
Qed.

End GetcwdKRtbaB.
