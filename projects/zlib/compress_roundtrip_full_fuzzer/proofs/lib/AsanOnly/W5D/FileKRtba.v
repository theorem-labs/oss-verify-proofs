(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** The file pass's fstat and getcwd at K, CLOSED at the driver's instance.  NEW.
    [fstatK_RTBAP] and [getcwdK_RTBAP] are the two K specs (rta_fstat_specJK, rta_getcwd_specJK) at the runtime
    signature RTBA, the relation MRSp, the AX environment with the instance's slot / flag / client-static pieces, the
    file callees' stack bound and the zero cost.  Each is the generic AX lemma with every premise discharged here:
    the J contract of the callee at the instance, the runtime facts, the slot facts, the errno fact of the client
    statics, the stack bound and the cost bound.  Neither theorem has a hypothesis. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5AB.RT_B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5AB.RTB_flag.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMSpec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2.RtPairA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtPairSim.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.JInstSP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.RtbArA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.RtbaSlotsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.RtbaLawsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.RtcGlueA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.RtStkA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.CstaticNeA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.RtM2FileDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtM2FileDefsJK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtEnvAX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtEnvAXLawsJK2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.DrvJRtbaP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.DrvJRtbaSP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtGetcwdAXJK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtFstatAXJK.
Import ListNotations.
Open Scope Z_scope.

Section FileKRtba.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.AsanRes}
  {LAY : layoutA}.
Local Notation RTBA := (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtbArA.RTBA CE__ AR__
  LAY).
Local Notation St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Prog.PState.
Local Notation gaddr := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr.
Local Notation gptr := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr.
Local Notation nstep := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtPairA.nstep_ok.
Local Notation nexitN := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Nodes.nexit.
Local Notation mnode := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtPairSim.mem_node.
Local Notation MRSp := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.JInstSP.MRSp.
Local Notation slot5 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AB.RT_B.slot5_B.
Local Notation flag5 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AB.RTB_flag.flag5_B.
Local Notation allowB := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtbaSlotsA.allowBA.
Local Notation cstat :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.CstaticNeA.client_static_ne.
Local Notation fcstk := (fun _ :
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtM2FileDefs.rt_fcallee =>
                           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtStkA.fcstkA).
Local Notation envK := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtEnvAX.envAX (St := St)
  gaddr (rts RTBA) (ART RTBA)
                          (rt_live RTBA) (rt_frames RTBA) (rt_sp0 RTBA) (rt_ceil RTBA) slot5 cstat flag5 allowB).
Local Notation glkK := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtEnvAXLawsJK2.glk2 (St
  := St) RTBA gaddr (ART RTBA)
                          (rt_live RTBA) (rt_frames RTBA) (rt_sp0 RTBA) (rt_ceil RTBA) slot5 cstat flag5 allowB).
Local Notation frameK := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtEnvAX.frameAX (St :=
  St)).
Local Notation clientK := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtEnvAX.clientAX (St
  := St)).
Local Notation ffrK := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtEnvAX.ffrAX (St :=
  St)).
Local Notation ffheldK := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtEnvAX.ffheldAX (St
  := St) (rts RTBA) (ART RTBA)
                             (rt_frames RTBA) flag5).

(* the runtime, slot and client-static facts of the instance, the stack bound and the cost bound *)
Local Ltac inst_facts :=
  first [ exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtbaSlotsA.AF_RTBA
        | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcGlueA.K5_RTBA
        | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcGlueA.KSH_RTBA
        | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtbaSlotsA.ART_flag_place_RTBA
        | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtbaLawsA.ART_live_ff_apart_RTBA
        | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcGlueA.ART_fr_det_RTBA
        | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.CstaticNeA.ERRNS_ne
        | (cbv [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtStkA.fcstkA RT_STACK]; lia)
        | (cbv [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtStkA.fcstkA RT_STACK]; cbv; lia)
        | (intros; lia) ].

Theorem fstatK_RTBAP :
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM2FileDefsJK.rta_fstat_specJK nstep nexitN
    mnode MRSp RTBA
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.reffA gaddr envK frameK clientK fcstk
      glkK
    (fun (_ : list (gptr * Z)) (_ _ : Z) => 0) ffrK ffheldK.
Proof.
  eapply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtFstatAXJK.rta_fstat_AXJK nstep nexitN
    mnode MRSp RTBA slot5 cstat
            flag5 allowB fcstk (fun (_ : list (gptr * Z)) (_ _ : Z) => 0)
            (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.DrvJRtbaSP.FSTATJ_RTBAP CE__ AR__
              LAY)); inst_facts.
Qed.

Theorem getcwdK_RTBAP :
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM2FileDefsJK.rta_getcwd_specJK nstep nexitN
    mnode MRSp RTBA
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.reffA gaddr envK frameK clientK fcstk
      glkK
    (fun (_ : list (gptr * Z)) (_ : Z) => 0) ffrK ffheldK
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.D_defs.ERRNO_A.
Proof.
  eapply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtGetcwdAXJK.rta_getcwd_AXJK nstep
    nexitN mnode MRSp RTBA slot5 cstat
            flag5 allowB fcstk (fun (_ : list (gptr * Z)) (_ : Z) => 0)
            (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.DrvJRtbaP.GETCWDJ_RTBAP CE__ AR__
              LAY)); inst_facts.
Qed.

End FileKRtba.
