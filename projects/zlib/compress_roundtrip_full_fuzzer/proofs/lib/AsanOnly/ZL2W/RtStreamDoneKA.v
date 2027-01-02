(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtStreamDoneKA —                   (          s2: SDONEK, the harness K instance at RTBA; g-residue
             s3: the stream reps as Variables with their keep laws as hypotheses).  NEW.
    [rta_stream_done_KA]: RtM2MemDefsJK.rta_stream_done_specJK (RtM2MemJK's SDONEK) at the AX instance over
    RT := RTBA, the instance of ZL2W/RtRunEndKA (envAX at (slot5_B, rt_cstatic, flag5_B, allowBA), frameAX /
    clientAX / ffrAX / ffheldAX, glk2, hstk := RtStkA.hstkA, rcore := rcore_cA at RtM0DRepA.dsrA and an abstract
    inflate rep isr).  It is g-residue's RtM2RunJK.rta_stream_done_cJK (        ) with its Section discharged:
    the laws by ZL2W/RtLawsRtbaX (JMEVT_X, LAWS_X, LSE_X, LSP_X, CLAWS_X, JLAWS_X, GLK_MONO_X), MON := RtLawsRtba.MON_RTBA,
    HSD := RtStkA.HSD_A.  stream_done makes no call.
    NAMED hypotheses (none assumed in a shipped closure):
    - MR_mat (JMEVT's; JInstS.MRS_mat at A5InstA's instance);
    - DSR_K at dsrA:             's open point (a) (          s4a);
    - isr / isown and ISR_K: g-residue's text 2;
    - cost_sd / COST_NN: the cost table's (any non-negative cost; 0 fits, as there is no callee). *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.MState
  ubsan_halts.Lib.Mem ubsan_halts.Lib.Frame ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Exec Asan.Lib.ImageA Asan.Lib.RzCPS ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AB.RT_B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AB.RTB_rec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AB.RTB_flag.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMSpec Asan.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.ZL2W.RtImageA Asan.ZL2W.RtKitA
  AsanOnly.ZL2W.RtM2ShA AsanOnly.ZL2W.RtM2FsA AsanOnly.ZL2W.RtEnvA0 AsanOnly.ZL2W.RtEnvA5 AsanOnly.ZL2W.RtEnvAX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtEnvAXLawsJK2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.RtbArA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.RtbaSlotsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2W.RtM2Defs Core.ZL2W.RtM2MemDefs
  Core.ZL2W.RtM2Run Core.ZL2W.RtM2ZDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtM2CoreA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtM2MemDefsJK
  AsanOnly.ZL2W.RtM2RunJK AsanOnly.ZL2W.RtLawsRtba AsanOnly.ZL2W.RtLawsRtbaX AsanOnly.ZL2W.RtM0DRepA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.RtStkA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.AS.AsanAcct.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AR.A.ZG_dioG.slia_W5AR_A_ZG_dioG. (* slia pin (
  applier): winner W5AR/A/ZG_dioG.v *)
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageA.rta_psegs.

Section StreamDoneKA.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.AsanRes}
  {LAY : layoutA}.
Local Notation RTBA := (@RtbArA.RTBA CE__ AR__ LAY).
Local Notation St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Prog.PState.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Hypothesis MR_mat : forall mm mo mo', MR mm mo ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.AS.AsanAcct.same_but_materialized mo mo' -> MR mm mo'.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Local Notation zA := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.rzc_specA cu u2win).
Variable rt_cstatic : Z -> Prop.
(** the deflate stream rep is RtDendAXJK's (RtM0DRepA.dsrA); its keep law is             's open point (a) *)
Hypothesis DSR_K : forall (ds : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMProg.zDS zA) (m m'
  : mem) S, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM0DRepA.dsrA
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr ds m S ->
  keeps psegs ((S + 48, S + 112) :: fp_of
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM0DRepA.dsownA
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr ds)) m m' ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM0DRepA.dsrA
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr ds m' S.
(** the inflate stream rep, abstract (g-residue's text 2), and its keep law *)
Variable isr : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMProg.zIS zA -> mem -> Z -> Prop.
Variable isown : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMProg.zIS zA -> list
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr * Z).
Hypothesis ISR_K : forall (is : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMProg.zIS zA) (m m'
  : mem) S, isr is m S ->
  keeps psegs ((S + 48, S + 112) :: fp_of
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr (isown is)) m m' -> isr is m' S.
(** the cost table's stream_done cost *)
Variable cost_sd : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr * Z) -> mrun zA
  -> Z -> Z -> Z -> Z.
Hypothesis COST_NN : forall Ob r R PL total, 0 <= cost_sd Ob r R PL total.

Local Notation envR := (envAX (St := St) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr
  (rts RTBA) (ART RTBA) (rt_live RTBA) (rt_frames RTBA) (rt_sp0 RTBA)
                         (rt_ceil RTBA) slot5_B rt_cstatic flag5_B
                           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtbaSlotsA.allowBA).
Local Notation frameR := (frameAX (St := St)).
Local Notation clientR := (clientAX (St := St)).
Local Notation ffrR := (ffrAX (St := St)).
Local Notation ffheldR := (ffheldAX (St := St) (rts RTBA) (ART RTBA) (rt_frames RTBA) flag5_B).
Local Notation glkR := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtEnvAXLawsJK2.glk2 (St
  := St) RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr (ART RTBA) (rt_live RTBA)
  (rt_frames RTBA) (rt_sp0 RTBA)
                         (rt_ceil RTBA) slot5_B rt_cstatic flag5_B
                           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtbaSlotsA.allowBA).
Local Notation rcoreR := (RtM2CoreA.rcore_cA zA
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM0DRepA.dsrA
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr) isr).
Local Notation rownR := (rown_c zA
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM0DRepA.dsownA
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr) isown).

(** ** SDONEK *)
Theorem rta_stream_done_KA : RtM2MemDefsJK.rta_stream_done_specJK step nexit silent MR RTBA
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.reffA zA
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr envR
  frameR clientR OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtStkA.hstkA rcoreR rownR glkR
    cost_sd ffrR ffheldR.
Proof using CE__ AR__ LAY step nexit silent MR MR_mat cu u2win rt_cstatic DSR_K isr isown ISR_K cost_sd COST_NN.
  eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM2RunJK.rta_stream_done_cJK.
  all: first
    [ exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX.JMEVT_X _ _ _ _ MR_mat)|
      exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX.LAWS_X rt_cstatic)|
      exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtba.MON_RTBA| exact DSR_K|
      exact ISR_K
    | exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX.LSE_X rt_cstatic)| exact
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX.LSP_X rt_cstatic)| exact
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtStkA.HSD_A| exact
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX.CLAWS_X rt_cstatic)
    | exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX.JLAWS_X rt_cstatic)|
      exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX.GLK_MONO_X rt_cstatic)|
      exact COST_NN ].
Qed.
End StreamDoneKA.
