(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* B twin (      ,           ;           s2 /        s2c):        's                  with       's                     over                      , md5                                  *)
(** * ZL2W.RtStreamDoneKB —                   (          s2: SDONEK, the harness K instance at RTBA; g-residue
             s3: the stream reps as Variables with their keep laws as hypotheses).  NEW.
    [rta_stream_done_KA]: RtM2MemDefsJKB.rta_stream_done_specJK (RtM2MemJK's SDONEK) at the AX instance over
    RT := RTBA, the instance of ZL2W/RtRunEndKA (envAX at (slot5_B, rt_cstatic, flag5_B, allowBA), frameAX /
    clientAX / ffrAX / ffheldAX, glk2, hstk := RtStkA.hstkA, rcore := rcore_cA at RtM0DRepB.dsrA and an abstract
    inflate rep isr).  It is g-residue's RtM2RunJKB.rta_stream_done_cJK (        ) with its Section discharged:
    the laws by ZL2W/RtLawsRtbaXB (JMEVT_X, LAWS_X, LSE_X, LSP_X, CLAWS_X, JLAWS_X, GLK_MONO_X), MON := RtLawsRtbaB.MON_RTBA,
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RT_B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RTB_rec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RTB_flag.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMSpec Asan.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB Asan.ZL2W.RtKitA
  AsanUbsan.ZL2W.RtM2ShB AsanUbsan.ZL2W.RtM2FsB AsanUbsan.ZL2W.RtEnvB0 AsanUbsan.ZL2W.RtEnvB5 AsanUbsan.ZL2W.RtEnvBX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtEnvBXLawsJK2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.RtbArA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5E.RtbaSlotsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2W.RtM2Defs Core.ZL2W.RtM2MemDefs
  Core.ZL2W.RtM2Run Core.ZL2W.RtM2ZDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtM2CoreB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtM2MemDefsJKB
  AsanUbsan.ZL2W.RtM2RunJKB AsanUbsan.ZL2W.RtLawsRtbaB AsanUbsan.ZL2W.RtLawsRtbaXB AsanUbsan.ZL2W.RtM0DRepB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5BR.A.ZG_dioG. (* [B14]
  DEV d1: the slia pin below names W5BR.A.ZG_dioG, which nothing here loaded (b16 red) *)
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BR.A.ZG_dioG.slia_W5AR_A_ZG_dioG. (* slia pin (
  applier): winner W5AR/A/ZG_dioG.v *)
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageB.rtb_psegs.

Section StreamDoneKA.
Context {CE__ : Ceiling} {AR__ : RtMSpecA.AsanRes} {LAY : layoutA}.
Local Notation RTBA := (@RtbArA.RTBA CE__ AR__ LAY).
Local Notation St := ubsan_halts.Spec.Prog.PState.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> Asan.AS.AsanAcct.same_but_materialized mo mo' -> MR mm mo'.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Local Notation zA := (RtMSpecA.rzc_specA cu u2win).
Variable rt_cstatic : Z -> Prop.
(** the deflate stream rep is RtDendAXJK's (RtM0DRepB.dsrA); its keep law is             's open point (a) *)
Hypothesis DSR_K : forall (ds : RtMProg.zDS zA) (m m' : mem) S, RtM0DRepB.dsrA Core.ZL2.RtMSpec.gptr
  Core.ZL2.RtMSpec.gaddr ds m S ->
  keeps psegs ((S + 48, S + 112) :: fp_of Core.ZL2.RtMSpec.gaddr (RtM0DRepB.dsownA Core.ZL2.RtMSpec.gptr ds)) m m' ->
    RtM0DRepB.dsrA Core.ZL2.RtMSpec.gptr Core.ZL2.RtMSpec.gaddr ds m' S.
(** the inflate stream rep, abstract (g-residue's text 2), and its keep law *)
Variable isr : RtMProg.zIS zA -> mem -> Z -> Prop.
Variable isown : RtMProg.zIS zA -> list (Core.ZL2.RtMSpec.gptr * Z).
Hypothesis ISR_K : forall (is : RtMProg.zIS zA) (m m' : mem) S, isr is m S ->
  keeps psegs ((S + 48, S + 112) :: fp_of Core.ZL2.RtMSpec.gaddr (isown is)) m m' -> isr is m' S.
(** the cost table's stream_done cost *)
Variable cost_sd : list (Core.ZL2.RtMSpec.gptr * Z) -> mrun zA -> Z -> Z -> Z -> Z.
Hypothesis COST_NN : forall Ob r R PL total, 0 <= cost_sd Ob r R PL total.
(**        B: the harness callee stack, the B export spec's (A: W5D.RtStkA.hstkA), and stream_done's 16 bytes *)
Variable hstkB : rt_hcallee -> Z.
Hypothesis HSD_B : 16 <= hstkB HStreamDone.

Local Notation envR := (envAX (St := St) Core.ZL2.RtMSpec.gaddr (rts RTBA) (ART RTBA) (rt_live RTBA) (rt_frames RTBA)
  (rt_sp0 RTBA)
                         (rt_ceil RTBA) slot5_B rt_cstatic flag5_B W5E.RtbaSlotsA.allowBA).
Local Notation frameR := (frameAX (St := St)).
Local Notation clientR := (clientAX (St := St)).
Local Notation ffrR := (ffrAX (St := St)).
Local Notation ffheldR := (ffheldAX (St := St) (rts RTBA) (ART RTBA) (rt_frames RTBA) flag5_B).
Local Notation glkR := (RtEnvBXLawsJK2.glk2 (St := St) RTBA Core.ZL2.RtMSpec.gaddr (ART RTBA) (rt_live RTBA) (rt_frames
  RTBA) (rt_sp0 RTBA)
                         (rt_ceil RTBA) slot5_B rt_cstatic flag5_B W5E.RtbaSlotsA.allowBA).
Local Notation rcoreR := (RtM2CoreB.rcore_cA zA Core.ZL2.RtMSpec.gaddr (RtM0DRepB.dsrA Core.ZL2.RtMSpec.gptr
  Core.ZL2.RtMSpec.gaddr) isr).
Local Notation rownR := (rown_c zA (RtM0DRepB.dsownA Core.ZL2.RtMSpec.gptr) isown).

(** ** SDONEK *)
Theorem rta_stream_done_KA : RtM2MemDefsJKB.rta_stream_done_specJK step nexit silent MR RTBA RtMSpecA.reffA zA
  Core.ZL2.RtMSpec.gaddr envR
  frameR clientR hstkB rcoreR rownR glkR cost_sd ffrR ffheldR.
Proof.
  eapply RtM2RunJKB.rta_stream_done_cJK.
  all: first
    [ exact (RtLawsRtbaXB.JMEVT_X _ _ _ _ MR_mat)| exact (RtLawsRtbaXB.LAWS_X rt_cstatic)| exact RtLawsRtbaB.MON_RTBA|
      exact DSR_K| exact ISR_K
    | exact (RtLawsRtbaXB.LSE_X rt_cstatic)| exact (RtLawsRtbaXB.LSP_X rt_cstatic)| exact HSD_B| exact
      (RtLawsRtbaXB.CLAWS_X rt_cstatic)
    | exact (RtLawsRtbaXB.JLAWS_X rt_cstatic)| exact (RtLawsRtbaXB.GLK_MONO_X rt_cstatic)| exact COST_NN ].
Qed.
End StreamDoneKA.
