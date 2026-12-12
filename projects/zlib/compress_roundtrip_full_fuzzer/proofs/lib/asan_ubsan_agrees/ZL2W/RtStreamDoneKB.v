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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import MState Mem Frame Cells Step Arr Exec ImageA RzCPS Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Gz.GzDefs asan_ubsan_agrees.Gz.GzRel asan_ubsan_agrees.Gz.GzContracts asan_ubsan_agrees.Gz.GzEnvLaws.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_state.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RT_B.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RTB_rec.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RTB_flag.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtImageB RtKitB RtM2ShB RtM2FsB RtEnvB0 RtEnvB5 RtEnvBX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtEnvBXLawsJK2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbArA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaSlotsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop plain_halts.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtM2Defs RtM2MemDefs RtM2Run RtM2ZDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtM2CoreB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtM2MemDefsJKB RtM2RunJKB RtLawsRtbaB RtLawsRtbaXB RtM0DRepB.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanAcct.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dioG. (* [B14]                         DEV d1: the slia pin below names W5BR.A.ZG_dioG, which nothing here loaded (b16 red) *)
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dioG.slia_W5AR_A_ZG_dioG. (* slia pin (        applier): winner W5AR/A/ZG_dioG.v *)
Import ListNotations.
Local Open Scope Z_scope.

Module RMS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.
Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Module RMP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtMProg.
Module PRG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Prog.
Module J := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtEnvBXLawsJK2.
Module RSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaSlotsA.
Module LR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLawsRtbaB.
Module LX := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLawsRtbaXB.
Module RDA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepB.
Module RS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2RunJKB.
Module AAc := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanAcct.
Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageB.rtb_psegs.

Section StreamDoneKA.
Context {CE__ : Ceiling} {AR__ : RMSA.AsanRes} {LAY : layoutA}.
Local Notation RTBA := (@RtbArA.RTBA CE__ AR__ LAY).
Local Notation St := PRG.PState.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> AAc.same_but_materialized mo mo' -> MR mm mo'.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Local Notation zA := (RMSA.rzc_specA cu u2win).
Variable rt_cstatic : Z -> Prop.
(** the deflate stream rep is RtDendAXJK's (RtM0DRepB.dsrA); its keep law is             's open point (a) *)
Hypothesis DSR_K : forall (ds : RMP.zDS zA) (m m' : mem) S, RDA.dsrA RMS.gptr RMS.gaddr ds m S ->
  keeps psegs ((S + 48, S + 112) :: fp_of RMS.gaddr (RDA.dsownA RMS.gptr ds)) m m' -> RDA.dsrA RMS.gptr RMS.gaddr ds m' S.
(** the inflate stream rep, abstract (g-residue's text 2), and its keep law *)
Variable isr : RMP.zIS zA -> mem -> Z -> Prop.
Variable isown : RMP.zIS zA -> list (RMS.gptr * Z).
Hypothesis ISR_K : forall (is : RMP.zIS zA) (m m' : mem) S, isr is m S ->
  keeps psegs ((S + 48, S + 112) :: fp_of RMS.gaddr (isown is)) m m' -> isr is m' S.
(** the cost table's stream_done cost *)
Variable cost_sd : list (RMS.gptr * Z) -> mrun zA -> Z -> Z -> Z -> Z.
Hypothesis COST_NN : forall Ob r R PL total, 0 <= cost_sd Ob r R PL total.
(**        B: the harness callee stack, the B export spec's (A: W5D.RtStkA.hstkA), and stream_done's 16 bytes *)
Variable hstkB : rt_hcallee -> Z.
Hypothesis HSD_B : 16 <= hstkB HStreamDone.

Local Notation envR := (envAX (St := St) RMS.gaddr (rts RTBA) (ART RTBA) (rt_live RTBA) (rt_frames RTBA) (rt_sp0 RTBA)
                         (rt_ceil RTBA) slot5_B rt_cstatic flag5_B RSA.allowBA).
Local Notation frameR := (frameAX (St := St)).
Local Notation clientR := (clientAX (St := St)).
Local Notation ffrR := (ffrAX (St := St)).
Local Notation ffheldR := (ffheldAX (St := St) (rts RTBA) (ART RTBA) (rt_frames RTBA) flag5_B).
Local Notation glkR := (J.glk2 (St := St) RTBA RMS.gaddr (ART RTBA) (rt_live RTBA) (rt_frames RTBA) (rt_sp0 RTBA)
                         (rt_ceil RTBA) slot5_B rt_cstatic flag5_B RSA.allowBA).
Local Notation rcoreR := (RtM2CoreB.rcore_cA zA RMS.gaddr (RDA.dsrA RMS.gptr RMS.gaddr) isr).
Local Notation rownR := (rown_c zA (RDA.dsownA RMS.gptr) isown).

(** ** SDONEK *)
Theorem rta_stream_done_KA : RtM2MemDefsJKB.rta_stream_done_specJK step nexit silent MR RTBA RMSA.reffA zA RMS.gaddr envR
  frameR clientR hstkB rcoreR rownR glkR cost_sd ffrR ffheldR.
Proof.
  eapply RS.rta_stream_done_cJK.
  all: first
    [ exact (LX.JMEVT_X _ _ _ _ MR_mat)| exact (LX.LAWS_X rt_cstatic)| exact LR.MON_RTBA| exact DSR_K| exact ISR_K
    | exact (LX.LSE_X rt_cstatic)| exact (LX.LSP_X rt_cstatic)| exact HSD_B| exact (LX.CLAWS_X rt_cstatic)
    | exact (LX.JLAWS_X rt_cstatic)| exact (LX.GLK_MONO_X rt_cstatic)| exact COST_NN ].
Qed.
End StreamDoneKA.
