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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import MState Mem Frame Cells Step Arr Exec ImageA RzCPS Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Gz.GzDefs plain_halts.Gz.GzRel plain_halts.Gz.GzContracts plain_halts.Gz.GzEnvLaws.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_state.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RT_B.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_rec.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_flag.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import RtImageA RtKitA RtM2ShA RtM2FsA RtEnvA0 RtEnvA5 RtEnvAX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtEnvAXLawsJK2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbArA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop plain_halts.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import RtM2Defs RtM2MemDefs RtM2Run RtM2ZDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtM2CoreA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtM2MemDefsJK RtM2RunJK RtLawsRtba RtLawsRtbaX RtM0DRepA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtStkA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.AsanAcct.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_dioG.slia_W5AR_A_ZG_dioG. (* slia pin (        applier): winner W5AR/A/ZG_dioG.v *)
Import ListNotations.
Local Open Scope Z_scope.

(* kitfix4 alias stage: Module RMS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec expanded *)
(* kitfix4 alias stage: Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA expanded *)
(* kitfix4 alias stage: Module RMP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMProg expanded *)
(* kitfix4 alias stage: Module PRG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog expanded *)
(* kitfix4 alias stage: Module J := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLawsJK2 expanded *)
(* kitfix4 alias stage: Module RSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA expanded *)
(* kitfix4 alias stage: Module LR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtLawsRtba expanded *)
(* kitfix4 alias stage: Module LX := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtLawsRtbaX expanded *)
(* kitfix4 alias stage: Module RDA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepA expanded *)
(* kitfix4 alias stage: Module RS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM2RunJK expanded *)
(* kitfix4 alias stage: Module STK := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtStkA expanded *)
(* kitfix4 alias stage: Module AAc := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.AsanAcct expanded *)
Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageA.rta_psegs.

Section StreamDoneKA.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.AsanRes} {LAY : layoutA}.
Local Notation RTBA := (@RtbArA.RTBA CE__ AR__ LAY).
Local Notation St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.AsanAcct.same_but_materialized mo mo' -> MR mm mo'.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Local Notation zA := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.rzc_specA cu u2win).
Variable rt_cstatic : Z -> Prop.
(** the deflate stream rep is RtDendAXJK's (RtM0DRepA.dsrA); its keep law is             's open point (a) *)
Hypothesis DSR_K : forall (ds : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtMProg.zDS zA) (m m' : mem) S, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepA.dsrA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr ds m S ->
  keeps psegs ((S + 48, S + 112) :: fp_of OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepA.dsownA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr ds)) m m' -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepA.dsrA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr ds m' S.
(** the inflate stream rep, abstract (g-residue's text 2), and its keep law *)
Variable isr : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtMProg.zIS zA -> mem -> Z -> Prop.
Variable isown : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtMProg.zIS zA -> list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr * Z).
Hypothesis ISR_K : forall (is : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtMProg.zIS zA) (m m' : mem) S, isr is m S ->
  keeps psegs ((S + 48, S + 112) :: fp_of OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (isown is)) m m' -> isr is m' S.
(** the cost table's stream_done cost *)
Variable cost_sd : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr * Z) -> mrun zA -> Z -> Z -> Z -> Z.
Hypothesis COST_NN : forall Ob r R PL total, 0 <= cost_sd Ob r R PL total.

Local Notation envR := (envAX (St := St) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (rts RTBA) (ART RTBA) (rt_live RTBA) (rt_frames RTBA) (rt_sp0 RTBA)
                         (rt_ceil RTBA) slot5_B rt_cstatic flag5_B OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA.allowBA).
Local Notation frameR := (frameAX (St := St)).
Local Notation clientR := (clientAX (St := St)).
Local Notation ffrR := (ffrAX (St := St)).
Local Notation ffheldR := (ffheldAX (St := St) (rts RTBA) (ART RTBA) (rt_frames RTBA) flag5_B).
Local Notation glkR := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLawsJK2.glk2 (St := St) RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (ART RTBA) (rt_live RTBA) (rt_frames RTBA) (rt_sp0 RTBA)
                         (rt_ceil RTBA) slot5_B rt_cstatic flag5_B OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA.allowBA).
Local Notation rcoreR := (RtM2CoreA.rcore_cA zA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepA.dsrA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr) isr).
Local Notation rownR := (rown_c zA (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepA.dsownA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr) isown).

(** ** SDONEK *)
Theorem rta_stream_done_KA : RtM2MemDefsJK.rta_stream_done_specJK step nexit silent MR RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.reffA zA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr envR
  frameR clientR OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtStkA.hstkA rcoreR rownR glkR cost_sd ffrR ffheldR.
Proof using CE__ AR__ LAY step nexit silent MR MR_mat cu u2win rt_cstatic DSR_K isr isown ISR_K cost_sd COST_NN.
  eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM2RunJK.rta_stream_done_cJK.
  all: first
    [ exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtLawsRtbaX.JMEVT_X _ _ _ _ MR_mat)| exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtLawsRtbaX.LAWS_X rt_cstatic)| exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtLawsRtba.MON_RTBA| exact DSR_K| exact ISR_K
    | exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtLawsRtbaX.LSE_X rt_cstatic)| exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtLawsRtbaX.LSP_X rt_cstatic)| exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtStkA.HSD_A| exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtLawsRtbaX.CLAWS_X rt_cstatic)
    | exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtLawsRtbaX.JLAWS_X rt_cstatic)| exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtLawsRtbaX.GLK_MONO_X rt_cstatic)| exact COST_NN ].
Qed.
End StreamDoneKA.
