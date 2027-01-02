(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtBridgeCIB — inflate's J statement carried RTCA -> RTBA at the B (RT-both) instance (       ,           ;
                s3: the B twin of        's inflate J bridge; witness note-0072).  NEW.
    The witness at B: B's INFLATEK (            's RtInflBXJK) takes INFJ : RtInflJSB.inflate_JMstmtA, whose J proof
    needs SM0 : stack_malloc_contractVF RT 0; its post pushes a class-0 frame, which no state of W5E's RTBA holds
    (W5BB/RT_B frames_B: class-5 slots only; ART_B pins the A frames to []), so the proof runs at W5E's RTCA.
    [inflate_J_CA_BA]:        's RtBridgeCA.inflate_J_CA_BA (ovl-bra2,       ) word for word with the B names
    (W5D -> W5E, W5A.A -> W5B.A, RtInflJS -> RtInflJSB; RtInflJSB = live's RtInflJS up to those names and the call's
    site address), over mmap-port's RtBridgeCB for the shared pieces (JM_CA_BA, after_CA_BA_gen), not a second copy. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Exec ubsan_halts.Lib.Step
  ubsan_halts.Lib.Arr ubsan_halts.Lib.FP ubsan_halts.Lib.Frame ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.ImplJAProofs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB AsanUbsan.ZL2W.RtInflJSB
  AsanUbsan.ZL2W.RtBridgeCB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5E.RtbArA AsanUbsan.W5E.RtcArA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.Zlib_iface.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BR.A.ZG_dioG.slia_W5BR_A_ZG_dioG. (* slia pin (
  applier): winner W5BR/A/ZG_dioG.v *)
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Section BridgeInflB.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.AsanRes}
  {LAY : layoutA}.
Local Notation RTBA := (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.RtbArA.RTBA CE__ AR__
  LAY).
Local Notation RTCA := (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.RtcArA.RTCA CE__ AR__
  LAY).
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.

Theorem inflate_J_CA_BA : forall cu u2win isr isown icost ichg,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtInflJSB.inflate_JMstmtA step nexit silent MR
    RTCA cu u2win isr isown icost ichg ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtInflJSB.inflate_JMstmtA step nexit silent MR
    RTBA cu u2win isr isown icost ichg.
Proof.
  intros cu u2win isr isown icost ichg H. unfold
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtInflJSB.inflate_JMstmtA in *.
  intros fl Σ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m S P Q
    room base i inp p1 p2 lo s HFL E0 E1 ET FC0 PUB ISR PERM SOK ENV UW BIN FIN PIN WRQ PQ QIN SEP LIN LRM LV CR.
  pose proof ENV as (HA & HMI & HSTK & HL1 & HL2 & HT & HM16 & HSP0 & HLEN & HCEIL).
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.RtcArA.ART_BA_frames Σ m HA) as EF.
  assert (ENV' : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.Zlib_iface.za_env RTCA Σ m sp
    lo).
  { split; [exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.RtcArA.ART_BA_CA Σ m HA)|].
    split; [exact HMI|]. split; [exact HSTK|]. split; [exact HL1|]. split; [exact HL2|]. split; [exact HT|].
    split; [exact HM16|]. split; [exact HSP0|]. split; [rewrite EF; exact HLEN| exact HCEIL]. }
  assert (SOK' : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.Zlib_iface.strm_ok RTCA Σ m
    S).
  { destruct SOK as (S1 & S2 & S3). split; [exact S1|]. split; [rewrite EF; exact S2| exact S3]. }
  pose proof (H fl Σ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                S P Q room base i inp p1 p2 lo s HFL E0 E1 ET FC0 PUB ISR PERM SOK' ENV' UW BIN FIN PIN WRQ PQ QIN SEP
                LIN LRM LV CR) as HJ.
  apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtBridgeCB.JM_CA_BA step nexit silent
    MR) in HJ.
  eapply (JM_mono step nexit silent MR RTBA); [exact HJ|].
  intros [[[rc i1] used] outb] s' Σ' ms' HP.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtInflJSB.inflJ_post in HP |- *.
  destruct HP as ((m' & RET & (HA' & MI' & WM' & STK') & PRES & HR) & FOB & PRL & EFR & ESP & EVS & HREST).
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtBridgeCB.after_CA_BA_gen Σ Σ' m m'
    HA HA' EFR) as (HB' & EFB).
  split.
  - exists m'. split; [exact RET|]. split; [exact (conj HB' (conj MI' (conj WM' STK')))|].
    split; [rewrite <- EF; exact PRES| exact HR].
  - split; [exact FOB|]. split; [exact PRL|]. split; [exact EFB|]. split; [exact ESP|]. split; [exact EVS| exact HREST].
Qed.
End BridgeInflB.
