(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtBridgeC2B — compress2's J statement carried RTCA -> RTBA at the B (RT-both) instance (            ,
                ;           s3, the B compress2 / deflate bridge).  NEW.
           's ZL2W/RtBridgeCA.compress2_J_CA_BA (l.150-181) with the B names (W5D -> W5E, W5A.A -> W5B.A) at the B
    statement ZL2W/RtC2JSB.compress2_JStmt (            's           , the form B's text 3 takes as HC2J).  It uses
    mmap-port's ZL2W/RtBridgeCB (       ) for JM_CA_BA and after_CA_BA, so the bridge kit has one editor; this text adds
    only the compress2 statement (as mmap-port asked of the inflate bridge,        s4).
    The witness (mmap-port       ): W5E's RTBA frames are class 5 only, so compress2's __asan_stack_malloc_2 cannot be
    proved at RTBA; it runs at W5E's RTCA, whose post keeps rt_frames, so the after state is an RTBA state again. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.W5B.SliaPin.S_P_Z_dkit.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB AsanUbsan.ZL2W.RtC2JSB
  AsanUbsan.ZL2W.RtBridgeCB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5E.RtbArA AsanUbsan.W5E.RtcArA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.Zc_iface.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.W5B.SliaPin.S_P_Z_dkit.slia_P_Z_dkit. (* slia pin (
  applier): winner P/Z_dkit.v *)
Import ListNotations.
Local Open Scope Z_scope.

Section BridgeC2B.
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

(** compress2's J statement, RTCA -> RTBA (its pre: zlen_cell / zhc_env; its post: c2J_post) *)
Theorem compress2_J_CA_BA : forall cu u2win,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtC2JSB.compress2_JStmt step nexit silent MR
    RTCA cu u2win ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtC2JSB.compress2_JStmt step nexit silent MR
    RTBA cu u2win.
Proof.
  intros cu u2win H. unfold
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtC2JSB.compress2_JStmt in *.
  intros Σ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m C cl PL
    NI n lv src oldc lo s E0 E1 E2 E3 E4 ET BC LC PC LIVC SHC ZPL BN FN LN PN INN SEP NB CLB LVB ENV LIB LV CR.
  pose proof ENV as (HA & HMI & HSTK & HL1 & HL2 & HT & HM16 & HSP0 & HLEN & HCEIL).
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.RtcArA.ART_BA_frames Σ m HA) as EF.
  assert (ENV' : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.Zc_iface.zhc_env RTCA Σ m sp
    lo
                   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtC2JSB.ZC2J_STACK).
  { split; [exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.RtcArA.ART_BA_CA Σ m HA)|].
    split; [exact HMI|]. split; [exact HSTK|]. split; [exact HL1|]. split; [exact HL2|]. split; [exact HT|].
    split; [exact HM16|]. split; [exact HSP0|]. split; [rewrite EF; exact HLEN| exact HCEIL]. }
  assert (ZPL' : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.Zc_iface.zlen_cell RTCA Σ m PL
    cl).
  { destruct ZPL as (Z1 & Z2 & Z3 & Z4). split; [exact Z1|]. split; [exact Z2|]. split; [exact Z3|].
    rewrite EF. exact Z4. }
  pose proof (H Σ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m C
                cl PL NI n lv src oldc lo s E0 E1 E2 E3 E4 ET BC LC PC LIVC SHC ZPL' BN FN LN PN INN SEP NB CLB LVB
                ENV' LIB LV CR) as HJ.
  apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtBridgeCB.JM_CA_BA step nexit silent
    MR) in HJ.
  eapply (JM_mono step nexit silent MR RTBA); [exact HJ|].
  intros r s' Σ' ms' HP.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtC2JSB.c2J_post in HP |- *.
  destruct HP as ((m' & RET & (HA' & MI' & STK') & PRES & HR) & ELV & EFR & ESP & EVS & ECR & EPS).
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtBridgeCB.after_CA_BA Σ Σ' m m' HA
    HLEN HA' EFR) as (HB' & EFB).
  split.
  - exists m'. split; [exact RET|]. split; [exact (conj HB' (conj MI' STK'))|].
    split; [rewrite <- EF; exact PRES| exact HR].
  - split; [exact ELV|]. split; [exact EFB|]. split; [exact ESP|]. split; [exact EVS|].
    split; [exact ECR| exact EPS].
Qed.
End BridgeC2B.
