(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): W5E/RtcSmA.v from live W5D/RtcSmA.v, md5                                  *)
(** * W5E.RtcSmA — unit-d            (                  RTC;            RC_CA's contracts need the drv frame line).
    NEW.  The V-class stack_malloc contracts (k = 0, 1, 2) at       's RTCA (W5D/RtcArA: RTC with the A5 instance's
    link, ART_CA := ART_C /\ lay_link /\ drv_consts).  W5AB/RTC_smV proves them at any RTC extension RTX XI whose
    extra invariant XI survives a fake-frame push; here XI := lay_link /\ drv_consts:
    - lay_link: the push keeps the layout (RtbArA.lay_link_lay);
    - drv_consts, the frame line: the push writes only sm_W (class k's hint, one flag byte, one frame, its shadow, the
      routine's stack), which misses the driver's footprint (DrvKeepA.in_drv_fp: three GOT / variable cells below
      SEGTOP_A and two strings' shadow just above SHB; DrvKeepA.drv_fp_range), so DrvKeepA.drv_munch keeps it. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.MState
  ubsan_halts.Lib.Mem ubsan_halts.Lib.Frame ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Exec Asan.Lib.ImageA Asan.Lib.RzCPS ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_fs_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_fs_ok.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_m2s.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RT_B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RTC_rec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RTC_smV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.RtbArA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.DrvKeepA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.RtcArA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
Import ListNotations.
Open Scope Z_scope.
Local Notation asegs := RtImageB.rtb_psegs.
Local Notation mem := (word -> option byte).

Section RTCAsm.
Context {CE__ : Ceiling} {AR__ : RtMSpecA.AsanRes}.
Context {LAY : layoutA}.

(** RTCA's invariant beyond ART_C *)
Definition XI_CA (B : rtsB) (m : mem) : Prop := @lay_link CE__ AR__ LAY B /\ drv_consts m.

Lemma XI_CA_keep : forall (S S' : rtsA) (g5 : fsst) (m m' : mem) (k : nat) (pos usp lo : Z),
  ART_A S m -> (k = 0 \/ k = 2 \/ k = 1)%nat -> 0 <= pos < NF (Z.of_nat k) -> FSB_ok2 (l_FSB (lay S)) ->
  l_FSB (lay S) + kFakeStackSize <= lo -> 0x10007fff8000 <= lo -> lo + 208 <= usp ->
  munch (sm_W (Z.of_nat k) (l_FSB (lay S)) pos usp) m m' -> wmono asegs m m' -> lay S' = lay S ->
  XI_CA (S, g5) m -> XI_CA (S', g5) m'.
Proof.
  intros S S' g5 m m' k pos usp lo HA Hk Hpos FSOK FSL HLO Hu MU WM EL (LL & DC).
  split.
  - exact (@lay_link_lay CE__ AR__ LAY (S, g5) (S', g5) EL LL).
  - apply (drv_munch _ m m' DC MU). intros x Hx.
    apply (disjoint_outside _ x 1); [| lia].
    apply (dsj_smW_low k (l_FSB (lay S)) pos usp lo x 1 Hk Hpos FSOK FSL HLO Hu ltac:(lia)).
    destruct (drv_fp_range x Hx) as [R|R]; [left | right]; unfold SEGTOP_A in R; lia.
Qed.

Theorem rtca_stack_malloc_0V : stack_malloc_contractV (@RTCA CE__ AR__ LAY) 0.
Proof. exact (rtx_stack_malloc_0V XI_CA XI_CA_keep). Qed.

Theorem rtca_stack_malloc_1V : stack_malloc_contractV (@RTCA CE__ AR__ LAY) 1.
Proof. exact (rtx_stack_malloc_1V XI_CA XI_CA_keep). Qed.

Theorem rtca_stack_malloc_2V : stack_malloc_contractV (@RTCA CE__ AR__ LAY) 2.
Proof. exact (rtx_stack_malloc_2V XI_CA XI_CA_keep). Qed.

End RTCAsm.
