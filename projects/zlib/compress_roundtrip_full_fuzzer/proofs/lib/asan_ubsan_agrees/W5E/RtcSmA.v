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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import MState Mem Frame Cells Step Arr Exec ImageA RzCPS Ceiling.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_fs_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_fs_ok.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_m2s.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_state.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_rep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RT_B.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RTC_rec.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RTC_smV.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbArA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.DrvKeepA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcArA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Import ListNotations.
Open Scope Z_scope.
Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Local Notation asegs := RtImageB.rtb_psegs.
Local Notation mem := (word -> option byte).

Section RTCAsm.
Context {CE__ : Ceiling} {AR__ : RMSA.AsanRes}.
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
