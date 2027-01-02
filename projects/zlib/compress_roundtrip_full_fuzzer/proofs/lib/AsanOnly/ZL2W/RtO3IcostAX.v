(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtO3IcostAX — O3: RtInflJA / RtInflJAX's ICOST_OK at icost := RtO5MemAX.icostM (= M), g-residue
                 (          s4,        s4,       ).  The runtime-free half is ZL2W/RtO3WbitsZ (shared with B's
      RtO3IcostBX); this text adds A's i_wszPA (W5A's Zg_infl_iface_flA, a Z-level call) and A's mcost bound
      (RtIchgAskAX.mcost_pow_le, the case split at 64512); the Z-level frame is unit-d's IWb23Z (       ). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.ZApi ubsan_halts.Spec.ZHarness ubsan_halts.Spec.ZInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.InflateState ubsan_halts.Z.InflateArms ubsan_halts.Z.Inflate ubsan_halts.Z.HarnessSmall
  ubsan_halts.Z.ZApiInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMSpec Core.ZL2.RtLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zg_infl_iface_flA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.Tr Core.M0J.TrLeave
  Core.M0J.TrCall Core.M0J.IStepE.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtIchgAskAX
  AsanOnly.ZL2W.RtO5MemAX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtO3WbitsZ.
Import ListNotations.
Open Scope Z_scope.

(** ICOST_OK (RtInflJAX l.83-84, RtInflJA l.135-136) at icost := RtO5MemAX.icostM, word for word *)
Lemma o3_ICOST_OK : forall (i : IRealS.istate
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr) x s_z inp room fl,
  IREL2 i x s_z ->
  mcost (i_wszPA fl inp x room)
  <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtO5MemAX.icostM
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtLoop.rlen inp) room.
Proof.
  intros i x s_z inp room fl HR2.
  unfold i_wszPA, zi_inflatePA.
  match goal with
  | |- context [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.HarnessSmall.inflate_p ?a
    (ubsan_halts.Z.ZApiInst.iz_s x) ?zc ?f] =>
      pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2W.RtO3WbitsZ.o3_post_W23 i x s_z a zc
        f HR2) as W1;
      destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.HarnessSmall.inflate_p a
        (ubsan_halts.Z.ZApiInst.iz_s x) zc f)
        as [[s' zr] b] eqn:E
  end.
  cbn [fst] in W1 |- *. unfold i_wszA. cbn [ubsan_halts.Z.ZApiInst.iz_s].
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtO5MemAX.icostM.
  apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIchgAskAX.mcost_pow_le.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2W.RtO3WbitsZ.W23z in W1. lia.
Qed.
