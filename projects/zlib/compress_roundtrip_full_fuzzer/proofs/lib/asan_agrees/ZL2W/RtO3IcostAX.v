(** * ZL2W.RtO3IcostAX — O3: RtInflJA / RtInflJAX's ICOST_OK at icost := RtO5MemAX.icostM (= M), g-residue
                 (          s4,        s4,       ).  The runtime-free half is ZL2W/RtO3WbitsZ (shared with B's
      RtO3IcostBX); this text adds A's i_wszPA (W5A's Zg_infl_iface_flA, a Z-level call) and A's mcost bound
      (RtIchgAskAX.mcost_pow_le, the case split at 64512); the Z-level frame is unit-d's IWb23Z (       ). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import ITree Nodes.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Import Prelim ZApi ZHarness ZInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZProg ZIface InflateState InflateArms Inflate HarnessSmall ZApiInst.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtLoop.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zg_infl_iface_flA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.Tr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.TrLeave
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.TrCall OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.IStepE.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIchgAskAX OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtO5MemAX.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtO3WbitsZ.
Import ListNotations.
Open Scope Z_scope.

(** ICOST_OK (RtInflJAX l.83-84, RtInflJA l.135-136) at icost := RtO5MemAX.icostM, word for word *)
Lemma o3_ICOST_OK : forall (i : GR.istate OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr) x s_z inp room fl,
  IREL2 i x s_z ->
  mcost (i_wszPA fl inp x room)
  <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtO5MemAX.icostM (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtLoop.rlen inp) room.
Proof.
  intros i x s_z inp room fl HR2.
  unfold i_wszPA, zi_inflatePA.
  match goal with
  | |- context [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.HarnessSmall.inflate_p ?a (ZAI.iz_s x) ?zc ?f] =>
      pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtO3WbitsZ.o3_post_W23 i x s_z a zc f HR2) as W1;
      destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.HarnessSmall.inflate_p a (ZAI.iz_s x) zc f)
        as [[s' zr] b] eqn:E
  end.
  cbn [fst] in W1 |- *. unfold i_wszA. cbn [ZAI.iz_s].
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtO5MemAX.icostM.
  apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIchgAskAX.mcost_pow_le.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtO3WbitsZ.W23z in W1. lia.
Qed.
