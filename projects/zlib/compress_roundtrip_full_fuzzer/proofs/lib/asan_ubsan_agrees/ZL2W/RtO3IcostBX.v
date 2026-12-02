(** * ZL2W.RtO3IcostBX — ICOST_OK_BX: B's ICOST_OK (       's RtInflJCB l.51-52, RtInflJAB's form) at
      icost := [icostMB] (= RtIchgCapBX.M_win = M, the B cap twin's constant), g-residue            (          s1:
      A's O3 carried by renaming).  B names only: W5B's RT_iface.mcost and Zg_infl_iface_flA.i_wszPA,        's
      M_win / mcost_pow_le; the runtime-free half is ZL2W/RtO3WbitsZ (shared with A).  No W5A / A text is read.
      The Z-level frame is unit-d's IWb23Z (       ), through RtO3WbitsZ. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Import Prelim ZApi ZHarness ZInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZProg ZIface InflateState InflateArms Inflate HarnessSmall ZApiInst.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtLoop.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zg_infl_iface_flA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.Tr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrLeave
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrCall OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.IStepE.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIchgCapBX.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtO3WbitsZ.
Import ListNotations.
Open Scope Z_scope.

(** B's entry bound: every call needs at most M *)
Definition icostMB (n room : Z) : Z := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIchgCapBX.M_win.

(** ICOST_OK_BX (RtInflJCB l.51-52) at icost := icostMB, word for word under B's names *)
Lemma o3_ICOST_OK_BX : forall (i : GR.istate OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr) x s_z inp room fl,
  IREL2 i x s_z -> mcost (i_wszPA fl inp x room) <= icostMB (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtLoop.rlen inp) room.
Proof.
  intros i x s_z inp room fl HR2.
  unfold i_wszPA, zi_inflatePA.
  match goal with
  | |- context [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.HarnessSmall.inflate_p ?a (ZAI.iz_s x) ?zc ?f] =>
      pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtO3WbitsZ.o3_post_W23 i x s_z a zc f HR2) as W1;
      destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.HarnessSmall.inflate_p a (ZAI.iz_s x) zc f)
        as [[s' zr] b] eqn:E
  end.
  cbn [fst] in W1 |- *. unfold i_wszA. cbn [ZAI.iz_s].
  unfold icostMB.
  apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIchgCapBX.mcost_pow_le.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtO3WbitsZ.W23z in W1. lia.
Qed.
