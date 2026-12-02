(** * ZL2W.RtVsh0B — the virtual shadow is empty at every RTBA / RTCA state (unit-d,           ;           s3).  B twin (                     , for unit-d        NW_ARTVSH0): W5A.A -> W5B.A and W5D -> W5E by exact edits; the proofs are unchanged.  NEW.
    pc-inflate's FIT GAP 3 Section premise of ZL2W/RtU2AXJK, word for word:
      [ART_vsh0 : forall (Σ : rts) (m : mem), RI.ART RT Σ m -> RI.rt_vsh RT Σ = []].
    Its two instances, from the layout link (       's witness,       ): at RTBA and RTCA, rt_vsh is
    `l_vsh (lay (fst B))` (W5D/RtbArA l.63, W5D/RtcArA l.37), and ART carries `lay (fst B) = LAY /\ .. /\ l_vsh LAY = []`
    (RtbArA.lay_link l.52-53; at RTCA, RtcGlueA.rtca_vsh l.250 already states it in l_vsh form).
    - [ART_vsh0_RTBA]: by RtbArA.rtba_link.
    - [ART_vsh0_RTCA]: RtcGlueA.rtca_vsh, read at rt_vsh RTCA (the same term by conversion). *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Ceiling.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_state.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbArA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcArA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcGlueA.
Local Notation mem := (word -> option byte).
Import ListNotations.
Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Module BAr := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbArA.
Module CAr := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcArA.
Module CGl := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcGlueA.

Section Vsh0.
Context {CE__ : Ceiling} {AR__ : RMSA.AsanRes} {LAY : layoutA}.
Local Notation RTBA := (@BAr.RTBA CE__ AR__ LAY).
Local Notation RTCA := (@CAr.RTCA CE__ AR__ LAY).

Theorem ART_vsh0_RTBA : forall (Σ : rts RTBA) (m : mem), ART RTBA Σ m -> rt_vsh RTBA Σ = [].
Proof.
  intros B m H. destruct (BAr.rtba_link B m H) as (E & _ & _ & _ & V).
  cbn [rt_vsh BAr.RTBA]. rewrite E. exact V.
Qed.

Theorem ART_vsh0_RTCA : forall (Σ : rts RTCA) (m : mem), ART RTCA Σ m -> rt_vsh RTCA Σ = [].
Proof. intros B m H. exact (CGl.rtca_vsh B m H). Qed.
End Vsh0.
