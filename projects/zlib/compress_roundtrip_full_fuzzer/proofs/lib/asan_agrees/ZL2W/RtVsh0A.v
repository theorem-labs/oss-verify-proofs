(** * ZL2W.RtVsh0A — the virtual shadow is empty at every RTBA / RTCA state (unit-d,           ;           s3).  NEW.
    pc-inflate's FIT GAP 3 Section premise of ZL2W/RtU2AXJK, word for word:
      [ART_vsh0 : forall (Σ : rts) (m : mem), RI.ART RT Σ m -> RI.rt_vsh RT Σ = []].
    Its two instances, from the layout link (       's witness,       ): at RTBA and RTCA, rt_vsh is
    `l_vsh (lay (fst B))` (W5D/RtbArA l.63, W5D/RtcArA l.37), and ART carries `lay (fst B) = LAY /\ .. /\ l_vsh LAY = []`
    (RtbArA.lay_link l.52-53; at RTCA, RtcGlueA.rtca_vsh l.250 already states it in l_vsh form).
    - [ART_vsh0_RTBA]: by RtbArA.rtba_link.
    - [ART_vsh0_RTCA]: RtcGlueA.rtca_vsh, read at rt_vsh RTCA (the same term by conversion). *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Ceiling.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_state.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbArA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcArA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcGlueA.
Local Notation mem := (word -> option byte).
Import ListNotations.
(* kitfix4 alias stage: Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA expanded *)
(* kitfix4 alias stage: Module BAr := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbArA expanded *) Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
(* kitfix4 alias stage: Module CAr := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcArA expanded *)
(* kitfix4 alias stage: Module CGl := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcGlueA expanded *)

Section Vsh0.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.AsanRes} {LAY : layoutA}.
Local Notation RTBA := (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbArA.RTBA CE__ AR__ LAY).
Local Notation RTCA := (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcArA.RTCA CE__ AR__ LAY).

Theorem ART_vsh0_RTBA : forall (Σ : rts RTBA) (m : mem), ART RTBA Σ m -> rt_vsh RTBA Σ = [].
Proof.
  intros B m H. destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbArA.rtba_link B m H) as (E & _ & _ & _ & V).
  cbn [rt_vsh OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbArA.RTBA]. rewrite E. exact V.
Qed.

Theorem ART_vsh0_RTCA : forall (Σ : rts RTCA) (m : mem), ART RTCA Σ m -> rt_vsh RTCA Σ = [].
Proof. intros B m H. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcGlueA.rtca_vsh B m H). Qed.
End Vsh0.
