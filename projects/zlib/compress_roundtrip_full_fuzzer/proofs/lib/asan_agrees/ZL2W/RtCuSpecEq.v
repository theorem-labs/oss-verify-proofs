(** * ZL2W.RtCuSpecEq —                           (          s5, road (A)). NEW.
    [14]                    (          s3): unit-d's two RtU2Arm equalities at 1.4 (RtU2Arm         ).

    [u2win_eq] by the definition; [cu_eq] by the definition plus [U2_BYTES] (a Spec run's output is bytes).  At 1.4 both
    are stated for every 0 <= n (no destLen = 0 arm, so no u2win_eq0 / cu_eq0), and cu_eq's code is Zc_iface.u2_rcm.
    The s_ copies in RtCuSpec are their originals by conversion ([s_*_eq] below). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Import ZApi ZApiC ZHarnessC ZInstC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2 Require Import RtLoop.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Zc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtU2Arm.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import RtCuSpec.
Import ListNotations.
Local Open Scope Z_scope.

(* kitfix4 alias stage: Module ZcI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Zc_iface expanded *)
(* kitfix4 alias stage: Module U2A := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtU2Arm expanded *)

(** the copies are their originals *)
Lemma s_u2_asks_eq : forall dlen src, s_u2_asks dlen src = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtU2Arm.u2_asks dlen src.
Proof. intros. reflexivity. Qed.

Lemma s_u2_slen_out_eq : forall slen0 x, s_u2_slen_out slen0 x = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Zc_iface.u2_slen_out slen0 x.
Proof. intros. reflexivity. Qed.

Lemma s_u2_rcm_eq : forall x err, s_u2_rcm x err = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Zc_iface.u2_rcm x err.
Proof. intros. reflexivity. Qed.

(** ** the two equalities *)
Theorem u2win_spec_eq : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtU2Arm.u2win_eq u2win_spec.
Proof. intros cb n _ _ _. unfold u2win_spec. apply s_u2_asks_eq. Qed.

Theorem cu_spec_eq : U2_BYTES -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtU2Arm.cu_eq cu_spec.
Proof.
  intros UB cb n x err HN HC HB E. split.
  - unfold cu_spec. rewrite E. rewrite s_u2_rcm_eq, s_u2_slen_out_eq. reflexivity.
  - intros _. exact (UB cb n x err HN HC HB E).
Qed.

(** both, in the order unit-d's c2-family premises name them (UW, CU) *)
Theorem cu_u2win_spec_eqs : U2_BYTES -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtU2Arm.u2win_eq u2win_spec /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtU2Arm.cu_eq cu_spec.
Proof. intros UB. split; [exact u2win_spec_eq | exact (cu_spec_eq UB)]. Qed.
