(* U twin of            (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.ZDisp — one trip of the slow machine is chunk-relaxed (pc-inflate,           ; Z1's S2)

    [dispatch_MonoCP]: from a smaller state [V] that satisfies [Good] (the MATCH ranges, and not in the zlib
    dictionary modes, which a gzip stream never reaches), with [More dI dO V u]:
    - a trip of [V] that runs is matched by a trip of [u], possibly one dispatch more (COPY / MATCH);
    - a trip of [V] that returns is matched exactly;
    - a trip of [V] that leaves is matched exactly, or leaves [V] starved. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMono.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsE.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsF.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsI.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsJ.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope am_scope.

Definition Good (V : iw) : Prop := match_rng V /\ is_mode (w_s V) <> DICTID /\ is_mode (w_s V) <> DICT.

(** [dispatch]'s body as a function of the mode. *)
Definition sel (fl m : Z) : AM unit :=
  let iv := ivar_slow in
  if m =? HEAD then arm_HEAD iv
  else if m =? FLAGS then arm_FLAGS
  else if m =? TIME then arm_TIME
  else if m =? OS then arm_OS
  else if m =? EXLEN then arm_EXLEN
  else if m =? EXTRA then arm_EXTRA
  else if m =? NAME then arm_NAME
  else if m =? COMMENT then arm_COMMENT
  else if m =? HCRC then arm_HCRC
  else if m =? DICTID then arm_DICTID iv fl
  else if m =? DICT then arm_DICT iv fl
  else if m =? TYPE then arm_TYPE iv fl
  else if m =? TYPEDO then arm_TYPEDO iv fl
  else if m =? STORED then arm_STORED iv fl
  else if m =? COPY_ then arm_COPY_
  else if m =? COPY then arm_COPY
  else if m =? TABLE then arm_TABLE iv fl
  else if m =? LENLENS then arm_LENLENS iv fl
  else if m =? CODELENS then arm_CODELENS iv fl
  else if m =? LEN_ then arm_LEN_ iv
  else if m =? LEN then arm_LEN iv
  else if m =? LENEXT then arm_LENEXT iv
  else if m =? DIST then arm_DIST iv
  else if m =? DISTEXT then arm_DISTEXT iv
  else if m =? MATCH then arm_MATCH iv
  else if m =? LIT then arm_LIT
  else if m =? CHECK then arm_CHECK
  else if m =? LENGTH then arm_LENGTH
  else if m =? DONE then arm_DONE
  else if m =? BAD then arm_BAD
  else if m =? MEM then arm_MEM
  else arm_SYNC.

Lemma dispatch_sel : forall fl w, dispatch ivar_slow fl w = sel fl (is_mode (w_s w)) w.
Proof. intros fl w. reflexivity. Qed.

Theorem dispatch_MonoCP : forall fl, MonoCP Good (dispatch ivar_slow fl) (dispatch ivar_slow fl).
Proof.
  intros fl dI dO V u M HG. pose proof (mo_s _ _ _ _ M) as Hs. destruct HG as (R & ND1 & ND2).
  rewrite (dispatch_sel fl V), (dispatch_sel fl u), Hs. unfold sel. cbv zeta.
  repeat (match goal with |- context [if is_mode (w_s V) =? ?X then _ else _] =>
            destruct (Z.eqb_spec (is_mode (w_s V)) X); cbv beta iota end);
  first
  [ contradiction
  | exact (MonoCP_MonoA (fun _ => True) _ _ (MonoA_HEAD ivar_slow) dI dO V u M I)
  | exact (MonoCP_FLAGS _ dI dO V u M R)
  | exact (MonoCP_TIME _ dI dO V u M R)
  | exact (MonoCP_OS _ dI dO V u M R)
  | exact (MonoCP_EXLEN _ dI dO V u M R)
  | exact (MonoCP_EXTRA _ dI dO V u M R)
  | exact (MonoCP_MonoA (fun _ => True) _ _ MonoA_NAME dI dO V u M I)
  | exact (MonoCP_MonoA (fun _ => True) _ _ MonoA_COMMENT dI dO V u M I)
  | exact (MonoCP_MonoA (fun _ => True) _ _ MonoA_HCRC dI dO V u M I)
  | exact (MonoCP_MonoA (fun _ => True) _ _ (MonoA_TYPE ivar_slow fl) dI dO V u M I)
  | exact (MonoCP_MonoA (fun _ => True) _ _ (MonoA_TYPEDO ivar_slow fl) dI dO V u M I)
  | exact (MonoCP_STORED ivar_slow fl dI dO V u M R)
  | exact (MonoCP_COPY_ ivar_slow fl dI dO V u M R)
  | (apply (MonoCP_COPY ivar_slow fl dI dO V u M); split; assumption)
  | exact (MonoCP_TABLE fl dI dO V u M R)
  | exact (MonoCP_LENLENS fl dI dO V u M R)
  | exact (MonoCP_CODELENS fl dI dO V u M R)
  | exact (MonoCP_LEN_s fl dI dO V u M R)
  | exact (MonoCP_LENs fl dI dO V u M R)
  | exact (MonoCP_LENEXT ivar_slow fl dI dO V u M R)
  | exact (MonoCP_DIST ivar_slow fl dI dO V u M R)
  | exact (MonoCP_DISTEXT ivar_slow fl dI dO V u M R)
  | (apply (MonoCP_MATCH ivar_slow fl dI dO V u M); split; assumption)
  | exact (MonoCP_MonoA (fun _ => True) _ _ MonoA_LIT dI dO V u M I)
  | exact (MonoCP_MonoA (fun _ => True) _ _ MonoA_CHECK dI dO V u M I)
  | exact (MonoCP_MonoA (fun _ => True) _ _ MonoA_LENGTH dI dO V u M I)
  | exact (MonoCP_MonoA (fun _ => True) _ _ MonoA_DONE dI dO V u M I)
  | exact (MonoCP_MonoA (fun _ => True) _ _ MonoA_BAD dI dO V u M I)
  | exact (MonoCP_MonoA (fun _ => True) _ _ MonoA_MEM dI dO V u M I)
  | exact (MonoCP_MonoA (fun _ => True) _ _ (MonoA_return Z_STREAM_ERROR) dI dO V u M I) ].
Qed.
