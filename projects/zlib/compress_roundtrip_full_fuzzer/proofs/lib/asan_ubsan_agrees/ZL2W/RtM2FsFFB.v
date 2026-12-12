(** * ZL2W.RtM2FsFFB — NEW, STATEMENT plus the one-way bridge (       ,           ; the B plan chain's K forms, TL
             s3): RtM2FsFF word for word at the both image (RtImageB / RtM2ShB / RtM2FsB): law_sha_own at the FAKE
      SLOT only (catch 16,                  (a) step 1).  The real-stack branch of RtM2FsB.law_sha_own is false at the
      runtime instance (its stack window's shadow is pinned to zero), so the K fake arm takes this slot branch alone;
      [law_sha_own_ff_of]: the two-branch law gives it. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Gz.GzDefs asan_ubsan_agrees.Gz.GzRel asan_ubsan_agrees.Gz.GzContracts asan_ubsan_agrees.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtImageB RtKitA RtM2ShB RtM2FsB.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageB.rtb_psegs.

Section FsFFB.
Context {St ptr Cl : Type}.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable ffr : Cl -> St -> Z -> Prop.

(** LA6 at the fake slot only *)
Definition law_sha_own_ff : Prop :=
  forall c s m m' O sp tp lo A n W,
  env c s m O sp tp lo -> 0 < n ->
  (ffr c s A /\ n = rta_ff_size) ->
  munch W m m' -> sub_fp W [sha_of A n] -> wmono psegs m m' -> mem_inv psegs m' ->
  env c s m' O sp tp lo /\ frame c s s m m' sp W.

Lemma law_sha_own_ff_of : law_sha_own env frame ffr -> law_sha_own_ff.
Proof.
  intros H c s m m' O sp tp lo A n W HE N0 HA MU SUB WM MI.
  exact (H c s m m' O sp tp lo A n W HE N0 (or_intror HA) MU SUB WM MI).
Qed.

End FsFFB.
