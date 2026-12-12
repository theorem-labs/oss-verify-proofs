(** * ZL2W.RtM2FsFF — law_sha_own at the FAKE SLOT only (g-residue,           ;           vacuity catch 16,       
      (a) step 1).  NEW.  STATEMENT plus the one-way bridge from the two-branch law.
    RtM2FsA.law_sha_own has two branches for the shadow write of the harness's own frame: the real stack
    (lo <= A /\ A + n <= sp) and the handed-out fake slot (ffr c s A /\ n = rta_ff_size).  At RTBA the real-stack branch
    is false (pc-inflate         RtbArA pins l_vsh LAY = [], so ART forces the stack window's shadow to zero).
    [law_sha_own_ff] is the slot branch alone, the form every walk outside the plan chain's real arm needs (their real
    arm is refuted by HFAKE / LFREL); it is RtEnvLawsJ2.lawJ_sha_own_ff's env-level twin.  [law_sha_own_ff_of]: the
    two-branch law gives it, so a plain-world instance that proved law_sha_own still feeds the walks. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Gz.GzDefs plain_halts.Gz.GzRel plain_halts.Gz.GzContracts plain_halts.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import RtImageA RtKitA RtM2ShA RtM2FsA.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageA.rta_psegs.

Section FsFF.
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

End FsFF.
