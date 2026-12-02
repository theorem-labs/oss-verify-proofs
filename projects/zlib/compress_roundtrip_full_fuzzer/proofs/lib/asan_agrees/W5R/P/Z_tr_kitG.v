(** * W5R.P.Z_tr_kitG — the trees family's layout fact at every deflateInit2 geometry (mmap-port,           ; geometry
      pin, the trees kit; beside Z_tr_kit, which carries no geometry)

    The trees walks state their layout as ONE premise, [dlay_ok L] (old).  Its G form [dlayR L WS HS LB] is the G layout
    [dlay_okG] together with the geometry's range (geoG_ranges), so a ported statement keeps its premise count and its
    proofs have the size bounds the old literals gave lia.  [lay_openR] opens it (keeping the premise for callees);
    [dlayR_of] builds it from a rep; [mv_groupG] is Z_tr_kit's [mv_group] for the G buffers' munch lemmas.  NEW. *)
(* W5R at 1.4 (                       ,                         after unit-d's               ): copy of                  md5                                 ; module paths of W5P's Z_drep / Z_irep dependents moved to W5R; Z_ZCALLOC / Z_ZCFREE are the harness's 1.4 rt_zalloc         / rt_zfree        . *)
(* w5-carry r2 (unit-d): P/Z_tr_kit.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac Image ZBridge Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_tr_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_tr_emit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImage.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_dkitG.slia_W5R_P_Z_dkitG. (* slia pin (        applier): winner W5R/P/Z_dkitG.v *)
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition dlayR (L : dlay) (WS HS LB : Z) : Prop :=
  dlay_okG L WS HS LB /\ 512 <= WS <= 32768 /\ 256 <= HS <= 65536 /\ 128 <= LB <= 32768.

Lemma dlayR_of : forall m L s WS HS LB, DSTG m L s -> dszG s WS HS LB -> dlayR L WS HS LB.
Proof.
  intros m L s WS HS LB ST (Ew & Eh & El). pose proof (geoG_ranges _ (stg_geo _ _ _ _ ST)) as (Rw & Rh & Rl).
  split; [rewrite <- Ew, <- Eh, <- El; exact (stg_lay _ _ _ _ ST)| lia].
Qed.

Lemma dlayR_old : forall L, dlay_ok L -> dlayR L 32768 32768 16384.
Proof. intros L H. split; [apply dlay_ok_G; exact H| lia]. Qed.

Ltac lay_openR LAY :=
  let L0 := fresh "LAYg" in let R := fresh "GRNG" in
  pose proof LAY as [L0 R]; lay_openG L0.

(** Z_tr_emit's [open_EM] for an [EMG LB]: its length fact needs [0 <= 4 * LB], so the geometry's range is first
    taken from a [dlayR] in context (a walk whose old proof never opened its layout premise still has it). *)
Ltac open_EMG H :=
  try (match goal with D : dlayR _ _ _ _ |- _ => let R := fresh "GRNG" in pose proof (proj2 D) as R end);
  open_EM H.

Ltac mv_groupG LEM H MUx WMx :=
  lazymatch type of MUx with
  | munch ?W ?ma ?mb => apply (LEM ma mb _ _ W) in H; [ | exact MUx | exact WMx | lia | cbn [disjoint_from]; slia ]
  end.
