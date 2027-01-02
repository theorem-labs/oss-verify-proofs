(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): ZL2W/RtShomeB.v from ZL2W/RtShome.v, stage md5                                  *)
(** * ZL2W.RtShomeB — the STREAM HOME of the K statements r2 (g-residue,           ;            `shome` in place of
      B1).  NEW.
    [shome ffr ffheld c s m A n]: the range [A, A + n) lies inside a fake-stack frame FF that the runtime has handed
    out to the call (ffr) and still holds (ffheld), below the frame's last word.  The W5AR zlib donors read it as
    strm_ok (S inside a frame of rt_frames) and B1 follows from it (the slot lies below lo).  It is built from the two
    generic fake-stack predicates the walks already carry, so it needs no law of its own beyond RtM2FsB's LF3
    (law_ff_frame: a call keeps the hand-outs) and LF8 (law_ffheld_frame: a call that misses the slot's cells keeps it
    held): [shome_sub] and [shome_frame]. *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Exec ubsan_halts.Lib.Step
  ubsan_halts.Lib.Arr ubsan_halts.Lib.FP ubsan_halts.Lib.Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB
  AsanUbsan.ZL2W.RtM2ShB AsanUbsan.ZL2W.RtM2FsB.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Section Shome.
Context {St ptr Cl : Type}.
Variable ffr : Cl -> St -> Z -> Prop.
Variable ffheld : Cl -> St -> mem -> Z -> Prop.

Definition shome (c : Cl) (s : St) (m : mem) (A n : Z) : Prop :=
  exists FF : Z, ffr c s FF /\ ffheld c s m FF /\ FF <= A /\ A + n <= FF + rta_ff_size - 8.

(** a sub-range of a home range is at home *)
Lemma shome_sub : forall c s m A n A' n', shome c s m A n -> A <= A' -> A' + n' <= A + n -> shome c s m A' n'.
Proof.
  intros c s m A n A' n' (FF & H1 & H2 & H3 & H4) L1 L2. exists FF.
  split; [exact H1|]. split; [exact H2|]. split; lia.
Qed.

(** a call keeps the home when its footprint misses the slot's runtime cells (LF3 and LF8) *)
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable ffcells : Cl -> Z -> list (Z * Z).
Hypothesis LF3 : law_ff_frame frame ffr.
Hypothesis LF8 : law_ffheld_frame env frame ffcells ffheld.

Lemma shome_frame : forall c s s' m m' O sp' tp lo sp X A n,
  frame c s s' m m' sp X -> env c s' m' O sp' tp lo -> shome c s m A n ->
  (forall FF, ffr c s FF -> Forall (fun iv => forall a, fst iv <= a < snd iv -> outside X a) (ffcells c FF)) ->
  shome c s' m' A n.
Proof using St ptr Cl ffr ffheld env frame ffcells LF3 LF8.
  intros c s s' m m' O sp' tp lo sp X A n FR E (FF & H1 & H2 & H3 & H4) OUT. exists FF.
  split; [exact (LF3 c s s' m m' sp X FF FR H1)|].
  split; [exact (LF8 c s s' m m' O sp' tp lo sp X FF FR E H2 (OUT FF H1))|]. split; lia.
Qed.
End Shome.
