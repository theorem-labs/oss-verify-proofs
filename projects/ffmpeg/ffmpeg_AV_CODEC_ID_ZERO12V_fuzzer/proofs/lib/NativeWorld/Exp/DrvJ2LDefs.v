From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPDefs.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Trevor Hansen, 2026-11: copied from DrvJ2LDefs.v (the contributor's ANULL proof, not in this repository) for VNULL's kit, in VNULL's namespace. *)
(* DrvJ2LDefs: computation only (soundness in DrvJ2Leaf).  The leaf of the >1024 certificates: DrvPDefs.leafP, or the
   newest condition is x = y and an older one is x <> y (ne_refuted: a branch side refuted by a join's x <> c, e.g.
   avcodec_open2's return code, joined from 0 and AVERROR(EINVAL), against harness's av_assert0(res != AVERROR_BUG)).
   Also the generator's helper ne_bug: the conditions atom <> AVERROR_BUG for a join's fresh atoms that every arrival
   binds to a literal other than AVERROR_BUG. *)
From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YP0m YP0e YP09 YP0l YP03 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import LoopCov.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvPDefs.
Import ListNotations.
Open Scope Z_scope.

Definition is_ne_of (c d : acond) : bool :=
  match ac_c d with BC_NE => sv_eqb (ac_a c) (ac_a d) && sv_eqb (ac_b c) (ac_b d) | _ => false end.
Definition ne_refuted (G : facts) : bool :=
  match f_conds G with
  | c :: rest => match ac_c c with BC_EQ => existsb (is_ne_of c) rest | _ => false end
  | [] => false
  end.
Definition leafJ (k : nat) (gs : list (nat * sv)) (ss : sstate) : bool := leafP k gs ss || ne_refuted (ss_facts ss).

Definition BUGV : Z := 18446744073151228606.
Definition ne_bug_atoms (sigs : list ren) : list nat :=
  match sigs with
  | [] => []
  | s0 :: _ => List.filter (fun a => forallb (fun s => match find (fun p => Nat.eqb (fst p) a) s with
                                                      | Some (_, SLit v) => negb (v =? BUGV) | _ => false end) sigs)
                           (map fst s0)
  end.
Definition add_ne_bug (J : sstate) (sigs : list ren) : sstate :=
  fold_left (fun s a => add_cond s (mkAC BC_NE (SOff a 0) (SLit BUGV))) (ne_bug_atoms sigs) J.

End NativeWorldImage.
