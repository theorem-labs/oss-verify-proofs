(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* P1 (port-dict's generator): the four pure list lemmas A/X_exit and A/I_fprintf took from compress tier 1's
   program-determinism chain (Spec.ProgDetTarget / ProgDetNodes / ProgDetDriver / ProgDetStdio), with the same
   statements and proofs; the chain itself (Pick-sensitive) is not imported. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes ubsan_halts.Lib.Decode.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.Monad ubsan_halts.Spec.Stdio Asan.Spec.Canon.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma zlen_app : forall {A} (l1 l2 : list A), zlength (l1 ++ l2) = zlength l1 + zlength l2.
Proof. intros. unfold zlength. rewrite length_app. lia. Qed.

Lemma zlength_zeros_out : forall j, zlength (zeros_out j) = 2 * Z.of_nat j.
Proof.
  induction j as [|j IH]; [reflexivity|]. rewrite zeros_out_S, zlen_app, IH. unfold zlength. cbn [length]. lia.
Qed.

Lemma evw_to_bytes : forall fd l, map (WriteEv (Z_to_bv 64 fd)) (to_bytes l) = evw fd l.
Proof. intros. unfold to_bytes, evw. rewrite map_map. reflexivity. Qed.

Lemma concat_pieces_usage : forall a, concat (pieces_usage a) = msg_usage a.
Proof. intros a. unfold pieces_usage, msg_usage. cbn [concat]. rewrite !app_nil_l, app_nil_r. reflexivity. Qed.
