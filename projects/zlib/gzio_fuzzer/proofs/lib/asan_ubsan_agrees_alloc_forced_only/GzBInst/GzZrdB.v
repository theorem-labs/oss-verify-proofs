(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Mem Cells Frame ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAB Require Import DAB_Zrd.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation mem := (word -> option byte).

(** A byte inside some interval of [K] lies inside one of them. *)
Lemma not_outside_in : forall K x, ~ outside K x -> exists iv, In iv K /\ fst iv <= x < snd iv.
Proof.
  induction K as [|[lo hi] K IH]; cbn; intros x H; [exfalso; exact (H I)|].
  destruct (Z_le_dec lo x) as [H1|H1]; [destruct (Z_lt_dec x hi) as [H2|H2]|].
  - exists (lo, hi). split; [left; reflexivity| cbn; lia].
  - destruct (IH x) as (iv & Hin & Hx); [intros Ho; apply H; split; [lia| exact Ho]|].
    exists iv. split; [right; exact Hin| exact Hx].
  - destruct (IH x) as (iv & Hin & Hx); [intros Ho; apply H; split; [lia| exact Ho]|].
    exists iv. split; [right; exact Hin| exact Hx].
Qed.

Lemma keeps_of_munch : forall segs W K (m m' : mem), munch W m m' -> wmono segs m m' ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) K -> keeps segs K m m'.
Proof.
  intros segs W K m m' MU WM D x Hx. destruct (not_outside_in K _ Hx) as (iv & Hin & Hr).
  rewrite Forall_forall in D. split; [| apply WM].
  apply MU. eapply disjoint_outside; [exact (D iv Hin)| lia].
Qed.

Section ZrdA.
Context {DS ptr : Type}.
Variable addr : ptr -> Z.
Variable dx : DS -> deflate_state.
Variables (ds dw dp dh db : DS -> ptr).
Variable dinv : deflate_state -> Prop.

(** GzW/DInstance's [dblocks], over the projections. *)
Definition dblocksA (d : DS) : list (ptr * Z) :=
  [(ds d, 5968); (dw d, 65536); (dp d, 65536); (dh d, 65536); (db d, 65536)].

(** The ASan deflate relation at the instance ([zrd] of projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzAT/GzHaltsA.v, with the not-finished flag). *)
Definition zrdA (b : bool) (m : mem) (S : Z) (d : DS) : Prop :=
  zrdfA_of dinv b m S (addr (ds d)) (addr (dw d)) (addr (dp d)) (addr (dh d)) (addr (db d)) (dx d).

Lemma gA_zrd_keep : zrd_keep_law bsegs addr zrdA dblocksA.
Proof.
  intros b m m' S d Z K. unfold zrdA in *. apply (zrdfA_keep dinv b m m'); [exact Z|].
  unfold dblocksA, fp_of in K. cbn [map fst snd] in K. exact K.
Qed.

(** ZRDF. *)
Lemma gA_zrd_framed : forall b W m m' S d, zrdA b m S d -> munch W m m' -> wmono bsegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocksA d)) ->
  zrdA b m' S d.
Proof.
  intros b W m m' S d Z MU WM D1 D2. apply (gA_zrd_keep b m m' S d Z).
  apply (keeps_of_munch bsegs W); [exact MU| exact WM|].
  constructor; [| exact D2]. cbn [fst snd].
  replace (S + ZSTREAM_SIZE - (S + ZSTREAM_PUB)) with (ZSTREAM_SIZE - ZSTREAM_PUB) by lia. exact D1.
Qed.
End ZrdA.
