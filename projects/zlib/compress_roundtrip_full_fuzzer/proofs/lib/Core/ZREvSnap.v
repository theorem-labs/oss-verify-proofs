(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZREvSnap — the canonical per-event          record.

    OWNER: q5-emitter (zlib z-repro campaign,           ).  Converged
    spelling (g6-bound consumer, crc-capstone design, this lane
    producer): the walk exports [Forall (EvSnapOk g) evs] on every
    event list.  Sits between SwEv (FlushEv) and the walk lemmas. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Chunk Core.Spec.PngModel.Bits Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.BwStream
  Core.Spec.PngModel.Deflate Core.Spec.PngModel.Trees Core.Spec.PngModel.CresChain Core.Spec.PngModel.CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.SwWin Core.SwTally Core.SwEv
  Core.ZRTreeFacts Core.ZRTreeState.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Definition EvSnapOk (g : DeflGeom) (ev : FlushEv) : Prop :=
  ZRTreeInv (d_ts (fe_s ev))
  /\ ts_optlen (d_ts (fe_s ev)) = 0
  /\ ts_statlen (d_ts (fe_s ev)) = 0
  /\ (fe_last ev = 0 -> ts_symnext (d_ts (fe_s ev)) = dg_sym_end g)
  /\ Forall FarOkTok (fe_toks ev)
  /\ (ls_blockstart (d_ls (fe_s ev)) < 0 ->
      dg_max_dist g < fe_end ev - fe_start ev)
  (* D2 (mmap-port,           ): every match in the block is within the window's published distance bound *)
  /\ Forall (WinOkTok (dg_max_dist g)) (fe_toks ev).

(** D2's per-site helpers (mmap-port,           ). *)

(** The slow path's lazy match is tallied at [strstart - 1 - match_start] of the state it was deferred in, and the
    deferred candidate is within [MAX_DIST] ([SwTally.MatchCand]). *)
Lemma win_slow_tok : forall g slid l done len,
  MatchCand g slid l done -> MIN_MATCH <= ls_matchlen l ->
  WinOkTok (dg_max_dist g) (TMatch len (ls_strstart l - 1 - ls_matchstart l)).
Proof.
  intros g slid l done len HC Hm. destruct (HC Hm) as (_ & _ & Hd & _). cbn [WinOkTok]. lia.
Qed.

(** A literal is always within the bound. *)
Lemma win_lit_tok : forall md c, WinOkTok md (TLit c).
Proof. intros md c. exact I. Qed.

(** Appending one token that is within the bound. *)
Lemma win_app1 : forall md toks t,
  Forall (WinOkTok md) toks -> WinOkTok md t -> Forall (WinOkTok md) (toks ++ [t]).
Proof.
  intros md toks t H1 H2. apply Forall_app. split; [exact H1|]. constructor; [exact H2 | apply Forall_nil].
Qed.
