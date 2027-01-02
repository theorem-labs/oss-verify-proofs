(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* UB twin of ZRSnapGlue.v (pc-inflate           , I4d E1 measuring pass,                        ): Requires and qualified paths of link 1's model-dependent modules point at their UB twins. *)
(** * ZRSnapGlue — one-lemma bridge between the walk record's token
      predicate and g6-bound's landed [ZReproG6N.tok_far_ok].

    OWNER: q5-emitter (zlib z-repro campaign,           ).

    [ZREvSnap.EvSnapOk]'s es_far clause spells [ZRTreeState.FarOkTok];
    g6's landed acct consumers spell [ZReproG6N.tok_far_ok].  The two
    are the SAME match term (citing G6N's name inside the record is a
    dependency cycle: ZReproG6N imports SwStep imports ZREvSnap), so
    the bridge is [reflexivity] — this file just gives the equation a
    name both sides can rewrite with. *)

From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Chunk Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.BwStream Core.Spec.PngModel.Deflate
  Core.Spec.PngModel.Trees Core.Spec.PngModel.CresChain Core.Spec.PngModel.CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZRTreeState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZREvSnap.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZReproG6N.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma farok_eq_tok_far_ok : FarOkTok = ZReproG6N.tok_far_ok.
Proof. reflexivity. Qed.

Lemma farok_forall_iff : forall l,
  Forall FarOkTok l <-> Forall ZReproG6N.tok_far_ok l.
Proof. intro l. rewrite farok_eq_tok_far_ok. reflexivity. Qed.

(** The direction g6-bound's discharge consumes. *)
Lemma farok_forall_to : forall l,
  Forall FarOkTok l -> Forall ZReproG6N.tok_far_ok l.
Proof. intro l. apply farok_forall_iff. Qed.

End RtBudS.
