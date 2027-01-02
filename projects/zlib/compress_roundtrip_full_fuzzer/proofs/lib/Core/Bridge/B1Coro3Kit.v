(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.B1Coro3Kit — B1 merge, batch 3 (            ,           ): the conversions the IRelCall corollaries
    need to take a general lemma at (w, m) = (15, 8) back to its old statement.
    - RT's configuration is preserved by a call ([k3_cfg_deflate], [k3_cfg_body]), and between calls its wrap is the
      configuration's ([k3_cfg_of_mt], [k3_cfg_of_fin]);
    - so a general result [mt_inv_g 15 8 t \/ fin_inv_g 15 8 t] whose configuration wraps 1 or 2 is the old
      [mt_inv t \/ fin_inv t] ([k3_mtfin_of_g]);
    - and a general [em_core_b_w] state related to an RT state with [cfg_facts] has the old floor ([k3_emb_of_rel]).
    It reads only files below IRelCallT (IRelCall, IRelCallC, IRelCallF, the DMatch / DEmit definitions) and
    RtParamsFacts.  NEW; pure Gallina; no axiom. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtDeflate14Facts.   (* [fb14] the 29 RT
  facts at the twin *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.RtParamsFacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefs
  Core.Bridge.DMatch.DMatchDefsG Core.Bridge.DMatch.MLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefs
  Core.Bridge.DEmit.DEmitDefsG Core.Bridge.DEmit.DEmitDefsG2 Core.Bridge.DEmit.DEmitIfaceGH.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.IRelCall Core.Bridge.IRelCallC Core.Bridge.IRelCallF Core.Bridge.IRelCallFG.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Lemma k3_wrap_g : forall w m t, mt_inv_g w m t -> Chunk.dg_wrap (RtDeflate14.d_cfg t) = RtDeflate14.d_wrap t.
Proof. intros w m t H. rewrite (mtg_cfg _ _ _ H) at 1. reflexivity. Qed.

Lemma k3_cfg_of_mt : forall t, mt_inv t ->
  cfg_facts (RtDeflate14.d_cfg t) /\ (Chunk.dg_wrap (RtDeflate14.d_cfg t) = 1 \/ Chunk.dg_wrap (RtDeflate14.d_cfg t) =
    2).
Proof. intros t H. pose proof (m_cfg_facts t H) as C. split; [exact C | exact (cf_wrap _ C)]. Qed.

Lemma k3_cfg_of_fin : forall t, fin_inv t ->
  cfg_facts (RtDeflate14.d_cfg t) /\ (Chunk.dg_wrap (RtDeflate14.d_cfg t) = 1 \/ Chunk.dg_wrap (RtDeflate14.d_cfg t) =
    2).
Proof.
  intros t (_ & _ & _ & M). pose proof (m_cfg_facts _ M) as C. cbn [RtDeflate14.d_cfg RtDeflate14.setD_wrap] in C.
  split; [exact C | exact (cf_wrap _ C)].
Qed.

Lemma k3_fin_to_g : forall t, fin_inv t -> fin_inv_g 15 8 t.
Proof.
  intros t (Hw & Hs & Hl & Hm). split; [unfold fin_wrap; lia|]. split; [exact Hs|]. split; [exact Hl|].
  exact (mt_inv_to_g _ Hm).
Qed.

Lemma k3_mtfin_to_g : forall t, mt_inv t \/ fin_inv t -> mt_inv_g 15 8 t \/ fin_inv_g 15 8 t.
Proof. intros t [H|H]; [left; exact (mt_inv_to_g _ H) | right; exact (k3_fin_to_g _ H)]. Qed.

Lemma k3_cfg_of_mtfin : forall t, mt_inv t \/ fin_inv t ->
  cfg_facts (RtDeflate14.d_cfg t) /\ (Chunk.dg_wrap (RtDeflate14.d_cfg t) = 1 \/ Chunk.dg_wrap (RtDeflate14.d_cfg t) =
    2).
Proof. intros t [H|H]; [exact (k3_cfg_of_mt t H) | exact (k3_cfg_of_fin t H)]. Qed.

Lemma k3_cfg_body : forall f t c t', RtDeflate14.deflate_body f t = RtDeflate14.DfRet c t' -> RtDeflate14.d_cfg t' =
  RtDeflate14.d_cfg t.
Proof. exact RtDeflate14Facts.cf_body. Qed.

Lemma k3_cfg_deflate : forall f t c t', RtDeflate14.deflate f t = RtDeflate14.DfRet c t' -> RtDeflate14.d_cfg t' =
  RtDeflate14.d_cfg t.
Proof.
  intros f t c t' E. unfold RtDeflate14.deflate in E. cbv zeta in E.
  repeat match type of E with
  | (if ?b then _ else _) = _ => destruct b
  end;
  first [ injection E as _ <-; cbn [RtDeflate14.d_cfg RtDeflate14.setD_lastflush]; rewrite
    ?RtParamsFacts.cf_flush_pending; reflexivity
        | rewrite (RtDeflate14Facts.cf_body _ _ _ _ E); rewrite ?RtParamsFacts.cf_flush_pending; reflexivity ].
Qed.

Lemma k3_mtfin_of_g : forall t, mt_inv_g 15 8 t \/ fin_inv_g 15 8 t ->
  Chunk.dg_wrap (RtDeflate14.d_cfg t) = 1 \/ Chunk.dg_wrap (RtDeflate14.d_cfg t) = 2 -> mt_inv t \/ fin_inv t.
Proof.
  intros t [H|(Fw & S & L & M)] W.
  - left. apply (proj2 (mt_inv_g_15_8 t)). split; [exact H|]. rewrite <- (k3_wrap_g _ _ _ H). exact W.
  - right. pose proof (k3_wrap_g _ _ _ M) as E. cbn [RtDeflate14.d_cfg RtDeflate14.d_wrap RtDeflate14.setD_wrap] in E.
    split; [lia|]. split; [exact S|]. split; [exact L|].
    apply (proj2 (mt_inv_g_15_8 _)). split; [exact M|]. cbn [RtDeflate14.d_wrap RtDeflate14.setD_wrap]. lia.
Qed.

Lemma k3_emb_of_rel : forall s t po pi, dst_rel s t po pi -> cfg_facts (RtDeflate14.d_cfg t) -> em_core_b_w s ->
  em_core_b s.
Proof.
  intros s t po pi D C B. apply em_core_b_of_w; [|exact B].
  destruct D as (G & _). destruct G as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Glb & _).
  rewrite Glb, (cf_lit_bufsize _ C). lia.
Qed.
