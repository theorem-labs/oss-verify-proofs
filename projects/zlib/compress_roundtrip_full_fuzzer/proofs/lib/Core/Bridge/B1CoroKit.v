(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.B1CoroKit — the wrapper and geometry facts B1's IRelParams corollaries need to go back from the
      (15, 8) instances of the G forms to the old records (g-residue,           , B1 batch 2). NEW.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

    - [rt_bi_g_wrap]: every form of [rt_bi_g] ties the configuration's wrapper to the state's ([mtg_cfg]), up to
      the sign a finished stream carries, so a configuration wrapper of 1 or 2 rules out [d_wrap = 0];
    - [rt_bi_of_g_cfg] / [mt0_fin0_of_g_cfg]: [rt_bi_of_g] / [mt0_inv_of_g] with that premise;
    - [rt_bi_cfg_k]: the configuration facts from any form of [rt_bi] (as IRelParamsG.rt_bi_cfg, which comes later);
    - [cfg_deflate]: RT's deflate keeps the configuration (RtDeflate14Facts.cf_body, cf_flush_pending);
    - [dst_rel_lbs]: S5's lit_bufsize is the configuration's, so at least 2048 under [cfg_facts]. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtDeflate14Facts.   (* [fb14] the 29 RT
  facts at the twin *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.RtParamsFacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefs
  Core.Bridge.DMatch.DMatchDefsG Core.Bridge.DMatch.MLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.IRelCall Core.Bridge.IRelCallF Core.Bridge.IRelCallL0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Lemma mtg_wrap_cfg : forall w m t, mt_inv_g w m t -> Chunk.dg_wrap (RtDeflate14.d_cfg t) = RtDeflate14.d_wrap t.
Proof. intros w m t H. rewrite (mtg_cfg _ _ _ H) at 1. reflexivity. Qed.

Lemma rt_bi_g_wrap : forall w m t, rt_bi_g w m t ->
  Chunk.dg_wrap (RtDeflate14.d_cfg t) = RtDeflate14.d_wrap t \/ Chunk.dg_wrap (RtDeflate14.d_cfg t) = -
    RtDeflate14.d_wrap t.
Proof.
  intros w m t [[[H|(_ & _ & _ & H)] _] | [H | (_ & _ & _ & H)]].
  - left. exact (mtg_wrap_cfg _ _ _ H).
  - right. exact (mtg_wrap_cfg _ _ _ H).
  - left. exact (mtg_wrap_cfg _ _ _ (m0g_idle _ _ _ H)).
  - right. exact (mtg_wrap_cfg _ _ _ (m0g_idle _ _ _ H)).
Qed.

Lemma rt_bi_of_g_cfg : forall t, rt_bi_g 15 8 t -> Chunk.dg_wrap (RtDeflate14.d_cfg t) <> 0 -> rt_bi t.
Proof.
  intros t H Hw. apply (rt_bi_of_g t H). destruct (rt_bi_g_wrap _ _ _ H) as [E|E]; lia.
Qed.

Lemma mt0_fin0_of_g_cfg : forall t, mt0_inv_g 15 8 t \/ fin0_inv_g 15 8 t -> Chunk.dg_wrap (RtDeflate14.d_cfg t) <> 0 ->
  mt0_inv t \/ fin0_inv t.
Proof.
  intros t H Hw.
  assert (L0 : Chunk.dg_level (RtDeflate14.d_cfg t) = 0)
    by (destruct H as [H|(_ & _ & _ & H)]; exact (m0g_level _ _ _ H)).
  destruct (rt_bi_of_g_cfg t (or_intror H) Hw) as [(_ & L) | [H0|H0]]; [lia | left; exact H0 | right; exact H0].
Qed.

Lemma mt0_inv_of_g_cfg : forall t, mt0_inv_g 15 8 t -> Chunk.dg_wrap (RtDeflate14.d_cfg t) <> 0 -> mt0_inv t.
Proof.
  intros t H Hw. apply (mt0_inv_of_g t H).
  pose proof (mtg_wrap_cfg _ _ _ (m0g_idle _ _ _ H)) as E. cbn [RtDeflate14.d_cfg RtDeflate14.d_wrap rt_idle
    RtDeflate14.setD_ls] in E. lia.
Qed.

Lemma rt_bi_cfg_k : forall t, rt_bi t -> cfg_facts (RtDeflate14.d_cfg t).
Proof.
  intros t [[[Hm|(_ & _ & _ & Hm)] _] | [H0 | (_ & _ & _ & H0)]].
  - exact (m_cfg_facts t Hm).
  - exact (m_cfg_facts _ Hm).
  - exact (m_cfg_facts _ (m0_idle _ H0)).
  - exact (m_cfg_facts _ (m0_idle _ H0)).
Qed.

Lemma cfg_wrap_ne0 : forall g, cfg_facts g -> Chunk.dg_wrap g <> 0.
Proof. intros g H. destruct (cf_wrap _ H); lia. Qed.

Lemma cfg_deflate : forall f t c t', RtDeflate14.deflate f t = RtDeflate14.DfRet c t' -> RtDeflate14.d_cfg t' =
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

Lemma dst_rel_lbs : forall s t po pi, dst_rel s t po pi -> cfg_facts (RtDeflate14.d_cfg t) -> 2048 <=
  ubsan_halts.Z.DeflateState.ds_lit_bufsize s.
Proof.
  intros s t po pi D H. destruct D as (G & _). destruct G as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Glb & _).
  rewrite Glb, (cf_lit_bufsize _ H). lia.
Qed.
