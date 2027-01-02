(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * M0J.DInitRT — M0 deflate, piece (b), the pure half (              ,           , NEW): the call-step relation
      [DCallRT.rbi] at deflateInit2's state, at every wrapper (0 raw, 1 zlib, 2 gzip), window 15 / memLevel 8.

    The S5 side is deflateInit2's state over the ZERO junk [RtM0DZero.G0] ([MEntryG.dinitG G0 w 15 8 lv sg]); the
    RT side is RT's clean reset [deflate_reset (cf_geom_g w lv 15 8 sg) w], which is what the harness model's
    [rt_dinit] returns and, by [RtM0DZero.rt_t0g_G0], RT's junk entry at the zero junk.  [rbi_init] holds with
    nothing before ([pre_out] = [pre_in] = []).

    Route: MEntryG's entry facts at the call-installed pair with no input and no room ([dm_entry_g],
    [dm_entry_g_mt]), carried back to the init pair by two equations: [es_eq] (the installed S5 state IS the init
    state: the empty call record is the init stream, by conversion) and [et_eq] (RT's empty call is RT's reset, through
    [rt_t0g_G0]).  The level-0 forms are DEntryGzS's [gz_rt_bi] / [gz_em_core_bl] at any wrapper; S5's emitter facts
    are BrTopDefs' [em_inv_of_DC] at the entry (DEntryGzS's [gz_s5_entry_facts_s] at any wrapper).
    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefsG
  Core.Bridge.DEmit.DEmitDefsG2 Core.Bridge.DEmit.DEmitIfaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState ubsan_halts.Z.Deflate
  ubsan_halts.Z.DeflateSafe ubsan_halts.Z.RefDeflSafeI1 ubsan_halts.Z.RefDeflSafeI2 ubsan_halts.Z.RefDeflSafeI5b.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.IRelCall Core.Bridge.IRelCallC Core.Bridge.IRelCallR2 Core.Bridge.IRelCallL0 Core.Bridge.IRelParamsF2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefs
  Core.Bridge.DEmit.BrTopDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.DMatch.MEntry
  Core.Bridge.DMatch.MEntryGz Core.Bridge.DMatch.MEntryG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.Risk.MsDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.RtParamsBs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.RtM0DZero.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.Dinv6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.DJunk6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.DCallRT.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


(** ** 1. S5's entry facts at any wrapper (DEntryGzS at wrap 2, generalised) *)

Lemma entry_facts_g : forall G w lv sg inp ao, 0 <= w <= 2 -> 0 <= lv <= 9 -> 0 <= sg <= 4 ->
  Forall (fun b => 0 <= b < 256) inp -> Chunk.zlen inp < 2 ^ 31 -> 0 <= ao < 2 ^ 31 ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflSafeI2.C0OK' (MEntryG.s5_callg G w 15 8
    lv sg inp ao)
  /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflSafeI1.DC (MEntryG.s5_callg G w 15 8
    lv sg inp ao) (MEntryG.s5_entryg G w 15 8 lv sg inp ao)
  /\ ubsan_halts.Z.DeflateState.cs_total_out (MEntryG.s5_callg G w 15 8 lv sg inp ao) +
    ubsan_halts.Z.DeflateState.cs_avail_out (MEntryG.s5_callg G w 15 8 lv sg inp ao)
     + 2 ^ 17 < 2 ^ 64
  /\ ubsan_halts.Z.DeflateState.ds_pending (MEntryG.s5_entryg G w 15 8 lv sg inp ao) = 0
  /\ ubsan_halts.Z.DeflateState.ds_sym_next (MEntryG.s5_entryg G w 15 8 lv sg inp ao) = 0
  /\ ubsan_halts.Z.DeflateState.ds_bi_valid (MEntryG.s5_entryg G w 15 8 lv sg inp ao) = 0.
Proof.
  intros G w lv sg inp ao Hw Hl Hs Hb Hcap Hao.
  set (zc := mkZCall (map (fun v => v mod 256) inp) ao (ubsan_halts.Z.DeflateState.zstrm_of_cs
    (ubsan_halts.Z.DeflateState.ds_strm (MEntryG.dinitG G w 15 8 lv sg)))).
  assert (Hzok : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateSafe.zstrm_okP
    (ubsan_halts.Z.DeflateState.zstrm_of_cs (ubsan_halts.Z.DeflateState.ds_strm (MEntryG.dinitG G w 15 8 lv sg)))).
  { pose proof (DJunk6.dinv6_init 0%N 1%N 2%N 3%N 4%N (G 0%N) (G 1%N) (G 2%N) (G 3%N) (G 4%N)
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Bridge.DMatch.MEntryGz.cs0g w lv sg
                  Hw Hl Hs) as (_ & _ & _ & _ & _ & Z). exact Z. }
  assert (Hzc : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateSafe.dcall_wf zc).
  { unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateSafe.dcall_wf, zc. cbn [zc_strm
    zc_avail_out zc_input].
    split; [exact Hzok|]. split; [lia|].
    rewrite (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Bridge.DMatch.MEntryGz.map_mod_bytes inp Hb).
      split; [|exact Hb].
    change (zlength inp) with (Chunk.zlen inp). lia. }
  split; [exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflSafeI2.C0OK'_of_call zc
    Hzc)|].
  split.
  { split.
    - apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflSafeI1.DD_set_strm. unfold
      MEntryG.dinitG. apply
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflSafeI5b.dFg_DD; lia.
    - exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflSafeI1.SV_entry
      (MEntryG.dinitG G w 15 8 lv sg) zc Hzc). }
  change (ubsan_halts.Z.DeflateState.cs_total_out (MEntryG.s5_callg G w 15 8 lv sg inp ao)) with 0.
  change (ubsan_halts.Z.DeflateState.cs_avail_out (MEntryG.s5_callg G w 15 8 lv sg inp ao)) with ao.
  split; [lia|]. split; [reflexivity|]. split; reflexivity.
Qed.

Lemma em_inv_g : forall G w lv sg inp ao, 0 <= w <= 2 -> 1 <= lv <= 9 -> 0 <= sg <= 4 ->
  Forall (fun b => 0 <= b < 256) inp -> Chunk.zlen inp < 2 ^ 31 -> 0 <= ao < 2 ^ 31 ->
  em_inv (MEntryG.s5_entryg G w 15 8 lv sg inp ao).
Proof.
  intros G w lv sg inp ao Hw Hl Hs Hb Hcap Hao.
  destruct (entry_facts_g G w lv sg inp ao Hw ltac:(lia) Hs Hb Hcap Hao) as (HC0 & HDC & Hroom & Hp & Hsn & _).
  apply (em_inv_of_DC (MEntryG.s5_callg G w 15 8 lv sg inp ao) _
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflSafeI2.c0'_ok _ HC0) HDC Hp Hsn);
    [| exact Hroom | change (ubsan_halts.Z.DeflateState.ds_lit_bufsize (MEntryG.s5_entryg G w 15 8 lv sg inp ao)) with
      16384; lia].
  change (ubsan_halts.Z.DeflateState.ds_level (MEntryG.s5_entryg G w 15 8 lv sg inp ao)) with lv. lia.
Qed.

Lemma em_core_bl_g : forall G w lv sg inp ao, 0 <= w <= 2 -> 0 <= lv <= 9 -> 0 <= sg <= 4 ->
  Forall (fun b => 0 <= b < 256) inp -> Chunk.zlen inp < 2 ^ 31 -> 0 <= ao < 2 ^ 31 ->
  em_core_bl (MEntryG.s5_entryg G w 15 8 lv sg inp ao).
Proof.
  intros G w lv sg inp ao Hw Hl Hs Hb Hcap Hao.
  destruct (Z.eq_dec lv 0) as [->|Hn0].
  - right.
    destruct (entry_facts_g G w 0 sg inp ao Hw ltac:(lia) Hs Hb Hcap Hao) as (_ & _ & _ & _ & Hsn & Hbv).
    pose proof (em_inv_g G w 1 sg inp ao Hw ltac:(lia) Hs Hb Hcap Hao) as He1.
    assert (Hv : em_view (ubsan_halts.Z.DeflateState.set_level (MEntryG.s5_entryg G w 15 8 0 sg inp ao) 1) = em_view
      (MEntryG.s5_entryg G w 15 8 1 sg inp ao))
      by reflexivity.
    constructor.
    + reflexivity.
    + exact (em_core_b_of _ (em_inv_frame _ _ Hv He1)).
    + exact Hsn.
    + rewrite Hbv. lia.
  - left. exact (em_core_b_of _ (em_inv_g G w lv sg inp ao Hw ltac:(lia) Hs Hb Hcap Hao)).
Qed.

(** ** 2. RT's [rt_bi_g] at the entry: [mt_inv_g] at levels 1-9, [mt0_inv_g] at level 0 *)

Lemma cfg_level_g : forall w lv sg, 0 <= lv <= 9 -> Chunk.dg_level (cf_geom_g w lv 15 8 sg) = lv.
Proof. intros w lv sg Hl. unfold cf_geom_g, Chunk.defl_geom_wrap; cbn [Chunk.dg_level]. apply MEntry.m_zdefl_level; lia.
  Qed.

Lemma rt_bi_entry_g : forall G w lv sg inp ao, 0 <= w <= 2 -> 0 <= lv <= 9 -> 0 <= sg <= 4 ->
  Chunk.zlen inp < 67108864 -> rt_bi_g 15 8 (MEntryG.rt_entryg G w 15 8 lv sg inp ao).
Proof.
  intros G w lv sg inp ao Hw Hl Hs Hcap.
  assert (Hg : geom_ok 15 8) by (unfold geom_ok; lia).
  pose proof (MEntryG.dm_entry_g_mt G w 15 8 lv sg inp ao Hg Hw Hl Hs Hcap) as Hmt.
  pose proof (cfg_level_g w lv sg Hl) as Hlv.
  destruct (Z.eq_dec lv 0) as [E0|Hn0].
  - subst lv. right. left.
    destruct (MEntryG.rt_g_scalars G w 15 8 0 sg inp ao) as (Ss & Sla & Sbs & Sins & Sml & Spl & Sma & Shw & Sws).
    assert (Em : PngModel.Trees.ts_matches (RtDeflate14.d_ts (MEntryG.rt_entryg G w 15 8 0 sg inp ao)) = 0) by
      reflexivity.
    constructor.
    + change (RtDeflate14.d_cfg (MEntryG.rt_entryg G w 15 8 0 sg inp ao)) with (cf_geom_g w 0 15 8 sg). exact Hlv.
    + exact Sla.
    + exact (mt_idle_cfg_g 15 8 (MEntryG.rt_entryg G w 15 8 0 sg inp ao) 0 sg Hmt ltac:(lia) ltac:(unfold
      PngModel.Trees.Z_FIXED; lia)
               eq_refl).
    + unfold chain_m. cbv zeta. rewrite Em.
      split; [lia|]. split; [| intros E; discriminate E].
      intros _. unfold MsDefs.ms_chain_ok. split.
      * intros i Hi. assert (Hi' : 0 <= i < Z.shiftl 1 (8 + 7)) by exact Hi.
        rewrite (MEntryG.rt_g_head G w 15 8 0 sg inp ao i Hi'). unfold RtDeflate14.NIL. split; [lia | left;
          reflexivity].
      * exists (fun _ => False). unfold MsDefs.ms_prev_cl. split; [|intros q Hq; destruct Hq].
        intros i Hi. left. assert (Hi' : 0 <= i < Z.shiftl 1 (8 + 7)) by exact Hi.
        exact (MEntryG.rt_g_head G w 15 8 0 sg inp ao i Hi').
    + rewrite Sbs. lia.
    + rewrite Sins. change (RtDeflate14.d_cfg (MEntryG.rt_entryg G w 15 8 0 sg inp ao)) with (cf_geom_g w 0 15 8 sg).
      change (Chunk.dg_w_size (cf_geom_g w 0 15 8 sg)) with (Z.shiftl 1 15). rewrite Z.shiftl_1_l. lia.
    + exact Sma.
    + rewrite Sml. unfold Chunk.MIN_MATCH. lia.
    + rewrite Spl. unfold Chunk.MIN_MATCH. lia.
  - left. split; [left; exact Hmt|].
    change (RtDeflate14.d_cfg (MEntryG.rt_entryg G w 15 8 lv sg inp ao)) with (cf_geom_g w lv 15 8 sg). rewrite Hlv.
      lia.
Qed.

(** ** 3. The empty call is the init pair *)

Lemma es_eq : forall w lv sg, MEntryG.s5_entryg RtM0DZero.G0 w 15 8 lv sg [] 0 = MEntryG.dinitG RtM0DZero.G0 w 15 8 lv
  sg.
Proof. intros w lv sg. reflexivity. Qed.

Lemma et_eq : forall w lv sg,
  MEntryG.rt_entryg RtM0DZero.G0 w 15 8 lv sg [] 0 = RtDeflate14.deflate_reset (cf_geom_g w lv 15 8 sg) w.
Proof. intros w lv sg. unfold MEntryG.rt_entryg. rewrite (RtM0DZero.rt_t0g_G0 w lv sg). reflexivity. Qed.

(** ** 4. [rbi] at deflateInit2's state *)

Theorem rbi_init : forall w lv sg, 0 <= w <= 2 -> 0 <= lv <= 9 -> 0 <= sg <= 4 ->
  rbi (MEntryG.dinitG RtM0DZero.G0 w 15 8 lv sg) (RtDeflate14.deflate_reset (cf_geom_g w lv 15 8 sg) w) [] [].
Proof.
  intros w lv sg Hw Hl Hs.
  assert (Hq : Dinv6.dinvq6 (MEntryG.dinitG RtM0DZero.G0 w 15 8 lv sg)).
  { split; [apply DJunk6.dinv6_init; assumption | apply DJunk6.dinit_QZ6]. }
  split.
  { rewrite <- (es_eq w lv sg), <- (et_eq w lv sg).
    exact (MEntryG.dm_entry_g RtM0DZero.G0 w 15 8 lv sg [] 0 ltac:(lia) Hl (Forall_nil _)). }
  split.
  { rewrite <- (et_eq w lv sg). apply rt_bi_entry_g; [exact Hw | exact Hl | exact Hs | cbv; reflexivity]. }
  split; [apply RtParamsBs.bs_init|].
  split.
  { rewrite <- (es_eq w lv sg). apply em_core_bl_to_w.
    apply em_core_bl_g; [exact Hw | exact Hl | exact Hs | constructor | cbv; reflexivity | lia]. }
  split; [exact (st4_of_dinvq6 _ Hq) | exact Hq].
Qed.
