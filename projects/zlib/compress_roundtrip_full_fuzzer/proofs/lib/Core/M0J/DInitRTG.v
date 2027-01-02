(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * M0J.DInitRTG — M0 deflate at every deflateInit2 geometry (              ,           , r0, NEW): the call-step
    relation [DCallRTG.rbiG wb9 ml] at deflateInit2's state, at every wrapper (0 raw, 1 zlib, 2 gzip), windowBits
    9..15 (after the 8 -> 9 bump), memLevel 1..9, level 0..9, strategy 0..4.

    M0J.DInitRT's route at (wb9, ml): MEntryG's entry facts at the call-installed pair with no input and no room
    (already general: [dm_entry_g], [dm_entry_g_mt] at [geom_ok]), carried back to the init pair by [es_eqG] (by
    conversion) and [et_eqG] (ZL2W.RtM0DZeroG.rt_t0g_G0G).  S5's emitter facts are BrTopDefs' [em_inv_of_DC_g] (the
    _w forms: no lit_bufsize floor).  The kit's DD at the init state is the one named premise [DJunk6G.DFG_DD_ALL]
    (Z/RefDeflSafeI5b.dFg_DD once its H2 is widened to memLevel 1..9).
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.RtM0DZeroG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.Dinv6G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.DJunk6G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.DCallRT.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.DCallRTG.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


Section InitG.
  Hypothesis HDD : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DJunk6G.DFG_DD_ALL.

  (** ** 1. S5's entry facts at every accepted setting *)
  Lemma entry_facts_gG : forall G w wb ml lv sg inp ao, 0 <= w <= 2 -> 9 <= wb <= 15 -> 1 <= ml <= 9 ->
    0 <= lv <= 9 -> 0 <= sg <= 4 ->
    Forall (fun b => 0 <= b < 256) inp -> Chunk.zlen inp < 2 ^ 31 -> 0 <= ao < 2 ^ 31 ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflSafeI2.C0OK' (MEntryG.s5_callg G w wb
      ml lv sg inp ao)
    /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflSafeI1.DC (MEntryG.s5_callg G w wb
      ml lv sg inp ao) (MEntryG.s5_entryg G w wb ml lv sg inp ao)
    /\ ubsan_halts.Z.DeflateState.cs_total_out (MEntryG.s5_callg G w wb ml lv sg inp ao) +
      ubsan_halts.Z.DeflateState.cs_avail_out (MEntryG.s5_callg G w wb ml lv sg inp ao)
       + 2 ^ 17 < 2 ^ 64
    /\ ubsan_halts.Z.DeflateState.ds_pending (MEntryG.s5_entryg G w wb ml lv sg inp ao) = 0
    /\ ubsan_halts.Z.DeflateState.ds_sym_next (MEntryG.s5_entryg G w wb ml lv sg inp ao) = 0
    /\ ubsan_halts.Z.DeflateState.ds_bi_valid (MEntryG.s5_entryg G w wb ml lv sg inp ao) = 0.
  Proof using HDD.
    intros G w wb ml lv sg inp ao Hw Hwb Hml Hl Hs Hb Hcap Hao.
    set (zc := mkZCall (map (fun v => v mod 256) inp) ao (ubsan_halts.Z.DeflateState.zstrm_of_cs
      (ubsan_halts.Z.DeflateState.ds_strm (MEntryG.dinitG G w wb ml lv sg)))).
    assert (Hzok : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateSafe.zstrm_okP
      (ubsan_halts.Z.DeflateState.zstrm_of_cs (ubsan_halts.Z.DeflateState.ds_strm (MEntryG.dinitG G w wb ml lv sg)))).
    { pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DJunk6G.dinv6G_init HDD 0%N 1%N 2%N
      3%N 4%N (G 0%N) (G 1%N) (G 2%N) (G 3%N) (G 4%N)
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Bridge.DMatch.MEntryGz.cs0g w wb ml
                    lv sg Hw Hwb Hml Hl Hs) as (_ & _ & Z). exact Z. }
    assert (Hzc : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateSafe.dcall_wf zc).
    { unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateSafe.dcall_wf, zc. cbn
      [zc_strm zc_avail_out zc_input].
      split; [exact Hzok|]. split; [lia|].
      rewrite (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Bridge.DMatch.MEntryGz.map_mod_bytes inp
        Hb). split; [|exact Hb].
      change (zlength inp) with (Chunk.zlen inp). lia. }
    split; [exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflSafeI2.C0OK'_of_call zc
      Hzc)|].
    split.
    { split.
      - apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflSafeI1.DD_set_strm. unfold
        MEntryG.dinitG. apply HDD; lia.
      - exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflSafeI1.SV_entry
        (MEntryG.dinitG G w wb ml lv sg) zc Hzc). }
    change (ubsan_halts.Z.DeflateState.cs_total_out (MEntryG.s5_callg G w wb ml lv sg inp ao)) with 0.
    change (ubsan_halts.Z.DeflateState.cs_avail_out (MEntryG.s5_callg G w wb ml lv sg inp ao)) with ao.
    split; [lia|]. split; [reflexivity|]. split; reflexivity.
  Qed.

  Lemma em_inv_w_gG : forall G w wb ml lv sg inp ao, 0 <= w <= 2 -> 9 <= wb <= 15 -> 1 <= ml <= 9 ->
    1 <= lv <= 9 -> 0 <= sg <= 4 ->
    Forall (fun b => 0 <= b < 256) inp -> Chunk.zlen inp < 2 ^ 31 -> 0 <= ao < 2 ^ 31 ->
    em_inv_w (MEntryG.s5_entryg G w wb ml lv sg inp ao).
  Proof using HDD.
    intros G w wb ml lv sg inp ao Hw Hwb Hml Hl Hs Hb Hcap Hao.
    destruct (entry_facts_gG G w wb ml lv sg inp ao Hw Hwb Hml ltac:(lia) Hs Hb Hcap Hao) as (HC0 & HDC & Hroom & Hp & Hsn & _).
    apply (em_inv_of_DC_g (MEntryG.s5_callg G w wb ml lv sg inp ao) _
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflSafeI2.c0'_ok _ HC0) HDC Hp Hsn);
      [| exact Hroom].
    change (ubsan_halts.Z.DeflateState.ds_level (MEntryG.s5_entryg G w wb ml lv sg inp ao)) with lv. lia.
  Qed.

  Lemma em_core_bl_w_gG : forall G w wb ml lv sg inp ao, 0 <= w <= 2 -> 9 <= wb <= 15 -> 1 <= ml <= 9 ->
    0 <= lv <= 9 -> 0 <= sg <= 4 ->
    Forall (fun b => 0 <= b < 256) inp -> Chunk.zlen inp < 2 ^ 31 -> 0 <= ao < 2 ^ 31 ->
    em_core_bl_w (MEntryG.s5_entryg G w wb ml lv sg inp ao).
  Proof using HDD.
    intros G w wb ml lv sg inp ao Hw Hwb Hml Hl Hs Hb Hcap Hao.
    destruct (Z.eq_dec lv 0) as [->|Hn0].
    - right.
      destruct (entry_facts_gG G w wb ml 0 sg inp ao Hw Hwb Hml ltac:(lia) Hs Hb Hcap Hao) as (_ & _ & _ & _ & Hsn & Hbv).
      pose proof (em_inv_w_gG G w wb ml 1 sg inp ao Hw Hwb Hml ltac:(lia) Hs Hb Hcap Hao) as He1.
      assert (Hv : em_view (ubsan_halts.Z.DeflateState.set_level (MEntryG.s5_entryg G w wb ml 0 sg inp ao) 1)
                   = em_view (MEntryG.s5_entryg G w wb ml 1 sg inp ao)) by reflexivity.
      constructor.
      + reflexivity.
      + exact (em_core_b_of_g _ (em_inv_w_frame _ _ Hv He1)).
      + exact Hsn.
      + rewrite Hbv. lia.
    - left. exact (em_core_b_of_g _ (em_inv_w_gG G w wb ml lv sg inp ao Hw Hwb Hml ltac:(lia) Hs Hb Hcap Hao)).
  Qed.
End InitG.

(** ** 2. RT's [rt_bi_g] at the entry: [mt_inv_g] at levels 1-9, [mt0_inv_g] at level 0, at (wb, ml) *)
Lemma cfg_level_gG : forall w lv wb ml sg, 0 <= lv <= 9 -> Chunk.dg_level (cf_geom_g w lv wb ml sg) = lv.
Proof. intros w lv wb ml sg Hl. unfold cf_geom_g, Chunk.defl_geom_wrap; cbn [Chunk.dg_level]. apply
  MEntry.m_zdefl_level; lia. Qed.

Lemma rt_bi_entry_gG : forall G w wb ml lv sg inp ao, geom_ok wb ml -> 0 <= w <= 2 -> 0 <= lv <= 9 -> 0 <= sg <= 4 ->
  Chunk.zlen inp < 67108864 -> rt_bi_g wb ml (MEntryG.rt_entryg G w wb ml lv sg inp ao).
Proof.
  intros G w wb ml lv sg inp ao Hg Hw Hl Hs Hcap.
  pose proof Hg as (Hwb & Hml).
  pose proof (MEntryG.dm_entry_g_mt G w wb ml lv sg inp ao Hg Hw Hl Hs Hcap) as Hmt.
  pose proof (cfg_level_gG w lv wb ml sg Hl) as Hlv.
  destruct (Z.eq_dec lv 0) as [E0|Hn0].
  - subst lv. right. left.
    destruct (MEntryG.rt_g_scalars G w wb ml 0 sg inp ao) as (Ss & Sla & Sbs & Sins & Sml & Spl & Sma & Shw & Sws).
    assert (Em : PngModel.Trees.ts_matches (RtDeflate14.d_ts (MEntryG.rt_entryg G w wb ml 0 sg inp ao)) = 0) by
      reflexivity.
    constructor.
    + change (RtDeflate14.d_cfg (MEntryG.rt_entryg G w wb ml 0 sg inp ao)) with (cf_geom_g w 0 wb ml sg). exact Hlv.
    + exact Sla.
    + exact (mt_idle_cfg_g wb ml (MEntryG.rt_entryg G w wb ml 0 sg inp ao) 0 sg Hmt ltac:(lia) ltac:(unfold
      PngModel.Trees.Z_FIXED; lia)
               eq_refl).
    + unfold chain_m. cbv zeta. rewrite Em.
      split; [lia|]. split; [| intros E; discriminate E].
      intros _. unfold MsDefs.ms_chain_ok. split.
      * intros i Hi. assert (Hi' : 0 <= i < Z.shiftl 1 (ml + 7)) by exact Hi.
        rewrite (MEntryG.rt_g_head G w wb ml 0 sg inp ao i Hi'). unfold RtDeflate14.NIL. split; [lia | left;
          reflexivity].
      * exists (fun _ => False). unfold MsDefs.ms_prev_cl. split; [|intros q Hq; destruct Hq].
        intros i Hi. left. assert (Hi' : 0 <= i < Z.shiftl 1 (ml + 7)) by exact Hi.
        exact (MEntryG.rt_g_head G w wb ml 0 sg inp ao i Hi').
    + rewrite Sbs. lia.
    + rewrite Sins. change (RtDeflate14.d_cfg (MEntryG.rt_entryg G w wb ml 0 sg inp ao)) with (cf_geom_g w 0 wb ml sg).
      change (Chunk.dg_w_size (cf_geom_g w 0 wb ml sg)) with (Z.shiftl 1 wb). rewrite Z.shiftl_1_l.
      pose proof (Z.pow_pos_nonneg 2 wb ltac:(lia) ltac:(lia)). lia.
    + exact Sma.
    + rewrite Sml. unfold Chunk.MIN_MATCH. lia.
    + rewrite Spl. unfold Chunk.MIN_MATCH. lia.
  - left. split; [left; exact Hmt|].
    change (RtDeflate14.d_cfg (MEntryG.rt_entryg G w wb ml lv sg inp ao)) with (cf_geom_g w lv wb ml sg). rewrite Hlv.
      lia.
Qed.

(** ** 3. The empty call is the init pair *)
Lemma es_eqG : forall w wb ml lv sg, MEntryG.s5_entryg RtM0DZero.G0 w wb ml lv sg [] 0 = MEntryG.dinitG RtM0DZero.G0 w
  wb ml lv sg.
Proof. intros w wb ml lv sg. reflexivity. Qed.

Lemma et_eqG : forall w wb ml lv sg,
  MEntryG.rt_entryg RtM0DZero.G0 w wb ml lv sg [] 0 = RtDeflate14.deflate_reset (cf_geom_g w lv wb ml sg) w.
Proof. intros w wb ml lv sg. unfold MEntryG.rt_entryg. rewrite
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtM0DZeroG.rt_t0g_G0G w wb ml lv sg). reflexivity.
  Qed.

(** ** 4. [rbiG] at deflateInit2's state, every accepted setting *)
Theorem rbiG_init : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DJunk6G.DFG_DD_ALL -> forall w wb
  ml lv sg, 0 <= w <= 2 -> 9 <= wb <= 15 -> 1 <= ml <= 9 ->
  0 <= lv <= 9 -> 0 <= sg <= 4 ->
  rbiG wb ml (MEntryG.dinitG RtM0DZero.G0 w wb ml lv sg) (RtDeflate14.deflate_reset (cf_geom_g w lv wb ml sg) w) [] [].
Proof.
  intros HDD w wb ml lv sg Hw Hwb Hml Hl Hs.
  assert (Hq : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.Dinv6G.dinvq6G (MEntryG.dinitG
    RtM0DZero.G0 w wb ml lv sg)).
  { split; [apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DJunk6G.dinv6G_init HDD);
    assumption | apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DJunk6G.dinit_QZ6G]. }
  split.
  { rewrite <- (es_eqG w wb ml lv sg), <- (et_eqG w wb ml lv sg).
    exact (MEntryG.dm_entry_g RtM0DZero.G0 w wb ml lv sg [] 0 ltac:(lia) Hl (Forall_nil _)). }
  split.
  { rewrite <- (et_eqG w wb ml lv sg). apply rt_bi_entry_gG;
      [unfold geom_ok; lia | exact Hw | exact Hl | exact Hs | cbv; reflexivity]. }
  split; [apply RtParamsBs.bs_init|].
  split.
  { rewrite <- (es_eqG w wb ml lv sg).
    apply (em_core_bl_w_gG HDD); [exact Hw | exact Hwb | exact Hml | exact Hl | exact Hs | constructor | cbv; reflexivity | lia]. }
  split; [exact (st4_of_dinvq6G _ Hq) | exact Hq].
Qed.
