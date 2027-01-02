(** * Bridge.DEmit.DEntryGzS — the gzio / minigzip deflate entry at every level and strategy, in J2-M4 r3's terms
      (g-residue, 2026-11-03, for minigzip S3)

    deflateInit2(lv, 8, 31, 8, sg) over ANY malloc junk, with the first deflate call installed
    ([MEntryGz.s5_gz_entrys] / [MEntryGz.rt_gz_entrys]), meets every premise of M4 r3's step
    ([IRelCallL0.M4b_call_r3]):
    - [dst_rel] with nothing before: [MEntryGz.dm_entry_gz_s];
    - RT's [rt_bi]: [MEntryGz.dm_entry_gz_mt_s] at levels 1-9; [mt0_inv] at level 0, whose idle view is
      IRelParamsF2's [mt_idle_cfg];
    - S5's [em_core_bl]: BrTopDefs' [em_inv_of_DC] at levels 1-9; at level 0 [em_core_b0], whose level-1 view has
      the level-1 entry's [em_view] ([em_core] reads no configuration number);
    - GZIP_STATE, the room.
    [gz_m4_entry] packs them; [gz_m4_first] runs the first call through [IRelCallL0T.m4b_call_r3].  The RT side
    starts at the junk entry [rt_gz_t0s] (RT's reset with S5's junk copied in), not at defl_new's clean state. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require DeflateState DeflateLz Deflate DeflateSafe
  RefDeflSafeI1 RefDeflSafeI2 RefDeflSafeI5b.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Base Chunk ZBitsOut Trees Deflate.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require ZRepro.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge Require Import IRelArr IRelDefl S5Fields IRelCall IRelCallC IRelCallF
  IRelCallR2 IRelCallL0 IRelCallL0T IRelParamsF2.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge.DEmit Require Import DEmitDefs BrTopDefs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge.DMatch Require Import DMatchDefs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge.DMatch Require MEntry MEntryGz.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge.Risk Require MsDefs.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Module TI1 := OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z.RefDeflSafeI1.
Module TI2 := OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z.RefDeflSafeI2.
Module TSf := OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z.DeflateSafe.
Module TDf := OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z.Deflate.
Module TI5b := OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z.RefDeflSafeI5b.
Module EG := OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge.DMatch.MEntryGz.

(** S5's side conditions at the entry (DTopGz's [gz_s5_entry_facts] at strategy [sg]). *)
Lemma gz_s5_entry_facts_s : forall G lv sg inp ao, 0 <= lv <= 9 -> 0 <= sg <= 4 ->
  Forall (fun b => 0 <= b < 256) inp -> Chunk.zlen inp < ZRepro.ZR_MAX_INPUT -> 0 < ao < 2 ^ 32 ->
  TI2.C0OK' (EG.s5_gz_calls G lv sg inp ao)
  /\ TI1.DC (EG.s5_gz_calls G lv sg inp ao) (EG.s5_gz_entrys G lv sg inp ao)
  /\ DS.cs_total_out (EG.s5_gz_calls G lv sg inp ao) + DS.cs_avail_out (EG.s5_gz_calls G lv sg inp ao)
     + 2 ^ 17 < 2 ^ 64
  /\ 0 < DS.cs_avail_out (EG.s5_gz_calls G lv sg inp ao)
  /\ DS.ds_status (EG.s5_gz_entrys G lv sg inp ao) = DS.GZIP_STATE
  /\ DS.ds_pending (EG.s5_gz_entrys G lv sg inp ao) = 0
  /\ DS.ds_sym_next (EG.s5_gz_entrys G lv sg inp ao) = 0
  /\ DS.ds_lookahead (EG.s5_gz_entrys G lv sg inp ao) = 0
  /\ DS.ds_bi_valid (EG.s5_gz_entrys G lv sg inp ao) = 0
  /\ DS.ds_strstart (EG.s5_gz_entrys G lv sg inp ao) = 0
  /\ DS.ds_block_start (EG.s5_gz_entrys G lv sg inp ao) = 0.
Proof.
  intros G lv sg inp ao Hl Hs Hb Hcap Hao.
  set (zc := mkZCall (map (fun v => v mod 256) inp) ao (DS.zstrm_of_cs (DS.ds_strm (EG.dinitG2s G lv sg)))).
  assert (Hz : DS.zstrm_of_cs (DS.ds_strm (EG.dinitG2s G lv sg)) = mkZS 0 0 0 2 (-1)) by reflexivity.
  assert (Hzc : TSf.dcall_wf zc).
  { unfold TSf.dcall_wf, zc. cbn [zc_strm zc_avail_out zc_input]. rewrite Hz.
    split; [unfold TSf.zstrm_okP; cbn [zs_total_in zs_total_out zs_adler zs_data_type]; lia|].
    split; [lia|].
    rewrite (EG.map_mod_bytes inp Hb).
    split; [|exact Hb].
    change (zlength inp) with (Chunk.zlen inp). unfold ZRepro.ZR_MAX_INPUT in Hcap. lia. }
  split; [exact (TI2.C0OK'_of_call zc Hzc)|].
  split.
  { split.
    - apply TI1.DD_set_strm. unfold EG.dinitG2s. apply TI5b.dFg_DD; lia.
    - exact (TI1.SV_entry (EG.dinitG2s G lv sg) zc Hzc). }
  change (DS.cs_total_out (EG.s5_gz_calls G lv sg inp ao)) with 0.
  change (DS.cs_avail_out (EG.s5_gz_calls G lv sg inp ao)) with ao.
  split; [lia|]. split; [lia|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|]. split; reflexivity.
Qed.

(** [em_inv] at the entry, levels 1-9. *)
Lemma gz_em_inv_s : forall G lv sg inp ao, 1 <= lv <= 9 -> 0 <= sg <= 4 ->
  Forall (fun b => 0 <= b < 256) inp -> Chunk.zlen inp < ZRepro.ZR_MAX_INPUT -> 0 < ao < 2 ^ 32 ->
  em_inv (EG.s5_gz_entrys G lv sg inp ao).
Proof.
  intros G lv sg inp ao Hl Hs Hb Hcap Hao.
  destruct (gz_s5_entry_facts_s G lv sg inp ao ltac:(lia) Hs Hb Hcap Hao)
    as (HC0 & HDC & Hroom & _ & _ & Hp & Hsn & _).
  apply (em_inv_of_DC (EG.s5_gz_calls G lv sg inp ao) _ (TI2.c0'_ok _ HC0) HDC Hp Hsn); [| exact Hroom].
  change (DS.ds_level (EG.s5_gz_entrys G lv sg inp ao)) with lv. lia.
Qed.

(** S5's [em_core_bl] at the entry: [em_core_b] at levels 1-9, [em_core_b0] at level 0. *)
Lemma gz_em_core_bl : forall G lv sg inp ao, 0 <= lv <= 9 -> 0 <= sg <= 4 ->
  Forall (fun b => 0 <= b < 256) inp -> Chunk.zlen inp < ZRepro.ZR_MAX_INPUT -> 0 < ao < 2 ^ 32 ->
  em_core_bl (EG.s5_gz_entrys G lv sg inp ao).
Proof.
  intros G lv sg inp ao Hl Hs Hb Hcap Hao.
  destruct (Z.eq_dec lv 0) as [->|Hn0].
  - right.
    destruct (gz_s5_entry_facts_s G 0 sg inp ao ltac:(lia) Hs Hb Hcap Hao)
      as (_ & _ & _ & _ & _ & _ & Hsn & _ & Hbv & _).
    pose proof (gz_em_inv_s G 1 sg inp ao ltac:(lia) Hs Hb Hcap Hao) as He1.
    assert (Hv : em_view (DS.set_level (EG.s5_gz_entrys G 0 sg inp ao) 1) = em_view (EG.s5_gz_entrys G 1 sg inp ao))
      by reflexivity.
    constructor.
    + reflexivity.
    + exact (em_core_b_of _ (em_inv_frame _ _ Hv He1)).
    + exact Hsn.
    + rewrite Hbv. lia.
  - left. exact (em_core_b_of _ (gz_em_inv_s G lv sg inp ao ltac:(lia) Hs Hb Hcap Hao)).
Qed.

(** RT's [rt_bi] at the entry: [mt_inv] at levels 1-9, [mt0_inv] at level 0. *)
Lemma gz_rt_bi : forall G lv sg inp ao, 0 <= lv <= 9 -> 0 <= sg <= 4 -> Chunk.zlen inp < 67108864 ->
  rt_bi (EG.rt_gz_entrys G lv sg inp ao).
Proof.
  intros G lv sg inp ao Hl Hs Hcap.
  pose proof (EG.dm_entry_gz_mt_s G lv sg inp ao Hl Hs Hcap) as Hmt.
  assert (Hlv : RC.dg_level (cf_geom_s 2 lv sg) = lv)
    by (unfold cf_geom_s, RC.defl_geom_wrap; cbn [RC.dg_level]; apply MEntry.m_zdefl_level; lia).
  destruct (Z.eq_dec lv 0) as [E0|Hn0].
  - subst lv. right. left.
    destruct (EG.rt_gz_scalars G 0 sg inp ao) as (Ss & Sla & Sbs & Sins & Sml & Spl & Sma & Shw & Sws).
    assert (Em : RT.ts_matches (RD.d_ts (EG.rt_gz_entrys G 0 sg inp ao)) = 0) by reflexivity.
    constructor.
    + change (RD.d_cfg (EG.rt_gz_entrys G 0 sg inp ao)) with (cf_geom_s 2 0 sg). exact Hlv.
    + exact Sla.
    + exact (mt_idle_cfg (EG.rt_gz_entrys G 0 sg inp ao) 0 sg Hmt ltac:(lia) ltac:(unfold RT.Z_FIXED; lia)).
    + unfold chain_m. cbv zeta. rewrite Em.
      split; [lia|]. split; [| intros E; discriminate E].
      intros _. unfold MsDefs.ms_chain_ok. split.
      * intros i Hi. rewrite (EG.rt_gz_head G 0 sg inp ao i Hi). unfold RD.NIL. split; [lia | left; reflexivity].
      * exists (fun _ => False). unfold MsDefs.ms_prev_cl. split; [|intros q Hq; destruct Hq].
        intros i Hi. left. exact (EG.rt_gz_head G 0 sg inp ao i Hi).
    + rewrite Sbs. lia.
    + rewrite Sins. change (RD.d_cfg (EG.rt_gz_entrys G 0 sg inp ao)) with (cf_geom_s 2 0 sg).
      change (RC.dg_w_size (cf_geom_s 2 0 sg)) with 32768. lia.
    + exact Sma.
    + rewrite Sml. unfold RC.MIN_MATCH. lia.
    + rewrite Spl. unfold RC.MIN_MATCH. lia.
  - left. split; [left; exact Hmt|].
    change (RD.d_cfg (EG.rt_gz_entrys G lv sg inp ao)) with (cf_geom_s 2 lv sg). rewrite Hlv. lia.
Qed.

(** Everything M4 r3's step asks of a related pair, at the entry. *)
Theorem gz_m4_entry : forall G lv sg inp ao, 0 <= lv <= 9 -> 0 <= sg <= 4 ->
  Forall (fun b => 0 <= b < 256) inp -> Chunk.zlen inp < 67108864 -> 0 < ao < 2 ^ 32 ->
  dst_rel (EG.s5_gz_entrys G lv sg inp ao) (EG.rt_gz_entrys G lv sg inp ao) [] []
  /\ rt_bi (EG.rt_gz_entrys G lv sg inp ao)
  /\ em_core_bl (EG.s5_gz_entrys G lv sg inp ao)
  /\ DS.ds_status (EG.s5_gz_entrys G lv sg inp ao) = DS.GZIP_STATE
  /\ 0 < DS.cs_avail_out (DS.ds_strm (EG.s5_gz_entrys G lv sg inp ao))
  /\ DS.cs_total_out (DS.ds_strm (EG.s5_gz_entrys G lv sg inp ao))
     + DS.cs_avail_out (DS.ds_strm (EG.s5_gz_entrys G lv sg inp ao)) + 2 ^ 17 < 2 ^ 64.
Proof.
  intros G lv sg inp ao Hl Hs Hb Hcap Hao.
  assert (Hcap' : Chunk.zlen inp < ZRepro.ZR_MAX_INPUT) by (unfold ZRepro.ZR_MAX_INPUT; lia).
  destruct (gz_s5_entry_facts_s G lv sg inp ao Hl Hs Hb Hcap' Hao)
    as (_ & _ & Hroom & Hao' & Hgz & _).
  split; [exact (EG.dm_entry_gz_s G lv sg inp ao Hl Hb)|].
  split; [exact (gz_rt_bi G lv sg inp ao Hl Hs Hcap)|].
  split; [exact (gz_em_core_bl G lv sg inp ao Hl Hs Hb Hcap' Hao)|].
  split; [exact Hgz|].
  split; [exact Hao'| exact Hroom].
Qed.

(** The session's first deflate call, Z_NO_FLUSH or Z_FINISH, from the entry: M4 r3's step. *)
Theorem gz_m4_first : forall G lv sg inp ao flush, 0 <= lv <= 9 -> 0 <= sg <= 4 ->
  Forall (fun b => 0 <= b < 256) inp -> Chunk.zlen inp < 67108864 -> 0 < ao < 2 ^ 32 ->
  (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
  exists code t', RD.deflate flush (EG.rt_gz_entrys G lv sg inp ao) = RD.DfRet code t'
    /\ snd (TDf.deflate_core (EG.s5_gz_entrys G lv sg inp ao) flush) = code
    /\ dst_rel (fst (TDf.deflate_core (EG.s5_gz_entrys G lv sg inp ao) flush)) t' [] []
    /\ rt_bi t' /\ em_core_bl (fst (TDf.deflate_core (EG.s5_gz_entrys G lv sg inp ao) flush)).
Proof.
  intros G lv sg inp ao flush Hl Hs Hb Hcap Hao Hfl.
  destruct (gz_m4_entry G lv sg inp ao Hl Hs Hb Hcap Hao) as (Hrel & Hbi & Hem & Hgz & Hao' & Hroom).
  exact (m4b_call_r3 _ _ [] [] flush Hfl Hrel Hbi Hem (or_intror (or_intror (or_intror Hgz))) Hao' Hroom).
Qed.
