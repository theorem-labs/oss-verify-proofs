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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch Require Import DMatchDefsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DEmit Require Import DEmitDefsG DEmitDefsG2 DEmitIfaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require DeflateState Deflate DeflateSafe RefDeflSafeI1 RefDeflSafeI2
  RefDeflSafeI5b.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Bridge.IRelArr asan_agrees.Bridge.IRelDefl asan_agrees.Bridge.IRelCall asan_agrees.Bridge.IRelCallC asan_agrees.Bridge.IRelCallR2 asan_agrees.Bridge.IRelCallL0
  asan_agrees.Bridge.IRelParamsF2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DEmit Require Import DEmitDefs BrTopDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch Require Import DMatchDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch Require MEntry MEntryGz MEntryG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.Risk Require MsDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.RtParamsBs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DZero.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.M0J.Dinv6.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DJunk6.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DCallRT.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Module MEG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch.MEntryG.
(* kitfix4 alias stage: Module MEGz := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch.MEntryGz expanded *)
Module MZ := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DZero.
(* kitfix4 alias stage: Module TI1 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefDeflSafeI1 expanded *)
(* kitfix4 alias stage: Module TI2 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefDeflSafeI2 expanded *)
(* kitfix4 alias stage: Module TI5b := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefDeflSafeI5b expanded *)
(* kitfix4 alias stage: Module TSf := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateSafe expanded *)

(** ** 1. S5's entry facts at any wrapper (DEntryGzS at wrap 2, generalised) *)

Lemma entry_facts_g : forall G w lv sg inp ao, 0 <= w <= 2 -> 0 <= lv <= 9 -> 0 <= sg <= 4 ->
  Forall (fun b => 0 <= b < 256) inp -> Chunk.zlen inp < 2 ^ 31 -> 0 <= ao < 2 ^ 31 ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefDeflSafeI2.C0OK' (MEG.s5_callg G w 15 8 lv sg inp ao)
  /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefDeflSafeI1.DC (MEG.s5_callg G w 15 8 lv sg inp ao) (MEG.s5_entryg G w 15 8 lv sg inp ao)
  /\ DS.cs_total_out (MEG.s5_callg G w 15 8 lv sg inp ao) + DS.cs_avail_out (MEG.s5_callg G w 15 8 lv sg inp ao)
     + 2 ^ 17 < 2 ^ 64
  /\ DS.ds_pending (MEG.s5_entryg G w 15 8 lv sg inp ao) = 0
  /\ DS.ds_sym_next (MEG.s5_entryg G w 15 8 lv sg inp ao) = 0
  /\ DS.ds_bi_valid (MEG.s5_entryg G w 15 8 lv sg inp ao) = 0.
Proof.
  intros G w lv sg inp ao Hw Hl Hs Hb Hcap Hao.
  set (zc := mkZCall (map (fun v => v mod 256) inp) ao (DS.zstrm_of_cs (DS.ds_strm (MEG.dinitG G w 15 8 lv sg)))).
  assert (Hzok : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateSafe.zstrm_okP (DS.zstrm_of_cs (DS.ds_strm (MEG.dinitG G w 15 8 lv sg)))).
  { pose proof (DJunk6.dinv6_init 0%N 1%N 2%N 3%N 4%N (G 0%N) (G 1%N) (G 2%N) (G 3%N) (G 4%N) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch.MEntryGz.cs0g w lv sg
                  Hw Hl Hs) as (_ & _ & _ & _ & _ & Z). exact Z. }
  assert (Hzc : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateSafe.dcall_wf zc).
  { unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateSafe.dcall_wf, zc. cbn [zc_strm zc_avail_out zc_input].
    split; [exact Hzok|]. split; [lia|].
    rewrite (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch.MEntryGz.map_mod_bytes inp Hb). split; [|exact Hb].
    change (zlength inp) with (Chunk.zlen inp). lia. }
  split; [exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefDeflSafeI2.C0OK'_of_call zc Hzc)|].
  split.
  { split.
    - apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefDeflSafeI1.DD_set_strm. unfold MEG.dinitG. apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefDeflSafeI5b.dFg_DD; lia.
    - exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefDeflSafeI1.SV_entry (MEG.dinitG G w 15 8 lv sg) zc Hzc). }
  change (DS.cs_total_out (MEG.s5_callg G w 15 8 lv sg inp ao)) with 0.
  change (DS.cs_avail_out (MEG.s5_callg G w 15 8 lv sg inp ao)) with ao.
  split; [lia|]. split; [reflexivity|]. split; reflexivity.
Qed.

Lemma em_inv_g : forall G w lv sg inp ao, 0 <= w <= 2 -> 1 <= lv <= 9 -> 0 <= sg <= 4 ->
  Forall (fun b => 0 <= b < 256) inp -> Chunk.zlen inp < 2 ^ 31 -> 0 <= ao < 2 ^ 31 ->
  em_inv (MEG.s5_entryg G w 15 8 lv sg inp ao).
Proof.
  intros G w lv sg inp ao Hw Hl Hs Hb Hcap Hao.
  destruct (entry_facts_g G w lv sg inp ao Hw ltac:(lia) Hs Hb Hcap Hao) as (HC0 & HDC & Hroom & Hp & Hsn & _).
  apply (em_inv_of_DC (MEG.s5_callg G w 15 8 lv sg inp ao) _ (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefDeflSafeI2.c0'_ok _ HC0) HDC Hp Hsn);
    [| exact Hroom | change (DS.ds_lit_bufsize (MEG.s5_entryg G w 15 8 lv sg inp ao)) with 16384; lia].
  change (DS.ds_level (MEG.s5_entryg G w 15 8 lv sg inp ao)) with lv. lia.
Qed.

Lemma em_core_bl_g : forall G w lv sg inp ao, 0 <= w <= 2 -> 0 <= lv <= 9 -> 0 <= sg <= 4 ->
  Forall (fun b => 0 <= b < 256) inp -> Chunk.zlen inp < 2 ^ 31 -> 0 <= ao < 2 ^ 31 ->
  em_core_bl (MEG.s5_entryg G w 15 8 lv sg inp ao).
Proof.
  intros G w lv sg inp ao Hw Hl Hs Hb Hcap Hao.
  destruct (Z.eq_dec lv 0) as [->|Hn0].
  - right.
    destruct (entry_facts_g G w 0 sg inp ao Hw ltac:(lia) Hs Hb Hcap Hao) as (_ & _ & _ & _ & Hsn & Hbv).
    pose proof (em_inv_g G w 1 sg inp ao Hw ltac:(lia) Hs Hb Hcap Hao) as He1.
    assert (Hv : em_view (DS.set_level (MEG.s5_entryg G w 15 8 0 sg inp ao) 1) = em_view (MEG.s5_entryg G w 15 8 1 sg inp ao))
      by reflexivity.
    constructor.
    + reflexivity.
    + exact (em_core_b_of _ (em_inv_frame _ _ Hv He1)).
    + exact Hsn.
    + rewrite Hbv. lia.
  - left. exact (em_core_b_of _ (em_inv_g G w lv sg inp ao Hw ltac:(lia) Hs Hb Hcap Hao)).
Qed.

(** ** 2. RT's [rt_bi_g] at the entry: [mt_inv_g] at levels 1-9, [mt0_inv_g] at level 0 *)

Lemma cfg_level_g : forall w lv sg, 0 <= lv <= 9 -> RC.dg_level (cf_geom_g w lv 15 8 sg) = lv.
Proof. intros w lv sg Hl. unfold cf_geom_g, RC.defl_geom_wrap; cbn [RC.dg_level]. apply MEntry.m_zdefl_level; lia. Qed.

Lemma rt_bi_entry_g : forall G w lv sg inp ao, 0 <= w <= 2 -> 0 <= lv <= 9 -> 0 <= sg <= 4 ->
  Chunk.zlen inp < 67108864 -> rt_bi_g 15 8 (MEG.rt_entryg G w 15 8 lv sg inp ao).
Proof.
  intros G w lv sg inp ao Hw Hl Hs Hcap.
  assert (Hg : geom_ok 15 8) by (unfold geom_ok; lia).
  pose proof (MEG.dm_entry_g_mt G w 15 8 lv sg inp ao Hg Hw Hl Hs Hcap) as Hmt.
  pose proof (cfg_level_g w lv sg Hl) as Hlv.
  destruct (Z.eq_dec lv 0) as [E0|Hn0].
  - subst lv. right. left.
    destruct (MEG.rt_g_scalars G w 15 8 0 sg inp ao) as (Ss & Sla & Sbs & Sins & Sml & Spl & Sma & Shw & Sws).
    assert (Em : RT.ts_matches (RD.d_ts (MEG.rt_entryg G w 15 8 0 sg inp ao)) = 0) by reflexivity.
    constructor.
    + change (RD.d_cfg (MEG.rt_entryg G w 15 8 0 sg inp ao)) with (cf_geom_g w 0 15 8 sg). exact Hlv.
    + exact Sla.
    + exact (mt_idle_cfg_g 15 8 (MEG.rt_entryg G w 15 8 0 sg inp ao) 0 sg Hmt ltac:(lia) ltac:(unfold RT.Z_FIXED; lia)
               eq_refl).
    + unfold chain_m. cbv zeta. rewrite Em.
      split; [lia|]. split; [| intros E; discriminate E].
      intros _. unfold MsDefs.ms_chain_ok. split.
      * intros i Hi. assert (Hi' : 0 <= i < Z.shiftl 1 (8 + 7)) by exact Hi.
        rewrite (MEG.rt_g_head G w 15 8 0 sg inp ao i Hi'). unfold RD.NIL. split; [lia | left; reflexivity].
      * exists (fun _ => False). unfold MsDefs.ms_prev_cl. split; [|intros q Hq; destruct Hq].
        intros i Hi. left. assert (Hi' : 0 <= i < Z.shiftl 1 (8 + 7)) by exact Hi.
        exact (MEG.rt_g_head G w 15 8 0 sg inp ao i Hi').
    + rewrite Sbs. lia.
    + rewrite Sins. change (RD.d_cfg (MEG.rt_entryg G w 15 8 0 sg inp ao)) with (cf_geom_g w 0 15 8 sg).
      change (RC.dg_w_size (cf_geom_g w 0 15 8 sg)) with (Z.shiftl 1 15). rewrite Z.shiftl_1_l. lia.
    + exact Sma.
    + rewrite Sml. unfold RC.MIN_MATCH. lia.
    + rewrite Spl. unfold RC.MIN_MATCH. lia.
  - left. split; [left; exact Hmt|].
    change (RD.d_cfg (MEG.rt_entryg G w 15 8 lv sg inp ao)) with (cf_geom_g w lv 15 8 sg). rewrite Hlv. lia.
Qed.

(** ** 3. The empty call is the init pair *)

Lemma es_eq : forall w lv sg, MEG.s5_entryg MZ.G0 w 15 8 lv sg [] 0 = MEG.dinitG MZ.G0 w 15 8 lv sg.
Proof. intros w lv sg. reflexivity. Qed.

Lemma et_eq : forall w lv sg,
  MEG.rt_entryg MZ.G0 w 15 8 lv sg [] 0 = RD.deflate_reset (cf_geom_g w lv 15 8 sg) w.
Proof. intros w lv sg. unfold MEG.rt_entryg. rewrite (MZ.rt_t0g_G0 w lv sg). reflexivity. Qed.

(** ** 4. [rbi] at deflateInit2's state *)

Theorem rbi_init : forall w lv sg, 0 <= w <= 2 -> 0 <= lv <= 9 -> 0 <= sg <= 4 ->
  rbi (MEG.dinitG MZ.G0 w 15 8 lv sg) (RD.deflate_reset (cf_geom_g w lv 15 8 sg) w) [] [].
Proof.
  intros w lv sg Hw Hl Hs.
  assert (Hq : Dinv6.dinvq6 (MEG.dinitG MZ.G0 w 15 8 lv sg)).
  { split; [apply DJunk6.dinv6_init; assumption | apply DJunk6.dinit_QZ6]. }
  split.
  { rewrite <- (es_eq w lv sg), <- (et_eq w lv sg).
    exact (MEG.dm_entry_g MZ.G0 w 15 8 lv sg [] 0 ltac:(lia) Hl (Forall_nil _)). }
  split.
  { rewrite <- (et_eq w lv sg). apply rt_bi_entry_g; [exact Hw | exact Hl | exact Hs | cbv; reflexivity]. }
  split; [apply RtParamsBs.bs_init|].
  split.
  { rewrite <- (es_eq w lv sg). apply em_core_bl_to_w.
    apply em_core_bl_g; [exact Hw | exact Hl | exact Hs | constructor | cbv; reflexivity | lia]. }
  split; [exact (st4_of_dinvq6 _ Hq) | exact Hq].
Qed.
