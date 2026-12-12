(** * Bridge.DMatch.MLz — group M: the window kit and pairs D18 ([insert_string],
    [update_hash]) and D19 ([clear_hash], [slide_hash]).

    - [m_cfg_facts] / [m_s5_geom]: compress_fuzzer's geometry constants on
      both sides, from [mt_inv] and [geom_rel].
    - [nl_rel] / [nonlz_view]: the five clusters of [dst_rel] that the
      matching code never touches, and the S5 fields they read.  A step that
      changes only LZ fields on both sides keeps [nl_rel] by [m_nl_frame]
      (one [destruct] of the two records, no setter unfolded in a goal).
    - [m_insert_string], [m_slide_hash], [m_clear_hash]: the pairs, stated on
      [lz_rel].

    S5's [insert_string] keeps a [wrap32] in the hash ([MBasic.m_update_hash])
    and writes [wrap16 str] where RT writes [u16 str] (the same function). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch Require Import DMatchDefsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require DeflateState DeflateLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Bridge.IRelArr asan_agrees.Bridge.IRelDefl plain_halts.Bridge.S5Fields.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DEmit Require DEmitDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch Require Import DMatchDefs MBasic.
(* kitfix4 alias stage: Module SDS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState expanded *)
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(* kitfix4 alias stage: Module SLz := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateLz expanded *)

(* ------------------------------------------------------------------------- *)
(* 1.  Geometry constants                                                    *)
(* ------------------------------------------------------------------------- *)

Record cfg_facts_g (w m : Z) (g : RC.DeflGeom) : Prop := mkCfgFactsG {
  cfg_geom : geom_ok w m;
  cfg_w_size : RC.dg_w_size g = 2 ^ w;
  cfg_w_mask : RC.dg_w_mask g = 2 ^ w - 1;
  cfg_hash_size : RC.dg_hash_size g = 2 ^ (m + 7);
  cfg_hash_mask : RC.dg_hash_mask g = 2 ^ (m + 7) - 1;
  cfg_hash_shift : RC.dg_hash_shift g = (m + 9) / 3;
  cfg_max_dist : RC.dg_max_dist g = 2 ^ w - 262;
  cfg_lit_bufsize : RC.dg_lit_bufsize g = 2 ^ (m + 6);
  cfg_sym_end : RC.dg_sym_end g = (2 ^ (m + 6) - 1) * 3;
  cfg_pbs : RC.dg_pending_buf_size g = 2 ^ (m + 6) * 4;
  cfg_strategy : cf_strat (RC.dg_strategy g);
  cfg_wrap : 0 <= RC.dg_wrap g <= 2;
  cfg_good : RC.dg_good_match g = RC.cfg_good_length (RC.dg_level g);
  cfg_lazy : RC.dg_max_lazy_match g = RC.cfg_max_lazy (RC.dg_level g);
  cfg_nice : RC.dg_nice_match g = RC.cfg_nice_length (RC.dg_level g);
  cfg_chain : RC.dg_max_chain_length g = RC.cfg_max_chain (RC.dg_level g)
}.

Record cfg_facts (g : RC.DeflGeom) : Prop := mkCfgFacts {
  cf_w_size : RC.dg_w_size g = 32768;
  cf_w_mask : RC.dg_w_mask g = 32767;
  cf_hash_size : RC.dg_hash_size g = 32768;
  cf_hash_mask : RC.dg_hash_mask g = 32767;
  cf_hash_shift : RC.dg_hash_shift g = 5;
  cf_max_dist : RC.dg_max_dist g = 32506;
  cf_lit_bufsize : RC.dg_lit_bufsize g = 16384;
  cf_sym_end : RC.dg_sym_end g = 49149;
  cf_pbs : RC.dg_pending_buf_size g = 65536;
  cf_strategy : cf_strat (RC.dg_strategy g);   (* J2-S1: was [= 0] *)
  cf_wrap : RC.dg_wrap g = 1 \/ RC.dg_wrap g = 2;   (* J2-G2: was [= 1]; no user reads it *)
  cf_good : RC.dg_good_match g = RC.cfg_good_length (RC.dg_level g);
  cf_lazy : RC.dg_max_lazy_match g = RC.cfg_max_lazy (RC.dg_level g);
  cf_nice : RC.dg_nice_match g = RC.cfg_nice_length (RC.dg_level g);
  cf_chain : RC.dg_max_chain_length g = RC.cfg_max_chain (RC.dg_level g)
}.

(** J2-G2: the geometry at either wrapper and any S1 strategy. *)
Lemma m_cfg_geom_w : forall wrap level st, wrap = 1 \/ wrap = 2 -> 0 <= level -> cf_strat st ->
  cfg_facts (cf_geom_s wrap level st).
Proof.
  intros wrap level st Hw Hl Hst.
  assert (Hz : RC.zdefl_level level = level)
    by (unfold RC.zdefl_level; destruct (Z.eqb_spec level (-1)); lia).
  unfold cf_geom_s, RC.defl_geom_wrap. constructor; cbn [RC.dg_level RC.dg_good_match RC.dg_max_lazy_match
    RC.dg_nice_match RC.dg_max_chain_length RC.dg_strategy RC.dg_wrap]; first [reflexivity | exact Hst | exact Hw].
Qed.

(** J2-S1: the geometry at any S1 strategy (the old [m_cfg_geom] is its strategy-0 instance). *)
Lemma m_cfg_geom_s : forall level st, 0 <= level -> cf_strat st -> cfg_facts (cf_geom_s 1 level st).
Proof.
  intros level st Hl Hst. apply m_cfg_geom_w; [left; reflexivity | exact Hl | exact Hst].
Qed.

Lemma m_cfg_geom_g : forall wrap level w m st, geom_ok w m -> 0 <= wrap <= 2 -> 0 <= level -> cf_strat st ->
  cfg_facts_g w m (cf_geom_g wrap level w m st).
Proof.
  intros wrap level w m st Hg Hw Hl Hst. pose proof Hg as (Hw9 & Hm1).
  assert (Hz : RC.zdefl_level level = level)
    by (unfold RC.zdefl_level; destruct (Z.eqb_spec level (-1)); lia).
  unfold cf_geom_g, RC.defl_geom_wrap. constructor; cbn [RC.dg_level RC.dg_good_match RC.dg_max_lazy_match
    RC.dg_nice_match RC.dg_max_chain_length RC.dg_strategy RC.dg_wrap RC.dg_w_size RC.dg_w_mask RC.dg_hash_size
    RC.dg_hash_mask RC.dg_hash_shift RC.dg_max_dist RC.dg_lit_bufsize RC.dg_sym_end RC.dg_pending_buf_size];
    rewrite ?Z.shiftl_1_l; first [exact Hg | exact Hst | exact Hw | reflexivity | unfold RC.MIN_LOOKAHEAD, RC.MIN_MATCH;
      first [reflexivity | f_equal; lia] | idtac].
Qed.
(* Corollary of the general lemma above. *)
Lemma m_cfg_geom : forall level, 0 <= level -> cfg_facts (cf_geom level).
Proof.
  intros level Hl.
  destruct (m_cfg_geom_g 1 level 15 8 0 ltac:(unfold geom_ok; lia) ltac:(lia) Hl
              ltac:(unfold cf_strat, RT.Z_FIXED; lia)).
  constructor; first [assumption | left; reflexivity].
Qed.

Lemma m_cfg_facts_g : forall w m t, mt_inv_g w m t -> cfg_facts_g w m (RD.d_cfg t).
Proof.
  intros w m t H. rewrite (mtg_cfg _ _ _ H). apply m_cfg_geom_g.
  - exact (mtg_geom _ _ _ H).
  - exact (mtg_wrap _ _ _ H).
  - pose proof (mtg_level _ _ _ H). lia.
  - exact (mtg_strat _ _ _ H).
Qed.
(* Corollary of the general lemma above. *)
Lemma m_cfg_facts : forall t, mt_inv t -> cfg_facts (RD.d_cfg t).
Proof.
  intros t H. destruct (proj1 (mt_inv_g_15_8 t) H) as (Hg & Hw).
  destruct (m_cfg_facts_g 15 8 t Hg).
  constructor; first [assumption
    | (rewrite (mtg_cfg _ _ _ Hg); unfold cf_geom_g, RC.defl_geom_wrap; cbn [RC.dg_wrap]; exact Hw)].
Qed.

(** The S5 side of the same constants, through [geom_rel]. *)
Record s5_geom_g (w m : Z) (s : DS.deflate_state) : Prop := mkS5GeomG {
  sgg_geom : geom_ok w m;
  sgg_w_size : DS.ds_w_size s = 2 ^ w;
  sgg_w_mask : DS.ds_w_mask s = 2 ^ w - 1;
  sgg_hash_size : DS.ds_hash_size s = 2 ^ (m + 7);
  sgg_hash_mask : DS.ds_hash_mask s = 2 ^ (m + 7) - 1;
  sgg_hash_shift : DS.ds_hash_shift s = (m + 9) / 3;
  sgg_lit_bufsize : DS.ds_lit_bufsize s = 2 ^ (m + 6);
  sgg_strategy : cf_strat (DS.ds_strategy s)
}.

Record s5_geom (s : DS.deflate_state) : Prop := mkS5Geom {
  sg_w_size : DS.ds_w_size s = 32768;
  sg_w_mask : DS.ds_w_mask s = 32767;
  sg_hash_size : DS.ds_hash_size s = 32768;
  sg_hash_mask : DS.ds_hash_mask s = 32767;
  sg_hash_shift : DS.ds_hash_shift s = 5;
  sg_lit_bufsize : DS.ds_lit_bufsize s = 16384;
  sg_strategy : cf_strat (DS.ds_strategy s)   (* J2-S1: was [= 0] *)
}.

Lemma m_s5_geom_g : forall w m s t, geom_rel s t -> mt_inv_g w m t -> s5_geom_g w m s.
Proof.
  intros w m s t Hg Hi. pose proof (m_cfg_facts_g w m t Hi) as Hc.
  unfold geom_rel in Hg. cbv zeta in Hg.
  destruct Hg as (_ & Hst & _ & Hws & Hwm & _ & Hhs & Hhm & Hsh & Hlb & _).
  constructor.
  - exact (cfg_geom _ _ _ Hc).
  - rewrite Hws. exact (cfg_w_size _ _ _ Hc).
  - rewrite Hwm. exact (cfg_w_mask _ _ _ Hc).
  - rewrite Hhs. exact (cfg_hash_size _ _ _ Hc).
  - rewrite Hhm. exact (cfg_hash_mask _ _ _ Hc).
  - rewrite Hsh. exact (cfg_hash_shift _ _ _ Hc).
  - rewrite Hlb. exact (cfg_lit_bufsize _ _ _ Hc).
  - rewrite Hst. exact (cfg_strategy _ _ _ Hc).
Qed.
(** today's records are the case (15, 8) *)
Lemma s5_geom_to_g : forall s, s5_geom s -> s5_geom_g 15 8 s.
Proof.
  intros s H. constructor; [unfold geom_ok; lia| | | | | | |exact (sg_strategy _ H)].
  - rewrite (sg_w_size _ H). reflexivity.
  - rewrite (sg_w_mask _ H). reflexivity.
  - rewrite (sg_hash_size _ H). reflexivity.
  - rewrite (sg_hash_mask _ H). reflexivity.
  - rewrite (sg_hash_shift _ H). reflexivity.
  - rewrite (sg_lit_bufsize _ H). reflexivity.
Qed.
Lemma cfg_facts_to_g : forall g, cfg_facts g -> cfg_facts_g 15 8 g.
Proof.
  intros g H. constructor; [unfold geom_ok; lia| | | | | | | | | |exact (cf_strategy _ H)| | | | |].
  - rewrite (cf_w_size _ H). reflexivity.
  - rewrite (cf_w_mask _ H). reflexivity.
  - rewrite (cf_hash_size _ H). reflexivity.
  - rewrite (cf_hash_mask _ H). reflexivity.
  - rewrite (cf_hash_shift _ H). reflexivity.
  - rewrite (cf_max_dist _ H). reflexivity.
  - rewrite (cf_lit_bufsize _ H). reflexivity.
  - rewrite (cf_sym_end _ H). reflexivity.
  - rewrite (cf_pbs _ H). reflexivity.
  - pose proof (cf_wrap _ H). lia.
  - exact (cf_good _ H).
  - exact (cf_lazy _ H).
  - exact (cf_nice _ H).
  - exact (cf_chain _ H).
Qed.
(** and back: [s5_geom] is exactly [s5_geom_g 15 8]; [cfg_facts] is [cfg_facts_g 15 8] with wrap 1 or 2 *)
Lemma s5_geom_of_g : forall s, s5_geom_g 15 8 s -> s5_geom s.
Proof. intros s H. destruct H. constructor; assumption. Qed.
Lemma cfg_facts_of_g : forall g, cfg_facts_g 15 8 g -> RC.dg_wrap g = 1 \/ RC.dg_wrap g = 2 -> cfg_facts g.
Proof. intros g H Hw. destruct H. constructor; assumption. Qed.
Lemma pow_ones : forall k, 0 <= k -> 2 ^ k - 1 = Z.ones k.
Proof. intros k Hk. rewrite Z.ones_equiv. reflexivity. Qed.
(* Corollary of the general lemma above. *)
Lemma m_s5_geom : forall s t, geom_rel s t -> mt_inv t -> s5_geom s.
Proof.
  intros s t Hg Hi. apply s5_geom_of_g. exact (m_s5_geom_g 15 8 s t Hg (mt_inv_to_g t Hi)).
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  The clusters the matching code never touches                          *)
(* ------------------------------------------------------------------------- *)

Definition nl_rel (s : DS.deflate_state) (t : RD.DSt) (pre_out pre_in : list Z) : Prop :=
  geom_rel s t /\ bw_rel s (RT.ts_bw (RD.d_ts t)) /\ sym_rel s t /\ tree_rel s t
  /\ strm_rel s t pre_out pre_in.

Lemma m_dst_split : forall s t po pi,
  dst_rel s t po pi <-> lz_rel s t /\ nl_rel s t po pi.
Proof.
  intros s t po pi. unfold dst_rel, nl_rel. split.
  - intros (Hg & Hl & Hb & Hs & Ht & Hm). tauto.
  - intros (Hl & Hg & Hb & Hs & Ht & Hm). tauto.
Qed.

(** Every S5 field [nl_rel] reads. *)
Definition nonlz_view (s : DS.deflate_state) :=
  (DS.ds_status s, DS.ds_pending_buf s, DS.ds_pending_buf_size s, DS.ds_pending_out s,
   DS.ds_pending s, DS.ds_wrap s, DS.ds_last_flush s, DS.ds_w_size s, DS.ds_w_bits s,
   DS.ds_w_mask s, DS.ds_hash_size s, DS.ds_hash_bits s, DS.ds_hash_mask s,
   DS.ds_hash_shift s, DS.ds_max_chain_length s, DS.ds_max_lazy_match s, DS.ds_level s,
   DS.ds_strategy s, DS.ds_good_match s, DS.ds_nice_match s,
   (DS.ds_dyn_ltree_fc s, DS.ds_dyn_ltree_dl s, DS.ds_dyn_dtree_fc s, DS.ds_dyn_dtree_dl s,
    DS.ds_bl_tree_fc s, DS.ds_bl_tree_dl s, DS.ds_l_max_code s, DS.ds_d_max_code s,
    DS.ds_bl_max_code s, DS.ds_bl_count s, DS.ds_heap s, DS.ds_heap_len s, DS.ds_heap_max s,
    DS.ds_depth s),
   DS.ds_lit_bufsize s, DS.ds_sym_next s, DS.ds_sym_end s, DS.ds_opt_len s,
   DS.ds_static_len s, DS.ds_matches s, DS.ds_bi_buf s, DS.ds_bi_valid s, DS.ds_strm s).

(** J2-S1: the S5 strategy is carried by every step that keeps the non-LZ view. *)
Lemma m_nonlz_strategy : forall s s', nonlz_view s' = nonlz_view s -> DS.ds_strategy s' = DS.ds_strategy s.
Proof.
  intros s s' Hv. destruct s, s'. unfold nonlz_view in Hv. cbn in Hv.
  injection Hv; intros; subst. reflexivity.
Qed.

Lemma m_nl_frame : forall s s' t l po pi,
  nonlz_view s' = nonlz_view s -> nl_rel s t po pi -> nl_rel s' (RD.setD_ls l t) po pi.
Proof.
  intros s s' t l po pi Hv H.
  destruct s, s'. unfold nonlz_view in Hv. cbn in Hv.
  injection Hv; intros; subst. exact H.
Qed.

(** RT's side of a pure LZ step: [d_ls] replaced, everything else kept. *)
Lemma m_lz_step : forall s s' t l po pi,
  dst_rel s t po pi -> nonlz_view s' = nonlz_view s -> lz_rel s' (RD.setD_ls l t) ->
  dst_rel s' (RD.setD_ls l t) po pi.
Proof.
  intros s s' t l po pi H Hv Hl. apply m_dst_split. split; [exact Hl|].
  apply m_dst_split in H as [_ Hn]. eapply m_nl_frame; eassumption.
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  D18: insert_string                                                    *)
(* ------------------------------------------------------------------------- *)

Lemma m_land_wmask_g : forall w x, 0 <= w -> 0 <= Z.land x (2 ^ w - 1) < 2 ^ w.
Proof.
  intros w x Hw. rewrite (pow_ones w Hw), Z.land_ones by lia. apply Z.mod_pos_bound.
  apply Z.pow_pos_nonneg; lia.
Qed.
Lemma m_land_lxor_wrap32_g : forall k x c, 0 <= k <= 32 ->
  Z.land (Z.lxor (wrap32 x) c) (2 ^ k - 1) = Z.land (Z.lxor x c) (2 ^ k - 1).
Proof.
  intros k x c Hk. rewrite wrap32_mod, (pow_ones k ltac:(lia)).
  apply Z.bits_inj'; intros n Hn.
  rewrite !Z.land_spec, !Z.lxor_spec.
  rewrite Z.testbit_ones by lia.
  destruct (Z.ltb_spec n k) as [Hlt|Hge].
  - rewrite (Z.mod_pow2_bits_low x 32 n) by lia. reflexivity.
  - rewrite !andb_false_r. reflexivity.
Qed.
Theorem m_update_hash_g : forall k s g h c, 0 <= k <= 32 ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.ds_hash_shift s = RC.dg_hash_shift g -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.ds_hash_mask s = 2 ^ k - 1 ->
  RC.dg_hash_mask g = 2 ^ k - 1 ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateLz.update_hash s h c = RD.update_hash g h c.
Proof.
  intros k s g h c Hk Hsh Hm Hm'. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateLz.update_hash, RD.update_hash.
  rewrite Hsh, Hm, Hm'. apply m_land_lxor_wrap32_g. exact Hk.
Qed.
Lemma m_update_hash_range_g : forall k g h c, 0 <= k ->
  RC.dg_hash_mask g = 2 ^ k - 1 -> 0 <= RD.update_hash g h c < 2 ^ k.
Proof.
  intros k g h c Hk Hm. unfold RD.update_hash. rewrite Hm. apply m_land_wmask_g. exact Hk.
Qed.
Lemma pow_pos_w : forall w, 9 <= w <= 15 -> 512 <= 2 ^ w <= 32768.
Proof.
  intros w Hw.
  pose proof (Z.pow_le_mono_r 2 9 w ltac:(lia) ltac:(lia)).
  pose proof (Z.pow_le_mono_r 2 w 15 ltac:(lia) ltac:(lia)).
  change (2 ^ 9) with 512 in *. change (2 ^ 15) with 32768 in *. lia.
Qed.
Lemma pow_pos_m7 : forall m, 1 <= m <= 9 -> 256 <= 2 ^ (m + 7) <= 65536.
Proof.
  intros m Hm.
  pose proof (Z.pow_le_mono_r 2 8 (m + 7) ltac:(lia) ltac:(lia)).
  pose proof (Z.pow_le_mono_r 2 (m + 7) 16 ltac:(lia) ltac:(lia)).
  change (2 ^ 8) with 256 in *. change (2 ^ 16) with 65536 in *. lia.
Qed.
Lemma pow_pos_m6 : forall m, 1 <= m <= 9 -> 128 <= 2 ^ (m + 6) <= 32768.
Proof.
  intros m Hm.
  pose proof (Z.pow_le_mono_r 2 7 (m + 6) ltac:(lia) ltac:(lia)).
  pose proof (Z.pow_le_mono_r 2 (m + 6) 15 ltac:(lia) ltac:(lia)).
  change (2 ^ 7) with 128 in *. change (2 ^ 15) with 32768 in *. lia.
Qed.
(** [gpow]: the window and memory-level bounds of the first geometry fact in context, for [lia]. *)
Ltac gpow_of w m G :=
  let A := fresh "GPw" in let B := fresh "GPm7" in let C := fresh "GPm6" in
  pose proof (pow_pos_w w (proj1 G)) as A; pose proof (pow_pos_m7 m (proj2 G)) as B;
  pose proof (pow_pos_m6 m (proj2 G)) as C.
Ltac gpow :=
  first [ match goal with H : cfg_facts_g ?w ?m _ |- _ => gpow_of w m (cfg_geom _ _ _ H) end
        | match goal with H : s5_geom_g ?w ?m _ |- _ => gpow_of w m (sgg_geom _ _ _ H) end
        | match goal with H : mt_inv_g ?w ?m _ |- _ => gpow_of w m (mtg_geom _ _ _ H) end
        | idtac ].

(** The original statements, as the [15] / [8] instances (corollary checks). *)
Local Ltac via_g_close := first [ eassumption | lia | reflexivity
  | (apply s5_geom_to_g; eassumption)
  | (apply cfg_facts_to_g; eassumption)
  | (apply mt_inv_to_g; eassumption) ].

(* Corollary of the general lemma above. *)
Lemma m_land_wmask : forall x, 0 <= Z.land x 32767 < 32768.
Proof.
  intros. first [ eapply (m_land_wmask_g 15); via_g_close
    | apply s5_geom_of_g; eapply (m_land_wmask_g 15); via_g_close ].
Qed.

(** The LZ half of [insert_string] at position [str]: the hash, the head
    read, and the two writes agree. *)
Theorem m_insert_string_g : forall w m s t str,
  lz_rel s t -> s5_geom_g w m s -> cfg_facts_g w m (RD.d_cfg t) -> RD.ls_windowsize (RD.d_ls t) = 2 * 2 ^ w ->
  0 <= str -> str + 2 < 2 * 2 ^ w ->
  snd (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateLz.insert_string s str) = fst (RD.insert_string (RD.d_cfg t) str (RD.d_ls t))
  /\ lz_rel (fst (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateLz.insert_string s str))
            (RD.setD_ls (snd (RD.insert_string (RD.d_cfg t) str (RD.d_ls t))) t)
  /\ nonlz_view (fst (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateLz.insert_string s str)) = nonlz_view s.
Proof.
  intros w m s t str Hl Hg Hc Hws Hs0 Hs1.
  pose proof (sgg_geom _ _ _ Hg) as (Hw9 & Hm1).
  pose proof (sgg_w_size _ _ _ Hg) as SWs. pose proof (sgg_w_mask _ _ _ Hg) as SWm.
  pose proof (sgg_hash_size _ _ _ Hg) as SHs. pose proof (sgg_hash_mask _ _ _ Hg) as SHm.
  pose proof (sgg_hash_shift _ _ _ Hg) as SHsh.
  pose proof (cfg_w_mask _ _ _ Hc) as CWm. pose proof (cfg_hash_mask _ _ _ Hc) as CHm.
  pose proof (cfg_hash_shift _ _ _ Hc) as CHsh.
  pose proof (pow_pos_w w ltac:(lia)) as Pw. pose proof (pow_pos_m7 m ltac:(lia)) as Pm.
  unfold lz_rel in Hl. cbv zeta in Hl.
  destruct Hl as (Hlw & Hlp & Hlh & Hrw & Hrp & Hrh & Hwsz & Hih & Hbs & Hml & Hpm & Hma & Hss & Hms
                  & Hla & Hpl & Hin & Hhw).
  rewrite Hws in *.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateLz.insert_string, RD.insert_string. cbv zeta.
  replace (str + (DS.MIN_MATCH - 1)) with (str + RC.MIN_MATCH - 1)
    by (unfold DS.MIN_MATCH, RC.MIN_MATCH; lia).
  rewrite <- (Hrw (str + RC.MIN_MATCH - 1)) by (unfold RC.MIN_MATCH; lia).
  rewrite (m_update_hash_g (m + 7) s (RD.d_cfg t)) by (lia || congruence). rewrite <- Hih.
  set (h := RD.update_hash (RD.d_cfg t) (DS.ds_ins_h s) (arr_get (DS.ds_window s) (str + RC.MIN_MATCH - 1))).
  assert (Hh : 0 <= h < 2 ^ (m + 7)) by (apply m_update_hash_range_g; [lia | exact CHm]).
  rewrite ds_head__set_ins_h.
  assert (Hmh : arr_get (DS.ds_head s) h = RD.ls_head (RD.d_ls t) h) by (apply Hrh; lia).
  cbn [fst snd]. split; [exact Hmh|].
  split.
  - unfold lz_rel. cbv zeta.
    autorewrite with s5f_head s5f_prev s5f_ins_h.
    cbn [RD.d_ls RD.setD_ls RD.setL_head RD.setL_prev RD.setL_insh RD.ls_window RD.ls_prev RD.ls_head RD.ls_insh
         RD.ls_blockstart RD.ls_matchlen RD.ls_prevmatch RD.ls_matchavail RD.ls_strstart RD.ls_matchstart
         RD.ls_lookahead RD.ls_prevlen RD.ls_insert RD.ls_highwater RD.ls_windowsize].
    rewrite Hws.
    rewrite SWm, CWm, SHs in *.
    pose proof (m_land_wmask_g w str ltac:(lia)) as Hpi.
    split; [exact Hlw|]. split; [rewrite arr_len_set; exact Hlp|]. split; [rewrite arr_len_set; exact Hlh|].
    split; [exact Hrw|].
    split.
    { rewrite SWs in *. rewrite Hmh. apply arr_rel_set; [exact Hrp|]. intros _. rewrite Hlp. exact Hpi. }
    split.
    { rewrite m_wrap16_u16. apply arr_rel_set; [exact Hrh|]. intros _. rewrite Hlh. exact Hh. }
    split; [exact Hwsz|]. split; [reflexivity|].
    split; [exact Hbs|]. split; [exact Hml|]. split; [exact Hpm|]. split; [exact Hma|]. split; [exact Hss|].
    split; [exact Hms|]. split; [exact Hla|]. split; [exact Hpl|]. split; [exact Hin|exact Hhw].
  - reflexivity.
Qed.
(* Corollary of the general lemma above. *)
Theorem m_insert_string : forall s t str,
  lz_rel s t -> s5_geom s -> cfg_facts (RD.d_cfg t) -> RD.ls_windowsize (RD.d_ls t) = 65536 ->
  0 <= str -> str + 2 < 65536 ->
  snd (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateLz.insert_string s str) = fst (RD.insert_string (RD.d_cfg t) str (RD.d_ls t))
  /\ lz_rel (fst (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateLz.insert_string s str))
            (RD.setD_ls (snd (RD.insert_string (RD.d_cfg t) str (RD.d_ls t))) t)
  /\ nonlz_view (fst (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateLz.insert_string s str)) = nonlz_view s.
Proof.
  intros. first [ eapply (m_insert_string_g 15 8); via_g_close
    | apply s5_geom_of_g; eapply (m_insert_string_g 15 8); via_g_close ].
Qed.

(* ------------------------------------------------------------------------- *)
(* 4.  D19: slide_hash and clear_hash                                        *)
(* ------------------------------------------------------------------------- *)

(** S5's write loop over [[0, n)], top down, is RT's pointwise update. *)
Lemma m_slide_loop : forall f a n w,
  1 <= n <= Z.of_nat f -> n <= arr_len a ->
  arr_len (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateLz.slide_hash_loop f a n w) = arr_len a
  /\ forall i, arr_get (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateLz.slide_hash_loop f a n w) i =
       if (0 <=? i) && (i <? n)
       then wrap16 (if w <=? arr_get a i then arr_get a i - w else DS.NIL) else arr_get a i.
Proof.
  induction f as [|f IH]; intros a n w Hn Hlen; [lia|].
  cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateLz.slide_hash_loop]. cbv zeta.
  set (v := wrap16 (if w <=? arr_get a (n - 1) then arr_get a (n - 1) - w else DS.NIL)).
  assert (Hp : 0 <= n - 1 < arr_len a) by lia.
  destruct (Z.eqb_spec (n - 1) 0) as [E|E]; cbn [negb].
  - split; [apply arr_len_set|]. intros i.
    rewrite arr_get_set. unfold arr_inb.
    destruct (Z.eqb_spec (n - 1) i); destruct (Z.leb_spec 0 i); destruct (Z.ltb_spec i n);
      destruct (Z.ltb_spec (n - 1) (arr_len a)); destruct (Z.leb_spec 0 (n - 1)); cbn [andb]; try lia;
      try reflexivity; subst i; reflexivity.
  - destruct (IH (arr_set a (n - 1) v) (n - 1) w ltac:(lia) ltac:(rewrite arr_len_set; lia)) as [IHl IHg].
    split; [rewrite IHl; apply arr_len_set|]. intros i. rewrite IHg.
    rewrite !arr_get_set. unfold arr_inb.
    destruct (Z.eqb_spec (n - 1) i); destruct (Z.leb_spec 0 i); destruct (Z.ltb_spec i (n - 1));
      destruct (Z.ltb_spec i n); destruct (Z.ltb_spec (n - 1) (arr_len a)); destruct (Z.leb_spec 0 (n - 1));
      cbn [andb]; try lia; try reflexivity; subst i; reflexivity.
Qed.

Lemma m_slide_rel : forall f a z n w,
  arr_rel a z 0 n -> 1 <= n <= Z.of_nat f -> n <= arr_len a ->
  arr_rel (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateLz.slide_hash_loop f a n w) (RD.slide_range n w z) 0 n
  /\ arr_len (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateLz.slide_hash_loop f a n w) = arr_len a.
Proof.
  intros f a z n w Hr Hn Hl. destruct (m_slide_loop f a n w Hn Hl) as [HL HG].
  split; [|exact HL]. intros i Hi. rewrite HG. unfold RD.slide_range, RD.slide_one.
  destruct (Z.leb_spec 0 i); destruct (Z.ltb_spec i n); cbn [andb]; try lia.
  rewrite (Hr i Hi), m_wrap16_u16. reflexivity.
Qed.

(** [slide_hash], LZ half. *)
Theorem m_slide_hash_g : forall w m s t,
  lz_rel s t -> s5_geom_g w m s -> cfg_facts_g w m (RD.d_cfg t) ->
  lz_rel (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateLz.slide_hash s) (RD.setD_ls (RD.slide_hash (RD.d_cfg t) (RD.d_ls t)) t)
  /\ nonlz_view (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateLz.slide_hash s) = nonlz_view s.
Proof.
  intros w m s t Hl Hg Hc.
  pose proof (sgg_geom _ _ _ Hg) as (Hw9 & Hm1).
  pose proof (sgg_w_size _ _ _ Hg) as SWs. pose proof (sgg_hash_size _ _ _ Hg) as SHs.
  pose proof (cfg_w_size _ _ _ Hc) as CWs. pose proof (cfg_hash_size _ _ _ Hc) as CHs.
  pose proof (pow_pos_w w ltac:(lia)) as Pw. pose proof (pow_pos_m7 m ltac:(lia)) as Pm.
  unfold lz_rel in Hl. cbv zeta in Hl.
  destruct Hl as (Hlw & Hlp & Hlh & Hrw & Hrp & Hrh & Hrest).
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateLz.slide_hash, RD.slide_hash. cbv zeta.
  split; [|reflexivity].
  unfold lz_rel. cbv zeta.
  autorewrite with s5f_prev s5f_head.
  cbn [RD.d_ls RD.setD_ls RD.setL_head RD.setL_prev RD.ls_window RD.ls_prev RD.ls_head RD.ls_insh
       RD.ls_blockstart RD.ls_matchlen RD.ls_prevmatch RD.ls_matchavail RD.ls_strstart RD.ls_matchstart
       RD.ls_lookahead RD.ls_prevlen RD.ls_insert RD.ls_highwater RD.ls_windowsize].
  rewrite SWs, SHs in *. rewrite CWs, CHs.
  destruct (m_slide_rel (Z.to_nat (2 ^ (m + 7))) (DS.ds_head s) (RD.ls_head (RD.d_ls t)) (2 ^ (m + 7)) (2 ^ w) Hrh
              ltac:(lia) ltac:(lia)) as [Hh1 Hh2].
  destruct (m_slide_rel (Z.to_nat (2 ^ w)) (DS.ds_prev s) (RD.ls_prev (RD.d_ls t)) (2 ^ w) (2 ^ w) Hrp
              ltac:(lia) ltac:(lia)) as [Hp1 Hp2].
  split; [exact Hlw|]. split; [rewrite Hp2; exact Hlp|]. split; [rewrite Hh2; exact Hlh|].
  split; [exact Hrw|]. split; [exact Hp1|]. split; [exact Hh1|]. exact Hrest.
Qed.
(* Corollary of the general lemma above. *)
Theorem m_slide_hash : forall s t,
  lz_rel s t -> s5_geom s -> cfg_facts (RD.d_cfg t) ->
  lz_rel (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateLz.slide_hash s) (RD.setD_ls (RD.slide_hash (RD.d_cfg t) (RD.d_ls t)) t)
  /\ nonlz_view (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateLz.slide_hash s) = nonlz_view s.
Proof.
  intros. first [ eapply (m_slide_hash_g 15 8); via_g_close
    | apply s5_geom_of_g; eapply (m_slide_hash_g 15 8); via_g_close ].
Qed.

(** [clear_hash] (CLEAR_HASH), LZ half. *)
Theorem m_clear_hash_g : forall w m s t,
  lz_rel s t -> s5_geom_g w m s -> cfg_facts_g w m (RD.d_cfg t) ->
  lz_rel (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateLz.clear_hash s) (RD.setD_ls (RD.clear_hash (RD.d_cfg t) (RD.d_ls t)) t)
  /\ nonlz_view (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateLz.clear_hash s) = nonlz_view s.
Proof.
  intros w m s t Hl Hg Hc.
  pose proof (sgg_geom _ _ _ Hg) as (Hw9 & Hm1).
  pose proof (sgg_hash_size _ _ _ Hg) as SHs. pose proof (cfg_hash_size _ _ _ Hc) as CHs.
  pose proof (pow_pos_m7 m ltac:(lia)) as Pm.
  unfold lz_rel in Hl. cbv zeta in Hl.
  destruct Hl as (Hlw & Hlp & Hlh & Hrw & Hrp & Hrh & Hrest).
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateLz.clear_hash, RD.clear_hash.
  split; [|reflexivity].
  unfold lz_rel. cbv zeta.
  autorewrite with s5f_head.
  cbn [RD.d_ls RD.setD_ls RD.setL_head RD.ls_window RD.ls_prev RD.ls_head RD.ls_insh
       RD.ls_blockstart RD.ls_matchlen RD.ls_prevmatch RD.ls_matchavail RD.ls_strstart RD.ls_matchstart
       RD.ls_lookahead RD.ls_prevlen RD.ls_insert RD.ls_highwater RD.ls_windowsize].
  rewrite SHs in *. rewrite CHs.
  split; [exact Hlw|]. split; [exact Hlp|].
  split; [rewrite arr_len_fill, arr_len_set; exact Hlh|].
  split; [exact Hrw|]. split; [exact Hrp|].
  split; [|exact Hrest].
  intros i Hi. rewrite arr_get_fill. unfold arr_inb. rewrite arr_len_set, Hlh.
  rewrite arr_get_set. unfold arr_inb. rewrite Hlh.
  replace ((0 <=? 2 ^ (m + 7) - 1) && (2 ^ (m + 7) - 1 <? 2 ^ (m + 7))) with true
    by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
  destruct (Z.leb_spec 0 i); destruct (Z.ltb_spec i (0 + Z.max 0 (2 ^ (m + 7) - 1)));
    destruct (Z.ltb_spec i (2 ^ (m + 7))); destruct (Z.eqb_spec (2 ^ (m + 7) - 1) i); cbn [andb]; try lia;
    unfold RD.NIL, DS.NIL; reflexivity.
Qed.
(* Corollary of the general lemma above. *)
Theorem m_clear_hash : forall s t,
  lz_rel s t -> s5_geom s -> cfg_facts (RD.d_cfg t) ->
  lz_rel (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateLz.clear_hash s) (RD.setD_ls (RD.clear_hash (RD.d_cfg t) (RD.d_ls t)) t)
  /\ nonlz_view (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateLz.clear_hash s) = nonlz_view s.
Proof.
  intros. first [ eapply (m_clear_hash_g 15 8); via_g_close
    | apply s5_geom_of_g; eapply (m_clear_hash_g 15 8); via_g_close ].
Qed.

(* ------------------------------------------------------------------------- *)
(* 5.  What group D's flush needs of the window                              *)
(* ------------------------------------------------------------------------- *)

Theorem m_fb_lz_g : forall w m t, mt_inv_g w m t -> DEmitDefs.fb_lz t.
Proof.
  intros w m t H. pose proof (m_cfg_facts_g w m t H) as Hc.
  pose proof (cfg_geom _ _ _ Hc) as (Hw9 & Hm1). pose proof (pow_pos_w w ltac:(lia)) as Pw.
  pose proof (mtg_ms _ _ _ H) as Hms. pose proof (mtg_win _ _ _ H) as Hwin.
  destruct (mtg_slid _ _ _ H) as (slid & Hs0 & Hdone & Hbs0 & _).
  (* B4: the block's reach (was the whole input below 2^32) *)
  pose proof (mtg_blk_range _ _ _ H) as Hrg. pose proof (mtg_bs _ _ _ H) as Hbs.
  pose proof (RK.mi_winsize _ Hms) as Hwz. pose proof (RK.mi_str _ Hms) as Hstr.
  pose proof (RK.mi_look _ Hms) as Hlk. pose proof (RK.mi_room _ Hms) as Hrm.
  unfold DEmitDefs.fb_lz. rewrite (cfg_w_size _ _ _ Hc) in *. rewrite Hwz.
  split; [lia|]. split; [reflexivity|]. split; [lia|]. split; [lia|].
  split; [mpow; lia|]. split; [mpow; lia|].
  intros i Hi. apply Hwin. lia.
Qed.
(* Corollary of the general lemma above. *)
Theorem m_fb_lz : forall t, mt_inv t -> DEmitDefs.fb_lz t.
Proof.
  intros. first [ eapply (m_fb_lz_g 15 8); via_g_close
    | apply s5_geom_of_g; eapply (m_fb_lz_g 15 8); via_g_close ].
Qed.

(* ------------------------------------------------------------------------- *)
(* 6.  Projections of lz_rel                                                 *)
(* ------------------------------------------------------------------------- *)

Section LzProj.
  Variables (s : DS.deflate_state) (t : RD.DSt).
  Hypothesis H : lz_rel s t.
  Let l := RD.d_ls t.
  Lemma lzr_wlen : arr_len (DS.ds_window s) = RD.ls_windowsize l.
  Proof. unfold lz_rel in H. cbv zeta in H. tauto. Qed.
  Lemma lzr_win : arr_rel (DS.ds_window s) (RD.ls_window l) 0 (RD.ls_windowsize l).
  Proof. unfold lz_rel in H. cbv zeta in H. tauto. Qed.
  Lemma lzr_wsz : DS.ds_window_size s = RD.ls_windowsize l.
  Proof. unfold lz_rel in H. cbv zeta in H. tauto. Qed.
  Lemma lzr_ih : DS.ds_ins_h s = RD.ls_insh l.
  Proof. unfold lz_rel in H. cbv zeta in H. tauto. Qed.
  Lemma lzr_bs : DS.ds_block_start s = RD.ls_blockstart l.
  Proof. unfold lz_rel in H. cbv zeta in H. tauto. Qed.
  Lemma lzr_ml : DS.ds_match_length s = RD.ls_matchlen l.
  Proof. unfold lz_rel in H. cbv zeta in H. tauto. Qed.
  Lemma lzr_pm : DS.ds_prev_match s = wrap32 (RD.ls_prevmatch l).
  Proof. unfold lz_rel in H. cbv zeta in H. tauto. Qed.
  Lemma lzr_ma : DS.ds_match_available s = RD.ls_matchavail l.
  Proof. unfold lz_rel in H. cbv zeta in H. tauto. Qed.
  Lemma lzr_ss : DS.ds_strstart s = RD.ls_strstart l.
  Proof. unfold lz_rel in H. cbv zeta in H. tauto. Qed.
  Lemma lzr_ms : DS.ds_match_start s = wrap32 (RD.ls_matchstart l).
  Proof. unfold lz_rel in H. cbv zeta in H. tauto. Qed.
  Lemma lzr_la : DS.ds_lookahead s = RD.ls_lookahead l.
  Proof. unfold lz_rel in H. cbv zeta in H. tauto. Qed.
  Lemma lzr_pl : DS.ds_prev_length s = RD.ls_prevlen l.
  Proof. unfold lz_rel in H. cbv zeta in H. tauto. Qed.
  Lemma lzr_ins : DS.ds_insert s = RD.ls_insert l.
  Proof. unfold lz_rel in H. cbv zeta in H. tauto. Qed.
  Lemma lzr_hw : DS.ds_high_water s = RD.ls_highwater l.
  Proof. unfold lz_rel in H. cbv zeta in H. tauto. Qed.
  Lemma lzr_prev : arr_rel (DS.ds_prev s) (RD.ls_prev l) 0 (DS.ds_w_size s).
  Proof. unfold lz_rel in H. cbv zeta in H. tauto. Qed.
  Lemma lzr_head : arr_rel (DS.ds_head s) (RD.ls_head l) 0 (DS.ds_hash_size s).
  Proof. unfold lz_rel in H. cbv zeta in H. tauto. Qed.
End LzProj.

(* ------------------------------------------------------------------------- *)
(* 7.  One setter at a time                                                  *)
(* ------------------------------------------------------------------------- *)

(** Every LZ step is a chain of single-field updates on both sides.  These
    lemmas carry [lz_rel] across one update each, with one setter database
    per goal (rewriting a whole chain at once with all its databases took
    32 s on a four-setter slide).  RT states are written [setD_ls l t] for a
    fixed frame [t]: [lz_rel] reads only [d_ls]. *)

Lemma rt_setD_ls_ls : forall a b t, RD.setD_ls a (RD.setD_ls b t) = RD.setD_ls a t.
Proof. intros a b t. destruct t. reflexivity. Qed.

Lemma rt_setD_ls_eta : forall t, RD.setD_ls (RD.d_ls t) t = t.
Proof. intros t. destruct t. reflexivity. Qed.

Ltac lz_one db :=
  match goal with H : lz_rel _ _ |- _ =>
    unfold lz_rel in H |- *; cbv zeta in H |- *;
    autorewrite with db;
    cbn [RD.d_ls RD.setD_ls RD.setL_window RD.setL_prev RD.setL_head RD.setL_insh
         RD.setL_blockstart RD.setL_matchlen RD.setL_prevmatch RD.setL_matchavail RD.setL_strstart
         RD.setL_matchstart RD.setL_lookahead RD.setL_prevlen RD.setL_insert RD.setL_highwater
         RD.ls_window RD.ls_prev RD.ls_head RD.ls_insh RD.ls_blockstart RD.ls_matchlen RD.ls_prevmatch
         RD.ls_matchavail RD.ls_strstart RD.ls_matchstart RD.ls_lookahead RD.ls_prevlen RD.ls_insert
         RD.ls_highwater RD.ls_windowsize] in H |- *;
    destruct H as (Hlw & Hlp & Hlh & Hrw & Hrp & Hrh & Hwsz & Hih & Hbs & Hml & Hpm & Hma & Hss & Hms
                   & Hla & Hpl & Hin & Hhw)
  end.

Lemma lz_set_window : forall s t l w z,
  lz_rel s (RD.setD_ls l t) -> arr_len w = arr_len (DS.ds_window s) ->
  arr_rel w z 0 (RD.ls_windowsize l) ->
  lz_rel (DS.set_window s w) (RD.setD_ls (RD.setL_window z l) t).
Proof. intros s t l w z H Hw Hr. lz_one s5f_window. rewrite Hw. repeat split; assumption. Qed.

Lemma lz_set_prev : forall s t l w z,
  lz_rel s (RD.setD_ls l t) -> arr_len w = arr_len (DS.ds_prev s) -> arr_rel w z 0 (DS.ds_w_size s) ->
  lz_rel (DS.set_prev s w) (RD.setD_ls (RD.setL_prev z l) t).
Proof. intros s t l w z H Hw Hr. lz_one s5f_prev. rewrite Hw. repeat split; assumption. Qed.

Lemma lz_set_head : forall s t l w z,
  lz_rel s (RD.setD_ls l t) -> arr_len w = arr_len (DS.ds_head s) -> arr_rel w z 0 (DS.ds_hash_size s) ->
  lz_rel (DS.set_head s w) (RD.setD_ls (RD.setL_head z l) t).
Proof. intros s t l w z H Hw Hr. lz_one s5f_head. rewrite Hw. repeat split; assumption. Qed.

Lemma lz_set_ins_h : forall s t l v5 v,
  lz_rel s (RD.setD_ls l t) -> v5 = v -> lz_rel (DS.set_ins_h s v5) (RD.setD_ls (RD.setL_insh v l) t).
Proof. intros. lz_one s5f_ins_h. repeat split; assumption. Qed.

Lemma lz_set_block_start : forall s t l v5 v,
  lz_rel s (RD.setD_ls l t) -> v5 = v -> lz_rel (DS.set_block_start s v5) (RD.setD_ls (RD.setL_blockstart v l) t).
Proof. intros. lz_one s5f_block_start. repeat split; assumption. Qed.

Lemma lz_set_match_length : forall s t l v5 v,
  lz_rel s (RD.setD_ls l t) -> v5 = v -> lz_rel (DS.set_match_length s v5) (RD.setD_ls (RD.setL_matchlen v l) t).
Proof. intros. lz_one s5f_match_length. repeat split; assumption. Qed.

Lemma lz_set_prev_match : forall s t l v5 v,
  lz_rel s (RD.setD_ls l t) -> v5 = wrap32 v ->
  lz_rel (DS.set_prev_match s v5) (RD.setD_ls (RD.setL_prevmatch v l) t).
Proof. intros. lz_one s5f_prev_match. repeat split; assumption. Qed.

Lemma lz_set_match_available : forall s t l v5 v,
  lz_rel s (RD.setD_ls l t) -> v5 = v ->
  lz_rel (DS.set_match_available s v5) (RD.setD_ls (RD.setL_matchavail v l) t).
Proof. intros. lz_one s5f_match_available. repeat split; assumption. Qed.

Lemma lz_set_strstart : forall s t l v5 v,
  lz_rel s (RD.setD_ls l t) -> v5 = v -> lz_rel (DS.set_strstart s v5) (RD.setD_ls (RD.setL_strstart v l) t).
Proof. intros. lz_one s5f_strstart. repeat split; assumption. Qed.

Lemma lz_set_match_start : forall s t l v5 v,
  lz_rel s (RD.setD_ls l t) -> v5 = wrap32 v ->
  lz_rel (DS.set_match_start s v5) (RD.setD_ls (RD.setL_matchstart v l) t).
Proof. intros. lz_one s5f_match_start. repeat split; assumption. Qed.

Lemma lz_set_lookahead : forall s t l v5 v,
  lz_rel s (RD.setD_ls l t) -> v5 = v -> lz_rel (DS.set_lookahead s v5) (RD.setD_ls (RD.setL_lookahead v l) t).
Proof. intros. lz_one s5f_lookahead. repeat split; assumption. Qed.

Lemma lz_set_prev_length : forall s t l v5 v,
  lz_rel s (RD.setD_ls l t) -> v5 = v -> lz_rel (DS.set_prev_length s v5) (RD.setD_ls (RD.setL_prevlen v l) t).
Proof. intros. lz_one s5f_prev_length. repeat split; assumption. Qed.

Lemma lz_set_insert : forall s t l v5 v,
  lz_rel s (RD.setD_ls l t) -> v5 = v -> lz_rel (DS.set_insert s v5) (RD.setD_ls (RD.setL_insert v l) t).
Proof. intros. lz_one s5f_insert. repeat split; assumption. Qed.

Lemma lz_set_high_water : forall s t l v5 v,
  lz_rel s (RD.setD_ls l t) -> v5 = v -> lz_rel (DS.set_high_water s v5) (RD.setD_ls (RD.setL_highwater v l) t).
Proof. intros. lz_one s5f_high_water. repeat split; assumption. Qed.
