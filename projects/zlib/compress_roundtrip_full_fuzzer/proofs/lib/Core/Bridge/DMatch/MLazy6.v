(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.DMatch.MLazy6 — group M: pair D15, the whole [deflate_slow]
    ([m_deflate_slow]).

    The loop ([m_slow_loop]): S5's [deflate_slow_loop] against RT's
    [ds_loop], trip by trip through [MLazy5.m_slow_step]; the fuels are
    deflate_fast's and the same measure bounds them.  The tail
    ([m_slow_tail]): the pending literal, if any ([m_tail_lit]: S5 tallies
    it and drops the buffer-full flag, as RT does), then [set_insert] and
    [deflate_tail] against [ds_tail flush true true] ([MFast7.m_tail_core],
    which needs only group D's [em_core]: the literal may have filled the
    symbol buffer). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtDeflate14Facts.   (* [fb14] the 29 RT
  facts at the twin *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefsG
  Core.Bridge.DMatch.MChainW Core.Bridge.DMatch.MFill2 Core.Bridge.DMatch.MFill3 Core.Bridge.DMatch.MFill4
  Core.Bridge.DMatch.MLm2 Core.Bridge.DMatch.MLm3 Core.Bridge.DMatch.MFast1 Core.Bridge.DMatch.MFast3
  Core.Bridge.DMatch.MFast4 Core.Bridge.DMatch.MFast5 Core.Bridge.DMatch.MLazy1 Core.Bridge.DMatch.MLazy2
  Core.Bridge.DMatch.MLazy3 Core.Bridge.DMatch.MLazy4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefsG
  Core.Bridge.DEmit.DEmitDefsG2 Core.Bridge.DEmit.DEmitIfaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelCallC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.RtParamsFacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState
  ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk ubsan_halts.Z.Trees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.S5Fields.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefs
  Core.Bridge.DMatch.MBasic Core.Bridge.DMatch.MLz Core.Bridge.DMatch.MFill1 Core.Bridge.DMatch.MFast2
  Core.Bridge.DMatch.MFast6 Core.Bridge.DMatch.MFast7 Core.Bridge.DMatch.MLazy5.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.DMatch.MFill2
  Core.Bridge.DMatch.MFill4.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


(* ------------------------------------------------------------------------- *)
(* 1.  The loop                                                              *)
(* ------------------------------------------------------------------------- *)

Theorem m_slow_loop_g : forall gw gm, em_pairs_w (2 ^ (gm + 6)) -> forall n m s t po pi flush,
  dst_rel s t po pi -> mt_inv_g gw gm t -> em_inv_w s -> 4 <= Chunk.dg_level (RtDeflate14.d_cfg t) <= 9 ->
  msr t < Z.of_nat n -> msr t < Z.of_nat m ->
  (floop_rel_g gw gm) po pi (ubsan_halts.Z.DeflateBlk.deflate_slow_loop n s flush) (RtDeflate14.ds_loop m flush t).
Proof.
  intros gw gm EP. induction n as [|n IH]; intros m s t po pi flush Hd Hm He Hlev Hn Hmm;
    pose proof ((msr_nonneg_g gw gm) t Hm) as H0; [lia|].
  destruct m as [|m]; [lia|].
  pose proof ((m_slow_step_g gw gm EP) s t po pi flush Hd Hm He Hlev) as Hs.
  cbn [ubsan_halts.Z.DeflateBlk.deflate_slow_loop RtDeflate14.ds_loop].
  destruct (ubsan_halts.Z.DeflateBlk.deflate_slow_body s flush) as [s' [| |bs]];
    destruct (RtDeflate14.ds_step flush t) as [t'|bs' t'|t']; cbn [fstep_rel_g] in Hs; try contradiction.
  - destruct Hs as (H1 & H2 & H3 & H4 & H5).
    apply IH; try assumption; [rewrite H5; exact Hlev | lia | lia].
  - exact Hs.
  - exact Hs.
Qed.
(* Corollary of the general lemma above. *)
Theorem m_slow_loop : forall n m s t po pi flush,
  dst_rel s t po pi -> mt_inv t -> em_inv s -> 4 <= Chunk.dg_level (RtDeflate14.d_cfg t) <= 9 ->
  msr t < Z.of_nat n -> msr t < Z.of_nat m ->
  floop_rel po pi (ubsan_halts.Z.DeflateBlk.deflate_slow_loop n s flush) (RtDeflate14.ds_loop m flush t).
Proof.
  intros n m s t po pi flush Hd Hm He Hlev Hn Hmm.
  pose proof (m_slow_loop_g 15 8 (em_pairs_w_hi 8 ltac:(lia)) n m s t po pi flush Hd (mt_inv_to_g t Hm)
                (em_inv_w_of s He) Hlev Hn Hmm) as G.
  (* the old records back: mt_inv from the 15 / 8 instance at the input's geometry (the wrap is the geometry's),
     em_inv from em_inv_w at the S5 state's lit_bufsize 2 ^ 14 *)
  assert (MT : forall u, RtDeflate14.d_cfg u = RtDeflate14.d_cfg t -> mt_inv_g 15 8 u -> mt_inv u).
  { intros u Cu Gu. apply (proj2 (mt_inv_g_15_8 u)). split; [exact Gu|].
    assert (Wu : Chunk.dg_wrap (RtDeflate14.d_cfg u) = RtDeflate14.d_wrap u)
      by (rewrite (mtg_cfg _ _ _ Gu) at 1; unfold cf_geom_g, Chunk.defl_geom_wrap; cbn [Chunk.dg_wrap]; reflexivity).
    assert (Wt : Chunk.dg_wrap (RtDeflate14.d_cfg t) = RtDeflate14.d_wrap t)
      by (rewrite (mt_cfg t Hm) at 1; unfold cf_geom_s, Chunk.defl_geom_wrap; cbn [Chunk.dg_wrap]; reflexivity).
    rewrite <- Wu, Cu, Wt. exact (mt_wrap t Hm). }
  assert (EM : forall s' t' po' pi', dst_rel s' t' po' pi' -> mt_inv_g 15 8 t' -> em_inv_w s' -> em_inv s').
  { intros s' t' po' pi' Hd' Gt Ew. apply em_inv_of_w; [|exact Ew].
    rewrite (sg_lit_bufsize _ (s5_geom_of_g _ (m_s5_geom_g 15 8 s' t' (proj1 Hd') Gt))). lia. }
  pose proof (RtParamsFacts.cf_ds_loop m flush t) as Cf.
  revert G Cf. destruct (ubsan_halts.Z.DeflateBlk.deflate_slow_loop n s flush) as [s' [bs|]];
    destruct (RtDeflate14.ds_loop m flush t) as [[bs'|] t']; cbn [floop_rel_g floop_rel snd]; intros G Cf; try exact G.
  - destruct G as (A & B & C & D). split; [exact A|]. split; [exact B|].
    split; [exact (MT t' Cf C) | intros N; exact (EM s' t' po pi B C (D N))].
  - destruct G as (A & B & C). split; [exact A|]. split; [exact (MT t' Cf B) | exact (EM s' t' po pi A B C)].
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  The tail                                                              *)
(* ------------------------------------------------------------------------- *)

Definition s5_tail_lit (s : ubsan_halts.Z.DeflateState.deflate_state) : ubsan_halts.Z.DeflateState.deflate_state :=
  if negb (Z.eqb (ubsan_halts.Z.DeflateState.ds_match_available s) 0) then
    let '(s, _) := ubsan_halts.Z.Trees.tr_tally_lit s (arr_get (ubsan_halts.Z.DeflateState.ds_window s)
      (ubsan_halts.Z.DeflateState.ds_strstart s - 1)) in
    ubsan_halts.Z.DeflateState.set_match_available s 0
  else s.

Definition rt_tail_lit (t : RtDeflate14.DSt) : RtDeflate14.DSt :=
  if negb (Z.eqb (RtDeflate14.ls_matchavail (RtDeflate14.d_ls t)) 0) then
    let tt := PngModel.Trees.tr_tally_lit (RtDeflate14.ls_window (RtDeflate14.d_ls t) (RtDeflate14.ls_strstart
      (RtDeflate14.d_ls t) - 1))
                              (Chunk.dg_sym_end (RtDeflate14.d_cfg t)) (RtDeflate14.d_ts t) in
    RtDeflate14.setD_ls (RtDeflate14.setL_matchavail 0 (RtDeflate14.d_ls t)) (RtDeflate14.setD_ts (snd tt) t)
  else t.

Lemma rt_tail_slow_shape : forall flush t,
  RtDeflate14.ds_tail flush true true t
  = rt_tail_core flush
      (RtDeflate14.setD_ls (RtDeflate14.setL_insert (if Z.ltb (RtDeflate14.ls_strstart (RtDeflate14.d_ls (rt_tail_lit
        t))) (Chunk.MIN_MATCH - 1)
                                   then RtDeflate14.ls_strstart (RtDeflate14.d_ls (rt_tail_lit t)) else Chunk.MIN_MATCH
                                     - 1)
                                  (RtDeflate14.d_ls (rt_tail_lit t))) (rt_tail_lit t)).
Proof. intros flush t. reflexivity. Qed.

Theorem m_tail_lit_g : forall gw gm, em_pairs_w (2 ^ (gm + 6)) -> forall s t po pi,
  dst_rel s t po pi -> mt_inv_g gw gm t -> em_inv_w s ->
  dst_rel (s5_tail_lit s) (rt_tail_lit t) po pi /\ mt_inv_g gw gm (rt_tail_lit t) /\ em_core_w (s5_tail_lit s).
Proof.
  intros gw gm EP s t po pi Hd Hm He.
  pose proof Hd as (_ & Hl & _).
  pose proof (lzr_ma _ _ Hl) as Ema. pose proof (lzr_ss _ _ Hl) as Ess. pose proof (lzr_win _ _ Hl) as Hrw.
  pose proof ((mt_ws_g gw gm) t Hm) as Hws. rewrite Hws in Hrw.
  pose proof ((mtg_ma _ _) t Hm) as Hma0. pose proof ((mtg_ms _ _) t Hm) as Hms.
  pose proof (RiskIface.mi_room _ Hms) as Hrm. pose proof (RiskIface.mi_look _ Hms) as Hlk. rewrite Hws in Hrm.
  unfold s5_tail_lit, rt_tail_lit. rewrite Ema.
  destruct (Z.eqb_spec (RtDeflate14.ls_matchavail (RtDeflate14.d_ls t)) 0) as [E0|E0]; cbn [negb].
  - split; [exact Hd|]. split; [exact Hm | exact (em_inv_w_core s He)].
  - assert (Hss1 : 1 <= RtDeflate14.ls_strstart (RtDeflate14.d_ls t)) by (destruct Hma0 as [M|[M1 M2]]; [lia | exact
    M2]).
    assert (Ew : arr_get (ubsan_halts.Z.DeflateState.ds_window s) (ubsan_halts.Z.DeflateState.ds_strstart s - 1) =
      RtDeflate14.ls_window (RtDeflate14.d_ls t) (RtDeflate14.ls_strstart (RtDeflate14.d_ls t) - 1))
      by (rewrite Ess; apply Hrw; lia).
    cbv zeta. rewrite Ew.
    destruct ((ep_lit _ EP) s t po pi (RtDeflate14.ls_window (RtDeflate14.d_ls t) (RtDeflate14.ls_strstart
      (RtDeflate14.d_ls t) - 1)) Hd He
        ltac:(rewrite (lbs_of_dst_g gw gm _ _ _ _ Hd ((m_cfg_facts_g gw gm) t Hm)); lia))
      as (T1 & T2 & T3 & T4).
    destruct (ubsan_halts.Z.Trees.tr_tally_lit s (RtDeflate14.ls_window (RtDeflate14.d_ls t) (RtDeflate14.ls_strstart
      (RtDeflate14.d_ls t) - 1))) as [st bf] eqn:ET.
    cbn [fst snd] in T1, T2, T3, T4.
    set (t' := RtDeflate14.setD_ts (snd (PngModel.Trees.tr_tally_lit (RtDeflate14.ls_window (RtDeflate14.d_ls t)
      (RtDeflate14.ls_strstart (RtDeflate14.d_ls t) - 1))
                                  (Chunk.dg_sym_end (RtDeflate14.d_cfg t)) (RtDeflate14.d_ts t))) t) in *.
    pose proof T1 as (_ & Hl1 & _).
    assert (Hl1' : lz_rel st (RtDeflate14.setD_ls (RtDeflate14.d_ls t') t')) by (rewrite rt_setD_ls_eta; exact Hl1).
    pose proof (lz_set_match_available st t' (RtDeflate14.d_ls t') 0 0 Hl1' eq_refl) as A1.
    split; [|split].
    + eapply m_lz_step; [exact T1 | reflexivity | exact A1].
    + apply ((mt_inv_lsonly_g gw gm) t _ Hm); try (constructor; reflexivity).
      all: first [right; reflexivity | exact (RiskIface.mi_ins _ Hms)
                 (* B4: the pending literal is tallied (one symbol) and the flag drops to 0 *)
                 | (apply (blk_ok_step t);
                    [ exact ((symnext_of_rel gw gm _ _ po pi T1) ((m_cfg_facts_g gw gm) t Hm))
                    | subst t'; cbn [RtDeflate14.d_ls RtDeflate14.d_ts RtDeflate14.setD_ls RtDeflate14.setD_ts]; rt_ls;
                      rewrite tally_lit_symnext; destruct Hma0 as [M|[M _]]; lia
                    | exact (proj1 ((mtg_blk _ _) t Hm)) ]) ].
    + exact (em_core_w_frame st _ (MFill2.m_em_of_nonlz st (ubsan_halts.Z.DeflateState.set_match_available st 0)
      eq_refl) T3).
Qed.
(* Corollary of the general lemma above. *)
Theorem m_tail_lit : forall s t po pi,
  dst_rel s t po pi -> mt_inv t -> em_inv s ->
  dst_rel (s5_tail_lit s) (rt_tail_lit t) po pi /\ mt_inv (rt_tail_lit t) /\ em_core (s5_tail_lit s).
Proof.
  intros s t po pi Hd Hm He.
  destruct (m_tail_lit_g 15 8 (em_pairs_w_hi 8 ltac:(lia)) s t po pi Hd (mt_inv_to_g t Hm) (em_inv_w_of s He))
    as (A & B & C).
  (* mt_inv back: rt_tail_lit keeps d_cfg, and the wrap is the geometry's *)
  assert (Cf : RtDeflate14.d_cfg (rt_tail_lit t) = RtDeflate14.d_cfg t)
    by (unfold rt_tail_lit; cbv zeta; repeat match goal with |- context [if ?b then _ else _] => destruct b end;
        reflexivity).
  assert (Mt : mt_inv (rt_tail_lit t)).
  { apply (proj2 (mt_inv_g_15_8 _)). split; [exact B|].
    assert (Wu : Chunk.dg_wrap (RtDeflate14.d_cfg (rt_tail_lit t)) = RtDeflate14.d_wrap (rt_tail_lit t))
      by (rewrite (mtg_cfg _ _ _ B) at 1; unfold cf_geom_g, Chunk.defl_geom_wrap; cbn [Chunk.dg_wrap]; reflexivity).
    assert (Wt : Chunk.dg_wrap (RtDeflate14.d_cfg t) = RtDeflate14.d_wrap t)
      by (rewrite (mt_cfg t Hm) at 1; unfold cf_geom_s, Chunk.defl_geom_wrap; cbn [Chunk.dg_wrap]; reflexivity).
    rewrite <- Wu, Cf, Wt. exact (mt_wrap t Hm). }
  split; [exact A|]. split; [exact Mt|].
  apply em_core_of_w; [|exact C].
  rewrite (sg_lit_bufsize _ (s5_geom_of_g _ (m_s5_geom_g 15 8 _ _ (proj1 A) B))). lia.
Qed.

Lemma m_tail_insert_core_g : forall gw gm s t po pi v5 v,
  dst_rel s t po pi -> mt_inv_g gw gm t -> em_core_w s -> v5 = v -> 0 <= v <= RtDeflate14.ls_strstart (RtDeflate14.d_ls
    t) ->
  dst_rel (ubsan_halts.Z.DeflateState.set_insert s v5) (RtDeflate14.setD_ls (RtDeflate14.setL_insert v (RtDeflate14.d_ls
    t)) t) po pi
  /\ mt_inv_g gw gm (RtDeflate14.setD_ls (RtDeflate14.setL_insert v (RtDeflate14.d_ls t)) t) /\ em_core_w
    (ubsan_halts.Z.DeflateState.set_insert s v5).
Proof.
  intros gw gm s t po pi v5 v Hd Hm He Hv Hr.
  pose proof Hd as (_ & Hl0 & _).
  assert (Hl : lz_rel s (RtDeflate14.setD_ls (RtDeflate14.d_ls t) t)) by (rewrite rt_setD_ls_eta; exact Hl0).
  split; [|split].
  - apply (m_lz_step s _ t _ po pi Hd); [reflexivity|]. exact (lz_set_insert s t (RtDeflate14.d_ls t) v5 v Hl Hv).
  - exact ((mt_inv_set_insert_g gw gm) t v Hm Hr).
  - exact (em_core_w_frame s (ubsan_halts.Z.DeflateState.set_insert s v5) (MFill2.m_em_of_nonlz s
    (ubsan_halts.Z.DeflateState.set_insert s v5) eq_refl) He).
Qed.
(* Corollary of the general lemma above. *)
Lemma m_tail_insert_core : forall s t po pi v5 v,
  dst_rel s t po pi -> mt_inv t -> em_core s -> v5 = v -> 0 <= v <= RtDeflate14.ls_strstart (RtDeflate14.d_ls t) ->
  dst_rel (ubsan_halts.Z.DeflateState.set_insert s v5) (RtDeflate14.setD_ls (RtDeflate14.setL_insert v (RtDeflate14.d_ls
    t)) t) po pi
  /\ mt_inv (RtDeflate14.setD_ls (RtDeflate14.setL_insert v (RtDeflate14.d_ls t)) t) /\ em_core
    (ubsan_halts.Z.DeflateState.set_insert s v5).
Proof.
  intros s t po pi v5 v Hd Hm Hc Ev Hv.
  destruct (m_tail_insert_core_g 15 8 s t po pi v5 v Hd (mt_inv_to_g t Hm) (em_core_w_of s Hc) Ev Hv)
    as (A & B & C).
  (* mt_inv back: the new state differs from t only in d_ls, so the geometry and the wrap are t's *)
  assert (Mt : mt_inv (RtDeflate14.setD_ls (RtDeflate14.setL_insert v (RtDeflate14.d_ls t)) t)).
  { apply (proj2 (mt_inv_g_15_8 _)). split; [exact B|]. exact (mt_wrap t Hm). }
  split; [exact A|]. split; [exact Mt|].
  apply em_core_of_w; [|exact C].
  change (ubsan_halts.Z.DeflateState.ds_lit_bufsize (ubsan_halts.Z.DeflateState.set_insert s v5)) with
    (ubsan_halts.Z.DeflateState.ds_lit_bufsize s).
  exact (proj1 (ec_lbs _ Hc)).
Qed.

Theorem m_slow_tail_g : forall gw gm, em_pairs_w (2 ^ (gm + 6)) -> forall s t po pi flush,
  dst_rel s t po pi -> mt_inv_g gw gm t -> em_inv_w s ->
  let s1 := s5_tail_lit s in
  let s2 := ubsan_halts.Z.DeflateState.set_insert s1 (if Z.ltb (ubsan_halts.Z.DeflateState.ds_strstart s1)
    (ubsan_halts.Z.DeflateState.MIN_MATCH - 1)
                              then ubsan_halts.Z.DeflateState.ds_strstart s1 else ubsan_halts.Z.DeflateState.MIN_MATCH -
                                1) in
  bs_of (snd (ubsan_halts.Z.DeflateBlk.deflate_tail s2 flush)) = fst (RtDeflate14.ds_tail flush true true t)
  /\ dst_rel (fst (ubsan_halts.Z.DeflateBlk.deflate_tail s2 flush)) (snd (RtDeflate14.ds_tail flush true true t)) po pi
  /\ mt_inv_g gw gm (snd (RtDeflate14.ds_tail flush true true t))
  /\ (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm (fst
    (ubsan_halts.Z.DeflateBlk.deflate_tail s2 flush))) <> 0 ->
      em_inv_w (fst (ubsan_halts.Z.DeflateBlk.deflate_tail s2 flush))).
Proof.
  intros gw gm EP s t po pi flush Hd Hm He s1 s2. subst s2 s1. rewrite rt_tail_slow_shape.
  destruct ((m_tail_lit_g gw gm EP) s t po pi Hd Hm He) as (J1 & J2 & J3).
  pose proof J1 as (_ & Hl & _).
  pose proof (RiskIface.mi_str _ ((mtg_ms _ _) _ J2)) as Hst.
  assert (Hr : 0 <= (if Z.ltb (RtDeflate14.ls_strstart (RtDeflate14.d_ls (rt_tail_lit t))) (Chunk.MIN_MATCH - 1)
                     then RtDeflate14.ls_strstart (RtDeflate14.d_ls (rt_tail_lit t)) else Chunk.MIN_MATCH - 1)
               <= RtDeflate14.ls_strstart (RtDeflate14.d_ls (rt_tail_lit t))).
  { unfold Chunk.MIN_MATCH. destruct (Z.ltb_spec (RtDeflate14.ls_strstart (RtDeflate14.d_ls (rt_tail_lit t))) (3 - 1));
    lia. }
  assert (Hv : (if Z.ltb (ubsan_halts.Z.DeflateState.ds_strstart (s5_tail_lit s)) (ubsan_halts.Z.DeflateState.MIN_MATCH
    - 1)
                then ubsan_halts.Z.DeflateState.ds_strstart (s5_tail_lit s) else ubsan_halts.Z.DeflateState.MIN_MATCH -
                  1)
               = (if Z.ltb (RtDeflate14.ls_strstart (RtDeflate14.d_ls (rt_tail_lit t))) (Chunk.MIN_MATCH - 1)
                  then RtDeflate14.ls_strstart (RtDeflate14.d_ls (rt_tail_lit t)) else Chunk.MIN_MATCH - 1))
    by (rewrite (lzr_ss _ _ Hl); reflexivity).
  destruct ((m_tail_insert_core_g gw gm) _ _ po pi _ _ J1 J2 J3 Hv Hr) as (K1 & K2 & K3).
  exact ((m_tail_core_g gw gm EP) _ _ po pi flush K1 K2 K3).
Qed.
(* Corollary of the general lemma above. *)
Theorem m_slow_tail : forall s t po pi flush,
  dst_rel s t po pi -> mt_inv t -> em_inv s ->
  let s1 := s5_tail_lit s in
  let s2 := ubsan_halts.Z.DeflateState.set_insert s1 (if Z.ltb (ubsan_halts.Z.DeflateState.ds_strstart s1)
    (ubsan_halts.Z.DeflateState.MIN_MATCH - 1)
                              then ubsan_halts.Z.DeflateState.ds_strstart s1 else ubsan_halts.Z.DeflateState.MIN_MATCH -
                                1) in
  bs_of (snd (ubsan_halts.Z.DeflateBlk.deflate_tail s2 flush)) = fst (RtDeflate14.ds_tail flush true true t)
  /\ dst_rel (fst (ubsan_halts.Z.DeflateBlk.deflate_tail s2 flush)) (snd (RtDeflate14.ds_tail flush true true t)) po pi
  /\ mt_inv (snd (RtDeflate14.ds_tail flush true true t))
  /\ (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm (fst
    (ubsan_halts.Z.DeflateBlk.deflate_tail s2 flush))) <> 0 ->
      em_inv (fst (ubsan_halts.Z.DeflateBlk.deflate_tail s2 flush))).
Proof.
  intros s t po pi flush Hd Hm He.
  pose proof (m_slow_tail_g 15 8 (em_pairs_w_hi 8 ltac:(lia)) s t po pi flush Hd (mt_inv_to_g t Hm)
                (em_inv_w_of s He)) as G.
  cbv zeta in G |- *.
  destruct G as (A & B & C & D).
  set (t' := snd (RtDeflate14.ds_tail flush true true t)) in *.
  (* mt_inv back: ds_tail keeps d_cfg (RtParamsFacts), and the wrap is the geometry's *)
  assert (Mt : mt_inv t').
  { apply (proj2 (mt_inv_g_15_8 _)). split; [exact C|].
    assert (Wu : Chunk.dg_wrap (RtDeflate14.d_cfg t') = RtDeflate14.d_wrap t')
      by (rewrite (mtg_cfg _ _ _ C) at 1; unfold cf_geom_g, Chunk.defl_geom_wrap; cbn [Chunk.dg_wrap]; reflexivity).
    assert (Wt : Chunk.dg_wrap (RtDeflate14.d_cfg t) = RtDeflate14.d_wrap t)
      by (rewrite (mt_cfg t Hm) at 1; unfold cf_geom_s, Chunk.defl_geom_wrap; cbn [Chunk.dg_wrap]; reflexivity).
    rewrite <- Wu. unfold t'. rewrite RtDeflate14Facts.cf_ds_tail, Wt. exact (mt_wrap t Hm). }
  split; [exact A|]. split; [exact B|]. split; [exact Mt|].
  intros N. apply em_inv_of_w; [|exact (D N)].
  rewrite (sg_lit_bufsize _ (s5_geom_of_g _ (m_s5_geom_g 15 8 _ _ (proj1 B) C))). lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  D15: deflate_slow                                                     *)
(* ------------------------------------------------------------------------- *)

Theorem m_deflate_slow_g : forall gw gm, em_pairs_w (2 ^ (gm + 6)) -> forall s t pre_out pre_in flush,
  dst_rel s t pre_out pre_in -> mt_inv_g gw gm t -> em_inv_w s ->
  4 <= Chunk.dg_level (RtDeflate14.d_cfg t) <= 9 ->
  bs_of (snd (ubsan_halts.Z.DeflateBlk.deflate_slow s flush)) = fst (RtDeflate14.deflate_slow flush t)
  /\ dst_rel (fst (ubsan_halts.Z.DeflateBlk.deflate_slow s flush)) (snd (RtDeflate14.deflate_slow flush t)) pre_out
    pre_in
  /\ mt_inv_g gw gm (snd (RtDeflate14.deflate_slow flush t))
  /\ (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm (fst
    (ubsan_halts.Z.DeflateBlk.deflate_slow s flush))) <> 0 ->
      em_inv_w (fst (ubsan_halts.Z.DeflateBlk.deflate_slow s flush))).
Proof.
  intros gw gm EP s t po pi flush Hd Hm He Hlev.
  pose proof ((msr_nonneg_g gw gm) t Hm) as H0. unfold msr in H0.
  assert (Hn : msr t < Z.of_nat (ubsan_halts.Z.DeflateBlk.lz_fuel s)).
  { pose proof Hd as (_ & Hl & _). unfold ubsan_halts.Z.DeflateBlk.lz_fuel, msr.
    rewrite (MFill4.m_avail_zlen s t po pi Hd), (lzr_la _ _ Hl). lia. }
  assert (Hf : msr t < Z.of_nat (RtDeflate14.ds_fuel t)) by (unfold RtDeflate14.ds_fuel, msr; lia).
  pose proof ((m_slow_loop_g gw gm EP) _ _ s t po pi flush Hd Hm He Hlev Hn Hf) as HL.
  unfold ubsan_halts.Z.DeflateBlk.deflate_slow, RtDeflate14.deflate_slow.
  destruct (ubsan_halts.Z.DeflateBlk.deflate_slow_loop (ubsan_halts.Z.DeflateBlk.lz_fuel s) s flush) as [s1 [b|]];
    destruct (RtDeflate14.ds_loop (RtDeflate14.ds_fuel t) flush t) as [[b'|] t1]; cbn [floop_rel_g] in HL; try
      contradiction.
  - exact HL.
  - destruct HL as (H1 & H2 & H3). exact ((m_slow_tail_g gw gm EP) s1 t1 po pi flush H1 H2 H3).
Qed.
(* Corollary of the general lemma above. *)
Theorem m_deflate_slow : forall s t pre_out pre_in flush,
  dst_rel s t pre_out pre_in -> mt_inv t -> em_inv s ->
  4 <= Chunk.dg_level (RtDeflate14.d_cfg t) <= 9 ->
  bs_of (snd (ubsan_halts.Z.DeflateBlk.deflate_slow s flush)) = fst (RtDeflate14.deflate_slow flush t)
  /\ dst_rel (fst (ubsan_halts.Z.DeflateBlk.deflate_slow s flush)) (snd (RtDeflate14.deflate_slow flush t)) pre_out
    pre_in
  /\ mt_inv (snd (RtDeflate14.deflate_slow flush t))
  /\ (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm (fst
    (ubsan_halts.Z.DeflateBlk.deflate_slow s flush))) <> 0 ->
      em_inv (fst (ubsan_halts.Z.DeflateBlk.deflate_slow s flush))).
Proof.
  intros s t pre_out pre_in flush Hd Hm He Hlev.
  destruct (m_deflate_slow_g 15 8 (em_pairs_w_hi 8 ltac:(lia)) s t pre_out pre_in flush Hd (mt_inv_to_g t Hm)
              (em_inv_w_of s He) Hlev) as (A & B & C & D).
  set (t' := snd (RtDeflate14.deflate_slow flush t)) in *.
  (* mt_inv back: deflate_slow keeps d_cfg (RtParamsFacts), and the wrap is the geometry's *)
  assert (Mt : mt_inv t').
  { apply (proj2 (mt_inv_g_15_8 _)). split; [exact C|].
    assert (Wu : Chunk.dg_wrap (RtDeflate14.d_cfg t') = RtDeflate14.d_wrap t')
      by (rewrite (mtg_cfg _ _ _ C) at 1; unfold cf_geom_g, Chunk.defl_geom_wrap; cbn [Chunk.dg_wrap]; reflexivity).
    assert (Wt : Chunk.dg_wrap (RtDeflate14.d_cfg t) = RtDeflate14.d_wrap t)
      by (rewrite (mt_cfg t Hm) at 1; unfold cf_geom_s, Chunk.defl_geom_wrap; cbn [Chunk.dg_wrap]; reflexivity).
    rewrite <- Wu. unfold t'. rewrite RtDeflate14Facts.cf_slow, Wt. exact (mt_wrap t Hm). }
  split; [exact A|]. split; [exact B|]. split; [exact Mt|].
  intros N. apply em_inv_of_w; [|exact (D N)].
  rewrite (sg_lit_bufsize _ (s5_geom_of_g _ (m_s5_geom_g 15 8 _ _ (proj1 B) C))). lia.
Qed.
