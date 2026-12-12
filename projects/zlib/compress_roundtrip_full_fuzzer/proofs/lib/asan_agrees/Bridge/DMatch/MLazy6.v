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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2 Require RtDeflate14Facts.   (* [fb14] the 29 RT facts at the twin *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch Require Import DMatchDefsG MChainW MFill2 MFill3 MFill4 MLm2 MLm3 MFast1 MFast3 MFast4 MFast5 MLazy1 MLazy2 MLazy3 MLazy4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DEmit Require Import DEmitDefsG DEmitDefsG2 DEmitIfaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge Require Import IRelCallC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.RtParamsFacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require DeflateState DeflateLz DeflateBlk Trees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Bridge.IRelArr asan_agrees.Bridge.IRelDefl plain_halts.Bridge.S5Fields.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DEmit Require Import DEmitIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch Require Import DMatchDefs MBasic MLz MFill1 MFast2 MFast6
  MFast7 MLazy5.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch Require MFill2 MFill4.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(* kitfix4 alias stage: Module SLz := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateLz expanded *)
Module SBlk := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateBlk.
Module STr := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.Trees.

(* ------------------------------------------------------------------------- *)
(* 1.  The loop                                                              *)
(* ------------------------------------------------------------------------- *)

Theorem m_slow_loop_g : forall gw gm, em_pairs_w (2 ^ (gm + 6)) -> forall n m s t po pi flush,
  dst_rel s t po pi -> mt_inv_g gw gm t -> em_inv_w s -> 4 <= RC.dg_level (RD.d_cfg t) <= 9 ->
  msr t < Z.of_nat n -> msr t < Z.of_nat m ->
  (floop_rel_g gw gm) po pi (SBlk.deflate_slow_loop n s flush) (RD.ds_loop m flush t).
Proof.
  intros gw gm EP. induction n as [|n IH]; intros m s t po pi flush Hd Hm He Hlev Hn Hmm;
    pose proof ((msr_nonneg_g gw gm) t Hm) as H0; [lia|].
  destruct m as [|m]; [lia|].
  pose proof ((m_slow_step_g gw gm EP) s t po pi flush Hd Hm He Hlev) as Hs.
  cbn [SBlk.deflate_slow_loop RD.ds_loop].
  destruct (SBlk.deflate_slow_body s flush) as [s' [| |bs]];
    destruct (RD.ds_step flush t) as [t'|bs' t'|t']; cbn [fstep_rel_g] in Hs; try contradiction.
  - destruct Hs as (H1 & H2 & H3 & H4 & H5).
    apply IH; try assumption; [rewrite H5; exact Hlev | lia | lia].
  - exact Hs.
  - exact Hs.
Qed.
(* Corollary of the general lemma above. *)
Theorem m_slow_loop : forall n m s t po pi flush,
  dst_rel s t po pi -> mt_inv t -> em_inv s -> 4 <= RC.dg_level (RD.d_cfg t) <= 9 ->
  msr t < Z.of_nat n -> msr t < Z.of_nat m ->
  floop_rel po pi (SBlk.deflate_slow_loop n s flush) (RD.ds_loop m flush t).
Proof.
  intros n m s t po pi flush Hd Hm He Hlev Hn Hmm.
  pose proof (m_slow_loop_g 15 8 (em_pairs_w_hi 8 ltac:(lia)) n m s t po pi flush Hd (mt_inv_to_g t Hm)
                (em_inv_w_of s He) Hlev Hn Hmm) as G.
  (* the old records back: mt_inv from the 15 / 8 instance at the input's geometry (the wrap is the geometry's),
     em_inv from em_inv_w at the S5 state's lit_bufsize 2 ^ 14 *)
  assert (MT : forall u, RD.d_cfg u = RD.d_cfg t -> mt_inv_g 15 8 u -> mt_inv u).
  { intros u Cu Gu. apply (proj2 (mt_inv_g_15_8 u)). split; [exact Gu|].
    assert (Wu : RC.dg_wrap (RD.d_cfg u) = RD.d_wrap u)
      by (rewrite (mtg_cfg _ _ _ Gu) at 1; unfold cf_geom_g, RC.defl_geom_wrap; cbn [RC.dg_wrap]; reflexivity).
    assert (Wt : RC.dg_wrap (RD.d_cfg t) = RD.d_wrap t)
      by (rewrite (mt_cfg t Hm) at 1; unfold cf_geom_s, RC.defl_geom_wrap; cbn [RC.dg_wrap]; reflexivity).
    rewrite <- Wu, Cu, Wt. exact (mt_wrap t Hm). }
  assert (EM : forall s' t' po' pi', dst_rel s' t' po' pi' -> mt_inv_g 15 8 t' -> em_inv_w s' -> em_inv s').
  { intros s' t' po' pi' Hd' Gt Ew. apply em_inv_of_w; [|exact Ew].
    rewrite (sg_lit_bufsize _ (s5_geom_of_g _ (m_s5_geom_g 15 8 s' t' (proj1 Hd') Gt))). lia. }
  pose proof (RtParamsFacts.cf_ds_loop m flush t) as Cf.
  revert G Cf. destruct (SBlk.deflate_slow_loop n s flush) as [s' [bs|]];
    destruct (RD.ds_loop m flush t) as [[bs'|] t']; cbn [floop_rel_g floop_rel snd]; intros G Cf; try exact G.
  - destruct G as (A & B & C & D). split; [exact A|]. split; [exact B|].
    split; [exact (MT t' Cf C) | intros N; exact (EM s' t' po pi B C (D N))].
  - destruct G as (A & B & C). split; [exact A|]. split; [exact (MT t' Cf B) | exact (EM s' t' po pi A B C)].
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  The tail                                                              *)
(* ------------------------------------------------------------------------- *)

Definition s5_tail_lit (s : DS.deflate_state) : DS.deflate_state :=
  if negb (Z.eqb (DS.ds_match_available s) 0) then
    let '(s, _) := STr.tr_tally_lit s (arr_get (DS.ds_window s) (DS.ds_strstart s - 1)) in
    DS.set_match_available s 0
  else s.

Definition rt_tail_lit (t : RD.DSt) : RD.DSt :=
  if negb (Z.eqb (RD.ls_matchavail (RD.d_ls t)) 0) then
    let tt := RT.tr_tally_lit (RD.ls_window (RD.d_ls t) (RD.ls_strstart (RD.d_ls t) - 1))
                              (RC.dg_sym_end (RD.d_cfg t)) (RD.d_ts t) in
    RD.setD_ls (RD.setL_matchavail 0 (RD.d_ls t)) (RD.setD_ts (snd tt) t)
  else t.

Lemma rt_tail_slow_shape : forall flush t,
  RD.ds_tail flush true true t
  = rt_tail_core flush
      (RD.setD_ls (RD.setL_insert (if Z.ltb (RD.ls_strstart (RD.d_ls (rt_tail_lit t))) (RC.MIN_MATCH - 1)
                                   then RD.ls_strstart (RD.d_ls (rt_tail_lit t)) else RC.MIN_MATCH - 1)
                                  (RD.d_ls (rt_tail_lit t))) (rt_tail_lit t)).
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
  pose proof (RK.mi_room _ Hms) as Hrm. pose proof (RK.mi_look _ Hms) as Hlk. rewrite Hws in Hrm.
  unfold s5_tail_lit, rt_tail_lit. rewrite Ema.
  destruct (Z.eqb_spec (RD.ls_matchavail (RD.d_ls t)) 0) as [E0|E0]; cbn [negb].
  - split; [exact Hd|]. split; [exact Hm | exact (em_inv_w_core s He)].
  - assert (Hss1 : 1 <= RD.ls_strstart (RD.d_ls t)) by (destruct Hma0 as [M|[M1 M2]]; [lia | exact M2]).
    assert (Ew : arr_get (DS.ds_window s) (DS.ds_strstart s - 1) = RD.ls_window (RD.d_ls t) (RD.ls_strstart (RD.d_ls t) - 1))
      by (rewrite Ess; apply Hrw; lia).
    cbv zeta. rewrite Ew.
    destruct ((ep_lit _ EP) s t po pi (RD.ls_window (RD.d_ls t) (RD.ls_strstart (RD.d_ls t) - 1)) Hd He
        ltac:(rewrite (lbs_of_dst_g gw gm _ _ _ _ Hd ((m_cfg_facts_g gw gm) t Hm)); lia))
      as (T1 & T2 & T3 & T4).
    destruct (STr.tr_tally_lit s (RD.ls_window (RD.d_ls t) (RD.ls_strstart (RD.d_ls t) - 1))) as [st bf] eqn:ET.
    cbn [fst snd] in T1, T2, T3, T4.
    set (t' := RD.setD_ts (snd (RT.tr_tally_lit (RD.ls_window (RD.d_ls t) (RD.ls_strstart (RD.d_ls t) - 1))
                                  (RC.dg_sym_end (RD.d_cfg t)) (RD.d_ts t))) t) in *.
    pose proof T1 as (_ & Hl1 & _).
    assert (Hl1' : lz_rel st (RD.setD_ls (RD.d_ls t') t')) by (rewrite rt_setD_ls_eta; exact Hl1).
    pose proof (lz_set_match_available st t' (RD.d_ls t') 0 0 Hl1' eq_refl) as A1.
    split; [|split].
    + eapply m_lz_step; [exact T1 | reflexivity | exact A1].
    + apply ((mt_inv_lsonly_g gw gm) t _ Hm); try (constructor; reflexivity).
      all: first [right; reflexivity | exact (RK.mi_ins _ Hms)
                 (* B4: the pending literal is tallied (one symbol) and the flag drops to 0 *)
                 | (apply (blk_ok_step t);
                    [ exact ((symnext_of_rel gw gm _ _ po pi T1) ((m_cfg_facts_g gw gm) t Hm))
                    | subst t'; cbn [RD.d_ls RD.d_ts RD.setD_ls RD.setD_ts]; rt_ls;
                      rewrite tally_lit_symnext; destruct Hma0 as [M|[M _]]; lia
                    | exact (proj1 ((mtg_blk _ _) t Hm)) ]) ].
    + exact (em_core_w_frame st _ (MFill2.m_em_of_nonlz st (DS.set_match_available st 0) eq_refl) T3).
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
  assert (Cf : RD.d_cfg (rt_tail_lit t) = RD.d_cfg t)
    by (unfold rt_tail_lit; cbv zeta; repeat match goal with |- context [if ?b then _ else _] => destruct b end;
        reflexivity).
  assert (Mt : mt_inv (rt_tail_lit t)).
  { apply (proj2 (mt_inv_g_15_8 _)). split; [exact B|].
    assert (Wu : RC.dg_wrap (RD.d_cfg (rt_tail_lit t)) = RD.d_wrap (rt_tail_lit t))
      by (rewrite (mtg_cfg _ _ _ B) at 1; unfold cf_geom_g, RC.defl_geom_wrap; cbn [RC.dg_wrap]; reflexivity).
    assert (Wt : RC.dg_wrap (RD.d_cfg t) = RD.d_wrap t)
      by (rewrite (mt_cfg t Hm) at 1; unfold cf_geom_s, RC.defl_geom_wrap; cbn [RC.dg_wrap]; reflexivity).
    rewrite <- Wu, Cf, Wt. exact (mt_wrap t Hm). }
  split; [exact A|]. split; [exact Mt|].
  apply em_core_of_w; [|exact C].
  rewrite (sg_lit_bufsize _ (s5_geom_of_g _ (m_s5_geom_g 15 8 _ _ (proj1 A) B))). lia.
Qed.

Lemma m_tail_insert_core_g : forall gw gm s t po pi v5 v,
  dst_rel s t po pi -> mt_inv_g gw gm t -> em_core_w s -> v5 = v -> 0 <= v <= RD.ls_strstart (RD.d_ls t) ->
  dst_rel (DS.set_insert s v5) (RD.setD_ls (RD.setL_insert v (RD.d_ls t)) t) po pi
  /\ mt_inv_g gw gm (RD.setD_ls (RD.setL_insert v (RD.d_ls t)) t) /\ em_core_w (DS.set_insert s v5).
Proof.
  intros gw gm s t po pi v5 v Hd Hm He Hv Hr.
  pose proof Hd as (_ & Hl0 & _).
  assert (Hl : lz_rel s (RD.setD_ls (RD.d_ls t) t)) by (rewrite rt_setD_ls_eta; exact Hl0).
  split; [|split].
  - apply (m_lz_step s _ t _ po pi Hd); [reflexivity|]. exact (lz_set_insert s t (RD.d_ls t) v5 v Hl Hv).
  - exact ((mt_inv_set_insert_g gw gm) t v Hm Hr).
  - exact (em_core_w_frame s (DS.set_insert s v5) (MFill2.m_em_of_nonlz s (DS.set_insert s v5) eq_refl) He).
Qed.
(* Corollary of the general lemma above. *)
Lemma m_tail_insert_core : forall s t po pi v5 v,
  dst_rel s t po pi -> mt_inv t -> em_core s -> v5 = v -> 0 <= v <= RD.ls_strstart (RD.d_ls t) ->
  dst_rel (DS.set_insert s v5) (RD.setD_ls (RD.setL_insert v (RD.d_ls t)) t) po pi
  /\ mt_inv (RD.setD_ls (RD.setL_insert v (RD.d_ls t)) t) /\ em_core (DS.set_insert s v5).
Proof.
  intros s t po pi v5 v Hd Hm Hc Ev Hv.
  destruct (m_tail_insert_core_g 15 8 s t po pi v5 v Hd (mt_inv_to_g t Hm) (em_core_w_of s Hc) Ev Hv)
    as (A & B & C).
  (* mt_inv back: the new state differs from t only in d_ls, so the geometry and the wrap are t's *)
  assert (Mt : mt_inv (RD.setD_ls (RD.setL_insert v (RD.d_ls t)) t)).
  { apply (proj2 (mt_inv_g_15_8 _)). split; [exact B|]. exact (mt_wrap t Hm). }
  split; [exact A|]. split; [exact Mt|].
  apply em_core_of_w; [|exact C].
  change (DS.ds_lit_bufsize (DS.set_insert s v5)) with (DS.ds_lit_bufsize s).
  exact (proj1 (ec_lbs _ Hc)).
Qed.

Theorem m_slow_tail_g : forall gw gm, em_pairs_w (2 ^ (gm + 6)) -> forall s t po pi flush,
  dst_rel s t po pi -> mt_inv_g gw gm t -> em_inv_w s ->
  let s1 := s5_tail_lit s in
  let s2 := DS.set_insert s1 (if Z.ltb (DS.ds_strstart s1) (DS.MIN_MATCH - 1)
                              then DS.ds_strstart s1 else DS.MIN_MATCH - 1) in
  bs_of (snd (SBlk.deflate_tail s2 flush)) = fst (RD.ds_tail flush true true t)
  /\ dst_rel (fst (SBlk.deflate_tail s2 flush)) (snd (RD.ds_tail flush true true t)) po pi
  /\ mt_inv_g gw gm (snd (RD.ds_tail flush true true t))
  /\ (DS.cs_avail_out (DS.ds_strm (fst (SBlk.deflate_tail s2 flush))) <> 0 ->
      em_inv_w (fst (SBlk.deflate_tail s2 flush))).
Proof.
  intros gw gm EP s t po pi flush Hd Hm He s1 s2. subst s2 s1. rewrite rt_tail_slow_shape.
  destruct ((m_tail_lit_g gw gm EP) s t po pi Hd Hm He) as (J1 & J2 & J3).
  pose proof J1 as (_ & Hl & _).
  pose proof (RK.mi_str _ ((mtg_ms _ _) _ J2)) as Hst.
  assert (Hr : 0 <= (if Z.ltb (RD.ls_strstart (RD.d_ls (rt_tail_lit t))) (RC.MIN_MATCH - 1)
                     then RD.ls_strstart (RD.d_ls (rt_tail_lit t)) else RC.MIN_MATCH - 1)
               <= RD.ls_strstart (RD.d_ls (rt_tail_lit t))).
  { unfold RC.MIN_MATCH. destruct (Z.ltb_spec (RD.ls_strstart (RD.d_ls (rt_tail_lit t))) (3 - 1)); lia. }
  assert (Hv : (if Z.ltb (DS.ds_strstart (s5_tail_lit s)) (DS.MIN_MATCH - 1)
                then DS.ds_strstart (s5_tail_lit s) else DS.MIN_MATCH - 1)
               = (if Z.ltb (RD.ls_strstart (RD.d_ls (rt_tail_lit t))) (RC.MIN_MATCH - 1)
                  then RD.ls_strstart (RD.d_ls (rt_tail_lit t)) else RC.MIN_MATCH - 1))
    by (rewrite (lzr_ss _ _ Hl); reflexivity).
  destruct ((m_tail_insert_core_g gw gm) _ _ po pi _ _ J1 J2 J3 Hv Hr) as (K1 & K2 & K3).
  exact ((m_tail_core_g gw gm EP) _ _ po pi flush K1 K2 K3).
Qed.
(* Corollary of the general lemma above. *)
Theorem m_slow_tail : forall s t po pi flush,
  dst_rel s t po pi -> mt_inv t -> em_inv s ->
  let s1 := s5_tail_lit s in
  let s2 := DS.set_insert s1 (if Z.ltb (DS.ds_strstart s1) (DS.MIN_MATCH - 1)
                              then DS.ds_strstart s1 else DS.MIN_MATCH - 1) in
  bs_of (snd (SBlk.deflate_tail s2 flush)) = fst (RD.ds_tail flush true true t)
  /\ dst_rel (fst (SBlk.deflate_tail s2 flush)) (snd (RD.ds_tail flush true true t)) po pi
  /\ mt_inv (snd (RD.ds_tail flush true true t))
  /\ (DS.cs_avail_out (DS.ds_strm (fst (SBlk.deflate_tail s2 flush))) <> 0 ->
      em_inv (fst (SBlk.deflate_tail s2 flush))).
Proof.
  intros s t po pi flush Hd Hm He.
  pose proof (m_slow_tail_g 15 8 (em_pairs_w_hi 8 ltac:(lia)) s t po pi flush Hd (mt_inv_to_g t Hm)
                (em_inv_w_of s He)) as G.
  cbv zeta in G |- *.
  destruct G as (A & B & C & D).
  set (t' := snd (RD.ds_tail flush true true t)) in *.
  (* mt_inv back: ds_tail keeps d_cfg (RtParamsFacts), and the wrap is the geometry's *)
  assert (Mt : mt_inv t').
  { apply (proj2 (mt_inv_g_15_8 _)). split; [exact C|].
    assert (Wu : RC.dg_wrap (RD.d_cfg t') = RD.d_wrap t')
      by (rewrite (mtg_cfg _ _ _ C) at 1; unfold cf_geom_g, RC.defl_geom_wrap; cbn [RC.dg_wrap]; reflexivity).
    assert (Wt : RC.dg_wrap (RD.d_cfg t) = RD.d_wrap t)
      by (rewrite (mt_cfg t Hm) at 1; unfold cf_geom_s, RC.defl_geom_wrap; cbn [RC.dg_wrap]; reflexivity).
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
  4 <= RC.dg_level (RD.d_cfg t) <= 9 ->
  bs_of (snd (SBlk.deflate_slow s flush)) = fst (RD.deflate_slow flush t)
  /\ dst_rel (fst (SBlk.deflate_slow s flush)) (snd (RD.deflate_slow flush t)) pre_out pre_in
  /\ mt_inv_g gw gm (snd (RD.deflate_slow flush t))
  /\ (DS.cs_avail_out (DS.ds_strm (fst (SBlk.deflate_slow s flush))) <> 0 ->
      em_inv_w (fst (SBlk.deflate_slow s flush))).
Proof.
  intros gw gm EP s t po pi flush Hd Hm He Hlev.
  pose proof ((msr_nonneg_g gw gm) t Hm) as H0. unfold msr in H0.
  assert (Hn : msr t < Z.of_nat (SBlk.lz_fuel s)).
  { pose proof Hd as (_ & Hl & _). unfold SBlk.lz_fuel, msr.
    rewrite (MFill4.m_avail_zlen s t po pi Hd), (lzr_la _ _ Hl). lia. }
  assert (Hf : msr t < Z.of_nat (RD.ds_fuel t)) by (unfold RD.ds_fuel, msr; lia).
  pose proof ((m_slow_loop_g gw gm EP) _ _ s t po pi flush Hd Hm He Hlev Hn Hf) as HL.
  unfold SBlk.deflate_slow, RD.deflate_slow.
  destruct (SBlk.deflate_slow_loop (SBlk.lz_fuel s) s flush) as [s1 [b|]];
    destruct (RD.ds_loop (RD.ds_fuel t) flush t) as [[b'|] t1]; cbn [floop_rel_g] in HL; try contradiction.
  - exact HL.
  - destruct HL as (H1 & H2 & H3). exact ((m_slow_tail_g gw gm EP) s1 t1 po pi flush H1 H2 H3).
Qed.
(* Corollary of the general lemma above. *)
Theorem m_deflate_slow : forall s t pre_out pre_in flush,
  dst_rel s t pre_out pre_in -> mt_inv t -> em_inv s ->
  4 <= RC.dg_level (RD.d_cfg t) <= 9 ->
  bs_of (snd (SBlk.deflate_slow s flush)) = fst (RD.deflate_slow flush t)
  /\ dst_rel (fst (SBlk.deflate_slow s flush)) (snd (RD.deflate_slow flush t)) pre_out pre_in
  /\ mt_inv (snd (RD.deflate_slow flush t))
  /\ (DS.cs_avail_out (DS.ds_strm (fst (SBlk.deflate_slow s flush))) <> 0 ->
      em_inv (fst (SBlk.deflate_slow s flush))).
Proof.
  intros s t pre_out pre_in flush Hd Hm He Hlev.
  destruct (m_deflate_slow_g 15 8 (em_pairs_w_hi 8 ltac:(lia)) s t pre_out pre_in flush Hd (mt_inv_to_g t Hm)
              (em_inv_w_of s He) Hlev) as (A & B & C & D).
  set (t' := snd (RD.deflate_slow flush t)) in *.
  (* mt_inv back: deflate_slow keeps d_cfg (RtParamsFacts), and the wrap is the geometry's *)
  assert (Mt : mt_inv t').
  { apply (proj2 (mt_inv_g_15_8 _)). split; [exact C|].
    assert (Wu : RC.dg_wrap (RD.d_cfg t') = RD.d_wrap t')
      by (rewrite (mtg_cfg _ _ _ C) at 1; unfold cf_geom_g, RC.defl_geom_wrap; cbn [RC.dg_wrap]; reflexivity).
    assert (Wt : RC.dg_wrap (RD.d_cfg t) = RD.d_wrap t)
      by (rewrite (mt_cfg t Hm) at 1; unfold cf_geom_s, RC.defl_geom_wrap; cbn [RC.dg_wrap]; reflexivity).
    rewrite <- Wu. unfold t'. rewrite RtDeflate14Facts.cf_slow, Wt. exact (mt_wrap t Hm). }
  split; [exact A|]. split; [exact B|]. split; [exact Mt|].
  intros N. apply em_inv_of_w; [|exact (D N)].
  rewrite (sg_lit_bufsize _ (s5_geom_of_g _ (m_s5_geom_g 15 8 _ _ (proj1 B) C))). lia.
Qed.
