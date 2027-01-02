(** * J2M3.M3Sf0Pk — [PK_SF0 m3_inv] (            , 2026-11-03; M3Sf0.v's open obligation,
                           item 3).  r2 (07:1xZ): the slow -> fast case too, at DfSide r2 and M3Sf0's m3_inv r3,
      so [pk_sf0] is the whole [PK_SF0 m3_inv] and [m3_sf0_face] needs only M1's and M2's obligations.

    deflateParams at an SF0 target (level 1-9, (r6) strategy 0 / 1 / 4) from an [m3_inv] state, in [params_case]:
    - at a compressing level, [params_set] changes only [d_cfg] ([ps_lz]); every M2 field that reads the
      configuration reads it through the frame ([dg_frame]: GeomOk2, SldInv / BsFloor, the events), or through
      g-residue's DsInv re-frame;
    - the compression function changes only at a block boundary: [params_case]'s no-flush disjunct with
      [last_flush = -2] is refuted at a BUSY state by M3's [lf_ok];
    - fast -> slow at the boundary: the open block is empty, so its token list is [] ([toks_nil_at_boundary]), and the
      slow side invariant follows from the fast one;
    - slow -> fast at the boundary (r2): the slow walk's DsInv gives [matchavail = 0] and [matchlen < 3] there,
      and [f2_lt3] (rt_pl, ml_ok, lookahead 0) gives [prevlen < 3]; that is DfSide r2.  The boundary itself comes
      from [params_case]: [lf_ok] / [lf_fin] refute the no-flush disjunct at BUSY / FINISH states, and a fresh
      state is a boundary by its window ([sf_bnd]).

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel
  Require Import Base Chunk ZBitsOut Trees Deflate DeflateParams.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SwWin SwTally SwChain SwInv SwEv SwStep SwPend RtSession
  RtParamsInv ZRTreeState DfArm J2M1.M1Session.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J2M2 Require Import M2Ledger M2Pend M2Inv.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J2M3 Require Import M3Gen M3Sf0 M3Bnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import RtParamsFacts RtParamsPl RtParamsMl.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(* ========================================================================== *)
(** ** 1. params_set at a compressing level                                    *)
(* ========================================================================== *)

Lemma ps_lz : forall lv sg t, dg_level (d_cfg t) <> 0 ->
  params_set lv sg t = setD_cfg (d_cfg (params_set lv sg t)) t.
Proof.
  intros lv sg t H. unfold params_set. cbv zeta.
  destruct (negb (Z.eqb (dg_level (d_cfg t)) lv)).
  - replace ((dg_level (d_cfg t) =? 0) && negb (ts_matches (d_ts t) =? 0)) with false
      by (symmetry; apply andb_false_iff; left; apply Z.eqb_neq; exact H).
    destruct t; reflexivity.
  - destruct t; reflexivity.
Qed.

Lemma ps_level_eq : forall lv sg t, dg_level (d_cfg (params_set lv sg t)) = lv.
Proof.
  intros lv sg t. unfold params_set. cbv zeta.
  destruct (Z.eqb_spec (dg_level (d_cfg t)) lv) as [E|E]; cbn [negb].
  - cbn [d_cfg setD_cfg dg_set_strategy dg_level]. exact E.
  - reflexivity.
Qed.

Lemma ps_strategy_eq : forall lv sg t, dg_strategy (d_cfg (params_set lv sg t)) = sg.
Proof. intros lv sg t. unfold params_set. cbv zeta. reflexivity. Qed.

Lemma ins_view_cfg : forall g t, ins_view (setD_cfg g t) = setD_cfg g (ins_view t).
Proof. intros g []. reflexivity. Qed.

(* ========================================================================== *)
(** ** 2. Frame facts                                                           *)
(* ========================================================================== *)

Lemma geomok2_frame : forall g g' wb hb, dg_frame g g' -> GeomOk2 g wb hb -> GeomOk2 g' wb hb.
Proof.
  intros g g' wb hb F H.
  destruct F as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F14 & F15).
  destruct H as [[G1 G2 G3] H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14].
  constructor; [constructor|..]; try congruence; try lia.
Qed.

Lemma dg_frame_maxd : forall g g', dg_frame g g' -> dg_max_dist g' = dg_max_dist g.
Proof. intros g g' F. destruct F as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & F15). exact F15. Qed.

Lemma dg_frame_symend : forall g g', dg_frame g g' -> dg_sym_end g' = dg_sym_end g.
Proof. intros g g' F. destruct F as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & F14 & _). exact F14. Qed.

Lemma zrside_frame : forall g g' toks u, dg_frame g g' -> ZRSideInv g toks u -> ZRSideInv g' toks u.
Proof.
  intros g g' toks u F (A1 & A2 & A3 & A4 & A5 & A6). unfold ZRSideInv.
  repeat (split; [assumption|]). unfold SldInv in *. rewrite (dg_frame_maxd g g' F). exact A6.
Qed.

Lemma bsfloor_frame : forall g g' u, dg_frame g g' -> BsFloor g u -> BsFloor g' u.
Proof. intros g g' u F H. unfold BsFloor in *. rewrite (dg_frame_maxd g g' F). exact H. Qed.

Lemma m1_evs_ok_frame : forall wbits g g' done evs, dg_frame g g' ->
  m1_evs_ok wbits g done evs -> m1_evs_ok wbits g' done evs.
Proof.
  unfold m1_evs_ok. intros wbits g g' done evs F H.
  eapply Forall_impl; [|exact H]. intros ev (A & B & C). split; [exact A|]. split; [|exact C].
  exact (dg_frame_trans _ _ _ F B).
Qed.

(** The side invariant's reads: the state's trees and positions, the configuration through [dg_max_dist]. *)
Lemma m1_side_cfg_same : forall g g' toks u, dg_frame g g' -> cfg_func (dg_level g') = cfg_func (dg_level g) ->
  m1_side g toks u -> m1_side g' toks (setD_cfg g' u).
Proof.
  intros g g' toks u F Ef [Hs Hf]. split.
  - intros E. rewrite Ef in E. pose proof (Hs E) as Z. destruct u. exact (zrside_frame g g' toks _ F Z).
  - intros E. rewrite Ef in E. destruct (Hf E) as (B & D & S). destruct u.
    split; [exact (bsfloor_frame g g' _ F B)|]. split; assumption.
Qed.

(* ========================================================================== *)
(** ** 4. fast -> slow at a block boundary                                      *)
(* ========================================================================== *)

Lemma side_fast_to_slow : forall g g' wrap slid Ins toks u,
  dg_frame g g' -> cfg_func (dg_level g) = DfFast -> cfg_func (dg_level g') = DfSlow ->
  DsInv g wrap slid Ins toks u -> m1_side g toks u ->
  ls_strstart (d_ls u) - ls_blockstart (d_ls u) + ls_lookahead (d_ls u) = 0 ->
  m1_side g' toks (setD_cfg g' u).
Proof.
  intros g g' wrap slid Ins toks u F Ef Es D [_ Hf] E.
  destruct (toks_nil_at_boundary _ _ _ _ _ _ D E) as (-> & _ & _ & _).
  destruct (Hf Ef) as (B & (S1 & S2 & S3) & (T1 & T2 & T3)).
  split.
  - intros _. unfold ZRSideInv. destruct u as [c0 st0 lf0 w0 ts0 ls0 sm0]. cbn [d_ts d_ls setD_cfg] in *.
    split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [constructor|]. split.
    + unfold FarPend. intros Hm. unfold MIN_MATCH in *. lia.
    + unfold SldInv. unfold BsFloor in B. cbn [d_ls] in B. rewrite (dg_frame_maxd g g' F). exact B.
  - intros X. rewrite Es in X. discriminate X.
Qed.

(* ========================================================================== *)
(** ** 4b. slow -> fast at a block boundary (r2)                                *)
(* ========================================================================== *)

Lemma side_slow_to_fast : forall g g' wrap slid Ins toks u,
  dg_frame g g' -> cfg_func (dg_level g) = DfSlow -> cfg_func (dg_level g') = DfFast ->
  DsInv g wrap slid Ins toks u -> m1_side g toks u ->
  ls_prevlen (d_ls u) < MIN_MATCH -> ls_matchlen (d_ls u) < MIN_MATCH ->
  ls_strstart (d_ls u) = ls_blockstart (d_ls u) ->
  m1_side g' toks (setD_cfg g' u).
Proof.
  intros g g' wrap slid Ins toks u F Es Ef D [Hs _] Hpl Hml Ess.
  destruct (Hs Es) as (T1 & T2 & T3 & _ & _ & Sld).
  pose proof (di_bble _ _ _ _ _ _ D) as Bb. pose proof (di_ma _ _ _ _ _ _ D) as Ma.
  clear D Hs.
  split.
  - intros X. rewrite Ef in X. discriminate X.
  - intros _. destruct u as [c0 st0 lf0 w0 ts0 ls0 sm0]. cbn [d_ts d_ls setD_cfg] in *.
    split; [|split].
    + unfold BsFloor. cbn [d_ls]. unfold SldInv in Sld. rewrite (dg_frame_maxd g g' F). exact Sld.
    + unfold DfSide. refine (conj _ (conj Hpl Hml)). lia.
    + unfold DfSnap. exact (conj T1 (conj T2 T3)).
Qed.

Lemma iv_fields : forall t,
  ls_lookahead (d_ls (ins_view t)) = ls_lookahead (d_ls t)
  /\ ls_strstart (d_ls (ins_view t)) = ls_strstart (d_ls t)
  /\ ls_blockstart (d_ls (ins_view t)) = ls_blockstart (d_ls t)
  /\ ls_matchavail (d_ls (ins_view t)) = ls_matchavail (d_ls t)
  /\ ls_prevlen (d_ls (ins_view t)) = ls_prevlen (d_ls t)
  /\ ls_matchlen (d_ls (ins_view t)) = ls_matchlen (d_ls t).
Proof.
  intros [c st lf w ts l sm]. destruct l.
  exact (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl eq_refl))))).
Qed.

(** A change of compression function happens at a block boundary with no lookahead: [params_case]'s first
    disjunct needs the same function, [lf_ok] / [lf_fin] refute the no-flush disjunct at BUSY / FINISH states, and
    a fresh state is a boundary by its window. *)
Lemma sf_bnd : forall wbits t fed lv sg, m2_inv wbits t fed -> lf_ok t -> lf_fin t -> params_case lv sg t ->
  dfn_eqb (cfg_func (dg_level (d_cfg t))) (cfg_func lv) = false ->
  ls_lookahead (d_ls t) = 0 /\ ls_strstart (d_ls t) = ls_blockstart (d_ls t).
Proof.
  intros wbits t fed lv sg [_ Hc] Hl Hf Hpc Hne.
  assert (Hpc' : d_lastflush t = -2 \/ (zs_in (d_strm t) = []
                 /\ ls_strstart (d_ls t) - ls_blockstart (d_ls t) + ls_lookahead (d_ls t) = 0)).
  { destruct Hpc as [[[_ E] | E] | E]; [rewrite Hne in E; discriminate E | left; exact E | right; exact E]. }
  destruct Hc as [Hi | [Ho | [Hcl | [Hfi | Hd]]]].
  - (* m1_init *)
    destruct Hi as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & _).
    destruct A8 as [_ _ W _ _ _ _ _ _ Bb0 Bble Ma _ _ _ _ _].
    destruct W as [Wss Wla _ _ _ Wd _ _ _ _]. rewrite A5 in Wd. unfold zlen in Wd. cbn [length Z.of_nat] in Wd.
    split; lia.
  - (* m2_open: BUSY *)
    destruct Ho as (hdr & its & slid & Ins & toks & O1 & O2 & O3 & O4 & O5 & O6 & O7 & [O8a O8b] & _).
    destruct Hpc' as [E | [_ Eb]]; [exfalso; exact (Hl O2 E)|].
    pose proof (wi_la _ _ _ _ (di_win _ _ _ _ _ _ O8a)) as La.
    pose proof (di_bble _ _ _ _ _ _ O8a) as Bb. pose proof (di_ma _ _ _ _ _ _ O8a) as Ma.
    destruct (iv_fields t) as (I1 & I2 & I3 & I4 & _ & _).
    rewrite I1 in La. rewrite I2, I3, I4 in Bb. rewrite I4 in Ma.
    split; lia.
  - (* m2_closing: FINISH, lookahead 0 *)
    destruct Hcl as (hdr & its & evf & C1 & C2 & C3 & C4 & _).
    destruct Hpc' as [E | [_ Eb]]; [exfalso; exact (Hf C2 E)|].
    split; lia.
  - (* m1_fin: FINISH, lookahead 0 *)
    destruct Hfi as (_ & _ & _ & F4 & _ & F6 & _).
    destruct Hpc' as [E | [_ Eb]]; [exfalso; exact (Hf F4 E)|].
    split; lia.
  - (* m1_dead: FINISH with input left, so no boundary disjunct *)
    destruct Hd as [D1 D2].
    destruct Hpc' as [E | [Ei _]]; exfalso; [exact (Hf D1 E) | exact (D2 Ei)].
Qed.

(* ========================================================================== *)
(** ** 5. PK at the SF0 targets                                                 *)
(* ========================================================================== *)

Lemma cfg_func_lz : forall lv, 1 <= lv <= 9 -> cfg_func lv = DfFast \/ cfg_func lv = DfSlow.
Proof.
  intros lv H. unfold cfg_func.
  replace (Z.eqb lv 0) with false by (symmetry; apply Z.eqb_neq; lia).
  destruct (Z.leb lv 3); [left|right]; reflexivity.
Qed.

Lemma dfn_eqb_refl_iff : forall a b, dfn_eqb a b = true <-> a = b.
Proof. intros [] []; cbn; split; intros H; try reflexivity; try discriminate H. Qed.

Theorem pk_sf0 : PK_SF0 m3_inv.
Proof.
  intros wbits t fed lv sg [[Hw Hc] [Hl [Hp [Hm Hf]]]] Hlv Hsg Hpc.
  destruct (params_set_keeps lv sg t) as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11).
  assert (Hsg2 : sg <> Z_HUFFMAN_ONLY /\ sg <> Z_RLE)
    by (unfold m1_strat_ok, Z_FILTERED, Z_FIXED, Z_HUFFMAN_ONLY, Z_RLE in *; lia).
  (* r2: slow -> fast happens at a boundary with no lookahead, where prevlen and matchlen are below 3 *)
  assert (Hsf : cfg_func (dg_level (d_cfg t)) = DfSlow -> cfg_func lv = DfFast ->
                ls_lookahead (d_ls t) = 0 /\ ls_strstart (d_ls t) = ls_blockstart (d_ls t)).
  { intros Fo Fn. apply (sf_bnd wbits t fed lv sg (conj Hw Hc) Hl Hf Hpc). rewrite Fo, Fn. reflexivity. }
  assert (Hlt3 : cfg_func (dg_level (d_cfg t)) = DfSlow -> cfg_func lv = DfFast ->
                 ls_prevlen (d_ls t) < MIN_MATCH /\ ls_matchlen (d_ls t) < MIN_MATCH).
  { intros Fo Fn. exact (f2_lt3 t Hp Hm (proj1 (Hsf Fo Fn))). }
  split; [split; [exact Hw|] | split; [intros Hb; rewrite K5; rewrite K3 in Hb; exact (Hl Hb)|]].
  2:{ split; [|split; [apply params_ml; exact Hm | intros Hb; rewrite K5; rewrite K3 in Hb; exact (Hf Hb)]].
    (* rt_pl across params_set; leaving deflate_slow inside SF0 is slow -> fast *)
    apply params_pl; [exact Hp|]. intros Us Un.
    assert (Fo : cfg_func (dg_level (d_cfg t)) = DfSlow) by exact (proj2 (proj2 (proj2 Us))).
    destruct (cfg_func_lz lv Hlv) as [Fn|Fn]; [exact (proj2 (Hlt3 Fo Fn))|]. exfalso. apply Un.
    split; [rewrite ps_level_eq; lia|]. split; [rewrite ps_strategy_eq; exact (proj1 Hsg2)|].
    split; [rewrite ps_strategy_eq; exact (proj2 Hsg2)|]. rewrite ps_level_eq. exact Fn. }
  pose proof (params_set_frame lv sg t) as F.
  set (g := d_cfg t) in *.
  set (g' := d_cfg (params_set lv sg t)) in *.
  assert (Elv : dg_level g' = lv) by (unfold g'; apply ps_level_eq).
  assert (Est : dg_strategy g' = sg) by (unfold g'; apply ps_strategy_eq).
  assert (Cfg : forall (G : GeomOk2 g 15 15) (Y : dg_sym_end g = 49149), m1_cfg_ok g').
  { intros G Y. split; [exact (geomok2_frame _ _ _ _ F G)|]. split; [lia|]. split; [rewrite Est; exact Hsg|].
    rewrite (dg_frame_symend _ _ F). exact Y. }
  assert (Wb : dg_w_bits g' = dg_w_bits g) by (destruct F as (_ & F2 & _); exact F2).
  destruct Hc as [Hi | [Ho | [Hcl | [Hfi | Hd]]]].
  - (* m1_init: a fresh state, so a boundary *)
    left. destruct Hi as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11).
    fold g in A8. fold g in A9. fold g in A10. fold g in A11.
    assert (L0 : dg_level g <> 0) by (destruct A9 as [_ [X _]]; intros E0; rewrite E0 in X; lia).
    assert (Et : params_set lv sg t = setD_cfg g' t) by (unfold g'; apply ps_lz; exact L0).
    pose proof (dsinv_params_empty g (m1_wrap wbits) 0 [] t lv sg A8) as A8'. fold g' in A8'.
    assert (Bd : ls_strstart (d_ls t) - ls_blockstart (d_ls t) + ls_lookahead (d_ls t) = 0).
    { pose proof A8 as A8c. destruct A8c as [_ _ W _ _ _ _ _ _ Bb0 Bble Ma _ _ _ _ _].
      destruct W as [Wss Wla _ _ _ Wd _ _ _ _]. rewrite A5 in Wd. unfold zlen in Wd. cbn [length Z.of_nat] in Wd.
      lia. }
    assert (Sd : m1_side g' [] (setD_cfg g' t)).
    { destruct A9 as (_ & X & _).
      destruct (cfg_func_lz (dg_level g) X) as [Fo|Fo]; destruct (cfg_func_lz lv Hlv) as [Fn|Fn].
      - apply (m1_side_cfg_same g); [exact F | rewrite Elv; congruence | exact A11].
      - apply (side_fast_to_slow g g' (m1_wrap wbits) 0 (fun _ => False) [] t F Fo);
          [congruence | exact A8 | exact A11 | exact Bd].
      - (* r2: slow -> fast *)
        destruct (Hlt3 Fo Fn) as [P3 M3]. destruct (Hsf Fo Fn) as [_ Ess].
        apply (side_slow_to_fast g g' (m1_wrap wbits) 0 (fun _ => False) [] t F Fo);
          [congruence | exact A8 | exact A11 | exact P3 | exact M3 | exact Ess].
      - apply (m1_side_cfg_same g); [exact F | rewrite Elv; congruence | exact A11]. }
    rewrite Et in A8' |- *.
    unfold m1_init. destruct t as [c0 st0 lf0 w0 ts0 ls0 sm0].
    cbn [d_status d_wrap d_strm d_ts d_cfg setD_cfg] in *.
    split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [exact A4|]. split; [exact A5|].
    split; [exact A6|]. split; [exact A7|]. split; [exact A8'|].
    split; [destruct A9 as (G & _ & _ & Y); exact (Cfg G Y)|].
    split; [rewrite Wb; exact A10 | exact Sd].
  - (* m2_open *)
    right; left.
    destruct Ho as (hdr & its & slid & Ins & toks & O1 & O2 & O3 & O4 & O5 & O6 & O7 & [O8a O8b] & O9 & O10 & O11
                    & O12 & O13).
    fold g in O4. fold g in O8a. fold g in O10. fold g in O11.
    assert (L0 : dg_level g <> 0) by (destruct O10 as [_ [X _]]; intros E0; rewrite E0 in X; lia).
    assert (Et : params_set lv sg t = setD_cfg g' t) by (unfold g'; apply ps_lz; exact L0).
    pose proof (dsinv_params_nohash g (m1_wrap wbits) slid Ins toks (ins_view t) lv sg O8a
                  ltac:(intros (X & _); exact (L0 X))) as D'.
    rewrite params_ins_view in D'. fold g' in D'.
    assert (Sd : m1_side g' toks (setD_cfg g' (ins_view t))).
    { destruct (cfg_func_lz (dg_level g) ltac:(destruct O10 as (_ & X & _); exact X)) as [Fo|Fo];
      destruct (cfg_func_lz lv Hlv) as [Fn|Fn].
      - apply (m1_side_cfg_same g); [exact F | rewrite Elv; congruence | exact O11].
      - assert (Bd : ls_strstart (d_ls t) - ls_blockstart (d_ls t) + ls_lookahead (d_ls t) = 0).
        { destruct Hpc as [[[_ Ef] | Elf] | [_ Eb]].
          - fold g in Ef. rewrite Fo, Fn in Ef. discriminate Ef.
          - exfalso. exact (Hl O2 Elf).
          - exact Eb. }
        apply (side_fast_to_slow g g' (m1_wrap wbits) slid Ins toks (ins_view t) F Fo); [congruence | exact O8a
          | exact O11 | exact Bd].
      - (* r2: slow -> fast *)
        destruct (Hlt3 Fo Fn) as [P3 M3]. destruct (Hsf Fo Fn) as [_ Ess].
        destruct (iv_fields t) as (_ & I2 & I3 & _ & I5 & I6).
        apply (side_slow_to_fast g g' (m1_wrap wbits) slid Ins toks (ins_view t) F Fo);
          [congruence | exact O8a | exact O11 | rewrite I5; exact P3 | rewrite I6; exact M3
          | rewrite I2, I3; exact Ess].
      - apply (m1_side_cfg_same g); [exact F | rewrite Elv; congruence | exact O11]. }
    rewrite Et in D' |- *. rewrite ins_view_cfg in D'.
    exists hdr, its, slid, Ins, toks.
    rewrite ins_view_cfg. destruct t as [c0 st0 lf0 w0 ts0 ls0 sm0].
    cbn [d_status d_wrap d_strm d_ts d_ls d_cfg setD_cfg] in *.
    split; [exact O1|]. split; [exact O2|]. split; [exact O3|].
    split; [exact (m1_evs_ok_frame _ _ _ _ _ F O4)|].
    split; [exact O5|]. split; [exact O6|]. split; [exact O7|].
    split; [split; [exact D' | exact O8b]|].
    split; [exact O9|].
    split; [destruct O10 as (G & _ & _ & Y); exact (Cfg G Y)|].
    split; [exact Sd|]. split; [exact O12 | exact O13].
  - (* m2_closing *)
    right; right; left.
    destruct Hcl as (hdr & its & evf & C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11 & C12 & C13 & C14
                     & C15).
    exists hdr, its, evf. rewrite K3, K4, K1, K2, K9.
    repeat (split; [assumption|]).
    split; [exact (m1_evs_ok_frame _ _ _ _ _ F C9)|].
    repeat (split; [assumption|]). assumption.
  - (* m1_fin *)
    right; right; right; left. unfold m1_fin in *. rewrite K3, K4, K1, K2, K9. exact Hfi.
  - (* m1_dead *)
    right; right; right; right. unfold m1_dead in *. rewrite K3, K1. exact Hd.
Qed.

(** M3 within SF0: what is left is M1's and M2's. *)
Theorem m3_sf0_face : M1_start -> M2_keep -> M2_block_keep m2_inv -> M1_end -> M3_face_SF0w.
Proof. intros Hs HK HB He. exact (m3_sf0_face_of Hs HK HB He pk_sf0). Qed.
