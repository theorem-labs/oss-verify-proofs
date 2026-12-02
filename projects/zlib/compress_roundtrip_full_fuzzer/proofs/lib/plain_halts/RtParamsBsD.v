(** * RtParamsBsD — [bd_sym]'s invariant [bs_inv] across deflate and deflateParams (            ,           ; the
      per-function walks are RtParamsBs)

    PROVED here: [deflate_bs : deflate flush t = DfRet c t1 -> bs_inv t -> bs_inv t1] (any flush, any
    configuration); [params_bs] (premises: matchavail = 0 when deflateParams leaves deflate_slow; strstart =
    block_start and matchavail = 0 when it enters level 0; strstart = block_start when it leaves level 0; the
    boundary and fresh lemmas of RtParamsBs give them); with [bs_init] and [bd_of_inv], [bd_sym] at every state of
    a session.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel Require Import Base Chunk ZBitsOut Trees Deflate DeflateParams.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts Require Import RtParamsFacts RtParamsPlW RtParamsPl RtParamsLf RtParamsBs.
Import ListNotations.
Unset Lia Cache.

Local Open Scope Z_scope.

(* ========================================================================== *)
(** ** 1. The four lz functions                                                 *)
(* ========================================================================== *)

Lemma bs_slow : forall flush s, bs_core s ->
  bs_core (snd (deflate_slow flush s))
  /\ (fst (deflate_slow flush s) = BlockDone -> ts_symnext (d_ts (snd (deflate_slow flush s))) = 0
                                              /\ ls_matchavail (d_ls (snd (deflate_slow flush s))) = 0).
Proof.
  intros flush s H. unfold deflate_slow. destruct (bs_ds_loop (ds_fuel s) flush s H) as [A B].
  destruct (ds_loop (ds_fuel s) flush s) as [[bs|] s']; cbn [fst snd] in A, B |- *.
  - split; [exact A | intros X; subst bs; exfalso; exact (B eq_refl)].
  - destruct (bs_ds_tail flush true true s' A ltac:(intros X; discriminate X)) as (C & D & E).
    split; [exact C | intros _; split; assumption].
Qed.

Lemma bs_fast : forall flush s, bs_core s -> ls_matchavail (d_ls s) = 0 ->
  bs_core (snd (deflate_fast flush s)) /\ ls_matchavail (d_ls (snd (deflate_fast flush s))) = 0
  /\ (fst (deflate_fast flush s) = BlockDone -> ts_symnext (d_ts (snd (deflate_fast flush s))) = 0).
Proof.
  intros flush s H M. unfold deflate_fast. destruct (bs_df_loop (ds_fuel s) flush s H M) as (A & B & C).
  destruct (df_loop (ds_fuel s) flush s) as [[bs|] s']; cbn [fst snd] in A, B, C |- *.
  - split; [exact A|]. split; [rewrite C; exact M | intros X; subst bs; exfalso; exact (B eq_refl)].
  - destruct (bs_ds_tail flush false true s' A ltac:(intros _; rewrite C; exact M)) as (D & E & F).
    split; [exact D|]. split; [exact F | intros _; exact E].
Qed.

Lemma bs_rle : forall flush s, bs_core s -> ls_matchavail (d_ls s) = 0 ->
  bs_core (snd (deflate_rle flush s)) /\ ls_matchavail (d_ls (snd (deflate_rle flush s))) = 0
  /\ (fst (deflate_rle flush s) = BlockDone -> ts_symnext (d_ts (snd (deflate_rle flush s))) = 0).
Proof.
  intros flush s H M. unfold deflate_rle. destruct (bs_dr_loop (ds_fuel s) flush s H M) as (A & B & C).
  destruct (dr_loop (ds_fuel s) flush s) as [[bs|] s']; cbn [fst snd] in A, B, C |- *.
  - split; [exact A|]. split; [rewrite C; exact M | intros X; subst bs; exfalso; exact (B eq_refl)].
  - destruct (bs_ds_tail flush false false s' A ltac:(intros _; rewrite C; exact M)) as (D & E & F).
    split; [exact D|]. split; [exact F | intros _; exact E].
Qed.

Lemma bs_huff : forall flush s, bs_core s -> ls_matchavail (d_ls s) = 0 ->
  bs_core (snd (deflate_huff flush s)) /\ ls_matchavail (d_ls (snd (deflate_huff flush s))) = 0
  /\ (fst (deflate_huff flush s) = BlockDone -> ts_symnext (d_ts (snd (deflate_huff flush s))) = 0).
Proof.
  intros flush s H M. unfold deflate_huff. destruct (bs_dh_loop (ds_fuel s) flush s H M) as (A & B & C).
  destruct (dh_loop (ds_fuel s) flush s) as [[bs|] s']; cbn [fst snd] in A, B, C |- *.
  - split; [exact A|]. split; [rewrite C; exact M | intros X; subst bs; exfalso; exact (B eq_refl)].
  - destruct (bs_ds_tail flush false false s' A ltac:(intros _; rewrite C; exact M)) as (D & E & F).
    split; [exact D|]. split; [exact F | intros _; exact E].
Qed.

(* ========================================================================== *)
(** ** 2. deflate_stored never tallies and never writes matchavail             *)
(* ========================================================================== *)

Ltac st_leaf :=
  bs_red; rewrite ?ls_fp, ?sn_fp in *; bs_red; cbn [ts_symnext set_bw set_matches] in *;
  rewrite ?sn_stored_block in *; bs_red; cbn [ts_symnext set_bw set_matches] in *; split; reflexivity.

(**           walk dst_tail's let-chain without inlining it. [cbv beta delta [dst_tail]] keeps the lets (plain
    [unfold] inlines them all, and the copies make pm_split split every if many times over); [spd_float_lets]
    turns each let into a local definition; [spd_clear_aux] hides the bodies of the non-state ones, so the if
    conditions stay short names; [spd_sub_states] puts the state values back; [spd_res_split] splits only the
    ifs that stand in the way of the projections. One conjunct at a time, so the two copies do not multiply. *)
Local Ltac spd_float_lets :=
  repeat match goal with
  | |- context C [let x := ?v in @?b x] =>
      let y := fresh "y" in
      pose (y := v);
      let t := eval cbv beta in (b y) in
      let G := context C [t] in
      change G
  end.
Local Ltac spd_clear_aux :=
  repeat match goal with
  | y := _ : ?T |- _ =>
      lazymatch T with
      | DSt => fail
      | LSt => fail
      | TSt => fail
      | (LSt * Z * bool)%type => fail
      | _ => clearbody y
      end
  end.
Local Ltac spd_sub_states :=
  repeat match goal with
  | y := _ : DSt |- _ => subst y
  | y := _ : LSt |- _ => subst y
  | y := _ : TSt |- _ => subst y
  | y := _ : (LSt * Z * bool)%type |- _ => subst y
  end.
Local Ltac spd_res_split :=
  repeat (bs_red; cbn [ts_symnext set_bw set_matches]; rewrite ?ls_fp, ?ls_fbo, ?sn_fp, ?sn_stored_block;
          match goal with
          | |- context [fst (if ?c then _ else _)] => destruct c
          | |- context [snd (if ?c then _ else _)] => destruct c
          | |- context [d_ls (if ?c then _ else _)] => destruct c
          | |- context [d_ts (if ?c then _ else _)] => destruct c
          | |- context [ls_prevlen (if ?c then _ else _)] => destruct c
          | |- context [ls_matchlen (if ?c then _ else _)] => destruct c
          | |- context [ls_lookahead (if ?c then _ else _)] => destruct c
          | |- context [ls_matchavail (if ?c then _ else _)] => destruct c
          | |- context [ts_symnext (if ?c then _ else _)] => destruct c
          end).

Lemma st_dst_step : forall flush mb s,
  ts_symnext (d_ts (snd (dst_step flush mb s))) = ts_symnext (d_ts s)
  /\ ls_matchavail (d_ls (snd (dst_step flush mb s))) = ls_matchavail (d_ls s).
Proof. intros flush mb s. unfold dst_step. cbv zeta. pm_split; st_leaf. Qed.

Lemma st_dst_loop : forall fuel flush mb s,
  ts_symnext (d_ts (snd (dst_loop fuel flush mb s))) = ts_symnext (d_ts s)
  /\ ls_matchavail (d_ls (snd (dst_loop fuel flush mb s))) = ls_matchavail (d_ls s).
Proof.
  induction fuel as [|f IH]; intros flush mb s; cbn [dst_loop]; [split; reflexivity|].
  pose proof (st_dst_step flush mb s) as [A B].
  destruct (dst_step flush mb s) as [[[|] last] s']; cbn [snd] in A, B |- *; [split; assumption|].
  destruct (Z.eqb last 0); cbn [snd]; [destruct (IH flush mb s') as [C D]; rewrite C, D|]; split; assumption.
Qed.

Lemma st_dst_win : forall g used s,
  ts_symnext (d_ts (dst_win_update g used s)) = ts_symnext (d_ts s)
  /\ ls_matchavail (d_ls (dst_win_update g used s)) = ls_matchavail (d_ls s).
Proof. intros g used s. unfold dst_win_update. cbv zeta. pm_split; st_leaf. Qed.

Lemma st_dst_hw : forall s,
  ts_symnext (d_ts (dst_highwater s)) = ts_symnext (d_ts s)
  /\ ls_matchavail (d_ls (dst_highwater s)) = ls_matchavail (d_ls s).
Proof. intros s. unfold dst_highwater. destruct (Z.ltb _ _); split; reflexivity. Qed.

Lemma st_dst_tail : forall flush g s,
  ts_symnext (d_ts (snd (dst_tail flush g s))) = ts_symnext (d_ts s)
  /\ ls_matchavail (d_ls (snd (dst_tail flush g s))) = ls_matchavail (d_ls s).
Proof.
  intros flush g s.
  split; cbv beta delta [dst_tail]; spd_float_lets; spd_clear_aux; spd_sub_states; spd_res_split.
  all: (bs_red; rewrite ?ls_fp, ?sn_fp in *; bs_red; cbn [ts_symnext set_bw set_matches] in *;
        rewrite ?sn_stored_block in *; bs_red; cbn [ts_symnext set_bw set_matches] in *; reflexivity).
Qed.

Lemma st_stored : forall flush s,
  ts_symnext (d_ts (snd (deflate_stored flush s))) = ts_symnext (d_ts s)
  /\ ls_matchavail (d_ls (snd (deflate_stored flush s))) = ls_matchavail (d_ls s).
Proof.
  intros flush s. unfold deflate_stored. cbv zeta.
  set (s1 := snd (dst_loop _ _ _ s)).
  destruct (st_dst_loop (Z.to_nat (zs_availout (d_strm s) / 5) + 3) flush
              (zmin (dg_pending_buf_size (d_cfg s) - 5) (dg_w_size (d_cfg s))) s) as [A1 B1]. fold s1 in A1, B1.
  set (used := zlen (zs_in (d_strm s)) - zlen (zs_in (d_strm s1))).
  destruct (st_dst_win (d_cfg s) used s1) as [A2 B2].
  destruct (st_dst_hw (dst_win_update (d_cfg s) used s1)) as [A3 B3].
  destruct (negb _); cbn [snd].
  - split; congruence.
  - destruct (st_dst_tail flush (d_cfg s) (dst_highwater (dst_win_update (d_cfg s) used s1))) as [A4 B4].
    split; congruence.
Qed.

(* ========================================================================== *)
(** ** 3. dispatch                                                              *)
(* ========================================================================== *)

Lemma bs_inv_frame : forall a b, d_cfg b = d_cfg a ->
  ls_strstart (d_ls b) = ls_strstart (d_ls a) -> ls_blockstart (d_ls b) = ls_blockstart (d_ls a) ->
  ls_matchavail (d_ls b) = ls_matchavail (d_ls a) -> ts_symnext (d_ts b) = ts_symnext (d_ts a) ->
  bs_inv a -> bs_inv b.
Proof.
  intros a b C S B M N (H1 & H2 & H3). unfold bs_inv, bs_core in *. rewrite C, S, B, M, N. split; [|split]; assumption.
Qed.

Lemma bs_inv_zero : forall b, ls_strstart (d_ls b) = ls_blockstart (d_ls b) -> ls_matchavail (d_ls b) = 0 ->
  ts_symnext (d_ts b) = 0 -> bs_inv b.
Proof.
  intros b S M N. unfold bs_inv, bs_core. rewrite M, N.
  split; [intros _; split; [left; reflexivity | split; [lia | left; reflexivity]]|]. split; intros _; reflexivity.
Qed.

Lemma bs_dispatch : forall flush s, bs_inv s ->
  bs_inv (snd (dispatch flush s))
  /\ (fst (dispatch flush s) = BlockDone -> ts_symnext (d_ts (snd (dispatch flush s))) = 0
                                          /\ ls_matchavail (d_ls (snd (dispatch flush s))) = 0).
Proof.
  intros flush s Hs. pose proof (cf_dispatch flush s) as Cd. destruct Hs as (Hc & Hm & Hz).
  destruct (uses_slow_dec (d_cfg s)) as [U|U].
  - (* deflate_slow *)
    pose proof (dispatch_slow flush s U) as Ed. rewrite Ed in Cd |- *.
    destruct U as (L & U2 & U3 & U4).
    destruct (bs_slow flush s (Hc L)) as [A B].
    split; [|exact B]. unfold bs_inv. rewrite Cd. split; [intros _; exact A|].
    split; [intros X; exfalso; apply X; split; [exact L|]; split; [exact U2|]; split; [exact U3 | exact U4] |].
    intros X. exfalso. exact (L X).
  - specialize (Hm U).
    clear Cd. unfold dispatch. cbv zeta.
    destruct (Z.eqb_spec (dg_level (d_cfg s)) 0) as [L|L].
    + (* deflate_stored *)
      destruct (st_stored flush s) as [A B].
      split.
      * unfold bs_inv. rewrite cf_stored, A, B. split; [intros X; exfalso; exact (X L)|].
        split; [intros _; exact Hm | intros _; exact (Hz L)].
      * intros _. split; [rewrite A; exact (Hz L) | rewrite B; exact Hm].
    + pose proof (Hc L) as Hcore.
      destruct (Z.eqb_spec (dg_strategy (d_cfg s)) Z_HUFFMAN_ONLY) as [H2|H2].
      { destruct (bs_huff flush s Hcore Hm) as (A & B & C). split; [|intros X; split; [exact (C X) | exact B]].
        unfold bs_inv. rewrite cf_huff. split; [intros _; exact A|].
        split; [intros _; exact B | intros X; exfalso; exact (L X)]. }
      destruct (Z.eqb_spec (dg_strategy (d_cfg s)) Z_RLE) as [H3|H3].
      { destruct (bs_rle flush s Hcore Hm) as (A & B & C). split; [|intros X; split; [exact (C X) | exact B]].
        unfold bs_inv. rewrite cf_rle. split; [intros _; exact A|].
        split; [intros _; exact B | intros X; exfalso; exact (L X)]. }
      destruct (cfg_func (dg_level (d_cfg s))) eqn:Ef.
      { exfalso. exact (cfg_func_stored _ L Ef). }
      { destruct (bs_fast flush s Hcore Hm) as (A & B & C). split; [|intros X; split; [exact (C X) | exact B]].
        unfold bs_inv. rewrite cf_fast. split; [intros _; exact A|].
        split; [intros _; exact B | intros X; exfalso; exact (L X)]. }
      { (* cfg_func = DfSlow with both strategy tests false is uses_slow: refuted by U *)
        exfalso. apply U. split; [exact L|]. split; [exact H2|]. split; [exact H3 | exact Ef]. }
Qed.

(* ========================================================================== *)
(** ** 4. The rest of deflate                                                   *)
(* ========================================================================== *)

Lemma sn_zh : forall s, ts_symnext (d_ts (zlib_header s)) = ts_symnext (d_ts s).
Proof. intros s. unfold zlib_header. cbv zeta. destruct (negb _); reflexivity. Qed.
Lemma sn_gh : forall s, ts_symnext (d_ts (gzip_header s)) = ts_symnext (d_ts s).
Proof. reflexivity. Qed.

Lemma bs_trailer : forall s c s', deflate_trailer s = DfRet c s' -> bs_inv s -> bs_inv s'.
Proof.
  intros s c s' E H. pose proof (cf_trailer s c s' E) as C.
  unfold deflate_trailer in E. cbv zeta in E. injection E as _ <-.
  apply (bs_inv_frame s); [exact C | | | | | exact H];
    destruct (Z.ltb 0 _); bs_red; rewrite ?ls_fp, ?sn_fp; bs_red; try reflexivity;
    destruct (Z.eqb (d_wrap s) 2); reflexivity.
Qed.

(** A leaf of deflate_run after dispatch: the dispatched state framed, or the FULL arm's reset (BlockDone). *)
Ltac bs_eq D2 :=
  bs_red; rewrite ?ls_fp, ?sn_fp, ?cf_flush_pending, ?sn_align, ?sn_stored_block; bs_red;
  unfold clear_hash; bs_red;
  first [ reflexivity | exact (proj1 (D2 eq_refl)) | exact (proj2 (D2 eq_refl)) ].

Ltac bs_out sa D1 D2 :=
  first [ apply (bs_inv_frame sa); [bs_eq D2 | bs_eq D2 | bs_eq D2 | bs_eq D2 | bs_eq D2 | exact D1]
        | apply bs_inv_zero; bs_eq D2 ].

Lemma bs_run : forall flush s c s', deflate_run flush s = DfRet c s' -> bs_inv s -> bs_inv s'.
Proof.
  intros flush s c s' E Hs. unfold deflate_run in E. cbv zeta in E.
  destruct (_ || _ || _).
  - destruct (bs_dispatch flush s Hs) as [D1 D2].
    destruct (dispatch flush s) as [bs sa]. cbn [fst snd] in D1, D2.
    cbn beta iota in E. revert E. destruct bs; cbn beta iota; pm_split; intros E; cbn beta iota in E;
      first [ apply bs_trailer in E; [exact E | bs_out sa D1 D2]
            | injection E as _ <-; bs_out sa D1 D2 ].
  - cbn beta iota in E.
    destruct (negb (Z.eqb flush Z_FINISH)); [injection E as _ <-; exact Hs|].
    destruct (Z.leb (d_wrap s) 0); [injection E as _ <-; exact Hs|].
    cbn beta iota in E. exact (bs_trailer s c s' E Hs).
Qed.

Lemma bs_pending : forall s, bs_inv s -> bs_inv (flush_pending s).
Proof.
  intros s H. apply (bs_inv_frame s); [rewrite cf_flush_pending; reflexivity | rewrite ls_fp; reflexivity
    | rewrite ls_fp; reflexivity | rewrite ls_fp; reflexivity | rewrite sn_fp; reflexivity | exact H].
Qed.

Lemma bs_body : forall flush s c s', deflate_body flush s = DfRet c s' -> bs_inv s -> bs_inv s'.
Proof.
  intros flush s c s' E Hs. unfold deflate_body in E. cbv zeta in E.
  destruct ((Z.eqb (d_status s) FINISH_STATE) && negb (Z.eqb (zlen (zs_in (d_strm s))) 0)); cbn beta iota in E.
  { injection E as _ <-. exact Hs. }
  set (s0 := if (Z.eqb (d_status s) INIT_STATE) && (Z.eqb (d_wrap s) 0) then setD_status BUSY_STATE s else s) in E.
  assert (H0 : bs_inv s0).
  { unfold s0. destruct (_ && _); [apply (bs_inv_frame s); try reflexivity; exact Hs | exact Hs]. }
  clearbody s0.
  destruct (Z.eqb (d_status s0) INIT_STATE); cbn beta iota in E.
  - assert (H2 : bs_inv (flush_pending (zlib_header s0))).
    { apply bs_pending. apply (bs_inv_frame s0); try reflexivity; [rewrite sn_zh; reflexivity | exact H0]. }
    destruct (negb _); cbn beta iota in E.
    + injection E as _ <-. apply (bs_inv_frame (flush_pending (zlib_header s0))); try reflexivity. exact H2.
    + exact (bs_run _ _ _ _ E H2).
  - destruct (Z.eqb (d_status s0) GZIP_STATE); cbn beta iota in E.
    + assert (H2 : bs_inv (flush_pending (gzip_header s0))).
      { apply bs_pending. apply (bs_inv_frame s0); try reflexivity. exact H0. }
      destruct (negb _); cbn beta iota in E.
      * injection E as _ <-. apply (bs_inv_frame (flush_pending (gzip_header s0))); try reflexivity. exact H2.
      * exact (bs_run _ _ _ _ E H2).
    + exact (bs_run _ _ _ _ E H0).
Qed.

Theorem deflate_bs : forall flush t c t1, deflate flush t = DfRet c t1 -> bs_inv t -> bs_inv t1.
Proof.
  intros flush t c t1 H Ht. unfold deflate in H. cbv zeta in H.
  assert (H0 : bs_inv (setD_lastflush flush t)) by (apply (bs_inv_frame t); try reflexivity; exact Ht).
  destruct ((Z.ltb Z_BLOCK flush) || (Z.ltb flush 0)); cbn beta iota in H.
  { injection H as _ <-. exact Ht. }
  destruct ((Z.eqb (d_status t) FINISH_STATE) && negb (Z.eqb flush Z_FINISH)); cbn beta iota in H.
  { injection H as _ <-. exact Ht. }
  destruct (Z.eqb (zs_availout (d_strm t)) 0); cbn beta iota in H.
  { injection H as _ <-. exact Ht. }
  destruct (negb (Z.eqb (zlen (bw_out (ts_bw (d_ts (setD_lastflush flush t))))) 0)); cbn beta iota in H.
  - pose proof (bs_pending _ H0) as H1.
    destruct (Z.eqb (zs_availout (d_strm (flush_pending (setD_lastflush flush t)))) 0); cbn beta iota in H.
    + injection H as _ <-. apply (bs_inv_frame (flush_pending (setD_lastflush flush t))); try reflexivity.
      exact H1.
    + exact (bs_body _ _ _ _ H H1).
  - destruct (_ && _ && _); cbn beta iota in H.
    + injection H as _ <-. exact H0.
    + exact (bs_body _ _ _ _ H H0).
Qed.

(* ========================================================================== *)
(** ** 5. deflateParams                                                         *)
(* ========================================================================== *)

Lemma bs_ps_level : forall lv sg t, dg_level (d_cfg (params_set lv sg t)) = lv.
Proof.
  intros lv sg t. unfold params_set. cbv zeta.
  destruct (Z.eqb_spec (dg_level (d_cfg t)) lv) as [E|E]; cbn [negb].
  - cbn [d_cfg setD_cfg dg_set_strategy dg_level]. exact E.
  - reflexivity.
Qed.

(** deflateParams' premises, all at a block boundary or a fresh state ([bs_boundary] / [bs_fresh]):
    - leaving deflate_slow: matchavail = 0;
    - entering level 0: strstart = block_start (bs_core then gives matchavail = 0 and sym_next = 0);
    - leaving level 0: strstart = block_start. *)
Theorem params_bs : forall lv sg t, bs_inv t ->
  (uses_slow (d_cfg t) -> ~ uses_slow (d_cfg (params_set lv sg t)) -> ls_matchavail (d_ls t) = 0) ->
  (dg_level (d_cfg t) <> 0 -> lv = 0 -> ls_strstart (d_ls t) = ls_blockstart (d_ls t)) ->
  (dg_level (d_cfg t) = 0 -> lv <> 0 -> ls_strstart (d_ls t) = ls_blockstart (d_ls t)) ->
  bs_inv (params_set lv sg t).
Proof.
  intros lv sg t (Hc & Hm & Hz) P1 P2 P3.
  assert (F : ls_strstart (d_ls (params_set lv sg t)) = ls_strstart (d_ls t)
              /\ ls_blockstart (d_ls (params_set lv sg t)) = ls_blockstart (d_ls t)
              /\ ls_matchavail (d_ls (params_set lv sg t)) = ls_matchavail (d_ls t)
              /\ ts_symnext (d_ts (params_set lv sg t)) = ts_symnext (d_ts t)).
  { unfold params_set. cbv zeta.
    destruct (negb _); [destruct (_ && _); [destruct (Z.eqb _ 1)|]|];
      unfold slide_hash, clear_hash; refine (conj _ (conj _ (conj _ _))); reflexivity. }
  destruct F as (Fs & Fb & Fm & Fn). pose proof (bs_ps_level lv sg t) as Lv.
  split; [|split].
  - intros Hl. rewrite Lv in Hl. unfold bs_core. rewrite Fs, Fb, Fm, Fn.
    destruct (Z.eq_dec (dg_level (d_cfg t)) 0) as [E0|E0].
    + pose proof (P3 E0 Hl) as Ess. pose proof (Hz E0) as N0.
      assert (M0 : ls_matchavail (d_ls t) = 0) by (apply Hm; intros (X & _); exact (X E0)).
      rewrite M0, N0, Ess. split; [left; reflexivity|]. split; [lia | left; reflexivity].
    + destruct (Hc E0) as (A & B & C). split; [exact A|]. split; [exact B | exact C].
  - intros Hn. rewrite Fm. destruct (uses_slow_dec (d_cfg t)) as [U|U]; [exact (P1 U Hn) | exact (Hm U)].
  - intros Hl0. rewrite Lv in Hl0. rewrite Fn.
    destruct (Z.eq_dec (dg_level (d_cfg t)) 0) as [E0|E0]; [exact (Hz E0)|].
    pose proof (P2 E0 Hl0) as Ess. destruct (Hc E0) as (A & B & C).
    destruct C as [C|C]; [exact C | lia].
Qed.

(* ========================================================================== *)
(** ** 6. The forms pc-inflate's M6 instance reads (       item 4)              *)
(* ========================================================================== *)

(** next_call_rt writes the stream only. *)
Lemma bs_strm : forall t st, bs_inv t -> bs_inv (setD_strm st t).
Proof. intros t st H. apply (bs_inv_frame t); try reflexivity. exact H. Qed.

Lemma dfn_eqb_true : forall a b, dfn_eqb a b = true -> a = b.
Proof. intros [] [] E; try reflexivity; discriminate E. Qed.

Lemma bs_ps_strategy : forall lv sg t, dg_strategy (d_cfg (params_set lv sg t)) = sg.
Proof. intros lv sg t. unfold params_set. cbv zeta. reflexivity. Qed.

Lemma cfg_func_0 : forall lv, cfg_func lv = DfStored -> lv = 0.
Proof.
  intros lv E. unfold cfg_func in E. destruct (Z.eqb_spec lv 0) as [X|X]; [exact X|].
  destruct (Z.leb lv 3); discriminate E.
Qed.

(** deflateParams at a boundary (the flush case, or last_flush = -2 by lf_fresh), or with the same strategy and
    block function (it then never leaves deflate_slow, enters level 0 or leaves it). *)
Theorem params_bs_r4 : forall lv sg t, bs_inv t ->
  ((ls_strstart (d_ls t) = ls_blockstart (d_ls t) /\ ls_matchavail (d_ls t) = 0)
   \/ (sg = dg_strategy (d_cfg t) /\ dfn_eqb (cfg_func (dg_level (d_cfg t))) (cfg_func lv) = true)) ->
  bs_inv (params_set lv sg t).
Proof.
  intros lv sg t H C. pose proof (bs_ps_level lv sg t) as Lv. pose proof (bs_ps_strategy lv sg t) as Sg.
  apply params_bs; [exact H | | |].
  - intros U Un. destruct C as [[_ M] | [Es Ef]]; [exact M|]. exfalso. apply Un. unfold uses_slow in *.
    destruct U as (L & U2 & U3 & U4). apply dfn_eqb_true in Ef. rewrite Lv, Sg.
    assert (Lv0 : lv <> 0) by (intros X; subst lv; rewrite U4 in Ef; cbn in Ef; discriminate Ef).
    split; [exact Lv0|]. split; [rewrite Es; exact U2|]. split; [rewrite Es; exact U3|].
    rewrite <- Ef. exact U4.
  - intros L L0. destruct C as [[S _] | [_ Ef]]; [exact S|]. exfalso. apply dfn_eqb_true in Ef. subst lv.
    apply L. apply cfg_func_0. rewrite Ef. reflexivity.
  - intros L0 L. destruct C as [[S _] | [_ Ef]]; [exact S|]. exfalso. apply dfn_eqb_true in Ef.
    rewrite L0 in Ef. apply L. apply cfg_func_0. rewrite <- Ef. reflexivity.
Qed.

