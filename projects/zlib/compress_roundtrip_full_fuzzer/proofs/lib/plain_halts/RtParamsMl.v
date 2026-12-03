(** * RtParamsMl — F2's second half, [ml_ok] (                       F2 := rt_pl /\ ml_ok): a match is never longer
      than the lookahead it was found in (            ,           ; shared with RtParamsFacts / RtParamsPl / ...)

    [ml_ok t := MIN_MATCH <= matchlen -> matchlen <= lookahead + 1], under every function:
    - deflate_slow: a trip leaves matchlen = MIN_MATCH - 1, or the match it just found (longest_match never returns
      more than the lookahead, [lm_le]) with one byte consumed;
    - deflate_fast / deflate_rle: a literal trip keeps a matchlen below MIN_MATCH, a match trip sets it to 0;
    - deflate_huff sets it to 0; deflate_stored, the tails, the markers and fill_window leave it, and fill_window only
      grows the lookahead.
    At a block boundary (lookahead 0) it gives [matchlen < 3]: the premise [params_pl] and [pl_prevlen_lt3] take.

    PROVED here: [deflate_ml], [params_ml], [ml_strm], [ml_init], [f2_lt3].

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel Require Import Base Chunk ZBitsOut Trees Deflate DeflateParams.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts Require Import RtParamsFacts RtParamsPlW RtParamsPl RtParamsBs.
Import ListNotations.
Unset Lia Cache.

Local Open Scope Z_scope.

Definition MLl (l : LSt) : Prop := MIN_MATCH <= ls_matchlen l -> ls_matchlen l <= ls_lookahead l + 1.
Definition ml_ok (t : DSt) : Prop := MLl (d_ls t).

(* ========================================================================== *)
(** ** 1. Frames                                                                *)
(* ========================================================================== *)

Lemma la_is : forall g p l, ls_lookahead (snd (insert_string g p l)) = ls_lookahead l.
Proof. reflexivity. Qed.

Lemma lm_le : forall g l c, fst (longest_match g l c) <= ls_lookahead l.
Proof.
  intros g l c. unfold longest_match. cbv zeta.
  destruct (Z.leb _ (ls_lookahead l)) eqn:E; cbn [fst]; [apply Z.leb_le in E; exact E | lia].
Qed.

Lemma la_fw_insert : forall f g str l, ls_lookahead (fw_insert f g str l) = ls_lookahead l.
Proof.
  induction f as [|f IH]; intros g str l; cbn [fw_insert]; [reflexivity|].
  destruct (Z.eqb (ls_insert l) 0); [reflexivity|]. cbv zeta.
  destruct (Z.ltb _ MIN_MATCH); [reflexivity|].
  match goal with |- context [fw_insert f g ?s ?l'] => rewrite (IH g s l') end. reflexivity.
Qed.

Lemma la_fw_seed : forall g l, ls_lookahead (fw_seed g l) = ls_lookahead l.
Proof.
  intros g l. unfold fw_seed. destruct (Z.leb _ _); [|reflexivity]. cbv zeta.
  match goal with |- context [fw_insert ?k g ?s ?l'] => rewrite (la_fw_insert k g s l') end. reflexivity.
Qed.

Lemma la_fw_step : forall g w l st b l' st', fw_step g w l st = (b, l', st') -> ls_lookahead l <= ls_lookahead l'.
Proof.
  intros g w l st b l' st' E. unfold fw_step in E. cbv zeta in E.
  repeat match type of E with context [if ?c then _ else _] => let Ec := fresh "Ec" in destruct c eqn:Ec end;
  injection E as _ <- _; rewrite ?la_fw_seed; unfold slide_hash;
  cbn [fst snd ls_lookahead setL_window setL_matchstart setL_strstart setL_blockstart setL_insert
       setL_lookahead setL_prev setL_head];
  first [ lia | unfold zlen; lia ].
Qed.

Lemma la_fw_loop : forall f g w l st, ls_lookahead l <= ls_lookahead (fst (fw_loop f g w l st)).
Proof.
  induction f as [|f IH]; intros g w l st; cbn [fw_loop fst]; [lia|].
  destruct (fw_step g w l st) as [[b l'] st'] eqn:E. pose proof (la_fw_step _ _ _ _ _ _ _ E) as A.
  destruct b; cbn [fst]; [exact A|].
  destruct (_ && _); cbn [fst]; [pose proof (IH g w l' st'); lia | exact A].
Qed.

Lemma la_fwh : forall l, ls_lookahead (fw_highwater l) = ls_lookahead l.
Proof.
  intros l. unfold fw_highwater.
  destruct (Z.ltb _ (ls_windowsize l)); [cbv zeta; destruct (Z.ltb _ _); [|destruct (Z.ltb _ _)]|]; reflexivity.
Qed.

Lemma ml_fillk : forall b s, MLl (d_ls s) -> MLl (d_ls (fill_if b s)).
Proof.
  intros b s H. unfold MLl in *. rewrite ml_fill. intros X. specialize (H X).
  destruct b; [|exact H]. unfold fill_if, fill_window. cbn [d_ls setD_ls setD_strm fst].
  rewrite la_fwh. pose proof (la_fw_loop (Z.to_nat (zlen (zs_in (d_strm s))) + 2) (d_cfg s) (d_wrap s) (d_ls s)
    (d_strm s)). lia.
Qed.

(* ========================================================================== *)
(** ** 2. The lz bodies end in MLl                                             *)
(* ========================================================================== *)

Ltac ml_gen :=
  repeat match goal with
  | |- context [insert_string ?g ?p ?l] =>
      let x := fresh "ph" in let F := fresh "Fph" in
      pose proof (conj (ml_is g p l) (la_is g p l)) as F; set (x := insert_string g p l) in *
  | |- context [longest_match ?g ?l ?c] =>
      let x := fresh "lmr" in let F := fresh "Flm" in
      pose proof (lm_le g l c) as F; set (x := longest_match g l c) in *
  | |- context [tr_tally_lit ?c ?se ?ts] => let x := fresh "ttl" in set (x := tr_tally_lit c se ts) in *
  | |- context [tr_tally_dist ?d ?n ?se ?ts] => let x := fresh "ttd" in set (x := tr_tally_dist d n se ts) in *
  | |- context [ds_insert ?k ?g ?mi ?l] => let x := fresh "di" in set (x := ds_insert k g mi l) in *
  | |- context [df_insert ?k ?g ?n ?l] => let x := fresh "fi" in set (x := df_insert k g n l) in *
  end.

Ltac ml_leaf :=
  unfold MLl; bs_red;
  repeat match goal with H : d_ls ?x = _ |- context [d_ls ?x] => rewrite H end;
  rewrite ?ls_fbo, ?ls_fp; bs_red; rewrite ?ls_fbo, ?ls_fp; bs_red;
  bs_bool; unfold MIN_MATCH, MAX_MATCH in *; intros; lia.

Lemma ml_ds_body : forall flush s, MLl (d_ls (rp_st (ds_body flush s))).
Proof. intros flush s. unfold ds_body. cbv zeta. ml_gen. bs_split; ml_leaf. Qed.
Lemma ml_df_body : forall flush s, MLl (d_ls (rp_st (df_body flush s))).
Proof. intros flush s. unfold df_body. cbv zeta. ml_gen. bs_split; ml_leaf. Qed.
Lemma ml_dr_body : forall flush s, MLl (d_ls (rp_st (dr_body flush s))).
Proof. intros flush s. unfold dr_body. cbv zeta. ml_gen. bs_split; ml_leaf. Qed.
Lemma ml_dh_body : forall flush s, MLl (d_ls (rp_st (dh_body flush s))).
Proof. intros flush s. unfold dh_body. cbv zeta. ml_gen. bs_split; ml_leaf. Qed.

Lemma ml_ds_step : forall flush s, MLl (d_ls s) -> MLl (d_ls (rp_st (ds_step flush s))).
Proof.
  intros flush s H. unfold ds_step, ds_fill. pose proof (ml_fillk (ds_need s) s H) as F.
  destruct (_ && _ && _); [exact F|]. destruct (_ && _); [exact F | apply ml_ds_body].
Qed.
Lemma ml_df_step : forall flush s, MLl (d_ls s) -> MLl (d_ls (rp_st (df_step flush s))).
Proof.
  intros flush s H. unfold df_step, ds_fill. pose proof (ml_fillk (ds_need s) s H) as F.
  destruct (_ && _ && _); [exact F|]. destruct (_ && _); [exact F | apply ml_df_body].
Qed.
Lemma ml_dr_step : forall flush s, MLl (d_ls s) -> MLl (d_ls (rp_st (dr_step flush s))).
Proof.
  intros flush s H. unfold dr_step, dr_fill. pose proof (ml_fillk (dr_need s) s H) as F.
  destruct (_ && _ && _); [exact F|]. destruct (_ && _); [exact F | apply ml_dr_body].
Qed.
Lemma ml_dh_step : forall flush s, MLl (d_ls s) -> MLl (d_ls (rp_st (dh_step flush s))).
Proof.
  intros flush s H. unfold dh_step, dh_fill. pose proof (ml_fillk (dh_need s) s H) as F.
  destruct (_ && _); [destruct (Z.eqb flush Z_NO_FLUSH); exact F | apply ml_dh_body].
Qed.

Lemma ml_ds_loop : forall fuel flush s, MLl (d_ls s) -> MLl (d_ls (snd (ds_loop fuel flush s))).
Proof.
  induction fuel as [|f IH]; intros flush s H0; cbn [ds_loop]; [exact H0|].
  pose proof (ml_ds_step flush s H0) as H.
  destruct (ds_step flush s) as [s'|bs s'|s']; cbn [rp_st snd] in H |- *; [apply IH|..]; exact H.
Qed.
Lemma ml_df_loop : forall fuel flush s, MLl (d_ls s) -> MLl (d_ls (snd (df_loop fuel flush s))).
Proof.
  induction fuel as [|f IH]; intros flush s H0; cbn [df_loop]; [exact H0|].
  pose proof (ml_df_step flush s H0) as H.
  destruct (df_step flush s) as [s'|bs s'|s']; cbn [rp_st snd] in H |- *; [apply IH|..]; exact H.
Qed.
Lemma ml_dr_loop : forall fuel flush s, MLl (d_ls s) -> MLl (d_ls (snd (dr_loop fuel flush s))).
Proof.
  induction fuel as [|f IH]; intros flush s H0; cbn [dr_loop]; [exact H0|].
  pose proof (ml_dr_step flush s H0) as H.
  destruct (dr_step flush s) as [s'|bs s'|s']; cbn [rp_st snd] in H |- *; [apply IH|..]; exact H.
Qed.
Lemma ml_dh_loop : forall fuel flush s, MLl (d_ls s) -> MLl (d_ls (snd (dh_loop fuel flush s))).
Proof.
  induction fuel as [|f IH]; intros flush s H0; cbn [dh_loop]; [exact H0|].
  pose proof (ml_dh_step flush s H0) as H.
  destruct (dh_step flush s) as [s'|bs s'|s']; cbn [rp_st snd] in H |- *; [apply IH|..]; exact H.
Qed.

(** The tail keeps matchlen and lookahead. *)
Lemma lm_ds_tail : forall flush e si s,
  ls_lookahead (d_ls (snd (ds_tail flush e si s))) = ls_lookahead (d_ls s)
  /\ ls_matchlen (d_ls (snd (ds_tail flush e si s))) = ls_matchlen (d_ls s).
Proof.
  intros flush e si s. unfold ds_tail. cbv zeta. ml_gen. bs_split; bs_red;
    repeat match goal with H : d_ls ?x = _ |- context [d_ls ?x] => rewrite H end;
    bs_red; split; reflexivity.
Qed.

Lemma ml_tail : forall flush e si s, MLl (d_ls s) -> MLl (d_ls (snd (ds_tail flush e si s))).
Proof. intros flush e si s H. unfold MLl in *. destruct (lm_ds_tail flush e si s) as [A B]. rewrite A, B. exact H. Qed.

Lemma ml_slow : forall flush s, MLl (d_ls s) -> MLl (d_ls (snd (deflate_slow flush s))).
Proof.
  intros flush s H0. unfold deflate_slow. pose proof (ml_ds_loop (ds_fuel s) flush s H0) as H.
  destruct (ds_loop (ds_fuel s) flush s) as [[bs|] s']; cbn [snd] in H |- *; [exact H | exact (ml_tail _ _ _ _ H)].
Qed.
Lemma ml_fast : forall flush s, MLl (d_ls s) -> MLl (d_ls (snd (deflate_fast flush s))).
Proof.
  intros flush s H0. unfold deflate_fast. pose proof (ml_df_loop (ds_fuel s) flush s H0) as H.
  destruct (df_loop (ds_fuel s) flush s) as [[bs|] s']; cbn [snd] in H |- *; [exact H | exact (ml_tail _ _ _ _ H)].
Qed.
Lemma ml_rle : forall flush s, MLl (d_ls s) -> MLl (d_ls (snd (deflate_rle flush s))).
Proof.
  intros flush s H0. unfold deflate_rle. pose proof (ml_dr_loop (ds_fuel s) flush s H0) as H.
  destruct (dr_loop (ds_fuel s) flush s) as [[bs|] s']; cbn [snd] in H |- *; [exact H | exact (ml_tail _ _ _ _ H)].
Qed.
Lemma ml_huff : forall flush s, MLl (d_ls s) -> MLl (d_ls (snd (deflate_huff flush s))).
Proof.
  intros flush s H0. unfold deflate_huff. pose proof (ml_dh_loop (ds_fuel s) flush s H0) as H.
  destruct (dh_loop (ds_fuel s) flush s) as [[bs|] s']; cbn [snd] in H |- *; [exact H | exact (ml_tail _ _ _ _ H)].
Qed.

(* ========================================================================== *)
(** ** 3. deflate_stored leaves matchlen and lookahead                         *)
(* ========================================================================== *)

Definition LMeq (a b : DSt) : Prop :=
  ls_lookahead (d_ls a) = ls_lookahead (d_ls b) /\ ls_matchlen (d_ls a) = ls_matchlen (d_ls b).

Ltac lm_leaf := bs_red; rewrite ?ls_fp; bs_red; split; reflexivity.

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

Lemma lm_dst_step : forall flush mb s, LMeq (snd (dst_step flush mb s)) s.
Proof. intros flush mb s. unfold LMeq, dst_step. cbv zeta. pm_split; lm_leaf. Qed.

Lemma lm_dst_loop : forall fuel flush mb s, LMeq (snd (dst_loop fuel flush mb s)) s.
Proof.
  induction fuel as [|f IH]; intros flush mb s; cbn [dst_loop]; [split; reflexivity|].
  pose proof (lm_dst_step flush mb s) as [A B].
  destruct (dst_step flush mb s) as [[[|] last] s']; cbn [snd] in A, B |- *; [split; assumption|].
  destruct (Z.eqb last 0); cbn [snd]; [destruct (IH flush mb s') as [C D]; split; congruence | split; assumption].
Qed.

Lemma lm_dst_win : forall g used s, LMeq (dst_win_update g used s) s.
Proof. intros g used s. unfold LMeq, dst_win_update. cbv zeta. pm_split; lm_leaf. Qed.

Lemma lm_dst_hw : forall s, LMeq (dst_highwater s) s.
Proof. intros s. unfold LMeq, dst_highwater. destruct (Z.ltb _ _); split; reflexivity. Qed.

Lemma lm_dst_tail : forall flush g s, LMeq (snd (dst_tail flush g s)) s.
Proof.
  intros flush g s. unfold LMeq.
  split; cbv beta delta [dst_tail]; spd_float_lets; spd_clear_aux; spd_sub_states; spd_res_split.
  all: (bs_red; rewrite ?ls_fp; bs_red; reflexivity).
Qed.

Lemma lm_stored : forall flush s, LMeq (snd (deflate_stored flush s)) s.
Proof.
  intros flush s. unfold deflate_stored. cbv zeta.
  set (s1 := snd (dst_loop _ _ _ s)).
  destruct (lm_dst_loop (Z.to_nat (zs_availout (d_strm s) / 5) + 3) flush
              (zmin (dg_pending_buf_size (d_cfg s) - 5) (dg_w_size (d_cfg s))) s) as [A1 B1]. fold s1 in A1, B1.
  set (used := zlen (zs_in (d_strm s)) - zlen (zs_in (d_strm s1))).
  destruct (lm_dst_win (d_cfg s) used s1) as [A2 B2].
  destruct (lm_dst_hw (dst_win_update (d_cfg s) used s1)) as [A3 B3].
  destruct (negb _); cbn [snd].
  - split; congruence.
  - destruct (lm_dst_tail flush (d_cfg s) (dst_highwater (dst_win_update (d_cfg s) used s1))) as [A4 B4].
    split; congruence.
Qed.

Lemma ml_dispatch : forall flush s, MLl (d_ls s) -> MLl (d_ls (snd (dispatch flush s))).
Proof.
  intros flush s H. unfold dispatch. cbv zeta.
  destruct (Z.eqb (dg_level (d_cfg s)) 0).
  { destruct (lm_stored flush s) as [A B]. unfold MLl in *. rewrite A, B. exact H. }
  destruct (Z.eqb (dg_strategy (d_cfg s)) Z_HUFFMAN_ONLY); [exact (ml_huff _ _ H)|].
  destruct (Z.eqb (dg_strategy (d_cfg s)) Z_RLE); [exact (ml_rle _ _ H)|].
  destruct (cfg_func (dg_level (d_cfg s))); [| exact (ml_fast _ _ H) | exact (ml_slow _ _ H)].
  destruct (lm_stored flush s) as [A B]. unfold MLl in *. rewrite A, B. exact H.
Qed.

(* ========================================================================== *)
(** ** 4. The rest of deflate keeps matchlen and lookahead                     *)
(* ========================================================================== *)

Lemma lm_trailer : forall s c s', deflate_trailer s = DfRet c s' -> LMeq s' s.
Proof.
  intros s c s' E. unfold deflate_trailer in E. cbv zeta in E. injection E as _ <-. unfold LMeq.
  destruct (Z.ltb 0 _); bs_red; rewrite ls_fp; split; reflexivity.
Qed.

Lemma lm_run : forall flush s c s', deflate_run flush s = DfRet c s' ->
  LMeq s' s \/ LMeq s' (snd (dispatch flush s)).
Proof.
  intros flush s c s' E. unfold deflate_run in E. cbv zeta in E.
  destruct (_ || _ || _).
  - right. destruct (dispatch flush s) as [bs sa]. cbn [snd].
    cbn beta iota in E. revert E. destruct bs; cbn beta iota; pm_split; intros E; cbn beta iota in E;
      first [ apply lm_trailer in E; destruct E as [E1 E2]; unfold LMeq; rewrite E1, E2;
              bs_red; rewrite ?ls_fp; unfold clear_hash; bs_red; split; reflexivity
            | injection E as _ <-; unfold LMeq; bs_red; rewrite ?ls_fp; unfold clear_hash; bs_red;
              split; reflexivity ].
  - left. cbn beta iota in E.
    destruct (negb (Z.eqb flush Z_FINISH)); [injection E as _ <-; split; reflexivity|].
    destruct (Z.leb (d_wrap s) 0); [injection E as _ <-; split; reflexivity|].
    cbn beta iota in E. exact (lm_trailer s c s' E).
Qed.

Lemma ml_run : forall flush s c s', deflate_run flush s = DfRet c s' -> ml_ok s -> ml_ok s'.
Proof.
  intros flush s c s' E H. unfold ml_ok, MLl in *.
  destruct (lm_run _ _ _ _ E) as [[A B] | [A B]]; rewrite A, B; [exact H|].
  exact (ml_dispatch flush s H).
Qed.

Lemma ml_body : forall flush s c s', deflate_body flush s = DfRet c s' -> ml_ok s -> ml_ok s'.
Proof.
  intros flush s c s' E Hs. unfold deflate_body in E. cbv zeta in E.
  destruct ((Z.eqb (d_status s) FINISH_STATE) && negb (Z.eqb (zlen (zs_in (d_strm s))) 0)); cbn beta iota in E.
  { injection E as _ <-. exact Hs. }
  set (s0 := if (Z.eqb (d_status s) INIT_STATE) && (Z.eqb (d_wrap s) 0) then setD_status BUSY_STATE s else s) in E.
  assert (H0 : ml_ok s0) by (unfold s0; destruct (_ && _); exact Hs).
  clearbody s0.
  destruct (Z.eqb (d_status s0) INIT_STATE); cbn beta iota in E.
  - assert (H2 : ml_ok (flush_pending (zlib_header s0))) by (unfold ml_ok; rewrite ls_fp; exact H0).
    destruct (negb _); cbn beta iota in E; [injection E as _ <-; exact H2 | exact (ml_run _ _ _ _ E H2)].
  - destruct (Z.eqb (d_status s0) GZIP_STATE); cbn beta iota in E.
    + assert (H2 : ml_ok (flush_pending (gzip_header s0))) by (unfold ml_ok; rewrite ls_fp; exact H0).
      destruct (negb _); cbn beta iota in E; [injection E as _ <-; exact H2 | exact (ml_run _ _ _ _ E H2)].
    + exact (ml_run _ _ _ _ E H0).
Qed.

Theorem deflate_ml : forall flush t c t1, deflate flush t = DfRet c t1 -> ml_ok t -> ml_ok t1.
Proof.
  intros flush t c t1 H Ht. unfold deflate in H. cbv zeta in H.
  destruct ((Z.ltb Z_BLOCK flush) || (Z.ltb flush 0)); cbn beta iota in H.
  { injection H as _ <-. exact Ht. }
  destruct ((Z.eqb (d_status t) FINISH_STATE) && negb (Z.eqb flush Z_FINISH)); cbn beta iota in H.
  { injection H as _ <-. exact Ht. }
  destruct (Z.eqb (zs_availout (d_strm t)) 0); cbn beta iota in H.
  { injection H as _ <-. exact Ht. }
  assert (H1 : ml_ok (flush_pending (setD_lastflush flush t))) by (unfold ml_ok; rewrite ls_fp; exact Ht).
  destruct (negb (Z.eqb (zlen (bw_out (ts_bw (d_ts (setD_lastflush flush t))))) 0)); cbn beta iota in H.
  - destruct (Z.eqb (zs_availout (d_strm (flush_pending (setD_lastflush flush t)))) 0); cbn beta iota in H.
    + injection H as _ <-. exact H1.
    + exact (ml_body _ _ _ _ H H1).
  - destruct (_ && _ && _); cbn beta iota in H.
    + injection H as _ <-. exact Ht.
    + exact (ml_body _ _ _ _ H Ht).
Qed.

(* ========================================================================== *)
(** ** 5. deflateParams, next_call_rt, the reset state, and F2 at a boundary    *)
(* ========================================================================== *)

Theorem params_ml : forall lv sg t, ml_ok t -> ml_ok (params_set lv sg t).
Proof.
  intros lv sg t H. unfold ml_ok, MLl in *.
  destruct (pm_params lv sg t) as [_ M]. destruct (params_set_keeps lv sg t) as (_ & _ & _ & _ & _ & _ & _ & _ & K9 & _).
  rewrite M, K9. exact H.
Qed.

Lemma ml_strm : forall t st, ml_ok t -> ml_ok (setD_strm st t).
Proof. intros t st H. exact H. Qed.

Lemma ml_init : forall g w, ml_ok (deflate_reset g w).
Proof. intros g w. unfold ml_ok, MLl. cbn. try unfold MIN_MATCH. lia. Qed.

(** F2 := rt_pl /\ ml_ok gives [prevlen < 3] and [matchlen < 3] at lookahead 0, under every function. *)
Theorem f2_lt3 : forall t, rt_pl t -> ml_ok t -> ls_lookahead (d_ls t) = 0 ->
  ls_prevlen (d_ls t) < MIN_MATCH /\ ls_matchlen (d_ls t) < MIN_MATCH.
Proof.
  intros t P M L. assert (Hm : ls_matchlen (d_ls t) < MIN_MATCH).
  { unfold ml_ok, MLl in M. destruct (Z_lt_le_dec (ls_matchlen (d_ls t)) MIN_MATCH) as [X|X]; [exact X|].
    specialize (M X). unfold MIN_MATCH in *. lia. }
  split; [|exact Hm]. apply (pl_prevlen_lt3 t P). intros _. exact Hm.
Qed.

