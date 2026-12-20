(** * RtParamsInsD — [rt_ins] across deflate and deflateParams (            , 2026-11-03; the lz walks are
      RtParamsIns)

    PROVED here: [deflate_ins : 2 <= w_size -> deflate flush t = DfRet c t1 -> rt_ins t -> rt_ins t1],
    [params_ins], [ins_strm], [ins_init].

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Import Base Chunk ZBitsOut Trees Deflate DeflateParams.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import RtParamsFacts RtParamsPlW RtParamsIns.
Import ListNotations.
Unset Lia Cache.

Local Open Scope Z_scope.

Ltac ins_leaf2 :=
  ins_red; rewrite ?ls_fbo, ?ls_fp; ins_red; rewrite ?ls_fbo, ?ls_fp; ins_red;
  repeat match goal with
  | H : (_ <? _) = true |- _ => apply Z.ltb_lt in H
  | H : (_ <? _) = false |- _ => apply Z.ltb_ge in H
  | H : (_ <=? _) = true |- _ => apply Z.leb_le in H
  | H : (_ <=? _) = false |- _ => apply Z.leb_gt in H
  end;
  try reflexivity; try lia.

(** ** 1. deflate_stored: insert stays at most w_size *)

Lemma ins_dst_step : forall flush mb s, ls_insert (d_ls (snd (dst_step flush mb s))) = ls_insert (d_ls s).
Proof. intros flush mb s. unfold dst_step. cbv zeta. ins_split; ins_leaf2. Qed.

Lemma ins_dst_loop : forall fuel flush mb s, ls_insert (d_ls (snd (dst_loop fuel flush mb s))) = ls_insert (d_ls s).
Proof.
  induction fuel as [|f IH]; intros flush mb s; cbn [dst_loop]; [reflexivity|].
  pose proof (ins_dst_step flush mb s) as H.
  destruct (dst_step flush mb s) as [[[|] last] s']; cbn [snd] in H |- *; [exact H|].
  destruct (Z.eqb last 0); cbn [snd]; [rewrite IH|]; exact H.
Qed.

Lemma ins_dst_win : forall g used s, ls_insert (d_ls s) <= dg_w_size g ->
  ls_insert (d_ls (dst_win_update g used s)) <= dg_w_size g.
Proof. intros g used s H. unfold dst_win_update. cbv zeta. unfold zmin. ins_split; ins_leaf2. Qed.

Lemma ins_dst_hw : forall s, ls_insert (d_ls (dst_highwater s)) = ls_insert (d_ls s).
Proof. intros s. unfold dst_highwater. destruct (Z.ltb _ _); reflexivity. Qed.

(* dst_tail has about a dozen independent tests; splitting on all of them (ins_split after
   cbv zeta and unfold zmin) gives thousands of cases and a proof term too large to check
   cheaply. Only four tests change ls_insert. So peel the result from the outside, one test at a
   time, and simplify after each split, so the tests that do not touch ls_insert leave the goal
   before they are ever split on. zmin stays folded. *)
Local Ltac tail_peel :=
  repeat first
    [ progress cbn [snd fst d_ls setD_ts setD_ls setD_strm ls_insert setL_blockstart setL_highwater
                    setL_window setL_strstart setL_insert]
    | rewrite ls_fp
    | match goal with |- context [snd (if ?c then _ else _)] => let E := fresh "Et" in destruct c eqn:E end
    | match goal with |- context [fst (if ?c then _ else _)] => let E := fresh "Et" in destruct c eqn:E end
    | match goal with |- context [d_ls (if ?c then _ else _)] => let E := fresh "Et" in destruct c eqn:E end
    | match goal with |- context [ls_insert (if ?c then _ else _)] => let E := fresh "Et" in destruct c eqn:E end ].

Local Ltac tail_leaf H ZM :=
  repeat match goal with
  | E : (_ <? _) = true |- _ => apply Z.ltb_lt in E
  | E : (_ <? _) = false |- _ => apply Z.ltb_ge in E
  | E : (_ && _) = _ |- _ => clear E
  | E : (_ || _) = _ |- _ => clear E
  | E : negb _ = _ |- _ => clear E
  | E : (_ =? _) = _ |- _ => clear E
  end;
  first [ exact H
        | lia
        | match goal with |- _ + zmin ?a ?b <= _ => pose proof (ZM a b); lia end ].

Lemma ins_dst_tail : forall flush g s, ls_insert (d_ls s) <= dg_w_size g ->
  ls_insert (d_ls (snd (dst_tail flush g s))) <= dg_w_size g.
Proof.
  intros flush g s H.
  assert (ZM : forall a b, zmin a b <= b) by (intros a b; unfold zmin; destruct (Z.ltb_spec b a); lia).
  unfold dst_tail. match goal with |- context [snd (if ?c then _ else _)] => destruct c end; [exact H|].
  cbv zeta.
  tail_peel; tail_leaf H ZM.
Qed.

Lemma ins_stored : forall flush s, rt_ins s -> rt_ins (snd (deflate_stored flush s)).
Proof.
  intros flush s H. unfold rt_ins in *. rewrite cf_stored. unfold deflate_stored. cbv zeta.
  set (s1 := snd (dst_loop _ _ _ s)).
  assert (H1 : ls_insert (d_ls s1) <= dg_w_size (d_cfg s)) by (unfold s1; rewrite ins_dst_loop; exact H).
  set (used := zlen (zs_in (d_strm s)) - zlen (zs_in (d_strm s1))).
  pose proof (ins_dst_win (d_cfg s) used s1 H1) as H2.
  assert (H3 : ls_insert (d_ls (dst_highwater (dst_win_update (d_cfg s) used s1))) <= dg_w_size (d_cfg s))
    by (rewrite ins_dst_hw; exact H2).
  destruct (negb _); cbn [snd]; [exact H3 | exact (ins_dst_tail _ _ _ H3)].
Qed.

(** ** 2. dispatch *)

Lemma ins_dispatch : forall flush s, 2 <= dg_w_size (d_cfg s) -> rt_ins s -> rt_ins (snd (dispatch flush s)).
Proof.
  intros flush s W H. pose proof (cf_dispatch flush s) as Cd. unfold rt_ins in *. rewrite Cd. clear Cd.
  unfold dispatch. cbv zeta.
  destruct (Z.eqb (dg_level (d_cfg s)) 0).
  { pose proof (ins_stored flush s H) as X. unfold rt_ins in X. rewrite cf_stored in X. exact X. }
  destruct (Z.eqb (dg_strategy (d_cfg s)) Z_HUFFMAN_ONLY); [pose proof (ins_huff flush s); lia|].
  destruct (Z.eqb (dg_strategy (d_cfg s)) Z_RLE); [pose proof (ins_rle flush s); lia|].
  destruct (cfg_func (dg_level (d_cfg s))).
  - pose proof (ins_stored flush s H) as X. unfold rt_ins in X. rewrite cf_stored in X. exact X.
  - pose proof (ins_fast flush s); lia.
  - pose proof (ins_slow flush s); lia.
Qed.

(** ** 3. The rest of deflate *)

Lemma ins_trailer : forall s c s', deflate_trailer s = DfRet c s' -> rt_ins s -> rt_ins s'.
Proof.
  intros s c s' E H. pose proof (cf_trailer s c s' E) as C. unfold rt_ins in *. rewrite C.
  unfold deflate_trailer in E. cbv zeta in E. injection E as _ <-.
  destruct (Z.ltb 0 _); ins_red; rewrite ls_fp; ins_red; exact H.
Qed.

Lemma ins_pending : forall s, rt_ins s -> rt_ins (flush_pending s).
Proof. intros s H. unfold rt_ins in *. rewrite cf_flush_pending, ls_fp. exact H. Qed.

Lemma ins_run : forall flush s c s', deflate_run flush s = DfRet c s' -> 2 <= dg_w_size (d_cfg s) ->
  rt_ins s -> rt_ins s'.
Proof.
  intros flush s c s' E W Hs. unfold deflate_run in E. cbv zeta in E.
  destruct (_ || _ || _).
  - pose proof (ins_dispatch flush s W Hs) as D. pose proof (cf_dispatch flush s) as Cd.
    destruct (dispatch flush s) as [bs sa]. cbn [snd] in D, Cd. unfold rt_ins in D.
    rewrite <- Cd in W. clear Cd Hs.
    cbn beta iota in E. revert E. destruct bs; cbn beta iota; pm_split; intros E; cbn beta iota in E;
      first [ apply ins_trailer in E; [exact E|]
            | injection E as _ <- ];
      clear - D W; unfold rt_ins;
      cbn [rp_st fst snd d_cfg d_ts d_ls setD_ls setD_ts setD_strm setD_status setD_cfg setD_wrap setD_lastflush
           ls_insert setL_blockstart setL_strstart setL_insert setL_head];
      rewrite ?ls_fp, ?cf_flush_pending; unfold clear_hash;
      cbn [rp_st fst snd d_cfg d_ts d_ls setD_ls setD_ts setD_strm setD_status setD_cfg setD_wrap setD_lastflush
           ls_insert setL_blockstart setL_strstart setL_insert setL_head];
      lia.
  - cbn beta iota in E.
    destruct (negb (Z.eqb flush Z_FINISH)); [injection E as _ <-; exact Hs|].
    destruct (Z.leb (d_wrap s) 0); [injection E as _ <-; exact Hs|].
    cbn beta iota in E. exact (ins_trailer s c s' E Hs).
Qed.

Lemma ins_body : forall flush s c s', deflate_body flush s = DfRet c s' -> 2 <= dg_w_size (d_cfg s) ->
  rt_ins s -> rt_ins s'.
Proof.
  intros flush s c s' E W Hs. unfold deflate_body in E. cbv zeta in E.
  destruct ((Z.eqb (d_status s) FINISH_STATE) && negb (Z.eqb (zlen (zs_in (d_strm s))) 0)); cbn beta iota in E.
  { injection E as _ <-. exact Hs. }
  set (s0 := if (Z.eqb (d_status s) INIT_STATE) && (Z.eqb (d_wrap s) 0) then setD_status BUSY_STATE s else s) in E.
  assert (H0 : rt_ins s0 /\ d_cfg s0 = d_cfg s) by (unfold s0; destruct (_ && _); split; first [exact Hs | reflexivity]).
  clearbody s0. destruct H0 as [H0 C0].
  destruct (Z.eqb (d_status s0) INIT_STATE); cbn beta iota in E.
  - assert (H2 : rt_ins (flush_pending (zlib_header s0))) by (apply ins_pending; exact H0).
    destruct (negb _); cbn beta iota in E.
    + injection E as _ <-. exact H2.
    + assert (Cz : d_cfg (zlib_header s0) = d_cfg s) by (rewrite <- C0; reflexivity).
      apply (ins_run _ _ _ _ E); [rewrite cf_flush_pending, Cz; exact W | exact H2].
  - destruct (Z.eqb (d_status s0) GZIP_STATE); cbn beta iota in E.
    + assert (H2 : rt_ins (flush_pending (gzip_header s0))) by (apply ins_pending; exact H0).
      destruct (negb _); cbn beta iota in E.
      * injection E as _ <-. exact H2.
      * assert (Cz : d_cfg (gzip_header s0) = d_cfg s) by (rewrite <- C0; reflexivity).
        apply (ins_run _ _ _ _ E); [rewrite cf_flush_pending, Cz; exact W | exact H2].
    + apply (ins_run _ _ _ _ E); [rewrite C0; exact W | exact H0].
Qed.

Theorem deflate_ins : forall flush t c t1, 2 <= dg_w_size (d_cfg t) ->
  deflate flush t = DfRet c t1 -> rt_ins t -> rt_ins t1.
Proof.
  intros flush t c t1 W H Ht. unfold deflate in H. cbv zeta in H.
  destruct ((Z.ltb Z_BLOCK flush) || (Z.ltb flush 0)); cbn beta iota in H.
  { injection H as _ <-. exact Ht. }
  destruct ((Z.eqb (d_status t) FINISH_STATE) && negb (Z.eqb flush Z_FINISH)); cbn beta iota in H.
  { injection H as _ <-. exact Ht. }
  destruct (Z.eqb (zs_availout (d_strm t)) 0); cbn beta iota in H.
  { injection H as _ <-. exact Ht. }
  destruct (negb (Z.eqb (zlen (bw_out (ts_bw (d_ts (setD_lastflush flush t))))) 0)); cbn beta iota in H.
  - pose proof (ins_pending (setD_lastflush flush t) Ht) as H1.
    destruct (Z.eqb (zs_availout (d_strm (flush_pending (setD_lastflush flush t)))) 0); cbn beta iota in H.
    + injection H as _ <-. exact H1.
    + apply (ins_body _ _ _ _ H); [rewrite cf_flush_pending; exact W | exact H1].
  - destruct (_ && _ && _); cbn beta iota in H.
    + injection H as _ <-. exact Ht.
    + exact (ins_body _ _ _ _ H W Ht).
Qed.

(** ** 4. deflateParams, next_call_rt, the reset state *)

Theorem params_ins : forall lv sg t, rt_ins t -> rt_ins (params_set lv sg t).
Proof.
  intros lv sg t H. unfold rt_ins in *.
  destruct (params_set_keeps lv sg t) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & K10 & _).
  pose proof (params_set_frame lv sg t) as F.
  destruct F as (_ & _ & F3 & _). rewrite K10, F3. exact H.
Qed.

Lemma ins_strm : forall t st, rt_ins t -> rt_ins (setD_strm st t).
Proof. intros t st H. exact H. Qed.

Lemma ins_init : forall g w, 0 <= dg_w_size g -> rt_ins (deflate_reset g w).
Proof. intros g w W. unfold rt_ins. cbn. exact W. Qed.
