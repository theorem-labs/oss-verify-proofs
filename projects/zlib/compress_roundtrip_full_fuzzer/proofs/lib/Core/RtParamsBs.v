(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * RtParamsBs — pc-inflate's [bd_sym] (r5): at an empty block boundary no symbol is pending (            ,
                ; shared by J2-M3 and J2-M6 with RtParamsFacts / RtParamsPl / RtParamsLf;                      ,
                             item 3)

    [bd_sym t := strstart = block_start -> matchavail = 0 -> sym_next = 0] is not inductive alone; it follows from
    [bs_inv]:
    - [bs_core]: matchavail is 0 or 1; [block_start <= strstart - matchavail]; and [sym_next = 0 \/ block_start <
      strstart - matchavail].  Every tally comes with strstart moving past [block_start + matchavail] (a literal moves
      strstart by 1 with matchavail kept, a match by its length, deflate_slow's match by [prevlen - 1 >= 2]); every
      FLUSH_BLOCK sets block_start := strstart and sym_next := 0; a window slide moves strstart and block_start
      together;
    - outside deflate_slow, [matchavail = 0] (only deflate_slow writes it);
    - at level 0, [sym_next = 0] (deflate_stored never tallies, and moves block_start up to strstart without a flush).
    PROVED here: [deflate_bs] (any flush, any configuration), [params_bs] (given [strstart = block_start /\
    matchavail = 0] when it leaves deflate_slow or enters level 0, see [bs_boundary] / [bs_fresh]), [bs_init],
    [bd_of_inv].

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Chunk Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate
  Core.Spec.PngModel.DeflateParams.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.RtParamsFacts Core.RtParamsPlW
  Core.RtParamsLf.
Import ListNotations.
(* [lia] need not look for quotients in this file. *)
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache.

Local Open Scope Z_scope.

(* ========================================================================== *)
(** ** 0. The predicates                                                        *)
(* ========================================================================== *)

Definition bs_core (t : DSt) : Prop :=
  (ls_matchavail (d_ls t) = 0 \/ ls_matchavail (d_ls t) = 1)
  /\ ls_blockstart (d_ls t) <= ls_strstart (d_ls t) - ls_matchavail (d_ls t)
  /\ (ts_symnext (d_ts t) = 0 \/ ls_blockstart (d_ls t) < ls_strstart (d_ls t) - ls_matchavail (d_ls t)).

(** [bs_core] off level 0 only: deflate_stored moves block_start and strstart by its own rules, and at level 0
    [sym_next = 0] already gives [bd_sym]. *)
Definition bs_inv (t : DSt) : Prop :=
  (dg_level (d_cfg t) <> 0 -> bs_core t)
  /\ (~ uses_slow (d_cfg t) -> ls_matchavail (d_ls t) = 0)
  /\ (dg_level (d_cfg t) = 0 -> ts_symnext (d_ts t) = 0).

(** r2 (                      item 1, the stronger form): at strstart = block_start, no pending literal and no
    symbol. *)
Definition bd_sym (t : DSt) : Prop :=
  ls_strstart (d_ls t) = ls_blockstart (d_ls t) -> ls_matchavail (d_ls t) = 0 /\ ts_symnext (d_ts t) = 0.

(**                       item 2: [rt_ma0] is [bs_inv]'s second clause. *)
Definition rt_ma0 (t : DSt) : Prop := ~ uses_slow (d_cfg t) -> ls_matchavail (d_ls t) = 0.

Lemma bd_of_core : forall t, bs_core t -> bd_sym t.
Proof. intros t (M & B & S) E. split; [lia|]. destruct S as [S|S]; [exact S|]. lia. Qed.

Lemma bd_of_inv : forall t, bs_inv t -> bd_sym t.
Proof.
  intros t (C & Hm & Z0). destruct (Z.eq_dec (dg_level (d_cfg t)) 0) as [E|E].
  - intros _. split; [|exact (Z0 E)]. apply Hm. intros (X & _). exact (X E).
  - exact (bd_of_core t (C E)).
Qed.

Lemma ma0_of_inv : forall t, bs_inv t -> rt_ma0 t.
Proof. intros t (_ & Hm & _). exact Hm. Qed.

(** What the parameter change needs: at a block boundary (no input, the open block empty) and at a fresh state. *)
Lemma bs_boundary : forall t, bs_core t -> 0 <= ls_lookahead (d_ls t) ->
  ls_strstart (d_ls t) - ls_blockstart (d_ls t) + ls_lookahead (d_ls t) = 0 ->
  ls_strstart (d_ls t) = ls_blockstart (d_ls t) /\ ls_matchavail (d_ls t) = 0.
Proof. intros t (M & B & S) L E. lia. Qed.

Lemma bs_fresh : forall t, lf_fresh t -> d_lastflush t = -2 ->
  ls_strstart (d_ls t) = ls_blockstart (d_ls t) /\ ls_matchavail (d_ls t) = 0.
Proof. intros t F E. destruct (F E) as (_ & A & B). split; assumption. Qed.

Lemma bs_init : forall g w, bs_inv (deflate_reset g w).
Proof.
  intros g w. split; [|split].
  - intros _. split; [left; reflexivity|]. split; [cbn; lia | left; reflexivity].
  - intros _. reflexivity.
  - intros _. reflexivity.
Qed.

(* ========================================================================== *)
(** ** 1. Frames                                                                *)
(* ========================================================================== *)

Lemma sn_trfb : forall buf sl last lv st dt ts, ts_symnext (snd (tr_flush_block buf sl last lv st dt ts)) = 0.
Proof. intros. unfold tr_flush_block. destruct (Z.ltb 0 lv); destruct (Z.eqb last 0); reflexivity. Qed.

Lemma sn_fp : forall s, ts_symnext (d_ts (flush_pending s)) = ts_symnext (d_ts s).
Proof. intros s. unfold flush_pending. cbv zeta. destruct (Z.eqb _ 0); reflexivity. Qed.

Lemma sn_fbo : forall last s, ts_symnext (d_ts (flush_block_only last s)) = 0.
Proof. intros last s. unfold flush_block_only. cbv zeta. rewrite sn_fp. cbn [d_ts setD_ls setD_ts]. apply sn_trfb. Qed.

Lemma bs_fb : forall last s o s', flush_block last s = (o, s') ->
  d_ls s' = setL_blockstart (ls_strstart (d_ls s)) (d_ls s) /\ ts_symnext (d_ts s') = 0 /\ d_cfg s' = d_cfg s
  /\ (forall b, o = Some b -> b <> BlockDone).
Proof.
  intros last s o s' E. unfold flush_block in E. cbv zeta in E.
  destruct (Z.eqb (zs_availout (d_strm (flush_block_only last s))) 0); injection E as Eo <-;
    (split; [apply ls_fbo | split; [apply sn_fbo | split; [apply cf_fbo|]]]);
    intros b X; subst o; try discriminate X; injection X as <-; destruct (Z.eqb last 0); discriminate.
Qed.

Lemma sn_align : forall ts, ts_symnext (tr_align ts) = ts_symnext ts.
Proof. reflexivity. Qed.
Lemma sn_stored_block : forall dat n last ts, ts_symnext (tr_stored_block dat n last ts) = ts_symnext ts.
Proof. reflexivity. Qed.

Lemma ss_is : forall g p l, ls_strstart (snd (insert_string g p l)) = ls_strstart l.
Proof. reflexivity. Qed.
Lemma bs_is : forall g p l, ls_blockstart (snd (insert_string g p l)) = ls_blockstart l.
Proof. reflexivity. Qed.
Lemma ma_is : forall g p l, ls_matchavail (snd (insert_string g p l)) = ls_matchavail l.
Proof. reflexivity. Qed.

Lemma bsm_ds_insert : forall k g mi l,
  ls_blockstart (ds_insert k g mi l) = ls_blockstart l /\ ls_matchavail (ds_insert k g mi l) = ls_matchavail l
  /\ ls_strstart l <= ls_strstart (ds_insert k g mi l).
Proof.
  induction k as [|k IH]; intros g mi l; cbn [ds_insert]; [split; [reflexivity|split; [reflexivity|lia]]|].
  cbv zeta.
  destruct (Z.leb _ mi);
    (destruct (Z.eqb _ 0);
     [ cbn; split; [reflexivity|split; [reflexivity|lia]]
     | match goal with |- context [ds_insert k g mi ?l'] => destruct (IH g mi l') as (A & B & C) end;
       rewrite A, B; cbn in C |- *; split; [reflexivity|split; [reflexivity|lia]] ]).
Qed.

Lemma bsm_df_insert : forall k g n l,
  ls_blockstart (df_insert k g n l) = ls_blockstart l /\ ls_matchavail (df_insert k g n l) = ls_matchavail l
  /\ ls_strstart l <= ls_strstart (df_insert k g n l).
Proof.
  induction k as [|k IH]; intros g n l; cbn [df_insert]; [split; [reflexivity|split; [reflexivity|lia]]|].
  cbv zeta.
  destruct (Z.eqb (n - 1) 0);
    [ cbn; split; [reflexivity|split; [reflexivity|lia]]
    | match goal with |- context [df_insert k g (n - 1) ?l'] => destruct (IH g (n - 1) l') as (A & B & C) end;
      rewrite A, B; cbn in C |- *; split; [reflexivity|split; [reflexivity|lia]] ].
Qed.

(** fill_window: a slide moves strstart and block_start together; nothing else touches them or matchavail. *)
Definition sbm (l l' : LSt) : Prop :=
  ls_strstart l' - ls_blockstart l' = ls_strstart l - ls_blockstart l /\ ls_matchavail l' = ls_matchavail l.

Lemma sbm_fw_insert : forall f g str l,
  ls_strstart (fw_insert f g str l) = ls_strstart l /\ ls_blockstart (fw_insert f g str l) = ls_blockstart l
  /\ ls_matchavail (fw_insert f g str l) = ls_matchavail l.
Proof.
  induction f as [|f IH]; intros g str l; cbn [fw_insert]; [split; [|split]; reflexivity|].
  destruct (Z.eqb (ls_insert l) 0); [split; [|split]; reflexivity|]. cbv zeta.
  destruct (Z.ltb _ MIN_MATCH); [split; [|split]; reflexivity|].
  match goal with |- context [fw_insert f g ?s ?l'] => destruct (IH g s l') as (A & B & C) end.
  rewrite A, B, C. split; [|split]; reflexivity.
Qed.

Lemma sbm_fw_seed : forall g l,
  ls_strstart (fw_seed g l) = ls_strstart l /\ ls_blockstart (fw_seed g l) = ls_blockstart l
  /\ ls_matchavail (fw_seed g l) = ls_matchavail l.
Proof.
  intros g l. unfold fw_seed. destruct (Z.leb _ _); [|split; [|split]; reflexivity]. cbv zeta.
  match goal with |- context [fw_insert ?k g ?s ?l'] => destruct (sbm_fw_insert k g s l') as (A & B & C) end.
  rewrite A, B, C. split; [|split]; reflexivity.
Qed.

Lemma sbm_fw_step : forall g w l st b l' st', fw_step g w l st = (b, l', st') -> sbm l l'.
Proof.
  intros g w l st b l' st' E. unfold fw_step in E. cbv zeta in E. unfold sbm.
  destruct (Z.leb (dg_w_size g + dg_max_dist g) (ls_strstart l));
    [destruct (Z.ltb _ (ls_insert _))|];
    (destruct (Z.eqb (zlen (zs_in st)) 0); injection E as _ <- _;
     [ unfold slide_hash; cbn; split; [lia|reflexivity]
     | match goal with |- context [fw_seed g ?l0] => destruct (sbm_fw_seed g l0) as (A & B & C) end;
       rewrite A, B, C; unfold slide_hash; cbn; split; [lia|reflexivity] ]).
Qed.

Lemma sbm_fw_loop : forall f g w l st, sbm l (fst (fw_loop f g w l st)).
Proof.
  induction f as [|f IH]; intros g w l st; cbn [fw_loop]; [split; reflexivity|].
  destruct (fw_step g w l st) as [[b l'] st'] eqn:E. pose proof (sbm_fw_step _ _ _ _ _ _ _ E) as [A B].
  destruct b; cbn [fst]; [split; assumption|].
  destruct (_ && _); cbn [fst]; [destruct (IH g w l' st') as [C D]; split; lia | split; assumption].
Qed.

Lemma sbm_fwh : forall l, sbm l (fw_highwater l).
Proof.
  intros l. unfold fw_highwater, sbm.
  destruct (Z.ltb _ (ls_windowsize l)); [cbv zeta; destruct (Z.ltb _ _); [|destruct (Z.ltb _ _)]|];
    split; reflexivity.
Qed.

Lemma bs_fill : forall b s, bs_core s -> bs_core (fill_if b s).
Proof.
  intros [] s H; [|exact H]. unfold fill_if, fill_window. cbn [d_ls d_ts setD_ls setD_strm fst].
  set (l1 := fst (fw_loop _ _ _ _ _)). pose proof (sbm_fw_loop (Z.to_nat (zlen (zs_in (d_strm s))) + 2)
    (d_cfg s) (d_wrap s) (d_ls s) (d_strm s)) as [A B]. fold l1 in A, B.
  destruct (sbm_fwh l1) as [C D]. destruct H as (M & Bl & S). unfold bs_core. cbn [d_ls d_ts setD_ls setD_strm].
  rewrite D, B. split; [exact M|]. split; [lia|]. destruct S as [S|S]; [left; exact S | right; lia].
Qed.

Lemma ma_fill : forall b s, ls_matchavail (d_ls (fill_if b s)) = ls_matchavail (d_ls s).
Proof.
  intros [] s; [|reflexivity]. unfold fill_if, fill_window. cbn [d_ls setD_ls setD_strm fst].
  destruct (sbm_fwh (fst (fw_loop (Z.to_nat (zlen (zs_in (d_strm s))) + 2) (d_cfg s) (d_wrap s) (d_ls s)
    (d_strm s)))) as [_ D]. rewrite D. apply sbm_fw_loop.
Qed.

(* ========================================================================== *)
(** ** 2. The lz bodies keep bs_core; an early return of BlockDone has no symbol *)
(* ========================================================================== *)

(** The lz loops never return BlockDone early: FLUSH_BLOCK's early returns are NeedMore / FinishStarted. *)
Definition ret_ok (r : DsStep) : Prop :=
  match r with DsRet bs s => bs <> BlockDone | _ => True end.

Ltac bs_split :=
  repeat match goal with
  | |- context [if ?c then _ else _] => let Ec := fresh "Ec" in destruct c eqn:Ec
  | |- context [match flush_block ?a ?b with _ => _ end] =>
      let o := fresh "o" in let s4 := fresh "s4" in let E := fresh "E" in
      let El := fresh "El" in let Es := fresh "Es" in let Ecf := fresh "Ecf" in let Eo := fresh "Eo" in
      destruct (flush_block a b) as [o s4] eqn:E; destruct (bs_fb _ _ _ _ E) as (El & Es & Ecf & Eo); clear E;
      destruct o; [specialize (Eo _ eq_refl)|]
  end.

Ltac bs_red :=
  cbn [rp_st fst snd d_cfg d_ts d_ls setD_ls setD_ts setD_strm setD_status setD_cfg setD_wrap setD_lastflush
       ls_strstart ls_blockstart ls_matchavail ls_lookahead ls_prevlen ls_matchlen
       setL_window setL_prev setL_head setL_insh setL_blockstart setL_matchlen setL_prevmatch
       setL_matchavail setL_strstart setL_matchstart setL_lookahead setL_prevlen setL_insert setL_highwater
       setL_windowsize ret_ok] in *.

(** Rewrites in the GOAL only (r2): rewriting into every branch hypothesis made the proof terms, and the kernel's
    check of them, explode on the rle / fast bodies.  The one hypothesis family that needs a frame is the
    matchavail test, rewritten where it occurs ([bs_rw_ma]). *)
Ltac bs_rw :=
  rewrite ?ls_fbo, ?ls_fp, ?sn_fbo, ?sn_fp, ?ss_is, ?bs_is, ?ma_is;
  cbn [rp_st fst snd d_cfg d_ts d_ls setD_ls setD_ts setD_strm setD_status setD_cfg setD_wrap setD_lastflush
       ls_strstart ls_blockstart ls_matchavail ls_lookahead ls_prevlen ls_matchlen
       setL_window setL_prev setL_head setL_insh setL_blockstart setL_matchlen setL_prevmatch
       setL_matchavail setL_strstart setL_matchstart setL_lookahead setL_prevlen setL_insert setL_highwater
       setL_windowsize ret_ok].

Ltac bs_rw_ma :=
  repeat match goal with
  | H : context [ls_matchavail (snd (insert_string ?g ?p ?l))] |- _ => rewrite (ma_is g p l) in H
  end.

(** The branch tests bs_core needs: order tests, matchavail tests and conjunctions of them.  Other equality tests
    are left as booleans: turned into [<>], they made lia split exponentially. *)
Ltac bs_bool :=
  repeat match goal with
  | H : (_ && _) = true |- _ => apply andb_true_iff in H; destruct H
  | H : (_ || _) = false |- _ => apply orb_false_iff in H; destruct H
  | H : negb _ = true |- _ => apply negb_true_iff in H
  | H : negb _ = false |- _ => apply negb_false_iff in H
  | H : (_ <=? _) = true |- _ => apply Z.leb_le in H
  | H : (_ <=? _) = false |- _ => apply Z.leb_gt in H
  | H : (_ <? _) = true |- _ => apply Z.ltb_lt in H
  | H : (_ <? _) = false |- _ => apply Z.ltb_ge in H
  | H : (ls_matchavail _ =? _) = false |- _ => apply Z.eqb_neq in H
  | H : (_ =? _) = true |- _ => apply Z.eqb_eq in H
  end.

(** r3: after [cbv zeta], NAME the heavy subterms the lets had shared ([set]: a let in the proof term, so the
    kernel checks each once).  Without this the kernel's check of bs_ds_body alone ran past 9 minutes (the tactics
    take 19 s): the zeta-expanded body copies the hash insert, the match search and the tallies into every branch.
    Each name comes with the frame facts the leaves read. *)
Ltac bs_gen :=
  repeat match goal with
  | |- context [insert_string ?g ?p ?l] =>
      let x := fresh "ph" in let F := fresh "Fph" in
      pose proof (conj (ss_is g p l) (conj (bs_is g p l) (ma_is g p l))) as F;
      set (x := insert_string g p l) in *
  | |- context [longest_match ?g ?l ?c] => let x := fresh "lmr" in set (x := longest_match g l c) in *
  | |- context [tr_tally_lit ?c ?se ?ts] => let x := fresh "ttl" in set (x := tr_tally_lit c se ts) in *
  | |- context [tr_tally_dist ?d ?n ?se ?ts] => let x := fresh "ttd" in set (x := tr_tally_dist d n se ts) in *
  | |- context [ds_insert ?k ?g ?mi ?l] =>
      let x := fresh "di" in let F := fresh "Fdi" in
      pose proof (bsm_ds_insert k g mi l) as F; set (x := ds_insert k g mi l) in *
  | |- context [df_insert ?k ?g ?n ?l] =>
      let x := fresh "fi" in let F := fresh "Ffi" in
      pose proof (bsm_df_insert k g n l) as F; set (x := df_insert k g n l) in *
  end.

Ltac bs_leaf :=
  unfold bs_core; bs_red;
  repeat match goal with H : d_ls ?x = _ |- context [d_ls ?x] => rewrite H end;
  repeat match goal with H : ts_symnext (d_ts ?x) = 0 |- context [ts_symnext (d_ts ?x)] => rewrite H end;
  rewrite ?ls_fbo, ?ls_fp, ?sn_fbo, ?sn_fp; bs_red; rewrite ?ls_fbo, ?ls_fp, ?sn_fbo, ?sn_fp; bs_red;
  bs_bool; unfold MIN_MATCH, MAX_MATCH in *;
  repeat split; try exact I; try assumption; try (intros; discriminate); try (intros; lia); try lia.

Lemma bs_ds_body : forall flush s, bs_core s -> bs_core (rp_st (ds_body flush s)) /\ ret_ok (ds_body flush s).
Proof.
  intros flush s (HM & HB & HS). unfold ds_body. cbv zeta.
  (* the final match state gets a name; the leaves read three of its fields only *)
  match goal with |- context [setD_ls ?L s] =>
    assert (F : ls_strstart L = ls_strstart (d_ls s) /\ ls_blockstart L = ls_blockstart (d_ls s)
                /\ ls_matchavail L = ls_matchavail (d_ls s))
      by (repeat match goal with |- context [if ?c then _ else _] => destruct c end; repeat split)
  end.
  revert F. match goal with |- context [setD_ls ?L s] => generalize L end. intros l2 (Fs & Fb & Fm).
  bs_gen. bs_split; split; bs_leaf.
Qed.

(** The three other lz bodies also never write matchavail. *)
Lemma bs_df_body : forall flush s, bs_core s -> ls_matchavail (d_ls s) = 0 ->
  bs_core (rp_st (df_body flush s)) /\ ret_ok (df_body flush s)
  /\ ls_matchavail (d_ls (rp_st (df_body flush s))) = ls_matchavail (d_ls s).
Proof. intros flush s (HM & HB & HS) HM0. unfold df_body. cbv zeta. bs_gen. bs_split; (split; [|split]); bs_leaf. Qed.

Lemma bs_dr_body : forall flush s, bs_core s -> ls_matchavail (d_ls s) = 0 ->
  bs_core (rp_st (dr_body flush s)) /\ ret_ok (dr_body flush s)
  /\ ls_matchavail (d_ls (rp_st (dr_body flush s))) = ls_matchavail (d_ls s).
Proof. intros flush s (HM & HB & HS) HM0. unfold dr_body. cbv zeta. bs_gen. bs_split; (split; [|split]); bs_leaf. Qed.

Lemma bs_dh_body : forall flush s, bs_core s -> ls_matchavail (d_ls s) = 0 ->
  bs_core (rp_st (dh_body flush s)) /\ ret_ok (dh_body flush s)
  /\ ls_matchavail (d_ls (rp_st (dh_body flush s))) = ls_matchavail (d_ls s).
Proof. intros flush s (HM & HB & HS) HM0. unfold dh_body. cbv zeta. bs_gen. bs_split; (split; [|split]); bs_leaf. Qed.

(** Steps: the fill keeps bs_core and matchavail. *)
Lemma bs_ds_step : forall flush s, bs_core s -> bs_core (rp_st (ds_step flush s)) /\ ret_ok (ds_step flush s).
Proof.
  intros flush s H. unfold ds_step, ds_fill.
  destruct (_ && _ && _); [split; [exact (bs_fill _ _ H) | intros X; discriminate X]|].
  destruct (_ && _); [split; [exact (bs_fill _ _ H) | exact I]|].
  exact (bs_ds_body flush _ (bs_fill _ _ H)).
Qed.

Lemma bs_df_step : forall flush s, bs_core s -> ls_matchavail (d_ls s) = 0 ->
  bs_core (rp_st (df_step flush s)) /\ ret_ok (df_step flush s)
  /\ ls_matchavail (d_ls (rp_st (df_step flush s))) = ls_matchavail (d_ls s).
Proof.
  intros flush s H M. unfold df_step, ds_fill.
  destruct (_ && _ && _); [split; [exact (bs_fill _ _ H) | split; [intros X; discriminate X | apply ma_fill]]|].
  destruct (_ && _); [split; [exact (bs_fill _ _ H) | split; [exact I | apply ma_fill]]|].
  destruct (bs_df_body flush (fill_if (ds_need s) s) (bs_fill (ds_need s) s H) ltac:(rewrite ma_fill; exact M)) as (A & B & C). rewrite ma_fill in C.
  split; [exact A|]. split; [exact B | exact C].
Qed.

Lemma bs_dr_step : forall flush s, bs_core s -> ls_matchavail (d_ls s) = 0 ->
  bs_core (rp_st (dr_step flush s)) /\ ret_ok (dr_step flush s)
  /\ ls_matchavail (d_ls (rp_st (dr_step flush s))) = ls_matchavail (d_ls s).
Proof.
  intros flush s H M. unfold dr_step, dr_fill.
  destruct (_ && _ && _); [split; [exact (bs_fill _ _ H) | split; [intros X; discriminate X | apply ma_fill]]|].
  destruct (_ && _); [split; [exact (bs_fill _ _ H) | split; [exact I | apply ma_fill]]|].
  destruct (bs_dr_body flush (fill_if (dr_need s) s) (bs_fill (dr_need s) s H) ltac:(rewrite ma_fill; exact M)) as (A & B & C). rewrite ma_fill in C.
  split; [exact A|]. split; [exact B | exact C].
Qed.

Lemma bs_dh_step : forall flush s, bs_core s -> ls_matchavail (d_ls s) = 0 ->
  bs_core (rp_st (dh_step flush s)) /\ ret_ok (dh_step flush s)
  /\ ls_matchavail (d_ls (rp_st (dh_step flush s))) = ls_matchavail (d_ls s).
Proof.
  intros flush s H M. unfold dh_step, dh_fill.
  destruct (_ && _).
  - destruct (Z.eqb flush Z_NO_FLUSH).
    + split; [exact (bs_fill _ _ H) | split; [intros X; discriminate X | apply ma_fill]].
    + split; [exact (bs_fill _ _ H) | split; [exact I | apply ma_fill]].
  - destruct (bs_dh_body flush (fill_if (dh_need s) s) (bs_fill (dh_need s) s H) ltac:(rewrite ma_fill; exact M)) as (A & B & C). rewrite ma_fill in C.
    split; [exact A|]. split; [exact B | exact C].
Qed.

(** Loops: bs_core, never an early BlockDone, and (outside deflate_slow) matchavail kept. *)
Lemma bs_ds_loop : forall fuel flush s, bs_core s ->
  bs_core (snd (ds_loop fuel flush s)) /\ fst (ds_loop fuel flush s) <> Some BlockDone.
Proof.
  induction fuel as [|f IH]; intros flush s H; cbn [ds_loop]; [split; [exact H | intros X; discriminate X]|].
  destruct (bs_ds_step flush s H) as [H1 R1].
  destruct (ds_step flush s) as [s'|bs s'|s']; cbn [rp_st ret_ok fst snd] in H1, R1 |- *.
  - exact (IH flush s' H1).
  - split; [exact H1 | intros X; injection X as X; exact (R1 X)].
  - split; [exact H1 | intros X; discriminate X].
Qed.

Lemma bs_df_loop : forall fuel flush s, bs_core s -> ls_matchavail (d_ls s) = 0 ->
  bs_core (snd (df_loop fuel flush s)) /\ fst (df_loop fuel flush s) <> Some BlockDone
  /\ ls_matchavail (d_ls (snd (df_loop fuel flush s))) = ls_matchavail (d_ls s).
Proof.
  induction fuel as [|f IH]; intros flush s H M; cbn [df_loop]; [split; [exact H | split; [intros X; discriminate X | reflexivity]]|].
  destruct (bs_df_step flush s H M) as (H1 & R1 & M1).
  destruct (df_step flush s) as [s'|bs s'|s']; cbn [rp_st ret_ok fst snd] in H1, R1, M1 |- *.
  - destruct (IH flush s' H1 ltac:(rewrite M1; exact M)) as (A & B & C). split; [exact A|]. split; [exact B|]. rewrite C. exact M1.
  - split; [exact H1|]. split; [intros X; injection X as X; exact (R1 X) | exact M1].
  - split; [exact H1|]. split; [intros X; discriminate X | exact M1].
Qed.

Lemma bs_dr_loop : forall fuel flush s, bs_core s -> ls_matchavail (d_ls s) = 0 ->
  bs_core (snd (dr_loop fuel flush s)) /\ fst (dr_loop fuel flush s) <> Some BlockDone
  /\ ls_matchavail (d_ls (snd (dr_loop fuel flush s))) = ls_matchavail (d_ls s).
Proof.
  induction fuel as [|f IH]; intros flush s H M; cbn [dr_loop]; [split; [exact H | split; [intros X; discriminate X | reflexivity]]|].
  destruct (bs_dr_step flush s H M) as (H1 & R1 & M1).
  destruct (dr_step flush s) as [s'|bs s'|s']; cbn [rp_st ret_ok fst snd] in H1, R1, M1 |- *.
  - destruct (IH flush s' H1 ltac:(rewrite M1; exact M)) as (A & B & C). split; [exact A|]. split; [exact B|]. rewrite C. exact M1.
  - split; [exact H1|]. split; [intros X; injection X as X; exact (R1 X) | exact M1].
  - split; [exact H1|]. split; [intros X; discriminate X | exact M1].
Qed.

Lemma bs_dh_loop : forall fuel flush s, bs_core s -> ls_matchavail (d_ls s) = 0 ->
  bs_core (snd (dh_loop fuel flush s)) /\ fst (dh_loop fuel flush s) <> Some BlockDone
  /\ ls_matchavail (d_ls (snd (dh_loop fuel flush s))) = ls_matchavail (d_ls s).
Proof.
  induction fuel as [|f IH]; intros flush s H M; cbn [dh_loop]; [split; [exact H | split; [intros X; discriminate X | reflexivity]]|].
  destruct (bs_dh_step flush s H M) as (H1 & R1 & M1).
  destruct (dh_step flush s) as [s'|bs s'|s']; cbn [rp_st ret_ok fst snd] in H1, R1, M1 |- *.
  - destruct (IH flush s' H1 ltac:(rewrite M1; exact M)) as (A & B & C). split; [exact A|]. split; [exact B|]. rewrite C. exact M1.
  - split; [exact H1|]. split; [intros X; injection X as X; exact (R1 X) | exact M1].
  - split; [exact H1|]. split; [intros X; discriminate X | exact M1].
Qed.

(** The tail: no symbol left, and no pending literal (deflate_slow emits it; the others have none). *)
Lemma bs_ds_tail : forall flush e si s, bs_core s -> (e = false -> ls_matchavail (d_ls s) = 0) ->
  bs_core (snd (ds_tail flush e si s)) /\ ts_symnext (d_ts (snd (ds_tail flush e si s))) = 0
  /\ ls_matchavail (d_ls (snd (ds_tail flush e si s))) = 0.
Proof.
  intros flush e si s (HM & HB & HS) He. destruct e; [clear He | specialize (He eq_refl)];
    unfold ds_tail; cbv zeta; bs_gen; bs_split; (split; [|split]); bs_leaf.
Qed.

