(*              GZH_BLIND chunk 3 (generated; see DeflateGzSw0) *)
(*              speed edition (          ) of      's           the nine slow bodies (deflate_fast_body, deflate_tail,
   deflate_huff_body, deflate_rle_body, deflate_slow_body, deflate_stored_body, deflate_stored_used, deflate_blocks,
   str_loop) are proved by stages. Each stretch of the model text is a Local Definition; a split lemma
   (cbv delta, then reflexivity) puts the body in stage form; each stage lemma is proved by hand (field rewrites,
   generalize, the small local rewrite base gz3). Every statement and every other proof is unchanged. *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees TreesTab DeflateLz DeflateBlk Deflate DeflateGz AdlerModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflateGzSw0 DeflateGzSw1 DeflateGzSw2.
Local Open Scope Z_scope.

(* the stage chains' rewrites: only the base lemmas they need (the whole gzsw base cost 2 s per chain) *)
#[local] Hint Rewrite gzsw_ds_lookahead gzsw_ds_prev_length gzsw_ds_match_length gzsw_ds_match_start gzsw_ds_strstart
  gzsw_ds_strm gzsw_ds_window gzsw_ds_ins_h gzsw_ds_w_size gzsw_ds_insert gzsw_ds_block_start gzsw_ds_pending
  gzsw_ds_pending_buf gzsw_ds_matches gzsw_set_lookahead gzsw_set_prev_length gzsw_set_prev_match gzsw_set_match_length
  gzsw_set_match_available gzsw_set_strstart gzsw_set_ins_h gzsw_set_window gzsw_set_matches gzsw_set_insert
  gzsw_set_block_start gzsw_set_strm gzsw_set_pending_buf gzsw_update_hash gzsw_deflate_fast_insert
  gzsw_flush_block_only gzsw_flush_pending : gz3.

(* ===================================================================== *)
(** ** deflate_fast_body (DeflateBlk.v), in stages; ff1 / ff2 / ff4l / ff5 also serve the other bodies *)
(* ===================================================================== *)

(* the lookahead *)
Local Definition gzsw3_ff1 (s : deflate_state) (flush : Z) : deflate_state * option loop_out :=
  if Z.ltb (ds_lookahead s) MIN_LOOKAHEAD then
    let s := fill_window s in
    if Z.ltb (ds_lookahead s) MIN_LOOKAHEAD && Z.eqb flush Z_NO_FLUSH then (s, Some (LRet need_more))
    else if Z.eqb (ds_lookahead s) 0 then (s, Some LBreak)
    else (s, None)
  else (s, None).
(* the hash insert *)
Local Definition gzsw3_ff2 (s : deflate_state) : deflate_state * Z :=
  if Z.leb MIN_MATCH (ds_lookahead s) then insert_string s (ds_strstart s) else (s, NIL).
(* the match *)
Local Definition gzsw3_ff3 (s : deflate_state) (hash_head : Z) : deflate_state :=
  if negb (Z.eqb hash_head NIL)
     && Z.leb (wrap32 (ds_strstart s - hash_head)) (ds_w_size s - MIN_LOOKAHEAD)
  then let '(s, ml) := longest_match s hash_head in set_match_length s ml
  else s.
(* a short match inserted *)
Local Definition gzsw3_ff4mt (s : deflate_state) : deflate_state :=
          let s := set_match_length s (ds_match_length s - 1) in
          let s := deflate_fast_insert (Z.to_nat (ds_match_length s)) s in
          set_strstart s (ds_strstart s + 1).
(* a long match skipped *)
Local Definition gzsw3_ff4me (s : deflate_state) : deflate_state :=
          let s := set_strstart s (ds_strstart s + ds_match_length s) in
          let s := set_match_length s 0 in
          let s := set_ins_h s (arr_get (ds_window s) (ds_strstart s)) in
          set_ins_h s (update_hash s (ds_ins_h s) (arr_get (ds_window s) (ds_strstart s + 1))).
(* a match's tally *)
Local Definition gzsw3_ff4m (s : deflate_state) : deflate_state * bool :=
      let '(s, bflush) := tr_tally_dist s (wrap32 (ds_strstart s - ds_match_start s))
                                          (ds_match_length s - MIN_MATCH) in
      let s := set_lookahead s (ds_lookahead s - ds_match_length s) in
      let s :=
        if Z.leb (ds_match_length s) (ds_max_lazy_match s)
           && Z.leb MIN_MATCH (ds_lookahead s)
        then gzsw3_ff4mt s
        else gzsw3_ff4me s
      in (s, bflush).
(* a literal's tally *)
Local Definition gzsw3_ff4l (s : deflate_state) : deflate_state * bool :=
      let '(s, bflush) := tr_tally_lit s (arr_get (ds_window s) (ds_strstart s)) in
      let s := set_lookahead s (ds_lookahead s - 1) in
      let s := set_strstart s (ds_strstart s + 1) in
      (s, bflush).
Local Definition gzsw3_ff4 (s : deflate_state) : deflate_state * bool :=
  if Z.leb MIN_MATCH (ds_match_length s) then gzsw3_ff4m s else gzsw3_ff4l s.
(* the flush *)
Local Definition gzsw3_ff5 (s : deflate_state) (bflush : bool) : deflate_state * loop_out :=
  if bflush then
    let '(s, r) := flush_block s 0 in
    match r with Some bs => (s, LRet bs) | None => (s, LCont) end
  else (s, LCont).

Lemma gzsw3_ff_split : forall s flush,
  deflate_fast_body s flush
  = let '(s, early) := gzsw3_ff1 s flush in
    match early with
    | Some o => (s, o)
    | None =>
      let '(s, hash_head) := gzsw3_ff2 s in
      let s := gzsw3_ff3 s hash_head in
      let '(s, bflush) := gzsw3_ff4 s in
      gzsw3_ff5 s bflush
    end.
Proof.
  intros. cbv beta delta [deflate_fast_body gzsw3_ff1 gzsw3_ff2 gzsw3_ff3 gzsw3_ff4 gzsw3_ff4m gzsw3_ff4mt gzsw3_ff4me
                          gzsw3_ff4l gzsw3_ff5].
  reflexivity.
Qed.

Lemma gzsw3_ff1_gz : forall s flush g, gzsw3_ff1 (set_gzhead s g) flush = gzP g (gzsw3_ff1 s flush).
Proof.
  intros. cbv beta delta [gzsw3_ff1]. rewrite gzsw_ds_lookahead.
  destruct (Z.ltb (ds_lookahead s) MIN_LOOKAHEAD); [|reflexivity].
  cbv zeta. rewrite gzsw_fill_window, gzsw_ds_lookahead.
  destruct (Z.ltb (ds_lookahead (fill_window s)) MIN_LOOKAHEAD && Z.eqb flush Z_NO_FLUSH);
    [rewrite gzsw_gzP_pair; reflexivity|].
  destruct (Z.eqb (ds_lookahead (fill_window s)) 0); rewrite gzsw_gzP_pair; reflexivity.
Qed.
Lemma gzsw3_ff2_gz : forall s g, gzsw3_ff2 (set_gzhead s g) = gzP g (gzsw3_ff2 s).
Proof.
  intros. cbv beta delta [gzsw3_ff2]. rewrite gzsw_ds_lookahead.
  destruct (Z.leb MIN_MATCH (ds_lookahead s)); [rewrite gzsw_ds_strstart; apply gzsw_insert_string|reflexivity].
Qed.
Lemma gzsw3_ff3_gz : forall s h g, gzsw3_ff3 (set_gzhead s g) h = set_gzhead (gzsw3_ff3 s h) g.
Proof.
  intros. cbv beta delta [gzsw3_ff3]. rewrite gzsw_ds_strstart, gzsw_ds_w_size.
  destruct (_ && _); [|reflexivity].
  rewrite gzsw_longest_match. destruct (longest_match s h) as [s1 ml].
  cbv beta iota delta [gzP]; cbn [fst snd]. apply gzsw_set_match_length.
Qed.
Lemma gzsw3_ff4mt_gz : forall s g, gzsw3_ff4mt (set_gzhead s g) = set_gzhead (gzsw3_ff4mt s) g.
Proof. intros. cbv beta delta [gzsw3_ff4mt]. cbv zeta. autorewrite with gz3. reflexivity. Qed.
Lemma gzsw3_ff4me_gz : forall s g, gzsw3_ff4me (set_gzhead s g) = set_gzhead (gzsw3_ff4me s) g.
Proof. intros. cbv beta delta [gzsw3_ff4me]. cbv zeta. autorewrite with gz3. reflexivity. Qed.
Lemma gzsw3_ff4m_gz : forall s g, gzsw3_ff4m (set_gzhead s g) = gzP g (gzsw3_ff4m s).
Proof.
  intros. cbv beta delta [gzsw3_ff4m].
  rewrite gzsw_ds_strstart, gzsw_ds_match_start, gzsw_ds_match_length, gzsw_tr_tally_dist.
  destruct (tr_tally_dist s (wrap32 (ds_strstart s - ds_match_start s)) (ds_match_length s - MIN_MATCH)) as [s1 b].
  cbv beta iota zeta delta [gzP]; cbn [fst snd].
  rewrite gzsw_ds_lookahead, gzsw_ds_match_length, gzsw_set_lookahead.
  generalize (set_lookahead s1 (ds_lookahead s1 - ds_match_length s1)); intro s2.
  rewrite gzsw_ds_match_length, gzsw_ds_max_lazy_match, gzsw_ds_lookahead.
  destruct (_ && _); [rewrite gzsw3_ff4mt_gz| rewrite gzsw3_ff4me_gz]; reflexivity.
Qed.
Lemma gzsw3_ff4l_gz : forall s g, gzsw3_ff4l (set_gzhead s g) = gzP g (gzsw3_ff4l s).
Proof.
  intros. cbv beta delta [gzsw3_ff4l]. rewrite gzsw_ds_window, gzsw_ds_strstart, gzsw_tr_tally_lit.
  destruct (tr_tally_lit s (arr_get (ds_window s) (ds_strstart s))) as [s1 b].
  cbv beta iota zeta delta [gzP]; cbn [fst snd]. autorewrite with gz3. reflexivity.
Qed.
Lemma gzsw3_ff4_gz : forall s g, gzsw3_ff4 (set_gzhead s g) = gzP g (gzsw3_ff4 s).
Proof.
  intros. cbv beta delta [gzsw3_ff4]. rewrite gzsw_ds_match_length.
  destruct (MIN_MATCH <=? ds_match_length s); [apply gzsw3_ff4m_gz| apply gzsw3_ff4l_gz].
Qed.
Lemma gzsw3_ff5_gz : forall s b g, gzsw3_ff5 (set_gzhead s g) b = gzP g (gzsw3_ff5 s b).
Proof.
  intros. cbv beta delta [gzsw3_ff5]. destruct b; [|reflexivity].
  rewrite gzsw_flush_block. destruct (flush_block s 0) as [s1 [bs|]]; reflexivity.
Qed.

Lemma gzsw_deflate_fast_body : forall (s : deflate_state) (flush : Z) (g : Z),
  deflate_fast_body (set_gzhead s g) flush = gzP g (deflate_fast_body s flush).
Proof.
  intros. rewrite !gzsw3_ff_split, gzsw3_ff1_gz.
  destruct (gzsw3_ff1 s flush) as [s1 [o|]]; cbv beta iota delta [gzP]; cbn [fst snd]; [reflexivity|].
  rewrite gzsw3_ff2_gz. destruct (gzsw3_ff2 s1) as [s2 h]. cbv beta iota delta [gzP]; cbn [fst snd].
  rewrite gzsw3_ff3_gz, gzsw3_ff4_gz. destruct (gzsw3_ff4 (gzsw3_ff3 s2 h)) as [s4 b].
  cbv beta iota delta [gzP]; cbn [fst snd]. apply gzsw3_ff5_gz.
Qed.
#[export] Hint Rewrite gzsw_deflate_fast_body : gzsw.
Lemma gzsw_deflate_fast_loop : forall (fuel : nat) (s : deflate_state) (flush : Z) (g : Z),
  deflate_fast_loop fuel (set_gzhead s g) flush = gzP g (deflate_fast_loop fuel s flush).
Proof.
  intros fuel; induction fuel as [|fuel IH]; intros s flush g; [reflexivity|].
  cbv beta iota delta [deflate_fast_loop]; fold deflate_fast_loop.
  rewrite gzsw_deflate_fast_body. destruct (deflate_fast_body s flush) as [s1 o].
  rewrite gzsw_gzP_pair. cbv beta iota. destruct o; cbv beta iota; [apply IH| |]; rewrite gzsw_gzP_pair; reflexivity.
Qed.
#[export] Hint Rewrite gzsw_deflate_fast_loop : gzsw.
Lemma gzsw_deflate_tail : forall (s : deflate_state) (flush : Z) (g : Z),
  deflate_tail (set_gzhead s g) flush = gzP g (deflate_tail s flush).
Proof.
  intros. cbv beta delta [deflate_tail]. destruct (Z.eqb flush Z_FINISH).
  - rewrite gzsw_flush_block. destruct (flush_block s 1) as [s1 [bs|]]; rewrite gzsw_gzP_pair; cbv beta iota.
    + rewrite gzsw_ds_pending, gzsw_ds_wrap, gzsw_ifp. reflexivity.
    + rewrite gzsw_gzP_pair. reflexivity.
  - rewrite gzsw_ds_sym_next. destruct (negb (Z.eqb (ds_sym_next s) 0)).
    + rewrite gzsw_flush_block. destruct (flush_block s 0) as [s1 [bs|]]; rewrite gzsw_gzP_pair; cbv beta iota;
        rewrite gzsw_gzP_pair; reflexivity.
    + cbv beta iota. rewrite gzsw_gzP_pair. reflexivity.
Qed.
#[export] Hint Rewrite gzsw_deflate_tail : gzsw.
Lemma gzsw_lz_fuel : forall (s : deflate_state) (g : Z),
  lz_fuel (set_gzhead s g) = (lz_fuel s).
Proof. intros; cbv beta iota delta [lz_fuel]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_lz_fuel : gzsw.
Lemma gzsw_deflate_fast : forall (s : deflate_state) (flush : Z) (g : Z),
  deflate_fast (set_gzhead s g) flush = gzP g (deflate_fast s flush).
Proof.
  intros. cbv beta delta [deflate_fast]. rewrite gzsw_lz_fuel, gzsw_deflate_fast_loop.
  destruct (deflate_fast_loop (lz_fuel s) s flush) as [s1 [bs|]]; rewrite gzsw_gzP_pair; cbv beta iota zeta;
    [rewrite gzsw_gzP_pair; reflexivity|].
  rewrite gzsw_ds_strstart, gzsw_set_insert, gzsw_deflate_tail. reflexivity.
Qed.
#[export] Hint Rewrite gzsw_deflate_fast : gzsw.

(* ===================================================================== *)
(** ** deflate_huff_body, in stages *)
(* ===================================================================== *)

Local Definition gzsw3_hb1 (s : deflate_state) (flush : Z) : deflate_state * option loop_out :=
    if Z.eqb (ds_lookahead s) 0 then
      let s := fill_window s in
      if Z.eqb (ds_lookahead s) 0 then
        if Z.eqb flush Z_NO_FLUSH then (s, Some (LRet need_more)) else (s, Some LBreak)
      else (s, None)
    else (s, None).
Local Definition gzsw3_hb3 (s : deflate_state) (bflush : bool) : deflate_state * loop_out :=
  let s := set_lookahead s (ds_lookahead s - 1) in
  let s := set_strstart s (ds_strstart s + 1) in
  gzsw3_ff5 s bflush.
Local Definition gzsw3_hb2 (s : deflate_state) : deflate_state * loop_out :=
  let s := set_match_length s 0 in
  let '(s, bflush) := tr_tally_lit s (arr_get (ds_window s) (ds_strstart s)) in
  gzsw3_hb3 s bflush.

Lemma gzsw3_hb_split : forall s flush,
  deflate_huff_body s flush
  = let '(s, early) := gzsw3_hb1 s flush in
    match early with
    | Some o => (s, o)
    | None => gzsw3_hb2 s
    end.
Proof. intros. cbv beta delta [deflate_huff_body gzsw3_hb1 gzsw3_hb2 gzsw3_hb3 gzsw3_ff5]. reflexivity. Qed.

Lemma gzsw3_hb1_gz : forall s flush g, gzsw3_hb1 (set_gzhead s g) flush = gzP g (gzsw3_hb1 s flush).
Proof.
  intros. cbv beta delta [gzsw3_hb1]. rewrite gzsw_ds_lookahead.
  destruct (Z.eqb (ds_lookahead s) 0); [|reflexivity].
  cbv zeta. rewrite gzsw_fill_window, gzsw_ds_lookahead.
  destruct (Z.eqb (ds_lookahead (fill_window s)) 0); [destruct (Z.eqb flush Z_NO_FLUSH)|];
    rewrite gzsw_gzP_pair; reflexivity.
Qed.
Lemma gzsw3_hb3_gz : forall s b g, gzsw3_hb3 (set_gzhead s g) b = gzP g (gzsw3_hb3 s b).
Proof. intros. cbv beta delta [gzsw3_hb3]. cbv zeta. autorewrite with gz3. apply gzsw3_ff5_gz. Qed.
Lemma gzsw3_hb2_gz : forall s g, gzsw3_hb2 (set_gzhead s g) = gzP g (gzsw3_hb2 s).
Proof.
  intros. cbv beta delta [gzsw3_hb2]. rewrite gzsw_set_match_length.
  generalize (set_match_length s 0); intro s1. cbv zeta.
  rewrite gzsw_ds_window, gzsw_ds_strstart, gzsw_tr_tally_lit.
  destruct (tr_tally_lit s1 (arr_get (ds_window s1) (ds_strstart s1))) as [s2 b].
  cbv beta iota delta [gzP]; cbn [fst snd]. apply gzsw3_hb3_gz.
Qed.

Lemma gzsw_deflate_huff_body : forall (s : deflate_state) (flush : Z) (g : Z),
  deflate_huff_body (set_gzhead s g) flush = gzP g (deflate_huff_body s flush).
Proof.
  intros. rewrite !gzsw3_hb_split, gzsw3_hb1_gz.
  destruct (gzsw3_hb1 s flush) as [s1 [o|]]; cbv beta iota delta [gzP]; cbn [fst snd]; [reflexivity|].
  apply gzsw3_hb2_gz.
Qed.
#[export] Hint Rewrite gzsw_deflate_huff_body : gzsw.
Lemma gzsw_deflate_huff_loop : forall (fuel : nat) (s : deflate_state) (flush : Z) (g : Z),
  deflate_huff_loop fuel (set_gzhead s g) flush = gzP g (deflate_huff_loop fuel s flush).
Proof.
  intros fuel; induction fuel as [|fuel IH]; intros s flush g; [reflexivity|].
  cbv beta iota delta [deflate_huff_loop]; fold deflate_huff_loop.
  rewrite gzsw_deflate_huff_body. destruct (deflate_huff_body s flush) as [s1 o].
  rewrite gzsw_gzP_pair. cbv beta iota. destruct o; cbv beta iota; [apply IH| |]; rewrite gzsw_gzP_pair; reflexivity.
Qed.
#[export] Hint Rewrite gzsw_deflate_huff_loop : gzsw.
Lemma gzsw_deflate_huff : forall (s : deflate_state) (flush : Z) (g : Z),
  deflate_huff (set_gzhead s g) flush = gzP g (deflate_huff s flush).
Proof.
  intros. cbv beta delta [deflate_huff]. rewrite gzsw_lz_fuel, gzsw_deflate_huff_loop.
  destruct (deflate_huff_loop (lz_fuel s) s flush) as [s1 [bs|]]; rewrite gzsw_gzP_pair; cbv beta iota zeta;
    [rewrite gzsw_gzP_pair; reflexivity|].
  rewrite gzsw_set_insert, gzsw_deflate_tail. reflexivity.
Qed.
#[export] Hint Rewrite gzsw_deflate_huff : gzsw.

(* ===================================================================== *)
(** ** deflate_rle_body, in stages *)
(* ===================================================================== *)

Local Definition gzsw3_rb1 (s : deflate_state) (flush : Z) : deflate_state * option loop_out :=
    if Z.leb (ds_lookahead s) MAX_MATCH then
      let s := fill_window s in
      if Z.leb (ds_lookahead s) MAX_MATCH && Z.eqb flush Z_NO_FLUSH then (s, Some (LRet need_more))
      else if Z.eqb (ds_lookahead s) 0 then (s, Some LBreak)
      else (s, None)
    else (s, None).
Local Definition gzsw3_rb2c (s : deflate_state) : deflate_state :=
  if Z.ltb (ds_lookahead s) (ds_match_length s) then set_match_length s (ds_lookahead s) else s.
Local Definition gzsw3_rb2o (s : deflate_state) (w : arr) (prev scan : Z) (ok : bool) : deflate_state :=
      if ok then
        let strend := ds_strstart s + MAX_MATCH in
        let scan := rle_cmp_loop 33%nat w prev scan strend in
        let s := set_match_length s (MAX_MATCH - (strend - scan)) in
        gzsw3_rb2c s
      else s.
Local Definition gzsw3_rb2r (s : deflate_state) : deflate_state :=
      let w := ds_window s in
      let scan := ds_strstart s - 1 in
      let prev := arr_get w scan in
      let '(scan, ok) := rle_cmpk 3%nat w prev scan in
      gzsw3_rb2o s w prev scan ok.
Local Definition gzsw3_rb2 (s : deflate_state) : deflate_state :=
  let s := set_match_length s 0 in
  if Z.leb MIN_MATCH (ds_lookahead s) && Z.ltb 0 (ds_strstart s) then gzsw3_rb2r s else s.
Local Definition gzsw3_rb3dt (s : deflate_state) (bflush : bool) : deflate_state * bool :=
      let s := set_lookahead s (ds_lookahead s - ds_match_length s) in
      let s := set_strstart s (ds_strstart s + ds_match_length s) in
      let s := set_match_length s 0 in
      (s, bflush).
Local Definition gzsw3_rb3d (s : deflate_state) : deflate_state * bool :=
      let '(s, bflush) := tr_tally_dist s 1 (ds_match_length s - MIN_MATCH) in
      gzsw3_rb3dt s bflush.
Local Definition gzsw3_rb3 (s : deflate_state) : deflate_state * bool :=
  if Z.leb MIN_MATCH (ds_match_length s) then gzsw3_rb3d s else gzsw3_ff4l s.

Lemma gzsw3_rb_split : forall s flush,
  deflate_rle_body s flush
  = let '(s, early) := gzsw3_rb1 s flush in
    match early with
    | Some o => (s, o)
    | None =>
      let s := gzsw3_rb2 s in
      let '(s, bflush) := gzsw3_rb3 s in
      gzsw3_ff5 s bflush
    end.
Proof.
  intros. cbv beta delta [deflate_rle_body gzsw3_rb1 gzsw3_rb2c gzsw3_rb2o gzsw3_rb2r gzsw3_rb2 gzsw3_rb3dt gzsw3_rb3d
                          gzsw3_rb3 gzsw3_ff4l gzsw3_ff5].
  reflexivity.
Qed.

Lemma gzsw3_rb1_gz : forall s flush g, gzsw3_rb1 (set_gzhead s g) flush = gzP g (gzsw3_rb1 s flush).
Proof.
  intros. cbv beta delta [gzsw3_rb1]. rewrite gzsw_ds_lookahead.
  destruct (Z.leb (ds_lookahead s) MAX_MATCH); [|reflexivity].
  cbv zeta. rewrite gzsw_fill_window, gzsw_ds_lookahead.
  destruct (Z.leb (ds_lookahead (fill_window s)) MAX_MATCH && Z.eqb flush Z_NO_FLUSH);
    [rewrite gzsw_gzP_pair; reflexivity|].
  destruct (Z.eqb (ds_lookahead (fill_window s)) 0); rewrite gzsw_gzP_pair; reflexivity.
Qed.
Lemma gzsw3_rb2c_gz : forall s g, gzsw3_rb2c (set_gzhead s g) = set_gzhead (gzsw3_rb2c s) g.
Proof.
  intros. cbv beta delta [gzsw3_rb2c]. rewrite gzsw_ds_lookahead, gzsw_ds_match_length.
  destruct (Z.ltb (ds_lookahead s) (ds_match_length s)); [apply gzsw_set_match_length|reflexivity].
Qed.
Lemma gzsw3_rb2o_gz : forall s w prev scan ok g,
  gzsw3_rb2o (set_gzhead s g) w prev scan ok = set_gzhead (gzsw3_rb2o s w prev scan ok) g.
Proof.
  intros. cbv beta delta [gzsw3_rb2o]. destruct ok; [|reflexivity].
  cbv zeta. rewrite gzsw_ds_strstart, gzsw_set_match_length. apply gzsw3_rb2c_gz.
Qed.
Lemma gzsw3_rb2r_gz : forall s g, gzsw3_rb2r (set_gzhead s g) = set_gzhead (gzsw3_rb2r s) g.
Proof.
  intros. cbv beta delta [gzsw3_rb2r]. cbv zeta. rewrite gzsw_ds_window, gzsw_ds_strstart.
  destruct (rle_cmpk _ _ _ _) as [sc ok]. apply gzsw3_rb2o_gz.
Qed.
Lemma gzsw3_rb2_gz : forall s g, gzsw3_rb2 (set_gzhead s g) = set_gzhead (gzsw3_rb2 s) g.
Proof.
  intros. cbv beta delta [gzsw3_rb2]. rewrite gzsw_set_match_length.
  generalize (set_match_length s 0); intro s1. cbv zeta. rewrite gzsw_ds_lookahead, gzsw_ds_strstart.
  destruct (_ && _); [apply gzsw3_rb2r_gz|reflexivity].
Qed.
Lemma gzsw3_rb3dt_gz : forall s b g, gzsw3_rb3dt (set_gzhead s g) b = gzP g (gzsw3_rb3dt s b).
Proof. intros. cbv beta delta [gzsw3_rb3dt]. cbv zeta. autorewrite with gz3. rewrite gzsw_gzP_pair. reflexivity. Qed.
Lemma gzsw3_rb3d_gz : forall s g, gzsw3_rb3d (set_gzhead s g) = gzP g (gzsw3_rb3d s).
Proof.
  intros. cbv beta delta [gzsw3_rb3d]. rewrite gzsw_ds_match_length, gzsw_tr_tally_dist.
  destruct (tr_tally_dist s 1 (ds_match_length s - MIN_MATCH)) as [s1 b].
  cbv beta iota delta [gzP]; cbn [fst snd]. apply gzsw3_rb3dt_gz.
Qed.
Lemma gzsw3_rb3_gz : forall s g, gzsw3_rb3 (set_gzhead s g) = gzP g (gzsw3_rb3 s).
Proof.
  intros. cbv beta delta [gzsw3_rb3]. rewrite gzsw_ds_match_length.
  destruct (MIN_MATCH <=? ds_match_length s); [apply gzsw3_rb3d_gz|apply gzsw3_ff4l_gz].
Qed.

Lemma gzsw_deflate_rle_body : forall (s : deflate_state) (flush : Z) (g : Z),
  deflate_rle_body (set_gzhead s g) flush = gzP g (deflate_rle_body s flush).
Proof.
  intros. rewrite !gzsw3_rb_split, gzsw3_rb1_gz.
  destruct (gzsw3_rb1 s flush) as [s1 [o|]]; cbv beta iota delta [gzP]; cbn [fst snd]; [reflexivity|].
  rewrite gzsw3_rb2_gz, gzsw3_rb3_gz. destruct (gzsw3_rb3 (gzsw3_rb2 s1)) as [s3 b].
  cbv beta iota delta [gzP]; cbn [fst snd]. apply gzsw3_ff5_gz.
Qed.
#[export] Hint Rewrite gzsw_deflate_rle_body : gzsw.
Lemma gzsw_deflate_rle_loop : forall (fuel : nat) (s : deflate_state) (flush : Z) (g : Z),
  deflate_rle_loop fuel (set_gzhead s g) flush = gzP g (deflate_rle_loop fuel s flush).
Proof.
  intros fuel; induction fuel as [|fuel IH]; intros s flush g; [reflexivity|].
  cbv beta iota delta [deflate_rle_loop]; fold deflate_rle_loop.
  rewrite gzsw_deflate_rle_body. destruct (deflate_rle_body s flush) as [s1 o].
  rewrite gzsw_gzP_pair. cbv beta iota. destruct o; cbv beta iota; [apply IH| |]; rewrite gzsw_gzP_pair; reflexivity.
Qed.
#[export] Hint Rewrite gzsw_deflate_rle_loop : gzsw.
Lemma gzsw_deflate_rle : forall (s : deflate_state) (flush : Z) (g : Z),
  deflate_rle (set_gzhead s g) flush = gzP g (deflate_rle s flush).
Proof.
  intros. cbv beta delta [deflate_rle]. rewrite gzsw_lz_fuel, gzsw_deflate_rle_loop.
  destruct (deflate_rle_loop (lz_fuel s) s flush) as [s1 [bs|]]; rewrite gzsw_gzP_pair; cbv beta iota zeta;
    [rewrite gzsw_gzP_pair; reflexivity|].
  rewrite gzsw_set_insert, gzsw_deflate_tail. reflexivity.
Qed.
#[export] Hint Rewrite gzsw_deflate_rle : gzsw.
Lemma gzsw_deflate_slow_insert : forall (fuel : nat) (s : deflate_state) (max_insert : Z) (g : Z),
  deflate_slow_insert fuel (set_gzhead s g) max_insert = set_gzhead (deflate_slow_insert fuel s max_insert) g.
Proof. intros fuel; induction fuel as [|fuel IH]; intros s max_insert g; cbv beta iota delta [deflate_slow_insert]; fold deflate_slow_insert; gzsolve3_ih g IH. Qed.
#[export] Hint Rewrite gzsw_deflate_slow_insert : gzsw.

(* ===================================================================== *)
(** ** deflate_slow_body, in stages (ff1 / ff2 / ff5 as in deflate_fast_body) *)
(* ===================================================================== *)

#[local] Hint Rewrite gzsw_deflate_slow_insert : gz3.

Local Definition gzsw3_sb3 (s : deflate_state) : deflate_state :=
  let s := set_prev_length s (ds_match_length s) in
  let s := set_prev_match s (ds_match_start s) in
  set_match_length s (MIN_MATCH - 1).
Local Definition gzsw3_sb4c (s : deflate_state) : deflate_state :=
      if Z.leb (ds_match_length s) 5
         && (Z.eqb (ds_strategy s) Z_FILTERED
             || (Z.eqb (ds_match_length s) MIN_MATCH
                 && Z.ltb TOO_FAR (wrap32 (ds_strstart s - ds_match_start s))))
      then set_match_length s (MIN_MATCH - 1)
      else s.
Local Definition gzsw3_sb4m (s : deflate_state) (hash_head : Z) : deflate_state :=
      let '(s, ml) := longest_match s hash_head in
      let s := set_match_length s ml in
      gzsw3_sb4c s.
Local Definition gzsw3_sb4 (s : deflate_state) (hash_head : Z) : deflate_state :=
    if negb (Z.eqb hash_head NIL) && Z.ltb (ds_prev_length s) (ds_max_lazy_match s)
       && Z.leb (wrap32 (ds_strstart s - hash_head)) (ds_w_size s - MIN_LOOKAHEAD)
    then gzsw3_sb4m s hash_head
    else s.
Local Definition gzsw3_sb5dt (s : deflate_state) (max_insert : Z) (bflush : bool) : deflate_state * loop_out :=
    let s := set_lookahead s (wrap32 (ds_lookahead s - (ds_prev_length s - 1))) in
    let s := set_prev_length s (ds_prev_length s - 2) in
    let s := deflate_slow_insert (Z.to_nat (ds_prev_length s)) s max_insert in
    let s := set_match_available s 0 in
    let s := set_match_length s (MIN_MATCH - 1) in
    let s := set_strstart s (ds_strstart s + 1) in
    gzsw3_ff5 s bflush.
Local Definition gzsw3_sb5d (s : deflate_state) : deflate_state * loop_out :=
    let max_insert := wrap32 (ds_strstart s + ds_lookahead s - MIN_MATCH) in
    let '(s, bflush) := tr_tally_dist s (wrap32 (ds_strstart s - 1 - ds_prev_match s))
                                        (ds_prev_length s - MIN_MATCH) in
    gzsw3_sb5dt s max_insert bflush.
Local Definition gzsw3_sb5lt (s : deflate_state) (bflush : bool) : deflate_state * loop_out :=
    let s := if bflush then flush_block_only s 0 else s in
    let s := set_strstart s (ds_strstart s + 1) in
    let s := set_lookahead s (ds_lookahead s - 1) in
    if Z.eqb (cs_avail_out (ds_strm s)) 0 then (s, LRet need_more) else (s, LCont).
Local Definition gzsw3_sb5l (s : deflate_state) : deflate_state * loop_out :=
    let '(s, bflush) := tr_tally_lit s (arr_get (ds_window s) (ds_strstart s - 1)) in
    gzsw3_sb5lt s bflush.
Local Definition gzsw3_sb5n (s : deflate_state) : deflate_state * loop_out :=
    let s := set_match_available s 1 in
    let s := set_strstart s (ds_strstart s + 1) in
    let s := set_lookahead s (ds_lookahead s - 1) in
    (s, LCont).
Local Definition gzsw3_sb5 (s : deflate_state) : deflate_state * loop_out :=
  if Z.leb MIN_MATCH (ds_prev_length s) && Z.leb (ds_match_length s) (ds_prev_length s) then gzsw3_sb5d s
  else if negb (Z.eqb (ds_match_available s) 0) then gzsw3_sb5l s
  else gzsw3_sb5n s.

Lemma gzsw3_sb_split : forall s flush,
  deflate_slow_body s flush
  = let '(s, early) := gzsw3_ff1 s flush in
    match early with
    | Some o => (s, o)
    | None =>
      let '(s, hash_head) := gzsw3_ff2 s in
      let s := gzsw3_sb3 s in
      let s := gzsw3_sb4 s hash_head in
      gzsw3_sb5 s
    end.
Proof.
  intros. cbv beta delta [deflate_slow_body gzsw3_ff1 gzsw3_ff2 gzsw3_ff5 gzsw3_sb3 gzsw3_sb4c gzsw3_sb4m gzsw3_sb4
                          gzsw3_sb5dt gzsw3_sb5d gzsw3_sb5lt gzsw3_sb5l gzsw3_sb5n gzsw3_sb5].
  reflexivity.
Qed.

Lemma gzsw3_sb3_gz : forall s g, gzsw3_sb3 (set_gzhead s g) = set_gzhead (gzsw3_sb3 s) g.
Proof. intros. cbv beta delta [gzsw3_sb3]. cbv zeta. autorewrite with gz3. reflexivity. Qed.
Lemma gzsw3_sb4c_gz : forall s g, gzsw3_sb4c (set_gzhead s g) = set_gzhead (gzsw3_sb4c s) g.
Proof.
  intros. cbv beta delta [gzsw3_sb4c]. rewrite gzsw_ds_match_length, gzsw_ds_strategy, gzsw_ds_strstart, gzsw_ds_match_start.
  destruct (_ && _); [apply gzsw_set_match_length|reflexivity].
Qed.
Lemma gzsw3_sb4m_gz : forall s h g, gzsw3_sb4m (set_gzhead s g) h = set_gzhead (gzsw3_sb4m s h) g.
Proof.
  intros. cbv beta delta [gzsw3_sb4m]. rewrite gzsw_longest_match. destruct (longest_match s h) as [s1 ml].
  cbv beta iota zeta delta [gzP]; cbn [fst snd]. rewrite gzsw_set_match_length. apply gzsw3_sb4c_gz.
Qed.
Lemma gzsw3_sb4_gz : forall s h g, gzsw3_sb4 (set_gzhead s g) h = set_gzhead (gzsw3_sb4 s h) g.
Proof.
  intros. cbv beta delta [gzsw3_sb4]. rewrite gzsw_ds_prev_length, gzsw_ds_max_lazy_match, gzsw_ds_strstart, gzsw_ds_w_size.
  destruct (_ && _ && _); [apply gzsw3_sb4m_gz|reflexivity].
Qed.
Lemma gzsw3_sb5dt_gz : forall s mi b g, gzsw3_sb5dt (set_gzhead s g) mi b = gzP g (gzsw3_sb5dt s mi b).
Proof. intros. cbv beta delta [gzsw3_sb5dt]. cbv zeta. autorewrite with gz3. apply gzsw3_ff5_gz. Qed.
Lemma gzsw3_sb5d_gz : forall s g, gzsw3_sb5d (set_gzhead s g) = gzP g (gzsw3_sb5d s).
Proof.
  intros. cbv beta delta [gzsw3_sb5d]. cbv zeta.
  rewrite gzsw_ds_strstart, gzsw_ds_lookahead, gzsw_ds_prev_match, gzsw_ds_prev_length, gzsw_tr_tally_dist.
  destruct (tr_tally_dist s (wrap32 (ds_strstart s - 1 - ds_prev_match s)) (ds_prev_length s - MIN_MATCH)) as [s1 b].
  cbv beta iota delta [gzP]; cbn [fst snd]. apply gzsw3_sb5dt_gz.
Qed.
Lemma gzsw3_sb5lt_gz : forall s b g, gzsw3_sb5lt (set_gzhead s g) b = gzP g (gzsw3_sb5lt s b).
Proof.
  intros. cbv beta delta [gzsw3_sb5lt]. destruct b; cbv beta iota zeta; autorewrite with gz3;
  rewrite gzsw_ifp; reflexivity.
Qed.
Lemma gzsw3_sb5l_gz : forall s g, gzsw3_sb5l (set_gzhead s g) = gzP g (gzsw3_sb5l s).
Proof.
  intros. cbv beta delta [gzsw3_sb5l]. rewrite gzsw_ds_window, gzsw_ds_strstart, gzsw_tr_tally_lit.
  destruct (tr_tally_lit s (arr_get (ds_window s) (ds_strstart s - 1))) as [s1 b].
  cbv beta iota delta [gzP]; cbn [fst snd]. apply gzsw3_sb5lt_gz.
Qed.
Lemma gzsw3_sb5n_gz : forall s g, gzsw3_sb5n (set_gzhead s g) = gzP g (gzsw3_sb5n s).
Proof. intros. cbv beta delta [gzsw3_sb5n]. cbv zeta. autorewrite with gz3. rewrite gzsw_gzP_pair. reflexivity. Qed.
Lemma gzsw3_sb5_gz : forall s g, gzsw3_sb5 (set_gzhead s g) = gzP g (gzsw3_sb5 s).
Proof.
  intros. cbv beta delta [gzsw3_sb5]. rewrite gzsw_ds_prev_length, gzsw_ds_match_length, gzsw_ds_match_available.
  destruct (_ && _); [apply gzsw3_sb5d_gz|].
  destruct (negb _); [apply gzsw3_sb5l_gz|apply gzsw3_sb5n_gz].
Qed.

Lemma gzsw_deflate_slow_body : forall (s : deflate_state) (flush : Z) (g : Z),
  deflate_slow_body (set_gzhead s g) flush = gzP g (deflate_slow_body s flush).
Proof.
  intros. rewrite !gzsw3_sb_split, gzsw3_ff1_gz.
  destruct (gzsw3_ff1 s flush) as [s1 [o|]]; cbv beta iota delta [gzP]; cbn [fst snd]; [reflexivity|].
  rewrite gzsw3_ff2_gz. destruct (gzsw3_ff2 s1) as [s2 h]. cbv beta iota delta [gzP]; cbn [fst snd].
  rewrite gzsw3_sb3_gz, gzsw3_sb4_gz. apply gzsw3_sb5_gz.
Qed.
#[export] Hint Rewrite gzsw_deflate_slow_body : gzsw.
Lemma gzsw_deflate_slow_loop : forall (fuel : nat) (s : deflate_state) (flush : Z) (g : Z),
  deflate_slow_loop fuel (set_gzhead s g) flush = gzP g (deflate_slow_loop fuel s flush).
Proof.
  intros fuel; induction fuel as [|fuel IH]; intros s flush g; [reflexivity|].
  cbv beta iota delta [deflate_slow_loop]; fold deflate_slow_loop.
  rewrite gzsw_deflate_slow_body. destruct (deflate_slow_body s flush) as [s1 o].
  rewrite gzsw_gzP_pair. cbv beta iota. destruct o; cbv beta iota; [apply IH| |]; rewrite gzsw_gzP_pair; reflexivity.
Qed.
#[export] Hint Rewrite gzsw_deflate_slow_loop : gzsw.
Lemma gzsw_deflate_slow : forall (s : deflate_state) (flush : Z) (g : Z),
  deflate_slow (set_gzhead s g) flush = gzP g (deflate_slow s flush).
Proof.
  intros. cbv beta delta [deflate_slow]. rewrite gzsw_lz_fuel, gzsw_deflate_slow_loop.
  destruct (deflate_slow_loop (lz_fuel s) s flush) as [s1 [bs|]]; rewrite gzsw_gzP_pair; cbv beta iota;
    [rewrite gzsw_gzP_pair; reflexivity|].
  rewrite gzsw_ds_match_available. destruct (negb (Z.eqb (ds_match_available s1) 0)).
  - rewrite gzsw_ds_window, gzsw_ds_strstart, gzsw_tr_tally_lit.
    destruct (tr_tally_lit s1 (arr_get (ds_window s1) (ds_strstart s1 - 1))) as [s2 x].
    rewrite gzsw_gzP_pair. cbv beta iota zeta.
    rewrite gzsw_set_match_available, gzsw_ds_strstart, gzsw_set_insert, gzsw_deflate_tail. reflexivity.
  - cbv zeta. rewrite gzsw_ds_strstart, gzsw_set_insert, gzsw_deflate_tail. reflexivity.
Qed.
#[export] Hint Rewrite gzsw_deflate_slow : gzsw.

(* ===================================================================== *)
(** ** deflate_stored_body, in stages *)
(* ===================================================================== *)

(* the stored block's length bytes, then the flush *)
Local Definition gzsw3_stA (s : deflate_state) (len : Z) : deflate_state :=
      let pb := ds_pending_buf s in
      let p := ds_pending s in
      let pb := arr_set pb (p - 4) (wrap8 len) in
      let pb := arr_set pb (p - 3) (wrap8 (Z.shiftr len 8)) in
      let pb := arr_set pb (p - 2) (wrap8 (Z.lnot len)) in
      let pb := arr_set pb (p - 1) (wrap8 (Z.shiftr (wrap32 (Z.lnot len)) 8)) in
      let s := set_pending_buf s pb in
      flush_pending s.
(* the window's part *)
Local Definition gzsw3_stB (s : deflate_state) (left len : Z) : deflate_state * Z :=
        if negb (Z.eqb left 0) then
          let left := if Z.ltb len left then len else left in
          let st := ds_strm s in
          let st := cs_emit st (arr_slice (ds_window s) (ds_block_start s) left) in
          let st := cset_avail_out st (cs_avail_out st - left) in
          let st := cset_total_out st (wrap64 (cs_total_out st + left)) in
          let s := set_strm s st in
          let s := set_block_start s (ds_block_start s + left) in
          (s, len - left)
        else (s, len).
(* the input's part *)
Local Definition gzsw3_stC (s : deflate_state) (len : Z) : deflate_state :=
        if negb (Z.eqb len 0) then
          let '(s, _) := read_buf s RB_next_out len in
          let st := ds_strm s in
          let st := cset_avail_out st (cs_avail_out st - len) in
          let st := cset_total_out st (wrap64 (cs_total_out st + len)) in
          set_strm s st
        else s.
Local Definition gzsw3_stD (s : deflate_state) (left len last : Z) : deflate_state * Z * bool :=
      let s := tr_stored_block s None 0 last in
      let s := gzsw3_stA s len in
      let '(s, len) := gzsw3_stB s left len in
      let s := gzsw3_stC s len in
      (s, last, false).

Lemma gzsw3_st_split : forall s flush min_block,
  deflate_stored_body s flush min_block
  = let len := MAX_STORED in
    let have := Z.shiftr (ds_bi_valid s + 42) 3 in
    if Z.ltb (cs_avail_out (ds_strm s)) have then (s, 0, true)
    else
      let have := cs_avail_out (ds_strm s) - have in
      let left := wrap32 (ds_strstart s - ds_block_start s) in
      let avail_in := cs_avail_in (ds_strm s) in
      let len := if Z.ltb (left + avail_in) len
                 then wrap32 (left + avail_in) else len in
      let len := if Z.ltb have len then have else len in
      let allb := Z.leb left len && Z.eqb (len - left) avail_in in
      if Z.ltb len min_block
         && ((Z.eqb len 0 && negb (Z.eqb flush Z_FINISH))
             || Z.eqb flush Z_NO_FLUSH
             || negb allb)
      then (s, 0, true)
      else
        let last := if Z.eqb flush Z_FINISH && allb then 1 else 0 in
        gzsw3_stD s left len last.
Proof. intros. cbv beta delta [deflate_stored_body gzsw3_stD gzsw3_stA gzsw3_stB gzsw3_stC]. reflexivity. Qed.

Lemma gzsw3_stA_gz : forall s len g, gzsw3_stA (set_gzhead s g) len = set_gzhead (gzsw3_stA s len) g.
Proof. intros. cbv beta delta [gzsw3_stA]. cbv zeta. autorewrite with gz3. reflexivity. Qed.
Lemma gzsw3_stB_gz : forall s left len g, gzsw3_stB (set_gzhead s g) left len = gzP g (gzsw3_stB s left len).
Proof.
  intros. cbv beta delta [gzsw3_stB]. destruct (negb (Z.eqb left 0)); [|reflexivity].
  cbv zeta. autorewrite with gz3. rewrite gzsw_gzP_pair. reflexivity.
Qed.
Lemma gzsw3_stC_gz : forall s len g, gzsw3_stC (set_gzhead s g) len = set_gzhead (gzsw3_stC s len) g.
Proof.
  intros. cbv beta delta [gzsw3_stC]. destruct (negb (Z.eqb len 0)); [|reflexivity].
  rewrite gzsw_read_buf. destruct (read_buf s RB_next_out len) as [s1 x].
  cbv beta iota zeta delta [gzP]; cbn [fst snd]. autorewrite with gz3. reflexivity.
Qed.
Lemma gzsw3_stD_gz : forall s left len last g,
  gzsw3_stD (set_gzhead s g) left len last
  = let '(x, y1, y2) := gzsw3_stD s left len last in (set_gzhead x g, y1, y2).
Proof.
  intros. cbv beta delta [gzsw3_stD]. cbv zeta.
  rewrite gzsw_tr_stored_block, gzsw3_stA_gz, gzsw3_stB_gz.
  destruct (gzsw3_stB (gzsw3_stA (tr_stored_block s None 0 last) len) left len) as [s1 l1].
  cbv beta iota delta [gzP]; cbn [fst snd]. rewrite gzsw3_stC_gz. reflexivity.
Qed.

Lemma gzsw_deflate_stored_body : forall (s : deflate_state) (flush : Z) (min_block : Z) (g : Z),
  deflate_stored_body (set_gzhead s g) flush min_block = let '(x, y1, y2) := (deflate_stored_body s flush min_block) in (set_gzhead x g, y1, y2).
Proof.
  intros. rewrite !gzsw3_st_split. cbv zeta.
  rewrite gzsw_ds_bi_valid, gzsw_ds_strm, gzsw_ds_strstart, gzsw_ds_block_start.
  match goal with |- (if ?c then _ else _) = _ => destruct c end; cbv beta iota; [reflexivity|].
  match goal with |- (if ?c then _ else _) = _ => destruct c end; cbv beta iota; [reflexivity|].
  apply gzsw3_stD_gz.
Qed.
#[export] Hint Rewrite gzsw_deflate_stored_body : gzsw.
Lemma gzsw_deflate_stored_loop : forall (fuel : nat) (s : deflate_state) (flush : Z) (min_block : Z) (g : Z),
  deflate_stored_loop fuel (set_gzhead s g) flush min_block = gzP g (deflate_stored_loop fuel s flush min_block).
Proof. intros fuel; induction fuel as [|fuel IH]; intros s flush min_block g; cbv beta iota delta [deflate_stored_loop]; fold deflate_stored_loop; gzsolve3_ih g IH. Qed.
#[export] Hint Rewrite gzsw_deflate_stored_loop : gzsw.
(* the high-water mark (deflate_stored_fin's first step and deflate_stored_used's last) *)
Local Definition gzsw3_suh (s : deflate_state) : deflate_state :=
  if Z.ltb (ds_high_water s) (ds_strstart s) then set_high_water s (ds_strstart s) else s.
(* deflate_stored_fin after its first step *)
Local Definition gzsw3_sfr (s : deflate_state) (flush : Z) : deflate_state * block_state :=
  let have := Z.shiftr (ds_bi_valid s + 42) 3 in
  let have := MIN (ds_pending_buf_size s - have) MAX_STORED in
  let min_block := MIN have (ds_w_size s) in
  let left := wrap32 (ds_strstart s - ds_block_start s) in
  if Z.leb min_block left
     || ((negb (Z.eqb left 0) || Z.eqb flush Z_FINISH) && negb (Z.eqb flush Z_NO_FLUSH)
         && Z.eqb (cs_avail_in (ds_strm s)) 0 && Z.leb left have)
  then
    let len := MIN left have in
    let last := if Z.eqb flush Z_FINISH && Z.eqb (cs_avail_in (ds_strm s)) 0 && Z.eqb len left
                then 1 else 0 in
    let s := tr_stored_block s (Some (ds_block_start s)) len last in
    let s := set_block_start s (ds_block_start s + len) in
    let s := flush_pending s in
    (s, if negb (Z.eqb last 0) then finish_started else need_more)
  else (s, need_more).

Lemma gzsw3_sf_split : forall s flush, deflate_stored_fin s flush = gzsw3_sfr (gzsw3_suh s) flush.
Proof. intros. cbv beta delta [deflate_stored_fin gzsw3_sfr gzsw3_suh]. reflexivity. Qed.

Lemma gzsw3_suh_gz : forall s g, gzsw3_suh (set_gzhead s g) = set_gzhead (gzsw3_suh s) g.
Proof.
  intros. cbv beta delta [gzsw3_suh]. rewrite gzsw_ds_high_water, gzsw_ds_strstart.
  destruct (Z.ltb (ds_high_water s) (ds_strstart s)); [apply gzsw_set_high_water|reflexivity].
Qed.
Lemma gzsw3_sfr_gz : forall s flush g, gzsw3_sfr (set_gzhead s g) flush = gzP g (gzsw3_sfr s flush).
Proof.
  intros. cbv beta delta [gzsw3_sfr]. cbv zeta.
  rewrite gzsw_ds_bi_valid, gzsw_ds_pending_buf_size, gzsw_ds_w_size, gzsw_ds_strstart, gzsw_ds_block_start,
    gzsw_ds_strm.
  match goal with |- (if ?c then _ else _) = _ => destruct c end; [|rewrite gzsw_gzP_pair; reflexivity].
  rewrite gzsw_tr_stored_block, gzsw_ds_block_start, gzsw_set_block_start, gzsw_flush_pending, gzsw_gzP_pair.
  reflexivity.
Qed.

Lemma gzsw_deflate_stored_fin : forall (s : deflate_state) (flush : Z) (g : Z),
  deflate_stored_fin (set_gzhead s g) flush = gzP g (deflate_stored_fin s flush).
Proof. intros. rewrite !gzsw3_sf_split, gzsw3_suh_gz. apply gzsw3_sfr_gz. Qed.
#[export] Hint Rewrite gzsw_deflate_stored_fin : gzsw.
Lemma gzsw_deflate_stored_slide : forall (s : deflate_state) (have : Z) (g : Z),
  deflate_stored_slide (set_gzhead s g) have = gzP g (deflate_stored_slide s have).
Proof. intros; cbv beta iota delta [deflate_stored_slide]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_deflate_stored_slide : gzsw.
(* deflate_stored_mid's slide *)
Local Definition gzsw3_smA (s : deflate_state) (have : Z) : deflate_state * Z :=
    if Z.ltb have (cs_avail_in (ds_strm s)) && Z.leb (ds_w_size s) (ds_block_start s)
    then deflate_stored_slide s have
    else (s, have).
(* its read into the window *)
Local Definition gzsw3_smR (s : deflate_state) (have : Z) : deflate_state :=
      let '(s, _) := read_buf s (RB_window (ds_strstart s)) have in
      let s := set_strstart s (ds_strstart s + have) in
      set_insert s (ds_insert s + MIN have (wrap32 (ds_w_size s - ds_insert s))).
(* the rest *)
Local Definition gzsw3_smB (s : deflate_state) (have flush : Z) : deflate_state * block_state :=
  let have := if Z.ltb (cs_avail_in (ds_strm s)) have then cs_avail_in (ds_strm s) else have in
  let s := if negb (Z.eqb have 0) then gzsw3_smR s have else s in
  deflate_stored_fin s flush.

Lemma gzsw3_sm_split : forall s flush,
  deflate_stored_mid s flush
  = let have := wrap32 (ds_window_size s - ds_strstart s) in
    let '(s, have) := gzsw3_smA s have in
    gzsw3_smB s have flush.
Proof. intros. cbv beta delta [deflate_stored_mid gzsw3_smA gzsw3_smR gzsw3_smB]. reflexivity. Qed.

Lemma gzsw3_smA_gz : forall s have g, gzsw3_smA (set_gzhead s g) have = gzP g (gzsw3_smA s have).
Proof.
  intros. cbv beta delta [gzsw3_smA]. rewrite gzsw_ds_strm, gzsw_ds_w_size, gzsw_ds_block_start.
  destruct (_ && _); [apply gzsw_deflate_stored_slide|reflexivity].
Qed.
Lemma gzsw3_smR_gz : forall s have g, gzsw3_smR (set_gzhead s g) have = set_gzhead (gzsw3_smR s have) g.
Proof.
  intros. cbv beta delta [gzsw3_smR]. rewrite gzsw_ds_strstart, gzsw_read_buf.
  destruct (read_buf s (RB_window (ds_strstart s)) have) as [s1 x].
  cbv beta iota zeta delta [gzP]; cbn [fst snd]. autorewrite with gz3. reflexivity.
Qed.
Lemma gzsw3_smB_gz : forall s have flush g, gzsw3_smB (set_gzhead s g) have flush = gzP g (gzsw3_smB s have flush).
Proof.
  intros. cbv beta delta [gzsw3_smB]. cbv zeta. rewrite gzsw_ds_strm.
  destruct (negb _); [rewrite gzsw3_smR_gz|]; apply gzsw_deflate_stored_fin.
Qed.

Lemma gzsw_deflate_stored_mid : forall (s : deflate_state) (flush : Z) (g : Z),
  deflate_stored_mid (set_gzhead s g) flush = gzP g (deflate_stored_mid s flush).
Proof.
  intros. rewrite !gzsw3_sm_split. cbv zeta. rewrite gzsw_ds_window_size, gzsw_ds_strstart, gzsw3_smA_gz.
  destruct (gzsw3_smA s (wrap32 (ds_window_size s - ds_strstart s))) as [s1 h].
  cbv beta iota delta [gzP]; cbn [fst snd]. apply gzsw3_smB_gz.
Qed.
#[export] Hint Rewrite gzsw_deflate_stored_mid : gzsw.

(* ===================================================================== *)
(** ** deflate_stored_used, in stages *)
(* ===================================================================== *)

Local Definition gzsw3_sua (s : deflate_state) : deflate_state :=
          let s := set_matches s 2 in
          let st := ds_strm s in
          let s := set_window s (arr_upd (ds_window s) 0
                     (arr_slice (cs_input st) (cs_next_in st - ds_w_size s) (ds_w_size s))) in
          let s := set_strstart s (ds_w_size s) in
          set_insert s (ds_strstart s).
Local Definition gzsw3_sue (s : deflate_state) : deflate_state :=
  if Z.ltb (ds_matches s) 2 then set_matches s (ds_matches s + 1) else s.
Local Definition gzsw3_suf (s : deflate_state) : deflate_state :=
  if Z.ltb (ds_strstart s) (ds_insert s) then set_insert s (ds_strstart s) else s.
Local Definition gzsw3_sud (s : deflate_state) : deflate_state :=
              let s := set_strstart s (ds_strstart s - ds_w_size s) in
              let s := set_window s (arr_blit (ds_window s) 0 (ds_window s) (ds_w_size s) (ds_strstart s)) in
              let s := gzsw3_sue s in
              gzsw3_suf s.
Local Definition gzsw3_suc (s : deflate_state) (used : Z) : deflate_state :=
  if Z.leb (ds_window_size s - ds_strstart s) used then gzsw3_sud s else s.
Local Definition gzsw3_sub (s : deflate_state) (used : Z) : deflate_state :=
          let s := gzsw3_suc s used in
          let st := ds_strm s in
          let s := set_window s (arr_upd (ds_window s) (ds_strstart s)
                     (arr_slice (cs_input st) (cs_next_in st - used) used)) in
          let s := set_strstart s (ds_strstart s + used) in
          set_insert s (ds_insert s + MIN used (wrap32 (ds_w_size s - ds_insert s))).
Local Definition gzsw3_su1 (s : deflate_state) (used : Z) : deflate_state :=
      let s := if Z.leb (ds_w_size s) used then gzsw3_sua s else gzsw3_sub s used in
      set_block_start s (ds_strstart s).

Lemma gzsw3_su_split : forall s used,
  deflate_stored_used s used
  = let used := wrap32 (used - cs_avail_in (ds_strm s)) in
    let s := if negb (Z.eqb used 0) then gzsw3_su1 s used else s in
    gzsw3_suh s.
Proof.
  intros. cbv beta delta [deflate_stored_used gzsw3_suh gzsw3_sua gzsw3_sue gzsw3_suf gzsw3_sud gzsw3_suc gzsw3_sub
                          gzsw3_su1].
  reflexivity.
Qed.

Lemma gzsw3_sua_gz : forall s g, gzsw3_sua (set_gzhead s g) = set_gzhead (gzsw3_sua s) g.
Proof. intros. cbv beta delta [gzsw3_sua]. cbv zeta. autorewrite with gz3. reflexivity. Qed.
Lemma gzsw3_sue_gz : forall s g, gzsw3_sue (set_gzhead s g) = set_gzhead (gzsw3_sue s) g.
Proof.
  intros. cbv beta delta [gzsw3_sue]. rewrite gzsw_ds_matches.
  destruct (Z.ltb (ds_matches s) 2); [apply gzsw_set_matches|reflexivity].
Qed.
Lemma gzsw3_suf_gz : forall s g, gzsw3_suf (set_gzhead s g) = set_gzhead (gzsw3_suf s) g.
Proof.
  intros. cbv beta delta [gzsw3_suf]. rewrite gzsw_ds_strstart, gzsw_ds_insert.
  destruct (Z.ltb (ds_strstart s) (ds_insert s)); [apply gzsw_set_insert|reflexivity].
Qed.
Lemma gzsw3_sud_gz : forall s g, gzsw3_sud (set_gzhead s g) = set_gzhead (gzsw3_sud s) g.
Proof.
  intros. cbv beta delta [gzsw3_sud]. cbv zeta. autorewrite with gz3.
  rewrite gzsw3_sue_gz. apply gzsw3_suf_gz.
Qed.
Lemma gzsw3_suc_gz : forall s used g, gzsw3_suc (set_gzhead s g) used = set_gzhead (gzsw3_suc s used) g.
Proof.
  intros. cbv beta delta [gzsw3_suc]. rewrite gzsw_ds_window_size, gzsw_ds_strstart.
  destruct (Z.leb (ds_window_size s - ds_strstart s) used); [apply gzsw3_sud_gz|reflexivity].
Qed.
Lemma gzsw3_sub_gz : forall s used g, gzsw3_sub (set_gzhead s g) used = set_gzhead (gzsw3_sub s used) g.
Proof.
  intros. cbv beta delta [gzsw3_sub]. rewrite gzsw3_suc_gz.
  generalize (gzsw3_suc s used); intro s1. cbv zeta. autorewrite with gz3. reflexivity.
Qed.
Lemma gzsw3_su1_gz : forall s used g, gzsw3_su1 (set_gzhead s g) used = set_gzhead (gzsw3_su1 s used) g.
Proof.
  intros. cbv beta delta [gzsw3_su1]. rewrite gzsw_ds_w_size.
  destruct (Z.leb (ds_w_size s) used); [rewrite gzsw3_sua_gz|rewrite gzsw3_sub_gz];
    cbv zeta; autorewrite with gz3; reflexivity.
Qed.

Lemma gzsw_deflate_stored_used : forall (s : deflate_state) (used : Z) (g : Z),
  deflate_stored_used (set_gzhead s g) used = set_gzhead (deflate_stored_used s used) g.
Proof.
  intros. rewrite !gzsw3_su_split. cbv zeta. rewrite gzsw_ds_strm.
  destruct (negb _); [rewrite gzsw3_su1_gz|]; apply gzsw3_suh_gz.
Qed.
#[export] Hint Rewrite gzsw_deflate_stored_used : gzsw.
Lemma gzsw_deflate_stored : forall (s : deflate_state) (flush : Z) (g : Z),
  deflate_stored (set_gzhead s g) flush = gzP g (deflate_stored s flush).
Proof. intros; cbv beta iota delta [deflate_stored]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_deflate_stored : gzsw.
Lemma gzsw_run_compress_func : forall (s : deflate_state) (flush : Z) (g : Z),
  run_compress_func (set_gzhead s g) flush = gzP g (run_compress_func s flush).
Proof.
  intros. cbv beta delta [run_compress_func]. rewrite gzsw_ds_level, gzsw_ds_strategy.
  destruct (Z.eqb (ds_level s) 0); [apply gzsw_deflate_stored|].
  destruct (Z.eqb (ds_strategy s) Z_HUFFMAN_ONLY); [apply gzsw_deflate_huff|].
  destruct (Z.eqb (ds_strategy s) Z_RLE); [apply gzsw_deflate_rle|].
  destruct (Z.leb (ds_level s) 3); [apply gzsw_deflate_fast|apply gzsw_deflate_slow].
Qed.
#[export] Hint Rewrite gzsw_run_compress_func : gzsw.
Lemma gzsw_tr_align : forall (s : deflate_state) (g : Z),
  tr_align (set_gzhead s g) = set_gzhead (tr_align s) g.
Proof. intros; cbv beta iota delta [tr_align]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_tr_align : gzsw.

(* ===================================================================== *)
(** ** deflate_blocks (Deflate.v), in stages *)
(* ===================================================================== *)

(* the flush modes after a finished block *)
Local Definition gzsw3_dbf (s : deflate_state) (flush : Z) : deflate_state :=
        if Z.eqb flush Z_PARTIAL_FLUSH then tr_align s
        else if negb (Z.eqb flush Z_BLOCK) then
          let s := tr_stored_block s None 0 0 in
          if Z.eqb flush Z_FULL_FLUSH then
            let s := clear_hash s in
            if Z.eqb (ds_lookahead s) 0 then
              let s := set_strstart s 0 in
              let s := set_block_start s 0 in
              set_insert s 0
            else s
          else s
        else s.
(* the status after the compress function *)
Local Definition gzsw3_dbs (s : deflate_state) (bstate : block_state) : deflate_state :=
  if block_state_eqb bstate finish_started || block_state_eqb bstate finish_done then set_status s FINISH_STATE else s.
(* more input needed *)
Local Definition gzsw3_dbn (s : deflate_state) : deflate_state :=
  if Z.eqb (cs_avail_out (ds_strm s)) 0 then set_last_flush s (-1) else s.
(* the tail after a finished block *)
Local Definition gzsw3_dbt (s : deflate_state) : deflate_state * option Z :=
  if Z.eqb (cs_avail_out (ds_strm s)) 0 then (set_last_flush s (-1), Some Z_OK) else (s, None).
(* after the compress function *)
Local Definition gzsw3_dbb (s : deflate_state) (bstate : block_state) (flush : Z) : deflate_state * option Z :=
  let s := gzsw3_dbs s bstate in
  if block_state_eqb bstate need_more || block_state_eqb bstate finish_started then (gzsw3_dbn s, Some Z_OK)
  else if block_state_eqb bstate block_done then gzsw3_dbt (flush_pending (gzsw3_dbf s flush))
  else (s, None).

Lemma gzsw3_db_split : forall s flush,
  deflate_blocks s flush
  = if negb (Z.eqb (cs_avail_in (ds_strm s)) 0) || negb (Z.eqb (ds_lookahead s) 0)
       || (negb (Z.eqb flush Z_NO_FLUSH) && negb (Z.eqb (ds_status s) FINISH_STATE))
    then let '(s, bstate) := run_compress_func s flush in gzsw3_dbb s bstate flush
    else (s, None).
Proof.
  intros. cbv beta delta [deflate_blocks gzsw3_dbb gzsw3_dbf gzsw3_dbs gzsw3_dbn gzsw3_dbt]. reflexivity.
Qed.

Lemma gzsw3_dbf_gz : forall s flush g, gzsw3_dbf (set_gzhead s g) flush = set_gzhead (gzsw3_dbf s flush) g.
Proof.
  intros. cbv beta delta [gzsw3_dbf]. cbv zeta.
  destruct (Z.eqb flush Z_PARTIAL_FLUSH); [apply gzsw_tr_align|].
  destruct (negb (Z.eqb flush Z_BLOCK)); [|reflexivity].
  rewrite gzsw_tr_stored_block. generalize (tr_stored_block s None 0 0); intro s1.
  destruct (Z.eqb flush Z_FULL_FLUSH); [|reflexivity].
  rewrite gzsw_clear_hash. generalize (clear_hash s1); intro s2.
  rewrite gzsw_ds_lookahead.
  destruct (Z.eqb (ds_lookahead s2) 0); [rewrite gzsw_set_strstart, gzsw_set_block_start, gzsw_set_insert|]; reflexivity.
Qed.
Lemma gzsw3_dbs_gz : forall s b g, gzsw3_dbs (set_gzhead s g) b = set_gzhead (gzsw3_dbs s b) g.
Proof. intros. cbv beta delta [gzsw3_dbs]. destruct (_ || _); [apply gzsw_set_status|reflexivity]. Qed.
Lemma gzsw3_dbn_gz : forall s g, gzsw3_dbn (set_gzhead s g) = set_gzhead (gzsw3_dbn s) g.
Proof.
  intros. cbv beta delta [gzsw3_dbn]. rewrite gzsw_ds_strm.
  destruct (Z.eqb (cs_avail_out (ds_strm s)) 0); [apply gzsw_set_last_flush|reflexivity].
Qed.
Lemma gzsw3_dbt_gz : forall s g, gzsw3_dbt (set_gzhead s g) = gzP g (gzsw3_dbt s).
Proof.
  intros. cbv beta delta [gzsw3_dbt]. rewrite gzsw_ds_strm.
  destruct (Z.eqb (cs_avail_out (ds_strm s)) 0); [rewrite gzsw_set_last_flush|]; reflexivity.
Qed.
Lemma gzsw3_dbb_gz : forall s b flush g, gzsw3_dbb (set_gzhead s g) b flush = gzP g (gzsw3_dbb s b flush).
Proof.
  intros. cbv beta delta [gzsw3_dbb]. rewrite gzsw3_dbs_gz. cbv zeta. generalize (gzsw3_dbs s b); intro s1.
  destruct (block_state_eqb b need_more || block_state_eqb b finish_started); [rewrite gzsw3_dbn_gz; reflexivity|].
  destruct (block_state_eqb b block_done); [|reflexivity].
  rewrite gzsw3_dbf_gz, gzsw_flush_pending. apply gzsw3_dbt_gz.
Qed.

Lemma gzsw_deflate_blocks : forall (s : deflate_state) (flush : Z) (g : Z),
  deflate_blocks (set_gzhead s g) flush = gzP g (deflate_blocks s flush).
Proof.
  intros. rewrite !gzsw3_db_split.
  rewrite gzsw_ds_strm, gzsw_ds_lookahead, gzsw_ds_status, gzsw_run_compress_func.
  destruct (_ || _ || _); [| reflexivity].
  destruct (run_compress_func s flush) as [s1 b].
  cbv beta iota delta [gzP]; cbn [fst snd]. apply gzsw3_dbb_gz.
Qed.
#[export] Hint Rewrite gzsw_deflate_blocks : gzsw.
Lemma gzsw_crc_pending : forall (s : deflate_state) (beg : Z) (g : Z),
  crc_pending (set_gzhead s g) beg = set_gzhead (crc_pending s beg) g.
Proof. intros; cbv beta iota delta [crc_pending]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_crc_pending : gzsw.
Lemma gzsw_hcrc_update : forall (gzh : gz_header) (s : deflate_state) (beg : Z) (g : Z),
  hcrc_update gzh (set_gzhead s g) beg = set_gzhead (hcrc_update gzh s beg) g.
Proof. intros; cbv beta iota delta [hcrc_update]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_hcrc_update : gzsw.
(* MANUAL (zd/gzsw/gen/manual.v): str_loop *)
(** a 3-tuple match over an if whose branch is a let: by hand (field rewrites, one case per condition, IH) *)
Lemma gzsw_str_loop : forall (fuel : nat) (gzh : gz_header) (str : list Z) (s : deflate_state) (beg : Z) (g : Z),
  str_loop fuel gzh str (set_gzhead s g) beg = match (str_loop fuel gzh str s beg) with inl (x, b) => inl (set_gzhead x g, b) | inr x => inr (set_gzhead x g) end.
Proof.
  intros fuel; induction fuel as [|fuel IH]; intros gzh str s beg g; [reflexivity|].
  cbv beta iota zeta delta [str_loop]; fold str_loop.
  rewrite gzsw_ds_pending, gzsw_ds_pending_buf_size.
  destruct (ds_pending s =? ds_pending_buf_size s).
  - rewrite gzsw_hcrc_update, gzsw_flush_pending, gzsw_ds_pending.
    destruct (negb (ds_pending (flush_pending (hcrc_update gzh s beg)) =? 0)); cbv beta iota.
    + rewrite gzsw_set_last_flush. reflexivity.
    + rewrite gzsw_ds_gzindex, gzsw_set_gzindex, gzsw_put_byte, IH. destruct (buf_get _ _ =? 0); reflexivity.
  - cbv beta iota. rewrite gzsw_ds_gzindex, gzsw_set_gzindex, gzsw_put_byte, IH.
    destruct (buf_get _ _ =? 0); reflexivity.
Qed.
#[export] Hint Rewrite gzsw_str_loop : gzsw.

Lemma gzsw_deflate_comment_state : forall (gzh : gz_header) (s : deflate_state) (g : Z),
  deflate_comment_state gzh (set_gzhead s g) = gzP g (deflate_comment_state gzh s).
Proof. intros; cbv beta iota delta [deflate_comment_state]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_deflate_comment_state : gzsw.
Lemma gzsw_copy_extra : forall (gzh : gz_header) (s : deflate_state) (n : Z) (g : Z),
  copy_extra gzh (set_gzhead s g) n = set_gzhead (copy_extra gzh s n) g.
Proof. intros; cbv beta iota delta [copy_extra]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_copy_extra : gzsw.
Lemma gzsw_extra_loop : forall (fuel : nat) (gzh : gz_header) (s : deflate_state) (beg : Z) (lft : Z) (g : Z),
  extra_loop fuel gzh (set_gzhead s g) beg lft = match (extra_loop fuel gzh s beg lft) with inl (x, b, l) => inl (set_gzhead x g, b, l) | inr x => inr (set_gzhead x g) end.
Proof. intros fuel; induction fuel as [|fuel IH]; intros gzh s beg lft g; cbv beta iota delta [extra_loop]; fold extra_loop; gzsolve3_ih g IH. Qed.
#[export] Hint Rewrite gzsw_extra_loop : gzsw.
