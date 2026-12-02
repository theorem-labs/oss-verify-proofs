(*              GZH_BLIND chunk 2 (generated; see DeflateGzSw0) *)
(*                     (claim                         ; the lead's base-speed plan,                  ): SUPERSEDES      's
   spec/zmodel/DeflateGzSw2.v caea7563 (cold 57.9 s u here, one 27.5 s and one 12.7 s sentence). The proofs of
   gzsw_tr_flush_block, gzsw_longest_match_body and gzsw_tr_stored_block go through local stages: Local Definitions
   named gzsw2_tfb.., gzsw2_lmb.., gzsw2_tsb.., each a stretch of the model text, with their lemmas;
   gzsw_detect_data_type goes by its loops' rows. Every other line, every statement and every name unchanged; the gzsw2
   names are ADDED. *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees TreesTab DeflateLz DeflateBlk Deflate DeflateGz AdlerModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflateGzSw0 DeflateGzSw1.
Local Open Scope Z_scope.

Lemma gzsw_compress_block : forall (s : deflate_state) (lfc : arr) (ldl : arr) (dfc : arr) (ddl : arr) (g : Z),
  compress_block (set_gzhead s g) lfc ldl dfc ddl = set_gzhead (compress_block s lfc ldl dfc ddl) g.
Proof. intros; cbv beta iota delta [compress_block]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_compress_block : gzsw.
Lemma gzsw_detect_loop1 : forall (fuel : nat) (s : deflate_state) (n : Z) (block_mask : Z) (g : Z),
  detect_loop1 fuel (set_gzhead s g) n block_mask = (detect_loop1 fuel s n block_mask).
Proof. intros fuel; induction fuel as [|fuel IH]; intros s n block_mask g; cbv beta iota delta [detect_loop1]; fold detect_loop1; gzsolve3_ih g IH. Qed.
#[export] Hint Rewrite gzsw_detect_loop1 : gzsw.
Lemma gzsw_detect_loop2 : forall (fuel : nat) (s : deflate_state) (n : Z) (g : Z),
  detect_loop2 fuel (set_gzhead s g) n = (detect_loop2 fuel s n).
Proof. intros fuel; induction fuel as [|fuel IH]; intros s n g; cbv beta iota delta [detect_loop2]; fold detect_loop2; gzsolve3_ih g IH. Qed.
#[export] Hint Rewrite gzsw_detect_loop2 : gzsw.
Lemma gzsw_detect_data_type : forall (s : deflate_state) (g : Z),
  detect_data_type (set_gzhead s g) = (detect_data_type s).
Proof.
  (*     (        ): the two loops by their rows above, the rest by conversion (gzsolve3: 2.7 s) *)
  intros; unfold detect_data_type; rewrite gzsw_detect_loop1, gzsw_detect_loop2; reflexivity.
Qed.
#[export] Hint Rewrite gzsw_detect_data_type : gzsw.
Lemma gzsw_init_block : forall (s : deflate_state) (g : Z),
  init_block (set_gzhead s g) = set_gzhead (init_block s) g.
Proof. intros; cbv beta iota delta [init_block]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_init_block : gzsw.
Lemma gzsw_send_all_trees_loop : forall (fuel : nat) (s : deflate_state) (blcodes : Z) (rank : Z) (g : Z),
  send_all_trees_loop fuel (set_gzhead s g) blcodes rank = set_gzhead (send_all_trees_loop fuel s blcodes rank) g.
Proof. intros fuel; induction fuel as [|fuel IH]; intros s blcodes rank g; cbv beta iota delta [send_all_trees_loop]; fold send_all_trees_loop; gzsolve3_ih g IH. Qed.
#[export] Hint Rewrite gzsw_send_all_trees_loop : gzsw.
Lemma gzsw_Code : forall (s : deflate_state) (t : tree_id) (n : Z) (g : Z),
  Code (set_gzhead s g) t n = (Code s t n).
Proof. intros; cbv beta iota delta [Code]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_Code : gzsw.
Lemma gzsw_send_dcode : forall (s : deflate_state) (c : Z) (t : tree_id) (g : Z),
  send_dcode (set_gzhead s g) c t = set_gzhead (send_dcode s c t) g.
Proof. intros; cbv beta iota delta [send_dcode]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_send_dcode : gzsw.
Lemma gzsw_send_tree_rep : forall (fuel : nat) (s : deflate_state) (curlen : Z) (count : Z) (g : Z),
  send_tree_rep fuel (set_gzhead s g) curlen count = set_gzhead (send_tree_rep fuel s curlen count) g.
Proof. intros fuel; induction fuel as [|fuel IH]; intros s curlen count g; cbv beta iota delta [send_tree_rep]; fold send_tree_rep; gzsolve3_ih g IH. Qed.
#[export] Hint Rewrite gzsw_send_tree_rep : gzsw.
Lemma gzsw_send_tree_loop : forall (fuel : nat) (s : deflate_state) (t : tree_id) (max_code : Z) (n : Z) (prevlen : Z) (nextlen : Z) (count : Z) (max_count : Z) (min_count : Z) (g : Z),
  send_tree_loop fuel (set_gzhead s g) t max_code n prevlen nextlen count max_count min_count = set_gzhead (send_tree_loop fuel s t max_code n prevlen nextlen count max_count min_count) g.
Proof. intros fuel; induction fuel as [|fuel IH]; intros s t max_code n prevlen nextlen count max_count min_count g; cbv beta iota delta [send_tree_loop]; fold send_tree_loop; gzsolve3_ih g IH. Qed.
#[export] Hint Rewrite gzsw_send_tree_loop : gzsw.
Lemma gzsw_send_tree : forall (s : deflate_state) (t : tree_id) (max_code : Z) (g : Z),
  send_tree (set_gzhead s g) t max_code = set_gzhead (send_tree s t max_code) g.
Proof. intros; cbv beta iota delta [send_tree]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_send_tree : gzsw.
Lemma gzsw_send_all_trees : forall (s : deflate_state) (lcodes : Z) (dcodes : Z) (blcodes : Z) (g : Z),
  send_all_trees (set_gzhead s g) lcodes dcodes blcodes = set_gzhead (send_all_trees s lcodes dcodes blcodes) g.
Proof. intros; cbv beta iota delta [send_all_trees]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_send_all_trees : gzsw.
(*     (        ): tr_stored_block in two stages (gzsolve3 over the whole let chain: 2.6 s) *)
(* Trees.v l.516-519: the header bits and the two lengths *)
Local Definition gzsw2_tsb1 (s : deflate_state) (stored_len last : Z) : deflate_state :=
  let s := send_bits s (Z.shiftl STORED_BLOCK 1 + last) 3 in
  let s := bi_windup s in
  let s := put_short s (wrap16 stored_len) in
  put_short s (wrap16 (Z.lnot stored_len)).
(* Trees.v l.520-527: the copy and the pending count *)
Local Definition gzsw2_tsb2 (s : deflate_state) (buf : option Z) (stored_len : Z) : deflate_state :=
  let s :=
    if negb (Z.eqb stored_len 0) then
      match buf with
      | Some off => set_pending_buf s (arr_blit (ds_pending_buf s) (ds_pending s) (ds_window s) off stored_len)
      | None => s
      end
    else s in
  set_pending s (ds_pending s + stored_len).
Lemma gzsw2_tsb_split : forall s buf stored_len last,
  tr_stored_block s buf stored_len last = gzsw2_tsb2 (gzsw2_tsb1 s stored_len last) buf stored_len.
Proof. intros. cbv beta zeta delta [tr_stored_block gzsw2_tsb1 gzsw2_tsb2]. reflexivity. Qed.
Lemma gzsw2_tsb1_gz : forall s stored_len last g,
  gzsw2_tsb1 (set_gzhead s g) stored_len last = set_gzhead (gzsw2_tsb1 s stored_len last) g.
Proof. intros; cbv beta iota delta [gzsw2_tsb1]; gzsolve3 g. Qed.
Lemma gzsw2_tsb2_gz : forall x buf stored_len g,
  gzsw2_tsb2 (set_gzhead x g) buf stored_len = set_gzhead (gzsw2_tsb2 x buf stored_len) g.
Proof. intros; cbv beta iota delta [gzsw2_tsb2]; gzsolve3 g. Qed.
Lemma gzsw_tr_stored_block : forall (s : deflate_state) (buf : option Z) (stored_len : Z) (last : Z) (g : Z),
  tr_stored_block (set_gzhead s g) buf stored_len last = set_gzhead (tr_stored_block s buf stored_len last) g.
Proof. intros. rewrite !gzsw2_tsb_split, gzsw2_tsb1_gz. apply gzsw2_tsb2_gz. Qed.
#[export] Hint Rewrite gzsw_tr_stored_block : gzsw.
(* MANUAL (zd/gzsw/gen/manual.v): tr_flush_block *)
(*     (        ): the brute form (zeta, then gzbrute) cost 27.5 s cold: once the 4-tuple match reduces, the whole
   build_bl_tree (build_tree ..) term stands for s at every use of the second half. Instead each stretch of Trees.v's text
   is a local stage (the next stage named in it), each stage commutes with set_gzhead by gzsolve3, and the 4-tuple is
   destructed into variables between the stages. The lemma's statement is unchanged. *)
(* Trees.v l.623-626: the data type and the two trees *)
Local Definition gzsw2_tfb1p (s : deflate_state) : deflate_state :=
  let s := if Z.eqb (cs_data_type (ds_strm s)) Z_UNKNOWN
           then set_strm s (cset_data_type (ds_strm s) (detect_data_type s)) else s in
  let s := build_tree s TL in
  build_tree s TD.
(* Trees.v l.627-633: the bit-length tree and the three lengths *)
Local Definition gzsw2_tfb1q (s : deflate_state) : deflate_state * Z * Z * Z :=
  let '(s, max_blindex) := build_bl_tree s in
  let opt_lenb := Z.shiftr (wrap64 (ds_opt_len s + 3 + 7)) 3 in
  let static_lenb := Z.shiftr (wrap64 (ds_static_len s + 3 + 7)) 3 in
  let opt_lenb := if Z.leb static_lenb opt_lenb || Z.eqb (ds_strategy s) Z_FIXED
                  then static_lenb else opt_lenb in
  (s, opt_lenb, static_lenb, max_blindex).
(* Trees.v l.620-636: the 4-tuple *)
Local Definition gzsw2_tfb1 (s : deflate_state) (stored_len : Z) : deflate_state * Z * Z * Z :=
  if Z.ltb 0 (ds_level s) then gzsw2_tfb1q (gzsw2_tfb1p s)
  else (s, wrap64 (stored_len + 5), wrap64 (stored_len + 5), 0).
(* Trees.v l.644-646: the dynamic-trees branch *)
Local Definition gzsw2_tfb2d (s : deflate_state) (max_blindex last : Z) : deflate_state :=
  let s := send_bits s (Z.shiftl DYN_TREES 1 + last) 3 in
  let s := send_all_trees s (ds_l_max_code s + 1) (ds_d_max_code s + 1) (max_blindex + 1) in
  compress_block s (ds_dyn_ltree_fc s) (ds_dyn_ltree_dl s) (ds_dyn_dtree_fc s) (ds_dyn_dtree_dl s).
(* Trees.v l.638-646: the block choice *)
Local Definition gzsw2_tfb2a (s : deflate_state) (opt_lenb static_lenb max_blindex : Z) (buf : option Z)
    (stored_len last : Z) : deflate_state :=
  if Z.leb (wrap64 (stored_len + 4)) opt_lenb && (match buf with Some _ => true | None => false end)
  then tr_stored_block s buf stored_len last
  else if Z.eqb static_lenb opt_lenb then
    let s := send_bits s (Z.shiftl STATIC_TREES 1 + last) 3 in
    compress_block s static_ltree_fc static_ltree_dl static_dtree_fc static_dtree_dl
  else gzsw2_tfb2d s max_blindex last.
(* Trees.v l.637-648: the second stage *)
Local Definition gzsw2_tfb2 (s : deflate_state) (opt_lenb static_lenb max_blindex : Z) (buf : option Z)
    (stored_len last : Z) : deflate_state :=
  let s := gzsw2_tfb2a s opt_lenb static_lenb max_blindex buf stored_len last in
  let s := init_block s in
  if negb (Z.eqb last 0) then bi_windup s else s.
Lemma gzsw2_tfb_split : forall s buf stored_len last,
  tr_flush_block s buf stored_len last
  = let '(s', opt_lenb, static_lenb, max_blindex) := gzsw2_tfb1 s stored_len in
    gzsw2_tfb2 s' opt_lenb static_lenb max_blindex buf stored_len last.
Proof.
  intros. cbv beta delta [tr_flush_block gzsw2_tfb1 gzsw2_tfb1p gzsw2_tfb1q gzsw2_tfb2 gzsw2_tfb2a gzsw2_tfb2d].
  reflexivity.
Qed.
Lemma gzsw2_tfb1p_gz : forall s g, gzsw2_tfb1p (set_gzhead s g) = set_gzhead (gzsw2_tfb1p s) g.
Proof. intros; cbv beta iota delta [gzsw2_tfb1p]; gzsolve3 g. Qed.
Lemma gzsw2_tfb1q_gz : forall s g,
  gzsw2_tfb1q (set_gzhead s g) = let '(x, a, b, c) := gzsw2_tfb1q s in (set_gzhead x g, a, b, c).
Proof. intros; cbv beta iota delta [gzsw2_tfb1q]; gzsolve3 g. Qed.
Lemma gzsw2_tfb1_gz : forall s stored_len g,
  gzsw2_tfb1 (set_gzhead s g) stored_len
  = let '(x, a, b, c) := gzsw2_tfb1 s stored_len in (set_gzhead x g, a, b, c).
Proof.
  intros. cbv beta delta [gzsw2_tfb1]. change (ds_level (set_gzhead s g)) with (ds_level s).
  destruct (0 <? ds_level s); [rewrite gzsw2_tfb1p_gz, gzsw2_tfb1q_gz; reflexivity| reflexivity].
Qed.
Lemma gzsw2_tfb2d_gz : forall x c last g,
  gzsw2_tfb2d (set_gzhead x g) c last = set_gzhead (gzsw2_tfb2d x c last) g.
Proof. intros; cbv beta iota delta [gzsw2_tfb2d]; gzsolve3 g. Qed.
Lemma gzsw2_tfb2a_gz : forall x a b c buf stored_len last g,
  gzsw2_tfb2a (set_gzhead x g) a b c buf stored_len last = set_gzhead (gzsw2_tfb2a x a b c buf stored_len last) g.
Proof. intros. cbv beta iota delta [gzsw2_tfb2a]. rewrite gzsw2_tfb2d_gz. gzsolve3 g. Qed.
Lemma gzsw2_tfb2_gz : forall x a b c buf stored_len last g,
  gzsw2_tfb2 (set_gzhead x g) a b c buf stored_len last = set_gzhead (gzsw2_tfb2 x a b c buf stored_len last) g.
Proof.
  intros. cbv beta delta [gzsw2_tfb2]. rewrite gzsw2_tfb2a_gz. cbv zeta.
  gzpush0. destruct (negb (last =? 0)); gzpush0; reflexivity.
Qed.
(** a 4-tuple match over an if: in stages (above) *)
Lemma gzsw_tr_flush_block : forall (s : deflate_state) (buf : option Z) (stored_len : Z) (last : Z) (g : Z),
  tr_flush_block (set_gzhead s g) buf stored_len last = set_gzhead (tr_flush_block s buf stored_len last) g.
Proof.
  intros. rewrite !gzsw2_tfb_split, gzsw2_tfb1_gz.
  destruct (gzsw2_tfb1 s stored_len) as [[[x a] b] c]. cbv beta iota. apply gzsw2_tfb2_gz.
Qed.
#[export] Hint Rewrite gzsw_tr_flush_block : gzsw.

Lemma gzsw_flush_block_only : forall (s : deflate_state) (last : Z) (g : Z),
  flush_block_only (set_gzhead s g) last = set_gzhead (flush_block_only s last) g.
Proof. intros; cbv beta iota delta [flush_block_only]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_flush_block_only : gzsw.
Lemma gzsw_flush_block : forall (s : deflate_state) (last : Z) (g : Z),
  flush_block (set_gzhead s g) last = gzP g (flush_block s last).
Proof. intros; cbv beta iota delta [flush_block]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_flush_block : gzsw.
(* MANUAL (zd/gzsw/gen/manual.v): longest_match_body *)
(*     (        ): the brute form cost 12.7 s cold; in two stages as tr_flush_block above. Statement unchanged. *)
(* DeflateLz.v l.267-286: the compare, the 5-tuple *)
Local Definition gzsw2_lmb1 (s : deflate_state) (cur_match best_len nice_match scan_end1 scan_end : Z)
    : deflate_state * Z * Z * Z * bool :=
  let w := ds_window s in
  let scan := ds_strstart s in
  let mtch := cur_match in
  if negb (Z.eqb (arr_get w (mtch + best_len)) scan_end)
     || negb (Z.eqb (arr_get w (mtch + best_len - 1)) scan_end1)
     || negb (Z.eqb (arr_get w mtch) (arr_get w scan))
     || negb (Z.eqb (arr_get w (mtch + 1)) (arr_get w (scan + 1)))
  then (s, best_len, scan_end1, scan_end, false)
  else
    let strend := scan + MAX_MATCH in
    let scan' := lm_cmp_loop 33%nat w (scan + 2) (mtch + 2) strend in
    let len := MAX_MATCH - (strend - scan') in
    if Z.ltb best_len len then
      let s := set_match_start s cur_match in
      let best_len := len in
      if Z.leb nice_match len then (s, best_len, scan_end1, scan_end, true)
      else (s, best_len, arr_get w (scan + best_len - 1), arr_get w (scan + best_len), false)
    else (s, best_len, scan_end1, scan_end, false).
(* DeflateLz.v l.287-296: the chain step, the 7-tuple *)
Local Definition gzsw2_lmb2 (s : deflate_state) (best_len scan_end1 scan_end : Z) (brk : bool)
    (cur_match chain_length limit : Z) : deflate_state * Z * Z * Z * Z * Z * bool :=
  if brk then (s, best_len, scan_end1, scan_end, cur_match, chain_length, false)
  else
    let cur_match := arr_get (ds_prev s) (Z.land cur_match (ds_w_mask s)) in
    if Z.ltb limit cur_match then
      let chain_length := wrap32 (chain_length - 1) in
      if negb (Z.eqb chain_length 0)
      then (s, best_len, scan_end1, scan_end, cur_match, chain_length, true)
      else (s, best_len, scan_end1, scan_end, cur_match, chain_length, false)
    else (s, best_len, scan_end1, scan_end, cur_match, chain_length, false).
Lemma gzsw2_lmb_split : forall s cur_match chain_length best_len nice_match limit scan_end1 scan_end,
  longest_match_body s cur_match chain_length best_len nice_match limit scan_end1 scan_end
  = let '(s', best_len', scan_end1', scan_end', brk) := gzsw2_lmb1 s cur_match best_len nice_match scan_end1 scan_end in
    gzsw2_lmb2 s' best_len' scan_end1' scan_end' brk cur_match chain_length limit.
Proof. intros. cbv beta zeta delta [longest_match_body gzsw2_lmb1 gzsw2_lmb2]. reflexivity. Qed.
Lemma gzsw2_lmb1_gz : forall s cur_match best_len nice_match scan_end1 scan_end g,
  gzsw2_lmb1 (set_gzhead s g) cur_match best_len nice_match scan_end1 scan_end
  = let '(x, a, b, c, d) := gzsw2_lmb1 s cur_match best_len nice_match scan_end1 scan_end in (set_gzhead x g, a, b, c, d).
Proof. intros; cbv beta iota delta [gzsw2_lmb1]; gzsolve3 g. Qed.
Lemma gzsw2_lmb2_gz : forall x best_len scan_end1 scan_end brk cur_match chain_length limit g,
  gzsw2_lmb2 (set_gzhead x g) best_len scan_end1 scan_end brk cur_match chain_length limit
  = let '(y, a, b, c, d, e, f) := gzsw2_lmb2 x best_len scan_end1 scan_end brk cur_match chain_length limit in
    (set_gzhead y g, a, b, c, d, e, f).
Proof. intros; cbv beta iota delta [gzsw2_lmb2]; gzsolve3 g. Qed.
(** a 7-tuple match over an if: in stages (above) *)
Lemma gzsw_longest_match_body : forall (s : deflate_state) (cur_match : Z) (chain_length : Z) (best_len : Z) (nice_match : Z) (limit : Z) (scan_end1 : Z) (scan_end : Z) (g : Z),
  longest_match_body (set_gzhead s g) cur_match chain_length best_len nice_match limit scan_end1 scan_end = let '(x, y1, y2, y3, y4, y5, y6) := (longest_match_body s cur_match chain_length best_len nice_match limit scan_end1 scan_end) in (set_gzhead x g, y1, y2, y3, y4, y5, y6).
Proof.
  intros. rewrite !gzsw2_lmb_split, gzsw2_lmb1_gz.
  destruct (gzsw2_lmb1 s cur_match best_len nice_match scan_end1 scan_end) as [[[[x a] b] c] d]. cbv beta iota.
  rewrite gzsw2_lmb2_gz.
  destruct (gzsw2_lmb2 x a b c d cur_match chain_length limit) as [[[[[[y a'] b'] c'] d'] e'] f']. reflexivity.
Qed.
#[export] Hint Rewrite gzsw_longest_match_body : gzsw.

(* MANUAL (zd/gzsw/gen/manual.v): lm_proj *)
(** longest_match's loop variables (lm_vars = deflate_state * Z^5): set_gzhead on the state component *)
Definition gzL (g : Z) (x : lm_vars) : lm_vars :=
  let '(s, a, b, c, d, e) := x in (set_gzhead s g, a, b, c, d, e).
Lemma gzsw_lm_lit : forall s a b c d e g, (set_gzhead s g, a, b, c, d, e) = gzL g (s, a, b, c, d, e).
Proof. reflexivity. Qed.
Lemma gzsw_lm_proj : forall (x : lm_vars) (g : Z), lm_proj (gzL g x) = gzP g (lm_proj x).
Proof. intros [[[[[s a] b] c] d] e] g. reflexivity. Qed.
#[export] Hint Rewrite gzsw_lm_proj : gzsw.
(* lm_step / lm_bin need longest_match_body's lemma (generated just before lm_proj, bottom-up) *)
Lemma gzsw_lm_step : forall nm lim (x : lm_vars) (g : Z),
  lm_step nm lim (gzL g x) = let '(y, c) := lm_step nm lim x in (gzL g y, c).
Proof.
  intros nm lim [[[[[s a] b] c] d] e] g. cbv beta iota delta [lm_step gzL].
  rewrite gzsw_longest_match_body.
  destruct (longest_match_body s a b c nm lim d e) as [[[[[[s' b'] d'] e'] a'] b''] k]. reflexivity.
Qed.
Lemma gzsw_lm_bin : forall p nm lim (x : lm_vars) (g : Z),
  lm_bin p nm lim (gzL g x) = let '(y, c) := lm_bin p nm lim x in (gzL g y, c).
Proof.
  induction p as [p IH | p IH |]; intros nm lim x g; cbn [lm_bin].
  - (* xI: one step, then two halves *)
    rewrite gzsw_lm_step. destruct (lm_step nm lim x) as [y c]. cbv beta iota.
    destruct c; [| reflexivity].
    rewrite IH. destruct (lm_bin p nm lim y) as [z c2]. cbv beta iota.
    destruct c2; [| reflexivity].
    rewrite IH. destruct (lm_bin p nm lim z) as [w c3]. reflexivity.
  - (* xO: two halves *)
    rewrite IH. destruct (lm_bin p nm lim x) as [y c]. cbv beta iota.
    destruct c; [| reflexivity].
    rewrite IH. destruct (lm_bin p nm lim y) as [y2 c2]. reflexivity.
  - apply gzsw_lm_step.
Qed.
#[export] Hint Rewrite gzsw_lm_lit gzsw_lm_step gzsw_lm_bin : gzsw.

(* MANUAL (zd/gzsw/gen/manual.v): longest_match_loop *)
Lemma gzsw_longest_match_loop : forall (fuel : nat) (s : deflate_state) (cur_match : Z) (chain_length : Z) (best_len : Z) (nice_match : Z) (limit : Z) (scan_end1 : Z) (scan_end : Z) (g : Z),
  longest_match_loop fuel (set_gzhead s g) cur_match chain_length best_len nice_match limit scan_end1 scan_end = gzP g (longest_match_loop fuel s cur_match chain_length best_len nice_match limit scan_end1 scan_end).
Proof. induction fuel as [|fuel IH]; intros s cur_match chain_length best_len nice_match limit scan_end1 scan_end g;
    cbv beta iota delta [longest_match_loop]; fold longest_match_loop;
    [ reflexivity
    | rewrite gzsw_longest_match_body;
      match goal with |- context [longest_match_body ?a ?b ?c ?d ?e ?f ?h ?i] =>
        destruct (longest_match_body a b c d e f h i) as [[[[[[s' bl] e1] e2] cm] cl] k] end;
      cbv beta iota; destruct k; [apply IH | reflexivity] ]. Qed.
#[export] Hint Rewrite gzsw_longest_match_loop : gzsw.

(* MANUAL (zd/gzsw/gen/manual.v): lm_trips *)
Lemma gzsw_lm_trips : forall (chain_length0 : Z) (s : deflate_state) (cur_match : Z) (chain_length : Z) (best_len : Z) (nice_match : Z) (limit : Z) (scan_end1 : Z) (scan_end : Z) (g : Z),
  lm_trips chain_length0 (set_gzhead s g) cur_match chain_length best_len nice_match limit scan_end1 scan_end = gzP g (lm_trips chain_length0 s cur_match chain_length best_len nice_match limit scan_end1 scan_end).
Proof. intros; cbv beta iota delta [lm_trips]; destruct (chain_length0 =? 0);
  [ rewrite gzsw_lm_lit, gzsw_lm_bin;
    match goal with |- context [lm_bin ?p ?a ?b ?x] => destruct (lm_bin p a b x) as [y c] end;
    cbv beta iota; apply gzsw_lm_proj
  | apply gzsw_longest_match_loop ]. Qed.
#[export] Hint Rewrite gzsw_lm_trips : gzsw.

Lemma gzsw_longest_match : forall (s : deflate_state) (cur_match : Z) (g : Z),
  longest_match (set_gzhead s g) cur_match = gzP g (longest_match s cur_match).
Proof. intros; cbv beta iota delta [longest_match]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_longest_match : gzsw.
Lemma gzsw_sym_buf_set : forall (s : deflate_state) (i : Z) (v : Z) (g : Z),
  sym_buf_set (set_gzhead s g) i v = set_gzhead (sym_buf_set s i v) g.
Proof. intros; cbv beta iota delta [sym_buf_set]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_sym_buf_set : gzsw.
Lemma gzsw_tr_tally_dist : forall (s : deflate_state) (distance : Z) (length : Z) (g : Z),
  tr_tally_dist (set_gzhead s g) distance length = gzP g (tr_tally_dist s distance length).
Proof. intros; cbv beta iota delta [tr_tally_dist]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_tr_tally_dist : gzsw.
Lemma gzsw_tr_tally_lit : forall (s : deflate_state) (c : Z) (g : Z),
  tr_tally_lit (set_gzhead s g) c = gzP g (tr_tally_lit s c).
Proof. intros; cbv beta iota delta [tr_tally_lit]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_tr_tally_lit : gzsw.
