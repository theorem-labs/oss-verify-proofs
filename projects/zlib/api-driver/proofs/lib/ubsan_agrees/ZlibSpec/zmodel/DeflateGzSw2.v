(*              GZH_BLIND chunk 2 (generated; see DeflateGzSw0) *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees TreesTab DeflateLz DeflateBlk Deflate DeflateGz AdlerModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import DeflateGzSw0 DeflateGzSw1.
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
Proof. intros; cbv beta iota delta [detect_data_type]; gzsolve3 g. Qed.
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
Lemma gzsw_tr_stored_block : forall (s : deflate_state) (buf : option Z) (stored_len : Z) (last : Z) (g : Z),
  tr_stored_block (set_gzhead s g) buf stored_len last = set_gzhead (tr_stored_block s buf stored_len last) g.
Proof. intros; cbv beta iota delta [tr_stored_block]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_tr_stored_block : gzsw.
(* MANUAL (zd/gzsw/gen/manual.v): tr_flush_block *)
(** a 4-tuple match over an if: the brute form, unfolded with zeta *)
Lemma gzsw_tr_flush_block : forall (s : deflate_state) (buf : option Z) (stored_len : Z) (last : Z) (g : Z),
  tr_flush_block (set_gzhead s g) buf stored_len last = set_gzhead (tr_flush_block s buf stored_len last) g.
Proof. intros; cbv beta iota zeta delta [tr_flush_block]; gzbrute. Qed.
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
(** a 7-tuple match over an if (the walk pairs 2-tuples only): the brute form, unfolded with zeta *)
Lemma gzsw_longest_match_body : forall (s : deflate_state) (cur_match : Z) (chain_length : Z) (best_len : Z) (nice_match : Z) (limit : Z) (scan_end1 : Z) (scan_end : Z) (g : Z),
  longest_match_body (set_gzhead s g) cur_match chain_length best_len nice_match limit scan_end1 scan_end = let '(x, y1, y2, y3, y4, y5, y6) := (longest_match_body s cur_match chain_length best_len nice_match limit scan_end1 scan_end) in (set_gzhead x g, y1, y2, y3, y4, y5, y6).
Proof. intros; cbv beta iota zeta delta [longest_match_body]; gzbrute. Qed.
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
