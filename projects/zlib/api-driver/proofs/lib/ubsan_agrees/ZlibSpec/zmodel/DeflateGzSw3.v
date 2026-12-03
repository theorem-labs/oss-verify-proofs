(*              GZH_BLIND chunk 3 (generated; see DeflateGzSw0) *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees TreesTab DeflateLz DeflateBlk Deflate DeflateGz AdlerModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import DeflateGzSw0 DeflateGzSw1 DeflateGzSw2.
Local Open Scope Z_scope.

Lemma gzsw_deflate_fast_body : forall (s : deflate_state) (flush : Z) (g : Z),
  deflate_fast_body (set_gzhead s g) flush = gzP g (deflate_fast_body s flush).
Proof. intros; cbv beta iota delta [deflate_fast_body]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_deflate_fast_body : gzsw.
Lemma gzsw_deflate_fast_loop : forall (fuel : nat) (s : deflate_state) (flush : Z) (g : Z),
  deflate_fast_loop fuel (set_gzhead s g) flush = gzP g (deflate_fast_loop fuel s flush).
Proof. intros fuel; induction fuel as [|fuel IH]; intros s flush g; cbv beta iota delta [deflate_fast_loop]; fold deflate_fast_loop; gzsolve3_ih g IH. Qed.
#[export] Hint Rewrite gzsw_deflate_fast_loop : gzsw.
Lemma gzsw_deflate_tail : forall (s : deflate_state) (flush : Z) (g : Z),
  deflate_tail (set_gzhead s g) flush = gzP g (deflate_tail s flush).
Proof. intros; cbv beta iota delta [deflate_tail]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_deflate_tail : gzsw.
Lemma gzsw_lz_fuel : forall (s : deflate_state) (g : Z),
  lz_fuel (set_gzhead s g) = (lz_fuel s).
Proof. intros; cbv beta iota delta [lz_fuel]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_lz_fuel : gzsw.
Lemma gzsw_deflate_fast : forall (s : deflate_state) (flush : Z) (g : Z),
  deflate_fast (set_gzhead s g) flush = gzP g (deflate_fast s flush).
Proof. intros; cbv beta iota delta [deflate_fast]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_deflate_fast : gzsw.
Lemma gzsw_deflate_huff_body : forall (s : deflate_state) (flush : Z) (g : Z),
  deflate_huff_body (set_gzhead s g) flush = gzP g (deflate_huff_body s flush).
Proof. intros; cbv beta iota delta [deflate_huff_body]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_deflate_huff_body : gzsw.
Lemma gzsw_deflate_huff_loop : forall (fuel : nat) (s : deflate_state) (flush : Z) (g : Z),
  deflate_huff_loop fuel (set_gzhead s g) flush = gzP g (deflate_huff_loop fuel s flush).
Proof. intros fuel; induction fuel as [|fuel IH]; intros s flush g; cbv beta iota delta [deflate_huff_loop]; fold deflate_huff_loop; gzsolve3_ih g IH. Qed.
#[export] Hint Rewrite gzsw_deflate_huff_loop : gzsw.
Lemma gzsw_deflate_huff : forall (s : deflate_state) (flush : Z) (g : Z),
  deflate_huff (set_gzhead s g) flush = gzP g (deflate_huff s flush).
Proof. intros; cbv beta iota delta [deflate_huff]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_deflate_huff : gzsw.
Lemma gzsw_deflate_rle_body : forall (s : deflate_state) (flush : Z) (g : Z),
  deflate_rle_body (set_gzhead s g) flush = gzP g (deflate_rle_body s flush).
Proof. intros; cbv beta iota delta [deflate_rle_body]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_deflate_rle_body : gzsw.
Lemma gzsw_deflate_rle_loop : forall (fuel : nat) (s : deflate_state) (flush : Z) (g : Z),
  deflate_rle_loop fuel (set_gzhead s g) flush = gzP g (deflate_rle_loop fuel s flush).
Proof. intros fuel; induction fuel as [|fuel IH]; intros s flush g; cbv beta iota delta [deflate_rle_loop]; fold deflate_rle_loop; gzsolve3_ih g IH. Qed.
#[export] Hint Rewrite gzsw_deflate_rle_loop : gzsw.
Lemma gzsw_deflate_rle : forall (s : deflate_state) (flush : Z) (g : Z),
  deflate_rle (set_gzhead s g) flush = gzP g (deflate_rle s flush).
Proof. intros; cbv beta iota delta [deflate_rle]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_deflate_rle : gzsw.
Lemma gzsw_deflate_slow_insert : forall (fuel : nat) (s : deflate_state) (max_insert : Z) (g : Z),
  deflate_slow_insert fuel (set_gzhead s g) max_insert = set_gzhead (deflate_slow_insert fuel s max_insert) g.
Proof. intros fuel; induction fuel as [|fuel IH]; intros s max_insert g; cbv beta iota delta [deflate_slow_insert]; fold deflate_slow_insert; gzsolve3_ih g IH. Qed.
#[export] Hint Rewrite gzsw_deflate_slow_insert : gzsw.
Lemma gzsw_deflate_slow_body : forall (s : deflate_state) (flush : Z) (g : Z),
  deflate_slow_body (set_gzhead s g) flush = gzP g (deflate_slow_body s flush).
Proof. intros; cbv beta iota delta [deflate_slow_body]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_deflate_slow_body : gzsw.
Lemma gzsw_deflate_slow_loop : forall (fuel : nat) (s : deflate_state) (flush : Z) (g : Z),
  deflate_slow_loop fuel (set_gzhead s g) flush = gzP g (deflate_slow_loop fuel s flush).
Proof. intros fuel; induction fuel as [|fuel IH]; intros s flush g; cbv beta iota delta [deflate_slow_loop]; fold deflate_slow_loop; gzsolve3_ih g IH. Qed.
#[export] Hint Rewrite gzsw_deflate_slow_loop : gzsw.
Lemma gzsw_deflate_slow : forall (s : deflate_state) (flush : Z) (g : Z),
  deflate_slow (set_gzhead s g) flush = gzP g (deflate_slow s flush).
Proof. intros; cbv beta iota delta [deflate_slow]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_deflate_slow : gzsw.
Lemma gzsw_deflate_stored_body : forall (s : deflate_state) (flush : Z) (min_block : Z) (g : Z),
  deflate_stored_body (set_gzhead s g) flush min_block = let '(x, y1, y2) := (deflate_stored_body s flush min_block) in (set_gzhead x g, y1, y2).
Proof. intros; cbv beta iota delta [deflate_stored_body]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_deflate_stored_body : gzsw.
Lemma gzsw_deflate_stored_loop : forall (fuel : nat) (s : deflate_state) (flush : Z) (min_block : Z) (g : Z),
  deflate_stored_loop fuel (set_gzhead s g) flush min_block = gzP g (deflate_stored_loop fuel s flush min_block).
Proof. intros fuel; induction fuel as [|fuel IH]; intros s flush min_block g; cbv beta iota delta [deflate_stored_loop]; fold deflate_stored_loop; gzsolve3_ih g IH. Qed.
#[export] Hint Rewrite gzsw_deflate_stored_loop : gzsw.
Lemma gzsw_deflate_stored_fin : forall (s : deflate_state) (flush : Z) (g : Z),
  deflate_stored_fin (set_gzhead s g) flush = gzP g (deflate_stored_fin s flush).
Proof. intros; cbv beta iota delta [deflate_stored_fin]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_deflate_stored_fin : gzsw.
Lemma gzsw_deflate_stored_slide : forall (s : deflate_state) (have : Z) (g : Z),
  deflate_stored_slide (set_gzhead s g) have = gzP g (deflate_stored_slide s have).
Proof. intros; cbv beta iota delta [deflate_stored_slide]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_deflate_stored_slide : gzsw.
Lemma gzsw_deflate_stored_mid : forall (s : deflate_state) (flush : Z) (g : Z),
  deflate_stored_mid (set_gzhead s g) flush = gzP g (deflate_stored_mid s flush).
Proof. intros; cbv beta iota delta [deflate_stored_mid]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_deflate_stored_mid : gzsw.
Lemma gzsw_deflate_stored_used : forall (s : deflate_state) (used : Z) (g : Z),
  deflate_stored_used (set_gzhead s g) used = set_gzhead (deflate_stored_used s used) g.
Proof. intros; cbv beta iota delta [deflate_stored_used]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_deflate_stored_used : gzsw.
Lemma gzsw_deflate_stored : forall (s : deflate_state) (flush : Z) (g : Z),
  deflate_stored (set_gzhead s g) flush = gzP g (deflate_stored s flush).
Proof. intros; cbv beta iota delta [deflate_stored]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_deflate_stored : gzsw.
Lemma gzsw_run_compress_func : forall (s : deflate_state) (flush : Z) (g : Z),
  run_compress_func (set_gzhead s g) flush = gzP g (run_compress_func s flush).
Proof. intros; cbv beta iota delta [run_compress_func]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_run_compress_func : gzsw.
Lemma gzsw_tr_align : forall (s : deflate_state) (g : Z),
  tr_align (set_gzhead s g) = set_gzhead (tr_align s) g.
Proof. intros; cbv beta iota delta [tr_align]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_tr_align : gzsw.
Lemma gzsw_deflate_blocks : forall (s : deflate_state) (flush : Z) (g : Z),
  deflate_blocks (set_gzhead s g) flush = gzP g (deflate_blocks s flush).
Proof. intros; cbv beta iota delta [deflate_blocks]; gzsolve3 g. Qed.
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
(** a 3-tuple match over an if whose branch is a let: the brute form with IH, unfolded with zeta *)
Lemma gzsw_str_loop : forall (fuel : nat) (gzh : gz_header) (str : list Z) (s : deflate_state) (beg : Z) (g : Z),
  str_loop fuel gzh str (set_gzhead s g) beg = match (str_loop fuel gzh str s beg) with inl (x, b) => inl (set_gzhead x g, b) | inr x => inr (set_gzhead x g) end.
Proof. intros fuel; induction fuel as [|fuel IH]; intros gzh str s beg g; cbv beta iota zeta delta [str_loop]; fold str_loop; gzbrute_ih IH. Qed.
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
