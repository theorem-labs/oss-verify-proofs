(*         (Part D, FG (C),           ): the gzhead transfer of DeflInst6x's SAFE predicates, part 2: FB6 (the flush
   block's safety: fb_safe with its send / compress / build_tree conditions, tfb_keeps, cty, FBS) reads no gzhead.
   `P (set_gzhead s g) <-> P s` for each predicate, by ZdGzkTac's congruence walk over             's gzsw base; the
   Fixpoint predicates by induction on their fuel. NEW. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel ScanModel SendModel CompressModel BuildTreeModel GenBitlenModel
  RefSendTree3 RefSendTree4 RefFlushBlk9 RefFlushBlk11 DeflateInvKeep OverlayFBS RefDeflFastOk FB6
  DeflateGzSw0 DeflateGzSw1 DeflateGzSw2 DeflateGzSw3 DeflateGzSw4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdGzkTac ZdGzkBtU.
Import ListNotations.
Local Open Scope Z_scope.

(** ** the send / compress layer *)

Lemma sbs_run_gz : forall cs s g, sbs_run (set_gzhead s g) cs = set_gzhead (sbs_run s cs) g.
Proof. induction cs as [|[v l] cs IH]; intros s g; cbn; [reflexivity|]. rewrite gzsw_send_bits. apply IH. Qed.

Lemma BINV_gz : forall PBL s g, BINV PBL (set_gzhead s g) <-> BINV PBL s.
Proof. intros. unfold BINV. autorewrite with gzsw. reflexivity. Qed.
Lemma sb_room_gz : forall PBL s l g, sb_room PBL (set_gzhead s g) l <-> sb_room PBL s l.
Proof. intros. unfold sb_room. autorewrite with gzsw. reflexivity. Qed.
Lemma PBB_gz : forall s g, PBB (set_gzhead s g) <-> PBB s.
Proof. intros. unfold PBB. autorewrite with gzsw. reflexivity. Qed.
#[export] Hint Rewrite sbs_run_gz BINV_gz sb_room_gz PBB_gz : gzk.

Lemma sbs_ok_gz : forall PBL cs s g, sbs_ok PBL (set_gzhead s g) cs <-> sbs_ok PBL s cs.
Proof.
  intros PBL cs. induction cs as [|[v l] cs IH]; intros s g; cbn [sbs_ok]; [tauto|].
  rewrite gzsw_send_bits, IH, sb_room_gz. tauto.
Qed.
#[export] Hint Rewrite sbs_ok_gz : gzk.

Lemma sym_lc_gz : forall s g sx, sym_lc (set_gzhead s g) sx = sym_lc s sx.
Proof. intros. unfold sym_lc. autorewrite with gzsw. reflexivity. Qed.
Lemma sym_dist_gz : forall s g sx, sym_dist (set_gzhead s g) sx = sym_dist s sx.
Proof. intros. unfold sym_dist, sym_d0, sym_d1. autorewrite with gzsw. reflexivity. Qed.
Lemma sym_calls_gz : forall s g lfc ldl dfc ddl sx,
  sym_calls (set_gzhead s g) lfc ldl dfc ddl sx = sym_calls s lfc ldl dfc ddl sx.
Proof. intros. unfold sym_calls. rewrite ?sym_lc_gz, ?sym_dist_gz. reflexivity. Qed.
#[export] Hint Rewrite sym_lc_gz sym_dist_gz sym_calls_gz : gzk.

Lemma sym_ok_gz : forall PBL s g lfc ldl dfc ddl sx,
  sym_ok PBL (set_gzhead s g) lfc ldl dfc ddl sx <-> sym_ok PBL s lfc ldl dfc ddl sx.
Proof. intros. cbv beta delta [sym_ok]. gzkf g. Qed.
#[export] Hint Rewrite sym_ok_gz : gzk.

Lemma cb_ok_gz : forall PBL n s g lfc ldl dfc ddl sx,
  cb_ok PBL n (set_gzhead s g) lfc ldl dfc ddl sx <-> cb_ok PBL n s lfc ldl dfc ddl sx.
Proof.
  intros PBL n. induction n as [|n IH]; intros s g lfc ldl dfc ddl sx; cbn [cb_ok]; [tauto|]. gzkf_ih g IH.
Qed.
#[export] Hint Rewrite cb_ok_gz : gzk.

Lemma compress_block_ok_gz : forall PBL s g lfc ldl dfc ddl,
  compress_block_ok PBL (set_gzhead s g) lfc ldl dfc ddl <-> compress_block_ok PBL s lfc ldl dfc ddl.
Proof. intros. cbv beta delta [compress_block_ok]. gzkf g. Qed.
#[export] Hint Rewrite compress_block_ok_gz : gzk.

(** ** the tree sends *)

Lemma sat_ok_gz : forall PBL f s g b r, sat_ok PBL f (set_gzhead s g) b r <-> sat_ok PBL f s b r.
Proof. intros PBL f. induction f as [|f IH]; intros s g b r; cbn [sat_ok]; [tauto|]. gzkf_ih g IH. Qed.
#[export] Hint Rewrite sat_ok_gz : gzk.

Lemma blc_gz : forall s g c, blc (set_gzhead s g) c = blc s c.
Proof. intros. unfold blc. autorewrite with gzsw. reflexivity. Qed.
Lemma st_calls_gz : forall s g mn cl pl cnt, st_calls (set_gzhead s g) mn cl pl cnt = st_calls s mn cl pl cnt.
Proof. intros. unfold st_calls. rewrite ?blc_gz. reflexivity. Qed.
#[export] Hint Rewrite blc_gz st_calls_gz : gzk.

Lemma send_tree_ok_gz : forall PBL f s g t mc n pl nl cnt mx mn,
  send_tree_ok PBL f (set_gzhead s g) t mc n pl nl cnt mx mn <-> send_tree_ok PBL f s t mc n pl nl cnt mx mn.
Proof.
  intros PBL f. induction f as [|f IH]; intros s g t mc n pl nl cnt mx mn; cbn [send_tree_ok]; [tauto|]. gzkf_ih g IH.
Qed.
#[export] Hint Rewrite send_tree_ok_gz : gzk.

Lemma send_tree_safe_gz : forall PBL ds t mc g,
  send_tree_safe PBL (set_gzhead ds g) t mc <-> send_tree_safe PBL ds t mc.
Proof. intros. unfold send_tree_safe, OK, RefSendTree3.cnts0. autorewrite with gzsw gzk. reflexivity. Qed.
#[export] Hint Rewrite send_tree_safe_gz : gzk.

(** ** fb_safe's stages *)

Lemma stat_ok_gz : forall PBL X g last, stat_ok PBL (set_gzhead X g) last <-> stat_ok PBL X last.
Proof. intros. cbv beta delta [stat_ok]. gzkf g. Qed.
Lemma sto_ok_gz : forall PBL ds X g buf len last,
  sto_ok PBL (set_gzhead ds g) (set_gzhead X g) buf len last <-> sto_ok PBL ds X buf len last.
Proof. intros. cbv beta delta [sto_ok]. gzkf g. Qed.
Lemma tail_ok_gz : forall PBL X g last,
  RefFlushBlk11.tail_ok PBL (set_gzhead X g) last <-> RefFlushBlk11.tail_ok PBL X last.
Proof. intros. cbv beta delta [RefFlushBlk11.tail_ok]. gzkf g. Qed.
Lemma dyn_ok_gz : forall PBL last X g mb, dyn_ok PBL last (set_gzhead X g) mb <-> dyn_ok PBL last X mb.
Proof. intros. cbv beta delta [dyn_ok]. gzkf g. Qed.
#[export] Hint Rewrite stat_ok_gz sto_ok_gz tail_ok_gz dyn_ok_gz bt_safe_gz : gzk.

