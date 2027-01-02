(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * M0J.DTotShiftT — W3, the S5 / DS shift lemma, part T (            ,           ;           s2): every function of
      live [Z/Trees.v] (and the compound accessors of [Z/DeflateState.v]) commutes with [shiftS d].

    Value functions read the same through [shiftS d]; state functions return [shiftS d] of the plain call; pair
    functions return [shp d] of it.  Proof shape: unfold one function, let [autorewrite with sh] move [shiftS]
    outward, case on whatever control flow is left, and close by conversion.
    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith Lia List Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.DTotShiftK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LetStep.
Import ListNotations.

Local Open Scope Z_scope.

(** rewrite matches by head constant only: [set_Code := set_Freq], [tr_flush_bits := bi_flush s] and the like must
    not be rewritten into each other *)
Set Keyed Unification.

(** ** 0. The tactic *)

Ltac sh_destr :=
  match goal with
  | |- context [match ?p with pair _ _ => _ end] =>
      match p with context [if ?c then _ else _] =>
        lazymatch c with true => fail | false => fail | _ => destruct c end end
  | |- context [match ?p with pair _ _ => _ end] =>
      lazymatch p with
      | (_, _) => fail
      | context [match _ with pair _ _ => _ end] => fail
      | context [if _ then _ else _] => fail
      | _ => destruct p
      end
  | |- context [match ?o with Some _ => _ | None => _ end] => lazymatch o with Some _ => fail | None => fail
                                                                       | _ => destruct o end
  | |- context [if ?c then _ else _] => lazymatch c with true => fail | false => fail | _ => destruct c end
  | t : tree_id |- _ => destruct t
  end.

Ltac sh_norm := autorewrite with sh; try unfold shp; cbn [fst snd].

Ltac sh_refl := match goal with |- ?a = ?a => reflexivity end.

Ltac sh_go := repeat (first [progress sh_norm | sh_destr]); try sh_refl.

Ltac sh_go_ih H := repeat (first [progress sh_norm | progress (rewrite ?H) | sh_destr]); try sh_refl.

(** One let at a time ([LetStep.lock_step]): a let value on the shifted state is the shift of the value on the state,
    and the rest of the body sees a variable.  [sh_lets_ih] also rewrites with an induction hypothesis. *)
Ltac sh_lets d := lock_step (shiftS d) (shc d) ltac:(autorewrite with sh; unfold shp; cbn [fst snd]; sh_refl).
Ltac sh_lets_ih d H :=
  lock_step (shiftS d) (shc d) ltac:(autorewrite with sh; unfold shp; cbn [fst snd]; rewrite ?H; sh_refl).

(** ** 1. DeflateState's compound accessors *)

Lemma shv_tree_fc : forall d s t, tree_fc (shiftS d s) t = tree_fc s t. Proof. intros d s []; reflexivity. Qed.
Lemma shv_tree_dl : forall d s t, tree_dl (shiftS d s) t = tree_dl s t. Proof. intros d s []; reflexivity. Qed.
Lemma shv_Freq : forall d s t n, Freq (shiftS d s) t n = Freq s t n. Proof. intros d s [] n; reflexivity. Qed.
Lemma shv_Code : forall d s t n, Code (shiftS d s) t n = Code s t n. Proof. intros d s [] n; reflexivity. Qed.
Lemma shv_Dad : forall d s t n, Dad (shiftS d s) t n = Dad s t n. Proof. intros d s [] n; reflexivity. Qed.
Lemma shv_Len : forall d s t n, Len (shiftS d s) t n = Len s t n. Proof. intros d s [] n; reflexivity. Qed.
Lemma shv_max_code : forall d s t, max_code (shiftS d s) t = max_code s t. Proof. intros d s []; reflexivity. Qed.
Lemma shv_sym_buf_get : forall d s i, sym_buf_get (shiftS d s) i = sym_buf_get s i. Proof. reflexivity. Qed.

Lemma sh_set_tree_fc : forall d s t a, set_tree_fc (shiftS d s) t a = shiftS d (set_tree_fc s t a).
Proof. intros d s [] a; reflexivity. Qed.
Lemma sh_set_tree_dl : forall d s t a, set_tree_dl (shiftS d s) t a = shiftS d (set_tree_dl s t a).
Proof. intros d s [] a; reflexivity. Qed.
Lemma sh_set_Freq : forall d s t n v, set_Freq (shiftS d s) t n v = shiftS d (set_Freq s t n v).
Proof. intros d s [] n v; reflexivity. Qed.
Lemma sh_set_Code : forall d s t n v, set_Code (shiftS d s) t n v = shiftS d (set_Code s t n v).
Proof. intros d s [] n v; reflexivity. Qed.
Lemma sh_set_Dad : forall d s t n v, set_Dad (shiftS d s) t n v = shiftS d (set_Dad s t n v).
Proof. intros d s [] n v; reflexivity. Qed.
Lemma sh_set_Len : forall d s t n v, set_Len (shiftS d s) t n v = shiftS d (set_Len s t n v).
Proof. intros d s [] n v; reflexivity. Qed.
Lemma sh_set_max_code : forall d s t v, set_max_code (shiftS d s) t v = shiftS d (set_max_code s t v).
Proof. intros d s [] v; reflexivity. Qed.
Lemma sh_sym_buf_set : forall d s i v, sym_buf_set (shiftS d s) i v = shiftS d (sym_buf_set s i v).
Proof. reflexivity. Qed.
Lemma sh_put_byte : forall d s c, put_byte (shiftS d s) c = shiftS d (put_byte s c).
Proof. reflexivity. Qed.

Global Hint Rewrite shv_tree_fc shv_tree_dl shv_Freq shv_Code shv_Dad shv_Len shv_max_code shv_sym_buf_get
  sh_set_tree_fc sh_set_tree_dl sh_set_Freq sh_set_Code sh_set_Dad sh_set_Len sh_set_max_code sh_sym_buf_set
  sh_put_byte : sh.

(** ** 2. Trees.v, the small functions *)

Lemma shv_heap_get : forall d s i, heap_get (shiftS d s) i = heap_get s i. Proof. reflexivity. Qed.
Lemma shv_depth_get : forall d s i, depth_get (shiftS d s) i = depth_get s i. Proof. reflexivity. Qed.
Lemma shv_bl_count_get : forall d s i, bl_count_get (shiftS d s) i = bl_count_get s i. Proof. reflexivity. Qed.
Lemma shv_smaller : forall d s t n m, smaller (shiftS d s) t n m = smaller s t n m.
Proof. intros d s [] n m; reflexivity. Qed.
Lemma sh_heap_set : forall d s i v, heap_set (shiftS d s) i v = shiftS d (heap_set s i v). Proof. reflexivity. Qed.
Lemma sh_depth_set : forall d s i v, depth_set (shiftS d s) i v = shiftS d (depth_set s i v). Proof. reflexivity. Qed.
Lemma sh_bl_count_set : forall d s i v, bl_count_set (shiftS d s) i v = shiftS d (bl_count_set s i v).
Proof. reflexivity. Qed.
Lemma sh_put_short : forall d s w, put_short (shiftS d s) w = shiftS d (put_short s w). Proof. reflexivity. Qed.

Global Hint Rewrite shv_heap_get shv_depth_get shv_bl_count_get shv_smaller sh_heap_set sh_depth_set
  sh_bl_count_set sh_put_short : sh.

Local Opaque shiftS shc.

Lemma sh_bi_flush : forall d s, bi_flush (shiftS d s) = shiftS d (bi_flush s).
Proof. intros d s. unfold bi_flush. sh_go. Qed.

Lemma sh_bi_windup : forall d s, bi_windup (shiftS d s) = shiftS d (bi_windup s).
Proof. intros d s. unfold bi_windup. sh_go. Qed.

Lemma sh_send_bits : forall d s v l, send_bits (shiftS d s) v l = shiftS d (send_bits s v l).
Proof. intros d s v l. unfold send_bits. sh_go. Qed.

Global Hint Rewrite sh_bi_flush sh_bi_windup sh_send_bits : sh.

Lemma sh_send_code : forall d s c a b, send_code (shiftS d s) c a b = shiftS d (send_code s c a b).
Proof. intros. unfold send_code. sh_go. Qed.
Lemma sh_send_dcode : forall d s c t, send_dcode (shiftS d s) c t = shiftS d (send_dcode s c t).
Proof. intros. unfold send_dcode. sh_go. Qed.
Lemma sh_init_block : forall d s, init_block (shiftS d s) = shiftS d (init_block s).
Proof. intros. unfold init_block. sh_go. Qed.
Global Hint Rewrite sh_send_code sh_send_dcode sh_init_block : sh.
Lemma sh_tr_init : forall d s, tr_init (shiftS d s) = shiftS d (tr_init s).
Proof. intros. unfold tr_init. sh_go. Qed.

Global Hint Rewrite sh_tr_init : sh.

(** ** 3. The heap and the code lengths *)

Lemma sh_pqdownheap_loop : forall n d s t v k j,
  pqdownheap_loop n (shiftS d s) t v k j = shp d (pqdownheap_loop n s t v k j).
Proof.
  induction n as [|n IH]; intros d s t v k j; cbn [pqdownheap_loop]; [reflexivity|]. sh_go_ih IH.
Qed.
Global Hint Rewrite sh_pqdownheap_loop : sh.

Lemma sh_pqdownheap : forall d s t k, pqdownheap (shiftS d s) t k = shiftS d (pqdownheap s t k).
Proof. intros. unfold pqdownheap. sh_go. Qed.
Global Hint Rewrite sh_pqdownheap : sh.

Local Ltac sh_norm ::= repeat (progress (rewrite ?sh_bl_count_set, ?shv_bl_count_get, ?shv_heap_get, ?sh_set_Len, ?shv_Len, ?shv_Dad, ?shv_Freq, ?shs_static_len, ?shg_static_len, ?shs_opt_len, ?shg_opt_len)); try unfold shp; cbn [fst snd].
Lemma sh_gen_bitlen_loop1 : forall n d s t mc b ml h o,
  gen_bitlen_loop1 n (shiftS d s) t mc b ml h o = shp d (gen_bitlen_loop1 n s t mc b ml h o).
Proof.
  induction n as [|n IH]; intros d s t mc b ml h o; cbn [gen_bitlen_loop1]; [reflexivity|]. sh_go_ih IH.
Qed.

Local Ltac sh_norm ::= autorewrite with sh; try unfold shp; cbn [fst snd].

Lemma shv_gen_bitlen_find : forall n d s b, gen_bitlen_find n (shiftS d s) b = gen_bitlen_find n s b.
Proof. induction n as [|n IH]; intros d s b; cbn [gen_bitlen_find]; [reflexivity|]. rewrite IH. reflexivity. Qed.
Global Hint Rewrite sh_gen_bitlen_loop1 shv_gen_bitlen_find : sh.

Lemma sh_gen_bitlen_loop2 : forall n d s ml o,
  gen_bitlen_loop2 n (shiftS d s) ml o = shiftS d (gen_bitlen_loop2 n s ml o).
Proof.
  induction n as [|n IH]; intros d s ml o; cbn [gen_bitlen_loop2]; [reflexivity|]. sh_go_ih IH.
Qed.

Lemma sh_gen_bitlen_loop3i : forall n d s t mc bits k h,
  gen_bitlen_loop3i n (shiftS d s) t mc bits k h = shp d (gen_bitlen_loop3i n s t mc bits k h).
Proof.
  induction n as [|n IH]; intros d s t mc bits k h; cbn [gen_bitlen_loop3i]; [reflexivity|]. sh_go_ih IH.
Qed.
Global Hint Rewrite sh_gen_bitlen_loop2 sh_gen_bitlen_loop3i : sh.

Lemma sh_gen_bitlen_loop3 : forall n d s t mc bits h,
  gen_bitlen_loop3 n (shiftS d s) t mc bits h = shiftS d (gen_bitlen_loop3 n s t mc bits h).
Proof.
  induction n as [|n IH]; intros d s t mc bits h; cbn [gen_bitlen_loop3]; [reflexivity|]. sh_go_ih IH.
Qed.
Global Hint Rewrite sh_gen_bitlen_loop3 : sh.

Local Ltac sh_norm ::= repeat (progress (rewrite ?sh_gen_bitlen_loop3, ?sh_gen_bitlen_loop2, ?sh_gen_bitlen_loop1, ?shv_heap_get, ?sh_set_Len, ?shv_max_code, ?shg_heap_max, ?shs_bl_count, ?shg_bl_count)); try unfold shp; cbn [fst snd].
Lemma sh_gen_bitlen : forall d s t, gen_bitlen (shiftS d s) t = shiftS d (gen_bitlen s t).
Proof. intros. unfold gen_bitlen. sh_go. Qed.
Local Ltac sh_norm ::= autorewrite with sh; try unfold shp; cbn [fst snd].
Global Hint Rewrite sh_gen_bitlen : sh.

Lemma sh_gen_codes_loop2 : forall n d s t nc mc k,
  gen_codes_loop2 n (shiftS d s) t nc mc k = shiftS d (gen_codes_loop2 n s t nc mc k).
Proof.
  induction n as [|n IH]; intros d s t nc mc k; cbn [gen_codes_loop2]; [reflexivity|]. sh_go_ih IH.
Qed.
Global Hint Rewrite sh_gen_codes_loop2 : sh.

Lemma sh_gen_codes : forall d s t mc, gen_codes (shiftS d s) t mc = shiftS d (gen_codes s t mc).
Proof. intros. unfold gen_codes. sh_go. Qed.
Global Hint Rewrite sh_gen_codes : sh.

(** ** 4. The trees *)

Lemma sh_build_tree_loop1 : forall n d s t e k mc,
  build_tree_loop1 n (shiftS d s) t e k mc = shp d (build_tree_loop1 n s t e k mc).
Proof.
  induction n as [|n IH]; intros d s t e k mc; cbn [build_tree_loop1]; [reflexivity|]. sh_go_ih IH.
Qed.
Local Ltac sh_norm ::= repeat (progress (rewrite ?sh_depth_set, ?sh_heap_set, ?sh_set_Freq, ?shs_static_len, ?shg_static_len, ?shs_opt_len, ?shg_opt_len, ?shs_heap_len, ?shg_heap_len)); try unfold shp; cbn [fst snd].
Lemma sh_build_tree_loop2 : forall n d s t mc,
  build_tree_loop2 n (shiftS d s) t mc = shp d (build_tree_loop2 n s t mc).
Proof.
  induction n as [|n IH]; intros d s t mc; cbn [build_tree_loop2]; [reflexivity|]. sh_go_ih IH.
Qed.
Local Ltac sh_norm ::= autorewrite with sh; try unfold shp; cbn [fst snd].
Lemma sh_build_tree_loop3 : forall n d s t k,
  build_tree_loop3 n (shiftS d s) t k = shiftS d (build_tree_loop3 n s t k).
Proof.
  induction n as [|n IH]; intros d s t k; cbn [build_tree_loop3]; [reflexivity|]. sh_go_ih IH.
Qed.
Local Ltac sh_norm ::= repeat (progress (rewrite ?sh_pqdownheap, ?sh_depth_set, ?sh_heap_set, ?shv_depth_get, ?shv_heap_get, ?sh_set_Dad, ?sh_set_Freq, ?shv_Freq, ?shs_heap_max, ?shg_heap_max, ?shs_heap_len, ?shg_heap_len)); try unfold shp; cbn [fst snd].
Lemma sh_build_tree_loop4 : forall n d s t k,
  build_tree_loop4 n (shiftS d s) t k = shiftS d (build_tree_loop4 n s t k).
Proof.
  induction n as [|n IH]; intros d s t k; [reflexivity|].
  cbv beta iota delta [build_tree_loop4]. fold build_tree_loop4. sh_lets_ih d IH.
Qed.
Local Ltac sh_norm ::= autorewrite with sh; try unfold shp; cbn [fst snd].
Global Hint Rewrite sh_build_tree_loop1 sh_build_tree_loop2 sh_build_tree_loop3 sh_build_tree_loop4 : sh.

Local Ltac sh_norm ::= repeat (progress (rewrite ?sh_build_tree_loop4, ?sh_build_tree_loop3, ?sh_build_tree_loop2, ?sh_build_tree_loop1, ?sh_gen_codes, ?sh_gen_bitlen, ?sh_heap_set, ?shv_heap_get, ?sh_set_max_code, ?shs_heap_max, ?shg_heap_max, ?shs_heap_len, ?shg_heap_len)); try unfold shp; cbn [fst snd].
Lemma sh_build_tree : forall d s t, build_tree (shiftS d s) t = shiftS d (build_tree s t).
Proof. intros. cbv beta delta [build_tree]. sh_lets d. Qed.
Local Ltac sh_norm ::= autorewrite with sh; try unfold shp; cbn [fst snd].
Global Hint Rewrite sh_build_tree : sh.

Lemma sh_scan_tree_loop : forall n d s t mc k pl nl c xc nc,
  scan_tree_loop n (shiftS d s) t mc k pl nl c xc nc = shiftS d (scan_tree_loop n s t mc k pl nl c xc nc).
Proof.
  induction n as [|n IH]; intros d s t mc k pl nl c xc nc; cbn [scan_tree_loop]; [reflexivity|].
  sh_go_ih IH.
Qed.
Global Hint Rewrite sh_scan_tree_loop : sh.

Lemma sh_scan_tree : forall d s t mc, scan_tree (shiftS d s) t mc = shiftS d (scan_tree s t mc).
Proof. intros. unfold scan_tree. sh_go. Qed.

Lemma sh_send_tree_rep : forall n d s cl c, send_tree_rep n (shiftS d s) cl c = shiftS d (send_tree_rep n s cl c).
Proof.
  induction n as [|n IH]; intros d s cl c; cbn [send_tree_rep]; [reflexivity|]. sh_go_ih IH.
Qed.
Global Hint Rewrite sh_scan_tree sh_send_tree_rep : sh.

Lemma sh_send_tree_loop : forall n d s t mc k pl nl c xc nc,
  send_tree_loop n (shiftS d s) t mc k pl nl c xc nc = shiftS d (send_tree_loop n s t mc k pl nl c xc nc).
Proof.
  induction n as [|n IH]; intros d s t mc k pl nl c xc nc; cbn [send_tree_loop]; [reflexivity|].
  sh_go_ih IH.
Qed.
Global Hint Rewrite sh_send_tree_loop : sh.

Lemma sh_send_tree : forall d s t mc, send_tree (shiftS d s) t mc = shiftS d (send_tree s t mc).
Proof. intros. unfold send_tree. sh_go. Qed.

Lemma shv_build_bl_tree_loop : forall n d s k, build_bl_tree_loop n (shiftS d s) k = build_bl_tree_loop n s k.
Proof.
  induction n as [|n IH]; intros d s k; cbn [build_bl_tree_loop]; [reflexivity|]. sh_go_ih IH.
Qed.
Global Hint Rewrite sh_send_tree shv_build_bl_tree_loop : sh.

Lemma sh_build_bl_tree : forall d s, build_bl_tree (shiftS d s) = shp d (build_bl_tree s).
Proof. intros. unfold build_bl_tree. sh_go. Qed.

Lemma sh_send_all_trees_loop : forall n d s b r,
  send_all_trees_loop n (shiftS d s) b r = shiftS d (send_all_trees_loop n s b r).
Proof.
  induction n as [|n IH]; intros d s b r; cbn [send_all_trees_loop]; [reflexivity|]. sh_go_ih IH.
Qed.
Global Hint Rewrite sh_build_bl_tree sh_send_all_trees_loop : sh.

Lemma sh_send_all_trees : forall d s l dc b, send_all_trees (shiftS d s) l dc b = shiftS d (send_all_trees s l dc b).
Proof. intros. unfold send_all_trees. sh_go. Qed.

Lemma sh_tr_stored_block : forall d s b n l, tr_stored_block (shiftS d s) b n l = shiftS d (tr_stored_block s b n l).
Proof. intros. unfold tr_stored_block. sh_go. Qed.

Lemma sh_tr_flush_bits : forall d s, tr_flush_bits (shiftS d s) = shiftS d (tr_flush_bits s).
Proof. intros. unfold tr_flush_bits. sh_go. Qed.

Local Ltac sh_norm ::= repeat (progress (rewrite ?sh_send_code, ?sh_send_bits, ?sh_bi_flush)); try unfold shp; cbn [fst snd].
Lemma sh_tr_align : forall d s, tr_align (shiftS d s) = shiftS d (tr_align s).
Proof. intros. cbv beta delta [tr_align]. sh_lets d. Qed.
Local Ltac sh_norm ::= autorewrite with sh; try unfold shp; cbn [fst snd].
Global Hint Rewrite sh_send_all_trees sh_tr_stored_block sh_tr_flush_bits sh_tr_align : sh.

(** ** 5. The block body, the data type, the block flush, the tallies *)

Local Ltac sh_norm ::= repeat (progress (rewrite ?sh_send_code, ?sh_send_bits, ?shv_sym_buf_get)); try unfold shp; cbn [fst snd].
Lemma sh_compress_block_sym : forall d s a b c e x,
  compress_block_sym (shiftS d s) a b c e x = shp d (compress_block_sym s a b c e x).
Proof. intros. cbv beta delta [compress_block_sym]. sh_lets d. Qed.
Local Ltac sh_norm ::= autorewrite with sh; try unfold shp; cbn [fst snd].
Global Hint Rewrite sh_compress_block_sym : sh.

Lemma sh_compress_block_loop : forall n d s a b c e x,
  compress_block_loop n (shiftS d s) a b c e x = shiftS d (compress_block_loop n s a b c e x).
Proof.
  induction n as [|n IH]; intros d s a b c e x; cbn [compress_block_loop]; [reflexivity|]. sh_go_ih IH.
Qed.
Global Hint Rewrite sh_compress_block_loop : sh.

Lemma sh_compress_block : forall d s a b c e, compress_block (shiftS d s) a b c e = shiftS d (compress_block s a b c e).
Proof. intros. unfold compress_block. sh_go. Qed.

Lemma shv_detect_loop1 : forall n d s k m, detect_loop1 n (shiftS d s) k m = detect_loop1 n s k m.
Proof.
  induction n as [|n IH]; intros d s k m; cbn [detect_loop1]; [reflexivity|]. sh_go_ih IH.
Qed.
Lemma shv_detect_loop2 : forall n d s k, detect_loop2 n (shiftS d s) k = detect_loop2 n s k.
Proof.
  induction n as [|n IH]; intros d s k; cbn [detect_loop2]; [reflexivity|]. sh_go_ih IH.
Qed.
Global Hint Rewrite sh_compress_block shv_detect_loop1 shv_detect_loop2 : sh.

Lemma shv_detect_data_type : forall d s, detect_data_type (shiftS d s) = detect_data_type s.
Proof. intros. unfold detect_data_type. sh_go. Qed.
Global Hint Rewrite shv_detect_data_type : sh.

Local Ltac sh_norm ::= repeat (progress (rewrite ?sh_compress_block, ?sh_tr_stored_block, ?sh_send_all_trees, ?sh_build_bl_tree, ?sh_build_tree, ?sh_init_block, ?sh_send_bits, ?sh_bi_windup, ?shg_static_len, ?shg_opt_len, ?shg_d_max_code, ?shg_l_max_code, ?shg_dyn_dtree_dl, ?shg_dyn_dtree_fc, ?shg_dyn_ltree_dl, ?shg_dyn_ltree_fc, ?shg_strategy)); try unfold shp; cbn [fst snd].
Lemma sh_tr_flush_block : forall d s b n l, tr_flush_block (shiftS d s) b n l = shiftS d (tr_flush_block s b n l).
Proof.
  intros. cbv beta delta [tr_flush_block]. sh_lets d.
Qed.

Local Ltac sh_norm ::= autorewrite with sh; try unfold shp; cbn [fst snd].

Local Ltac sh_norm ::= repeat (progress (rewrite ?sh_sym_buf_set, ?sh_set_Freq, ?shv_Freq, ?shg_sym_end, ?shs_sym_next, ?shg_sym_next)); try unfold shp; cbn [fst snd].
Lemma sh_tr_tally_lit : forall d s c, tr_tally_lit (shiftS d s) c = shp d (tr_tally_lit s c).
Proof. intros. unfold tr_tally_lit. sh_go. Qed.

Local Ltac sh_norm ::= autorewrite with sh; try unfold shp; cbn [fst snd].

Local Ltac sh_norm ::= repeat (progress (rewrite ?sh_sym_buf_set, ?sh_set_Freq, ?shv_Freq, ?shg_sym_end, ?shs_sym_next, ?shg_sym_next)); try unfold shp; cbn [fst snd].
Lemma sh_tr_tally_dist : forall d s a b, tr_tally_dist (shiftS d s) a b = shp d (tr_tally_dist s a b).
Proof. intros. unfold tr_tally_dist. sh_go. Qed.

Local Ltac sh_norm ::= autorewrite with sh; try unfold shp; cbn [fst snd].

Local Ltac sh_norm ::= repeat (progress (rewrite ?sh_sym_buf_set, ?sh_set_Freq, ?shv_Freq, ?shs_matches, ?shg_matches, ?shg_sym_end, ?shs_sym_next, ?shg_sym_next)); try unfold shp; cbn [fst snd].
Lemma sh_tr_tally : forall d s a b, tr_tally (shiftS d s) a b = shp d (tr_tally s a b).
Proof. intros. cbv beta delta [tr_tally]. sh_lets d. Qed.
Local Ltac sh_norm ::= autorewrite with sh; try unfold shp; cbn [fst snd].
Global Hint Rewrite sh_tr_flush_block sh_tr_tally_lit sh_tr_tally_dist sh_tr_tally : sh.
