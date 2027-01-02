(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefDeflateDictM.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 3 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZChecksum.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import AdlerModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import Deflate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RefDeflateDictM () := KReplay.lz_vm "#$DWI99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only1Z<DeflateState=d!s3%_state00I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z3leb!sC=add!sC=subC!uQx9ds_w_size!t-y=MIN_LOOKAHEAD!t2y;ds_strstart!wa,4Init9Datatypes4bool00!tPl?Ref!tS&DictM3SDKC!tK;3fs!th>prod00K!sFA1!u0l9!u,&Lz:slide_hash!zs>t!z9z?set_block_!x%$!t4y<set!y4+!u?~match!u?~e:set_window!t/l6ZIface8arr_blit!#3j}!u/$K!#67>1!uMs6wrap32!uKy>!uK+!#6<}<ds_lookahead!u>}!zz~!zz%>ds!~H~!~H&9ds_inse!}7~t!t/'!#6+;eq!#6+y;cs_avail_in!t0y7!#<5$mK!#<1@!#:#v8read_bufK!t&u6rb_dst!u-n!z41MIN_MATCH!t-y=set!~bv!v>,Bfill!#4y&!{EB6to_na!}v{!|n&_h!#8Wr7arr_get!v\v;updat!#Az%!v5x8!#5,$_h!#<'?2!sD=8positive03!~9B!#;ql!#GD29SDK_trans!t1|6SDK_if!t-|8SDK_refl!t0|:SDK!#Chr!t23?SDK!#>-w!t73<SDK!#HFt!uE8!#?@v!wb8!#?Dq!t23>!#NM+_SDK!wa}!#<\&!t4~tM=SDK!#:Wu!#3`7!#9+p!t13F!#;h4!vXp!#9D+@!t8/body!#<x;2le!uf|2AI!tF<8ltb_spec!#Wu;8BoolSpec!#^H=2l!#X]25Logic3an!#XX?list01I4!s}&9micromega:ZM!s1';!t:%!v/$!#`9-!sr80K!sr56VarMap1t03!sD@2!sD@!tt7!sD,!tF75Tauto8GFormula08!sh6=Ring!ua+7!sQ'0C!su;5eKind!u|=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!vz8!st13Op205!#A+F2K!utA1!sF<6option!t\8!u#21!u#I3!vhF5!x;<8B!sJ&!sH6!{h-CZ!sT$Checker_soundK!|}72eq01I!s@;0!t4A=!t40C!{T<4fin!#iP<8eq!#3VA7reflect!#f:m!#H-0!#aW%m!t,l!#K<-upd!s~s9arr_slic!#\cy8cs_inpu!#OMy=cset!#Wq~ate:cs_next!t/|!u;%tota!u;}<!t2$!u=&!#u/x5cstrm!|h{7ds_wrap!xR|et_adler!#Bhu;!t#$32!}wp!|u4!u4{9crc!u2r!#jr-64!v1y;cs!|b,!#8^:3snd!#<[H!#?NE4C!#E]7not!#?@F1!#:S;3nat00!u:<7nat_in!wdm7!ve&=setdict_inn!ypn!#Yb3sdput3K!#I:;!#B2<!v8$!#rIs3ar!udm5ZProg3blkI!#DHB0K!#9Ux!$,G01!#B<5;ZifyClasses7rew_iff!#nU<max!sjB5mkrel!#fx<of_nat!|=87iff_sym!sc34Znat5Nat2Z7inj!tp$!tSDapp!sK68ZifyInst@!tV%_!#hW$_eq!#E0<max!#E06!#F_%or!#PwC!#Im6!#Pw:!#KwD5Psatz06!sOK!sxL4!#5==3Pol!}C/!#g`53!}aA!u{O!#P6F6!sJF3!#67;4neg!#v_y8set_!#|V|!t,$prev!#5Qr7arr_set!#CJ|!u+$!|u;4lan!vQz!$9R$mask!uR}!x_p!#AZ-16!#5e=8inj_succ!sJ>9is_nonneg!#@UD!|?-7!#6I%9MorphismsMtrans_co_eq_inv_impl_m!sE&!s`5?Relation!s6&=eq_Tran!#A'$!t8??eq_proper_proxy!#8|78!tT$d_r!#8ZA:!tu,!sPB6eq!#9RE;!#;k%_rev!#42E7!#9,75False00".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition sdput (s t : deflate_state) : deflate_state :=
  mkDS (ds_status s) (ds_pending_buf s) (ds_pending_buf_size s) (ds_pending_out s) (ds_pending s) (ds_wrap t) (ds_gzhead s) (ds_gzindex s) (ds_method s) (ds_last_flush s) (ds_w_size s) (ds_w_bits s) (ds_w_mask s) (ds_window t) (ds_window_size s) (ds_prev t) (ds_head t) (ds_ins_h t) (ds_hash_size s) (ds_hash_bits s) (ds_hash_mask s) (ds_hash_shift s) (ds_block_start t) (ds_match_length t) (ds_prev_match s) (ds_match_available t) (ds_strstart t) (ds_match_start t) (ds_lookahead t) (ds_prev_length t) (ds_max_chain_length s) (ds_max_lazy_match s) (ds_level s) (ds_strategy s) (ds_good_match s) (ds_nice_match s) (ds_dyn_ltree_fc s) (ds_dyn_ltree_dl s) (ds_dyn_dtree_fc s) (ds_dyn_dtree_dl s) (ds_bl_tree_fc s) (ds_bl_tree_dl s) (ds_l_max_code s) (ds_d_max_code s) (ds_bl_max_code s) (ds_bl_count s) (ds_heap s) (ds_heap_len s) (ds_heap_max s) (ds_depth s) (ds_lit_bufsize s) (ds_sym_next s) (ds_sym_end s) (ds_opt_len s) (ds_static_len s) (ds_matches s) (ds_insert t) (ds_bi_buf s) (ds_bi_valid s) (ds_high_water t) (ds_self_blk s) (ds_window_blk s) (ds_prev_blk s) (ds_head_blk s) (ds_pending_buf_blk s) (ds_strm t).

Definition SDK (s t : deflate_state) : Prop := t = sdput s t.

Lemma sdput_self : forall s, sdput s s = s.
Proof. intros s; destruct s; reflexivity. Qed.
Lemma SDK_refl : forall s, SDK s s.
Proof. intros s. unfold SDK. symmetry. apply sdput_self. Qed.
Lemma sdput_l : forall s t u, sdput (sdput s t) u = sdput s u.
Proof. intros. reflexivity. Qed.
Lemma sdput_r : forall s t u, sdput s (sdput t u) = sdput s u.
Proof. intros. reflexivity. Qed.
Lemma SDK_trans : forall s t u, SDK s t -> SDK t u -> SDK s u.
Proof. intros s t u Ht Hu. unfold SDK in *. rewrite Hu, Ht, sdput_l, sdput_r. reflexivity. Qed.
Lemma SDK_if : forall s (b : bool) t u, SDK s t -> SDK s u -> SDK s (if b then t else u).
Proof. intros s b t u Ht Hu. destruct b; assumption. Qed.

Definition cset_ao (s : deflate_state) (v : Z) : deflate_state := set_strm s (cset_avail_out (ds_strm s) v).

Lemma SDK_wrap : forall s v, SDK s (set_wrap s v).
Proof. intros. reflexivity. Qed.
Lemma SDK_window : forall s v, SDK s (set_window s v).
Proof. intros. reflexivity. Qed.
Lemma SDK_prev : forall s v, SDK s (set_prev s v).
Proof. intros. reflexivity. Qed.
Lemma SDK_head : forall s v, SDK s (set_head s v).
Proof. intros. reflexivity. Qed.
Lemma SDK_ins_h : forall s v, SDK s (set_ins_h s v).
Proof. intros. reflexivity. Qed.
Lemma SDK_block_start : forall s v, SDK s (set_block_start s v).
Proof. intros. reflexivity. Qed.
Lemma SDK_match_length : forall s v, SDK s (set_match_length s v).
Proof. intros. reflexivity. Qed.
Lemma SDK_match_available : forall s v, SDK s (set_match_available s v).
Proof. intros. reflexivity. Qed.
Lemma SDK_strstart : forall s v, SDK s (set_strstart s v).
Proof. intros. reflexivity. Qed.
Lemma SDK_match_start : forall s v, SDK s (set_match_start s v).
Proof. intros. reflexivity. Qed.
Lemma SDK_lookahead : forall s v, SDK s (set_lookahead s v).
Proof. intros. reflexivity. Qed.
Lemma SDK_prev_length : forall s v, SDK s (set_prev_length s v).
Proof. intros. reflexivity. Qed.
Lemma SDK_insert : forall s v, SDK s (set_insert s v).
Proof. intros. reflexivity. Qed.
Lemma SDK_high_water : forall s v, SDK s (set_high_water s v).
Proof. intros. reflexivity. Qed.
Lemma SDK_strm : forall s v, SDK s (set_strm s v).
Proof. intros. reflexivity. Qed.
Lemma cao_set_status : forall s v w, set_status (cset_ao s v) w = cset_ao (set_status s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_pending_buf : forall s v w, set_pending_buf (cset_ao s v) w = cset_ao (set_pending_buf s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_pending_buf_size : forall s v w, set_pending_buf_size (cset_ao s v) w = cset_ao (set_pending_buf_size s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_pending_out : forall s v w, set_pending_out (cset_ao s v) w = cset_ao (set_pending_out s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_pending : forall s v w, set_pending (cset_ao s v) w = cset_ao (set_pending s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_wrap : forall s v w, set_wrap (cset_ao s v) w = cset_ao (set_wrap s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_gzhead : forall s v w, set_gzhead (cset_ao s v) w = cset_ao (set_gzhead s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_gzindex : forall s v w, set_gzindex (cset_ao s v) w = cset_ao (set_gzindex s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_method : forall s v w, set_method (cset_ao s v) w = cset_ao (set_method s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_last_flush : forall s v w, set_last_flush (cset_ao s v) w = cset_ao (set_last_flush s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_w_size : forall s v w, set_w_size (cset_ao s v) w = cset_ao (set_w_size s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_w_bits : forall s v w, set_w_bits (cset_ao s v) w = cset_ao (set_w_bits s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_w_mask : forall s v w, set_w_mask (cset_ao s v) w = cset_ao (set_w_mask s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_window : forall s v w, set_window (cset_ao s v) w = cset_ao (set_window s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_window_size : forall s v w, set_window_size (cset_ao s v) w = cset_ao (set_window_size s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_prev : forall s v w, set_prev (cset_ao s v) w = cset_ao (set_prev s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_head : forall s v w, set_head (cset_ao s v) w = cset_ao (set_head s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_ins_h : forall s v w, set_ins_h (cset_ao s v) w = cset_ao (set_ins_h s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_hash_size : forall s v w, set_hash_size (cset_ao s v) w = cset_ao (set_hash_size s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_hash_bits : forall s v w, set_hash_bits (cset_ao s v) w = cset_ao (set_hash_bits s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_hash_mask : forall s v w, set_hash_mask (cset_ao s v) w = cset_ao (set_hash_mask s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_hash_shift : forall s v w, set_hash_shift (cset_ao s v) w = cset_ao (set_hash_shift s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_block_start : forall s v w, set_block_start (cset_ao s v) w = cset_ao (set_block_start s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_match_length : forall s v w, set_match_length (cset_ao s v) w = cset_ao (set_match_length s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_prev_match : forall s v w, set_prev_match (cset_ao s v) w = cset_ao (set_prev_match s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_match_available : forall s v w, set_match_available (cset_ao s v) w = cset_ao (set_match_available s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_strstart : forall s v w, set_strstart (cset_ao s v) w = cset_ao (set_strstart s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_match_start : forall s v w, set_match_start (cset_ao s v) w = cset_ao (set_match_start s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_lookahead : forall s v w, set_lookahead (cset_ao s v) w = cset_ao (set_lookahead s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_prev_length : forall s v w, set_prev_length (cset_ao s v) w = cset_ao (set_prev_length s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_max_chain_length : forall s v w, set_max_chain_length (cset_ao s v) w = cset_ao (set_max_chain_length s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_max_lazy_match : forall s v w, set_max_lazy_match (cset_ao s v) w = cset_ao (set_max_lazy_match s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_level : forall s v w, set_level (cset_ao s v) w = cset_ao (set_level s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_strategy : forall s v w, set_strategy (cset_ao s v) w = cset_ao (set_strategy s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_good_match : forall s v w, set_good_match (cset_ao s v) w = cset_ao (set_good_match s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_nice_match : forall s v w, set_nice_match (cset_ao s v) w = cset_ao (set_nice_match s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_dyn_ltree_fc : forall s v w, set_dyn_ltree_fc (cset_ao s v) w = cset_ao (set_dyn_ltree_fc s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_dyn_ltree_dl : forall s v w, set_dyn_ltree_dl (cset_ao s v) w = cset_ao (set_dyn_ltree_dl s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_dyn_dtree_fc : forall s v w, set_dyn_dtree_fc (cset_ao s v) w = cset_ao (set_dyn_dtree_fc s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_dyn_dtree_dl : forall s v w, set_dyn_dtree_dl (cset_ao s v) w = cset_ao (set_dyn_dtree_dl s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_bl_tree_fc : forall s v w, set_bl_tree_fc (cset_ao s v) w = cset_ao (set_bl_tree_fc s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_bl_tree_dl : forall s v w, set_bl_tree_dl (cset_ao s v) w = cset_ao (set_bl_tree_dl s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_l_max_code : forall s v w, set_l_max_code (cset_ao s v) w = cset_ao (set_l_max_code s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_d_max_code : forall s v w, set_d_max_code (cset_ao s v) w = cset_ao (set_d_max_code s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_bl_max_code : forall s v w, set_bl_max_code (cset_ao s v) w = cset_ao (set_bl_max_code s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_bl_count : forall s v w, set_bl_count (cset_ao s v) w = cset_ao (set_bl_count s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_heap : forall s v w, set_heap (cset_ao s v) w = cset_ao (set_heap s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_heap_len : forall s v w, set_heap_len (cset_ao s v) w = cset_ao (set_heap_len s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_heap_max : forall s v w, set_heap_max (cset_ao s v) w = cset_ao (set_heap_max s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_depth : forall s v w, set_depth (cset_ao s v) w = cset_ao (set_depth s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_lit_bufsize : forall s v w, set_lit_bufsize (cset_ao s v) w = cset_ao (set_lit_bufsize s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_sym_next : forall s v w, set_sym_next (cset_ao s v) w = cset_ao (set_sym_next s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_sym_end : forall s v w, set_sym_end (cset_ao s v) w = cset_ao (set_sym_end s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_opt_len : forall s v w, set_opt_len (cset_ao s v) w = cset_ao (set_opt_len s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_static_len : forall s v w, set_static_len (cset_ao s v) w = cset_ao (set_static_len s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_matches : forall s v w, set_matches (cset_ao s v) w = cset_ao (set_matches s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_insert : forall s v w, set_insert (cset_ao s v) w = cset_ao (set_insert s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_bi_buf : forall s v w, set_bi_buf (cset_ao s v) w = cset_ao (set_bi_buf s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_bi_valid : forall s v w, set_bi_valid (cset_ao s v) w = cset_ao (set_bi_valid s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_high_water : forall s v w, set_high_water (cset_ao s v) w = cset_ao (set_high_water s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_self_blk : forall s v w, set_self_blk (cset_ao s v) w = cset_ao (set_self_blk s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_window_blk : forall s v w, set_window_blk (cset_ao s v) w = cset_ao (set_window_blk s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_prev_blk : forall s v w, set_prev_blk (cset_ao s v) w = cset_ao (set_prev_blk s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_head_blk : forall s v w, set_head_blk (cset_ao s v) w = cset_ao (set_head_blk s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_pending_buf_blk : forall s v w, set_pending_buf_blk (cset_ao s v) w = cset_ao (set_pending_buf_blk s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_status : forall s v, ds_status (cset_ao s v) = ds_status s.
Proof. intros. reflexivity. Qed.
Lemma cao_pending_buf : forall s v, ds_pending_buf (cset_ao s v) = ds_pending_buf s.
Proof. intros. reflexivity. Qed.
Lemma cao_pending_buf_size : forall s v, ds_pending_buf_size (cset_ao s v) = ds_pending_buf_size s.
Proof. intros. reflexivity. Qed.
Lemma cao_pending_out : forall s v, ds_pending_out (cset_ao s v) = ds_pending_out s.
Proof. intros. reflexivity. Qed.
Lemma cao_pending : forall s v, ds_pending (cset_ao s v) = ds_pending s.
Proof. intros. reflexivity. Qed.
Lemma cao_wrap : forall s v, ds_wrap (cset_ao s v) = ds_wrap s.
Proof. intros. reflexivity. Qed.
Lemma cao_gzhead : forall s v, ds_gzhead (cset_ao s v) = ds_gzhead s.
Proof. intros. reflexivity. Qed.
Lemma cao_gzindex : forall s v, ds_gzindex (cset_ao s v) = ds_gzindex s.
Proof. intros. reflexivity. Qed.
Lemma cao_method : forall s v, ds_method (cset_ao s v) = ds_method s.
Proof. intros. reflexivity. Qed.
Lemma cao_last_flush : forall s v, ds_last_flush (cset_ao s v) = ds_last_flush s.
Proof. intros. reflexivity. Qed.
Lemma cao_w_size : forall s v, ds_w_size (cset_ao s v) = ds_w_size s.
Proof. intros. reflexivity. Qed.
Lemma cao_w_bits : forall s v, ds_w_bits (cset_ao s v) = ds_w_bits s.
Proof. intros. reflexivity. Qed.
Lemma cao_w_mask : forall s v, ds_w_mask (cset_ao s v) = ds_w_mask s.
Proof. intros. reflexivity. Qed.
Lemma cao_window : forall s v, ds_window (cset_ao s v) = ds_window s.
Proof. intros. reflexivity. Qed.
Lemma cao_window_size : forall s v, ds_window_size (cset_ao s v) = ds_window_size s.
Proof. intros. reflexivity. Qed.
Lemma cao_prev : forall s v, ds_prev (cset_ao s v) = ds_prev s.
Proof. intros. reflexivity. Qed.
Lemma cao_head : forall s v, ds_head (cset_ao s v) = ds_head s.
Proof. intros. reflexivity. Qed.
Lemma cao_ins_h : forall s v, ds_ins_h (cset_ao s v) = ds_ins_h s.
Proof. intros. reflexivity. Qed.
Lemma cao_hash_size : forall s v, ds_hash_size (cset_ao s v) = ds_hash_size s.
Proof. intros. reflexivity. Qed.
Lemma cao_hash_bits : forall s v, ds_hash_bits (cset_ao s v) = ds_hash_bits s.
Proof. intros. reflexivity. Qed.
Lemma cao_hash_mask : forall s v, ds_hash_mask (cset_ao s v) = ds_hash_mask s.
Proof. intros. reflexivity. Qed.
Lemma cao_hash_shift : forall s v, ds_hash_shift (cset_ao s v) = ds_hash_shift s.
Proof. intros. reflexivity. Qed.
Lemma cao_block_start : forall s v, ds_block_start (cset_ao s v) = ds_block_start s.
Proof. intros. reflexivity. Qed.
Lemma cao_match_length : forall s v, ds_match_length (cset_ao s v) = ds_match_length s.
Proof. intros. reflexivity. Qed.
Lemma cao_prev_match : forall s v, ds_prev_match (cset_ao s v) = ds_prev_match s.
Proof. intros. reflexivity. Qed.
Lemma cao_match_available : forall s v, ds_match_available (cset_ao s v) = ds_match_available s.
Proof. intros. reflexivity. Qed.
Lemma cao_strstart : forall s v, ds_strstart (cset_ao s v) = ds_strstart s.
Proof. intros. reflexivity. Qed.
Lemma cao_match_start : forall s v, ds_match_start (cset_ao s v) = ds_match_start s.
Proof. intros. reflexivity. Qed.
Lemma cao_lookahead : forall s v, ds_lookahead (cset_ao s v) = ds_lookahead s.
Proof. intros. reflexivity. Qed.
Lemma cao_prev_length : forall s v, ds_prev_length (cset_ao s v) = ds_prev_length s.
Proof. intros. reflexivity. Qed.
Lemma cao_max_chain_length : forall s v, ds_max_chain_length (cset_ao s v) = ds_max_chain_length s.
Proof. intros. reflexivity. Qed.
Lemma cao_max_lazy_match : forall s v, ds_max_lazy_match (cset_ao s v) = ds_max_lazy_match s.
Proof. intros. reflexivity. Qed.
Lemma cao_level : forall s v, ds_level (cset_ao s v) = ds_level s.
Proof. intros. reflexivity. Qed.
Lemma cao_strategy : forall s v, ds_strategy (cset_ao s v) = ds_strategy s.
Proof. intros. reflexivity. Qed.
Lemma cao_good_match : forall s v, ds_good_match (cset_ao s v) = ds_good_match s.
Proof. intros. reflexivity. Qed.
Lemma cao_nice_match : forall s v, ds_nice_match (cset_ao s v) = ds_nice_match s.
Proof. intros. reflexivity. Qed.
Lemma cao_dyn_ltree_fc : forall s v, ds_dyn_ltree_fc (cset_ao s v) = ds_dyn_ltree_fc s.
Proof. intros. reflexivity. Qed.
Lemma cao_dyn_ltree_dl : forall s v, ds_dyn_ltree_dl (cset_ao s v) = ds_dyn_ltree_dl s.
Proof. intros. reflexivity. Qed.
Lemma cao_dyn_dtree_fc : forall s v, ds_dyn_dtree_fc (cset_ao s v) = ds_dyn_dtree_fc s.
Proof. intros. reflexivity. Qed.
Lemma cao_dyn_dtree_dl : forall s v, ds_dyn_dtree_dl (cset_ao s v) = ds_dyn_dtree_dl s.
Proof. intros. reflexivity. Qed.
Lemma cao_bl_tree_fc : forall s v, ds_bl_tree_fc (cset_ao s v) = ds_bl_tree_fc s.
Proof. intros. reflexivity. Qed.
Lemma cao_bl_tree_dl : forall s v, ds_bl_tree_dl (cset_ao s v) = ds_bl_tree_dl s.
Proof. intros. reflexivity. Qed.
Lemma cao_l_max_code : forall s v, ds_l_max_code (cset_ao s v) = ds_l_max_code s.
Proof. intros. reflexivity. Qed.
Lemma cao_d_max_code : forall s v, ds_d_max_code (cset_ao s v) = ds_d_max_code s.
Proof. intros. reflexivity. Qed.
Lemma cao_bl_max_code : forall s v, ds_bl_max_code (cset_ao s v) = ds_bl_max_code s.
Proof. intros. reflexivity. Qed.
Lemma cao_bl_count : forall s v, ds_bl_count (cset_ao s v) = ds_bl_count s.
Proof. intros. reflexivity. Qed.
Lemma cao_heap : forall s v, ds_heap (cset_ao s v) = ds_heap s.
Proof. intros. reflexivity. Qed.
Lemma cao_heap_len : forall s v, ds_heap_len (cset_ao s v) = ds_heap_len s.
Proof. intros. reflexivity. Qed.
Lemma cao_heap_max : forall s v, ds_heap_max (cset_ao s v) = ds_heap_max s.
Proof. intros. reflexivity. Qed.
Lemma cao_depth : forall s v, ds_depth (cset_ao s v) = ds_depth s.
Proof. intros. reflexivity. Qed.
Lemma cao_lit_bufsize : forall s v, ds_lit_bufsize (cset_ao s v) = ds_lit_bufsize s.
Proof. intros. reflexivity. Qed.
Lemma cao_sym_next : forall s v, ds_sym_next (cset_ao s v) = ds_sym_next s.
Proof. intros. reflexivity. Qed.
Lemma cao_sym_end : forall s v, ds_sym_end (cset_ao s v) = ds_sym_end s.
Proof. intros. reflexivity. Qed.
Lemma cao_opt_len : forall s v, ds_opt_len (cset_ao s v) = ds_opt_len s.
Proof. intros. reflexivity. Qed.
Lemma cao_static_len : forall s v, ds_static_len (cset_ao s v) = ds_static_len s.
Proof. intros. reflexivity. Qed.
Lemma cao_matches : forall s v, ds_matches (cset_ao s v) = ds_matches s.
Proof. intros. reflexivity. Qed.
Lemma cao_insert : forall s v, ds_insert (cset_ao s v) = ds_insert s.
Proof. intros. reflexivity. Qed.
Lemma cao_bi_buf : forall s v, ds_bi_buf (cset_ao s v) = ds_bi_buf s.
Proof. intros. reflexivity. Qed.
Lemma cao_bi_valid : forall s v, ds_bi_valid (cset_ao s v) = ds_bi_valid s.
Proof. intros. reflexivity. Qed.
Lemma cao_high_water : forall s v, ds_high_water (cset_ao s v) = ds_high_water s.
Proof. intros. reflexivity. Qed.
Lemma cao_self_blk : forall s v, ds_self_blk (cset_ao s v) = ds_self_blk s.
Proof. intros. reflexivity. Qed.
Lemma cao_window_blk : forall s v, ds_window_blk (cset_ao s v) = ds_window_blk s.
Proof. intros. reflexivity. Qed.
Lemma cao_prev_blk : forall s v, ds_prev_blk (cset_ao s v) = ds_prev_blk s.
Proof. intros. reflexivity. Qed.
Lemma cao_head_blk : forall s v, ds_head_blk (cset_ao s v) = ds_head_blk s.
Proof. intros. reflexivity. Qed.
Lemma cao_pending_buf_blk : forall s v, ds_pending_buf_blk (cset_ao s v) = ds_pending_buf_blk s.
Proof. intros. reflexivity. Qed.
Lemma cao_strm : forall s v, ds_strm (cset_ao s v) = cset_avail_out (ds_strm s) v.
Proof. intros. reflexivity. Qed.
Lemma cao_cs_input : forall st v, cs_input (cset_avail_out st v) = cs_input st.
Proof. intros. reflexivity. Qed.
Lemma cao_cset_input : forall st v w, cset_input (cset_avail_out st v) w = cset_avail_out (cset_input st w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_cs_next_in : forall st v, cs_next_in (cset_avail_out st v) = cs_next_in st.
Proof. intros. reflexivity. Qed.
Lemma cao_cset_next_in : forall st v w, cset_next_in (cset_avail_out st v) w = cset_avail_out (cset_next_in st w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_cs_avail_in : forall st v, cs_avail_in (cset_avail_out st v) = cs_avail_in st.
Proof. intros. reflexivity. Qed.
Lemma cao_cset_avail_in : forall st v w, cset_avail_in (cset_avail_out st v) w = cset_avail_out (cset_avail_in st w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_cs_out_rev : forall st v, cs_out_rev (cset_avail_out st v) = cs_out_rev st.
Proof. intros. reflexivity. Qed.
Lemma cao_cset_out_rev : forall st v w, cset_out_rev (cset_avail_out st v) w = cset_avail_out (cset_out_rev st w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_cs_total_in : forall st v, cs_total_in (cset_avail_out st v) = cs_total_in st.
Proof. intros. reflexivity. Qed.
Lemma cao_cset_total_in : forall st v w, cset_total_in (cset_avail_out st v) w = cset_avail_out (cset_total_in st w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_cs_total_out : forall st v, cs_total_out (cset_avail_out st v) = cs_total_out st.
Proof. intros. reflexivity. Qed.
Lemma cao_cset_total_out : forall st v w, cset_total_out (cset_avail_out st v) w = cset_avail_out (cset_total_out st w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_cs_msg : forall st v, cs_msg (cset_avail_out st v) = cs_msg st.
Proof. intros. reflexivity. Qed.
Lemma cao_cset_msg : forall st v w, cset_msg (cset_avail_out st v) w = cset_avail_out (cset_msg st w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_cs_data_type : forall st v, cs_data_type (cset_avail_out st v) = cs_data_type st.
Proof. intros. reflexivity. Qed.
Lemma cao_cset_data_type : forall st v w, cset_data_type (cset_avail_out st v) w = cset_avail_out (cset_data_type st w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_cs_adler : forall st v, cs_adler (cset_avail_out st v) = cs_adler st.
Proof. intros. reflexivity. Qed.
Lemma cao_cset_adler : forall st v w, cset_adler (cset_avail_out st v) w = cset_avail_out (cset_adler st w) v.
Proof. intros. reflexivity. Qed.

Lemma set_strm_cao : forall s v st, set_strm (cset_ao s v) (cset_avail_out st v) = cset_ao (set_strm s st) v.
Proof. intros. reflexivity. Qed.
Lemma update_hash_cao : forall s v h c, update_hash (cset_ao s v) h c = update_hash s h c.
Proof. intros. reflexivity. Qed.
Lemma deflateStateCheck_cao : forall s v, deflateStateCheck (cset_ao s v) = deflateStateCheck s.
Proof. intros. reflexivity. Qed.

Lemma slide_hash_SDK : forall s, SDK s (slide_hash s).
Proof. intros s. unfold slide_hash. eapply SDK_trans; [apply SDK_head | apply SDK_prev]. Qed.

Lemma clear_hash_SDK : forall s, SDK s (clear_hash s).
Proof. intros s. unfold clear_hash. eapply SDK_trans; [apply SDK_head | apply SDK_head]. Qed.

Ltac sdk1 :=
  lazymatch goal with
  | |- SDK ?s ?s => apply SDK_refl
  | |- SDK ?s (if ?b then _ else _) => apply SDK_if
  | |- SDK ?s (set_wrap ?t ?v) => apply (SDK_trans s t); [| apply SDK_wrap]
  | |- SDK ?s (set_window ?t ?v) => apply (SDK_trans s t); [| apply SDK_window]
  | |- SDK ?s (set_prev ?t ?v) => apply (SDK_trans s t); [| apply SDK_prev]
  | |- SDK ?s (set_head ?t ?v) => apply (SDK_trans s t); [| apply SDK_head]
  | |- SDK ?s (set_ins_h ?t ?v) => apply (SDK_trans s t); [| apply SDK_ins_h]
  | |- SDK ?s (set_block_start ?t ?v) => apply (SDK_trans s t); [| apply SDK_block_start]
  | |- SDK ?s (set_match_length ?t ?v) => apply (SDK_trans s t); [| apply SDK_match_length]
  | |- SDK ?s (set_match_available ?t ?v) => apply (SDK_trans s t); [| apply SDK_match_available]
  | |- SDK ?s (set_strstart ?t ?v) => apply (SDK_trans s t); [| apply SDK_strstart]
  | |- SDK ?s (set_match_start ?t ?v) => apply (SDK_trans s t); [| apply SDK_match_start]
  | |- SDK ?s (set_lookahead ?t ?v) => apply (SDK_trans s t); [| apply SDK_lookahead]
  | |- SDK ?s (set_prev_length ?t ?v) => apply (SDK_trans s t); [| apply SDK_prev_length]
  | |- SDK ?s (set_insert ?t ?v) => apply (SDK_trans s t); [| apply SDK_insert]
  | |- SDK ?s (set_high_water ?t ?v) => apply (SDK_trans s t); [| apply SDK_high_water]
  | |- SDK ?s (set_strm ?t ?v) => apply (SDK_trans s t); [| apply SDK_strm]
  | |- SDK ?s (slide_hash ?t) => apply (SDK_trans s t); [| apply slide_hash_SDK]
  | |- SDK ?s (clear_hash ?t) => apply (SDK_trans s t); [| apply clear_hash_SDK]
  end.
Ltac sdk := repeat sdk1.

Lemma read_buf_SDK : forall s off more, SDK s (fst (read_buf s (RB_window off) more)).
Proof.
  intros s off more. unfold read_buf. cbv zeta.
  destruct (_ =? 0); [apply SDK_refl|]. cbn [fst]. sdk.
Qed.

Lemma fill_window_insert_SDK : forall n s str, SDK s (fill_window_insert n s str).
Proof.
  induction n as [|n IH]; intros s str; cbn [fill_window_insert]; [apply SDK_refl|].
  destruct (negb _); [|apply SDK_refl]. cbv zeta.
  destruct (_ <? _); [sdk|].
  match goal with |- SDK _ (fill_window_insert _ ?t _) => apply (SDK_trans s t); [sdk | apply IH] end.
Qed.

Lemma fill_window_body_SDK : forall s ws, SDK s (fst (fill_window_body s ws)).
Proof.
  ltac2:(KReplay.run1z (kr_t_RefDeflateDictM ()) [] "##X-p%1p%2p'2g0000S10g001VS11g0024S12g002QS13f0g002nS14g003Kf1O1g004kO2O2g006OS15f1O1O2S16g0081S17Q17g008QS18f3g009nS19Q10!s>%:KS1:!s4$1Q!s/&7O2S1;Q17!s7'!sv$<!tK$:kS1=!s;%g00;KS1>!sO$0g00<iS1?Q15g00=FS1@g00>lS1Ag00@OS1Bg00B5S1C!tT$CVS1D!sl%DoS1Ef3!uB$FOS1FQ!s5%f2g00FmS1GQ14f2Q!s-$Q!ur$HDS1H!sY&IiS1If3O1O2Q15!s/%O1S1JO2O1O6S1KO2S1L!se%g00KLS1MQ1LO1f2!sP%NO2S1O!t'$5Q1O!s?%S1PO2S1Q!s[%M1S1RQ1Q!sB'SO2S1TO1S1Ug00NVS1VQ1T!w@%Wg00P6S1XQ1TQ1UO2S1YQ1Tn010!s#$20101S1ZO1S1[!te$3Q1J!t['\O4Q!w%'f3Q1JO4!s`00!w6$;g00QWS1]g00R4S1^g00SVS1_!xm$1Q1FO2!sm'7f1g00U4S1`O4!xB+!sj%UTS1a!sF$W0S1b!tY$!yY$Q1I!y`%O1f0O3!sr+!x\%Q!zR$XLS1c!sY$Ig00YlS1df1!s6%f1!s^$!vJ$eO1Q1VQ1eO1S1f!zj&[PS1gg00]6S1hQ1Vg00]VS1iQ1iQ1eg00_6S1j!tv$E!sa$!we'!s1$fO2S1kO3O2S1lg00`NS1mQ!s1$amS1nQ1lO1Q!sf,!s4$3Q1kg00cLS1og00cjS1p!uX$3!so%q!vX%qQ1kO3Q1e!w=1g00dOS1rO4S1si201xi211si221nn2001120000121!s%$2!sd-001S1ti234more!sS6!tO$f0Q1]Q1^Q1_Q!|d'Q!|_$Q1@Q1AQ1BQ1Cf2Q!|F$Q1Ef2!xW$!s0&f1!{H%!s-'!s%$H!sJ%If2!|,'!s/$!s&&6O2S1u!sU'MQ1uO1f!sE&S1v!w8'v!s<&2S1w!s:$RQ1w!s:,xO1S1y!xP$x!t4%XQ1xQ1yO2Q1x!{\1O!z\/!yb%8f4Q!#4>&!{A%f0!z+-!v#=4!v#,4!v#+4O!|C$!v#$3!v#0!sJ$If4!v#'4!#3-&z!v&,{!v&-{O1f3!v&'|!v&'|!s<&2S1}!v&'}!s:,~O1S20!v&$~!v&+~Q20O2Q1~!v&3S21Q!}J3Q1aQ21Q!}A'Q2!}B%!s-$O!x;$!#36$z!tk&3S22Q1s!z@B101!yy%g00doS23f3Q1ZQ1[g00fRS2!vK$WQ1YQ1TQ!sD%TQ1Y!s1&Q!s<,OQ1Q!s1&LQ1O!s1$!s3$g00h2S25!#7;%iTS26f3Q1KO2O5g00k8S27!s[$N!s8&laS28!sx$P!s8&nGS29!t=$SO2O5S2:g0100S2;!#6H&O5Q2:O6g011TS2<Q1ZO1O5Q18f3!y[-!yS+[!v}$O3O2eg013<S2=!s;$!vx$1[!vx%1[!xR$2>Q1\O3Q18!sI$9!wX'a!s5$bQ2>O1!sH$O3O2Q22Q1<!w~-8!zh?6!zh,6!zh+6O1f5!zh&5!zh0!sJ$If6!zh'6!}i22?!ze,2?O1f5!ze&2@!ze&2@!s<&2S2A!ze&2A!s:,BO1S2CQ1VQ2B!ze'2BQ2CO2Q2B!ze3!v'+f0O3S2DO2Q18f7!w7-!z},f1!zK:O3O2S2Ei242HRpB1124f0!v\H9!v\,9!v\+9O1f8!v\&8!v\0!sJ$If9!v\'9!v\3F!v\-FO1f8!v\'G!v\'G!s<&2S2H!v\'H!s:,IO1S2J!v\$I!v\+IQ2JO2Q2I!v\<!#=l+1f0O4O3S2KO2Q23f:f2!#<E'Q!#<@&Q1df2!#<;%2!#6l$S2LO2S2MO1!tK$MO1S2N!tb%OQ1gQ1hQ1VQ!#<2$2M!#;E+!sX%!uR%MO1Q2NO2S2PO3S2QO2S2RQ1mQ2RQ1nQ2RO!#;~,!s4%3Q2PQ1oQ!#;t+S2SO2S2TO1O1S2UQ2TQ!su%VQ2M!#;}0S2W!uY$!xP?:!xP,:!xP+:O1f9!xP&9!xP0!sJ$If:!xP':!xP/S2XO2S2Y!xS-YO1f9O2O1S2ZO2S2[!v&'[!s?%S2\O2S2]!xY']!s='^O2S2_O1S2`!w7$_!y>%a!x_$_Q2`O2S2bQ2_!#Ca12cO1S2df!xK%Q2cQ2dQ24f:Q2aQ!sW$!s?&_!s4$!s1$]!s<,[!s4$!s1$Y!s4$3f:!s3&!uc$Q26f:Q2X!#5e$7!s?$Z!s3%8!sV$\!s3%9!sn$^!#6I$eQ2;!u''O5Q2eO6Q2<Q2cO1O5f0O5Q24f2Q2OQ!x3$Q23f2!xF$V!s1&R!s4$!s1$M!s4$3f2!s3&5f2O1g014bf2Q2L!t?%fg016IS2g!sI$Q!tD%g!s`$S!#8>$17lQ!yS,O5Q2fO6S2h!#7w$:!#7w52WQ1r!#7w$S2iepB0124!s+$2i252s2!s2$5!|o$2i261pi271di281z!#4C%601!#4C$7128f1O1pB2126!s+$4i291bn0112901!x;%!s?$9!#Bx'f2!#@OPf4!#=x6f4!#=w'!#?~/O1Q1zO3S2j!#=iD0!#=i&Q!#<c$!#;K9f3!#;J+Q2=f3!tE&!sX$!#MM%S2kQ1JO3!si01Q1af3Q1bQ2kO1!sF$!#;@$j!#;@1f6Q2DO2Q2E!#7}3f9Q!#5:-2Wf0Q!xN$!x'2!w}/!wnG!wi-0!wi'!w}98f1!#:F7!s5$<Q16!#7<'!#4O>1!#4O+1!#4O'1O1f0!#4O%0!#4O/!#MU-!#Me%!#4,$l!#9|+m!#4O,m!#MB%!wQ$n!#4L&n!#MX'2o!#4I&o!s:,pO1S2qQ1VQ2p!#9|'pQ2qO2Q2p!#9|4GQ13Q2l!t7&!#Pr,1Q2l!#Pr4t!#Km:e!vs1g019\!x$%!sD$i2:2ws!x?$:!s+$1o").
Qed.

Lemma fill_window_loop_SDK : forall f s ws, SDK s (fill_window_loop f s ws).
Proof.
  induction f as [|f IH]; intros s ws; cbn [fill_window_loop]; [apply SDK_refl|].
  pose proof (fill_window_body_SDK s ws) as HB. destruct (fill_window_body s ws) as [s1 brk]. cbn [fst] in HB.
  destruct brk; [exact HB|]. destruct (_ && _); [|exact HB].
  apply (SDK_trans s s1); [exact HB | apply IH].
Qed.

Lemma fill_window_high_SDK : forall s, SDK s (fill_window_high s).
Proof.
  intros s. unfold fill_window_high. cbv zeta.
  destruct (_ <? ds_window_size s); [|apply SDK_refl].
  destruct (_ <? ds_strstart s + ds_lookahead s); [sdk|].
  destruct (_ <? _); [sdk | apply SDK_refl].
Qed.

Lemma fill_window_SDK : forall s, SDK s (fill_window s).
Proof.
  intros s. unfold fill_window. cbv zeta.
  eapply SDK_trans; [apply fill_window_loop_SDK | apply fill_window_high_SDK].
Qed.

Lemma setdict_inner_SDK : forall f s str n, SDK s (fst (setdict_inner f s str n)).
Proof.
  induction f as [|f IH]; intros s str n; cbn [setdict_inner]; [apply SDK_refl|]. cbv zeta.
  destruct (negb _).
  - match goal with |- SDK _ (fst (setdict_inner _ ?t ?a ?b)) => apply (SDK_trans s t); [sdk | apply IH] end.
  - cbn [fst]. sdk.
Qed.

Lemma setdict_outer_SDK : forall f s, SDK s (setdict_outer f s).
Proof.
  induction f as [|f IH]; intros s; cbn [setdict_outer]; [apply SDK_refl|]. cbv zeta.
  destruct (_ <=? _); [|apply SDK_refl].
  pose proof (setdict_inner_SDK (Z.to_nat (ds_lookahead s - (MIN_MATCH - 1))) s (ds_strstart s) (ds_lookahead s - (MIN_MATCH - 1))) as HI.
  destruct (setdict_inner _ s _ _) as [s1 str1]. cbn [fst] in HI.
  eapply SDK_trans; [| apply IH]. eapply SDK_trans; [| apply fill_window_SDK]. sdk. exact HI.
Qed.

Lemma slide_hash_cao : forall s v, slide_hash (cset_ao s v) = cset_ao (slide_hash s) v.
Proof. intros. reflexivity. Qed.
Lemma clear_hash_cao : forall s v, clear_hash (cset_ao s v) = cset_ao (clear_hash s) v.
Proof. intros. reflexivity. Qed.

Ltac cao1 :=
  match goal with
  | |- context [ds_status (cset_ao ?s ?v)] => rewrite (cao_status s v)
  | |- context [ds_pending_buf (cset_ao ?s ?v)] => rewrite (cao_pending_buf s v)
  | |- context [ds_pending_buf_size (cset_ao ?s ?v)] => rewrite (cao_pending_buf_size s v)
  | |- context [ds_pending_out (cset_ao ?s ?v)] => rewrite (cao_pending_out s v)
  | |- context [ds_pending (cset_ao ?s ?v)] => rewrite (cao_pending s v)
  | |- context [ds_wrap (cset_ao ?s ?v)] => rewrite (cao_wrap s v)
  | |- context [ds_gzhead (cset_ao ?s ?v)] => rewrite (cao_gzhead s v)
  | |- context [ds_gzindex (cset_ao ?s ?v)] => rewrite (cao_gzindex s v)
  | |- context [ds_method (cset_ao ?s ?v)] => rewrite (cao_method s v)
  | |- context [ds_last_flush (cset_ao ?s ?v)] => rewrite (cao_last_flush s v)
  | |- context [ds_w_size (cset_ao ?s ?v)] => rewrite (cao_w_size s v)
  | |- context [ds_w_bits (cset_ao ?s ?v)] => rewrite (cao_w_bits s v)
  | |- context [ds_w_mask (cset_ao ?s ?v)] => rewrite (cao_w_mask s v)
  | |- context [ds_window (cset_ao ?s ?v)] => rewrite (cao_window s v)
  | |- context [ds_window_size (cset_ao ?s ?v)] => rewrite (cao_window_size s v)
  | |- context [ds_prev (cset_ao ?s ?v)] => rewrite (cao_prev s v)
  | |- context [ds_head (cset_ao ?s ?v)] => rewrite (cao_head s v)
  | |- context [ds_ins_h (cset_ao ?s ?v)] => rewrite (cao_ins_h s v)
  | |- context [ds_hash_size (cset_ao ?s ?v)] => rewrite (cao_hash_size s v)
  | |- context [ds_hash_bits (cset_ao ?s ?v)] => rewrite (cao_hash_bits s v)
  | |- context [ds_hash_mask (cset_ao ?s ?v)] => rewrite (cao_hash_mask s v)
  | |- context [ds_hash_shift (cset_ao ?s ?v)] => rewrite (cao_hash_shift s v)
  | |- context [ds_block_start (cset_ao ?s ?v)] => rewrite (cao_block_start s v)
  | |- context [ds_match_length (cset_ao ?s ?v)] => rewrite (cao_match_length s v)
  | |- context [ds_prev_match (cset_ao ?s ?v)] => rewrite (cao_prev_match s v)
  | |- context [ds_match_available (cset_ao ?s ?v)] => rewrite (cao_match_available s v)
  | |- context [ds_strstart (cset_ao ?s ?v)] => rewrite (cao_strstart s v)
  | |- context [ds_match_start (cset_ao ?s ?v)] => rewrite (cao_match_start s v)
  | |- context [ds_lookahead (cset_ao ?s ?v)] => rewrite (cao_lookahead s v)
  | |- context [ds_prev_length (cset_ao ?s ?v)] => rewrite (cao_prev_length s v)
  | |- context [ds_max_chain_length (cset_ao ?s ?v)] => rewrite (cao_max_chain_length s v)
  | |- context [ds_max_lazy_match (cset_ao ?s ?v)] => rewrite (cao_max_lazy_match s v)
  | |- context [ds_level (cset_ao ?s ?v)] => rewrite (cao_level s v)
  | |- context [ds_strategy (cset_ao ?s ?v)] => rewrite (cao_strategy s v)
  | |- context [ds_good_match (cset_ao ?s ?v)] => rewrite (cao_good_match s v)
  | |- context [ds_nice_match (cset_ao ?s ?v)] => rewrite (cao_nice_match s v)
  | |- context [ds_dyn_ltree_fc (cset_ao ?s ?v)] => rewrite (cao_dyn_ltree_fc s v)
  | |- context [ds_dyn_ltree_dl (cset_ao ?s ?v)] => rewrite (cao_dyn_ltree_dl s v)
  | |- context [ds_dyn_dtree_fc (cset_ao ?s ?v)] => rewrite (cao_dyn_dtree_fc s v)
  | |- context [ds_dyn_dtree_dl (cset_ao ?s ?v)] => rewrite (cao_dyn_dtree_dl s v)
  | |- context [ds_bl_tree_fc (cset_ao ?s ?v)] => rewrite (cao_bl_tree_fc s v)
  | |- context [ds_bl_tree_dl (cset_ao ?s ?v)] => rewrite (cao_bl_tree_dl s v)
  | |- context [ds_l_max_code (cset_ao ?s ?v)] => rewrite (cao_l_max_code s v)
  | |- context [ds_d_max_code (cset_ao ?s ?v)] => rewrite (cao_d_max_code s v)
  | |- context [ds_bl_max_code (cset_ao ?s ?v)] => rewrite (cao_bl_max_code s v)
  | |- context [ds_bl_count (cset_ao ?s ?v)] => rewrite (cao_bl_count s v)
  | |- context [ds_heap (cset_ao ?s ?v)] => rewrite (cao_heap s v)
  | |- context [ds_heap_len (cset_ao ?s ?v)] => rewrite (cao_heap_len s v)
  | |- context [ds_heap_max (cset_ao ?s ?v)] => rewrite (cao_heap_max s v)
  | |- context [ds_depth (cset_ao ?s ?v)] => rewrite (cao_depth s v)
  | |- context [ds_lit_bufsize (cset_ao ?s ?v)] => rewrite (cao_lit_bufsize s v)
  | |- context [ds_sym_next (cset_ao ?s ?v)] => rewrite (cao_sym_next s v)
  | |- context [ds_sym_end (cset_ao ?s ?v)] => rewrite (cao_sym_end s v)
  | |- context [ds_opt_len (cset_ao ?s ?v)] => rewrite (cao_opt_len s v)
  | |- context [ds_static_len (cset_ao ?s ?v)] => rewrite (cao_static_len s v)
  | |- context [ds_matches (cset_ao ?s ?v)] => rewrite (cao_matches s v)
  | |- context [ds_insert (cset_ao ?s ?v)] => rewrite (cao_insert s v)
  | |- context [ds_bi_buf (cset_ao ?s ?v)] => rewrite (cao_bi_buf s v)
  | |- context [ds_bi_valid (cset_ao ?s ?v)] => rewrite (cao_bi_valid s v)
  | |- context [ds_high_water (cset_ao ?s ?v)] => rewrite (cao_high_water s v)
  | |- context [ds_self_blk (cset_ao ?s ?v)] => rewrite (cao_self_blk s v)
  | |- context [ds_window_blk (cset_ao ?s ?v)] => rewrite (cao_window_blk s v)
  | |- context [ds_prev_blk (cset_ao ?s ?v)] => rewrite (cao_prev_blk s v)
  | |- context [ds_head_blk (cset_ao ?s ?v)] => rewrite (cao_head_blk s v)
  | |- context [ds_pending_buf_blk (cset_ao ?s ?v)] => rewrite (cao_pending_buf_blk s v)
  | |- context [ds_strm (cset_ao ?s ?v)] => rewrite (cao_strm s v)
  | |- context [cs_input (cset_avail_out ?st ?v)] => rewrite (cao_cs_input st v)
  | |- context [cs_next_in (cset_avail_out ?st ?v)] => rewrite (cao_cs_next_in st v)
  | |- context [cs_avail_in (cset_avail_out ?st ?v)] => rewrite (cao_cs_avail_in st v)
  | |- context [cs_out_rev (cset_avail_out ?st ?v)] => rewrite (cao_cs_out_rev st v)
  | |- context [cs_total_in (cset_avail_out ?st ?v)] => rewrite (cao_cs_total_in st v)
  | |- context [cs_total_out (cset_avail_out ?st ?v)] => rewrite (cao_cs_total_out st v)
  | |- context [cs_msg (cset_avail_out ?st ?v)] => rewrite (cao_cs_msg st v)
  | |- context [cs_data_type (cset_avail_out ?st ?v)] => rewrite (cao_cs_data_type st v)
  | |- context [cs_adler (cset_avail_out ?st ?v)] => rewrite (cao_cs_adler st v)
  | |- context [set_status (cset_ao ?s ?v) ?w] => rewrite (cao_set_status s v w)
  | |- context [set_pending_buf (cset_ao ?s ?v) ?w] => rewrite (cao_set_pending_buf s v w)
  | |- context [set_pending_buf_size (cset_ao ?s ?v) ?w] => rewrite (cao_set_pending_buf_size s v w)
  | |- context [set_pending_out (cset_ao ?s ?v) ?w] => rewrite (cao_set_pending_out s v w)
  | |- context [set_pending (cset_ao ?s ?v) ?w] => rewrite (cao_set_pending s v w)
  | |- context [set_wrap (cset_ao ?s ?v) ?w] => rewrite (cao_set_wrap s v w)
  | |- context [set_gzhead (cset_ao ?s ?v) ?w] => rewrite (cao_set_gzhead s v w)
  | |- context [set_gzindex (cset_ao ?s ?v) ?w] => rewrite (cao_set_gzindex s v w)
  | |- context [set_method (cset_ao ?s ?v) ?w] => rewrite (cao_set_method s v w)
  | |- context [set_last_flush (cset_ao ?s ?v) ?w] => rewrite (cao_set_last_flush s v w)
  | |- context [set_w_size (cset_ao ?s ?v) ?w] => rewrite (cao_set_w_size s v w)
  | |- context [set_w_bits (cset_ao ?s ?v) ?w] => rewrite (cao_set_w_bits s v w)
  | |- context [set_w_mask (cset_ao ?s ?v) ?w] => rewrite (cao_set_w_mask s v w)
  | |- context [set_window (cset_ao ?s ?v) ?w] => rewrite (cao_set_window s v w)
  | |- context [set_window_size (cset_ao ?s ?v) ?w] => rewrite (cao_set_window_size s v w)
  | |- context [set_prev (cset_ao ?s ?v) ?w] => rewrite (cao_set_prev s v w)
  | |- context [set_head (cset_ao ?s ?v) ?w] => rewrite (cao_set_head s v w)
  | |- context [set_ins_h (cset_ao ?s ?v) ?w] => rewrite (cao_set_ins_h s v w)
  | |- context [set_hash_size (cset_ao ?s ?v) ?w] => rewrite (cao_set_hash_size s v w)
  | |- context [set_hash_bits (cset_ao ?s ?v) ?w] => rewrite (cao_set_hash_bits s v w)
  | |- context [set_hash_mask (cset_ao ?s ?v) ?w] => rewrite (cao_set_hash_mask s v w)
  | |- context [set_hash_shift (cset_ao ?s ?v) ?w] => rewrite (cao_set_hash_shift s v w)
  | |- context [set_block_start (cset_ao ?s ?v) ?w] => rewrite (cao_set_block_start s v w)
  | |- context [set_match_length (cset_ao ?s ?v) ?w] => rewrite (cao_set_match_length s v w)
  | |- context [set_prev_match (cset_ao ?s ?v) ?w] => rewrite (cao_set_prev_match s v w)
  | |- context [set_match_available (cset_ao ?s ?v) ?w] => rewrite (cao_set_match_available s v w)
  | |- context [set_strstart (cset_ao ?s ?v) ?w] => rewrite (cao_set_strstart s v w)
  | |- context [set_match_start (cset_ao ?s ?v) ?w] => rewrite (cao_set_match_start s v w)
  | |- context [set_lookahead (cset_ao ?s ?v) ?w] => rewrite (cao_set_lookahead s v w)
  | |- context [set_prev_length (cset_ao ?s ?v) ?w] => rewrite (cao_set_prev_length s v w)
  | |- context [set_max_chain_length (cset_ao ?s ?v) ?w] => rewrite (cao_set_max_chain_length s v w)
  | |- context [set_max_lazy_match (cset_ao ?s ?v) ?w] => rewrite (cao_set_max_lazy_match s v w)
  | |- context [set_level (cset_ao ?s ?v) ?w] => rewrite (cao_set_level s v w)
  | |- context [set_strategy (cset_ao ?s ?v) ?w] => rewrite (cao_set_strategy s v w)
  | |- context [set_good_match (cset_ao ?s ?v) ?w] => rewrite (cao_set_good_match s v w)
  | |- context [set_nice_match (cset_ao ?s ?v) ?w] => rewrite (cao_set_nice_match s v w)
  | |- context [set_dyn_ltree_fc (cset_ao ?s ?v) ?w] => rewrite (cao_set_dyn_ltree_fc s v w)
  | |- context [set_dyn_ltree_dl (cset_ao ?s ?v) ?w] => rewrite (cao_set_dyn_ltree_dl s v w)
  | |- context [set_dyn_dtree_fc (cset_ao ?s ?v) ?w] => rewrite (cao_set_dyn_dtree_fc s v w)
  | |- context [set_dyn_dtree_dl (cset_ao ?s ?v) ?w] => rewrite (cao_set_dyn_dtree_dl s v w)
  | |- context [set_bl_tree_fc (cset_ao ?s ?v) ?w] => rewrite (cao_set_bl_tree_fc s v w)
  | |- context [set_bl_tree_dl (cset_ao ?s ?v) ?w] => rewrite (cao_set_bl_tree_dl s v w)
  | |- context [set_l_max_code (cset_ao ?s ?v) ?w] => rewrite (cao_set_l_max_code s v w)
  | |- context [set_d_max_code (cset_ao ?s ?v) ?w] => rewrite (cao_set_d_max_code s v w)
  | |- context [set_bl_max_code (cset_ao ?s ?v) ?w] => rewrite (cao_set_bl_max_code s v w)
  | |- context [set_bl_count (cset_ao ?s ?v) ?w] => rewrite (cao_set_bl_count s v w)
  | |- context [set_heap (cset_ao ?s ?v) ?w] => rewrite (cao_set_heap s v w)
  | |- context [set_heap_len (cset_ao ?s ?v) ?w] => rewrite (cao_set_heap_len s v w)
  | |- context [set_heap_max (cset_ao ?s ?v) ?w] => rewrite (cao_set_heap_max s v w)
  | |- context [set_depth (cset_ao ?s ?v) ?w] => rewrite (cao_set_depth s v w)
  | |- context [set_lit_bufsize (cset_ao ?s ?v) ?w] => rewrite (cao_set_lit_bufsize s v w)
  | |- context [set_sym_next (cset_ao ?s ?v) ?w] => rewrite (cao_set_sym_next s v w)
  | |- context [set_sym_end (cset_ao ?s ?v) ?w] => rewrite (cao_set_sym_end s v w)
  | |- context [set_opt_len (cset_ao ?s ?v) ?w] => rewrite (cao_set_opt_len s v w)
  | |- context [set_static_len (cset_ao ?s ?v) ?w] => rewrite (cao_set_static_len s v w)
  | |- context [set_matches (cset_ao ?s ?v) ?w] => rewrite (cao_set_matches s v w)
  | |- context [set_insert (cset_ao ?s ?v) ?w] => rewrite (cao_set_insert s v w)
  | |- context [set_bi_buf (cset_ao ?s ?v) ?w] => rewrite (cao_set_bi_buf s v w)
  | |- context [set_bi_valid (cset_ao ?s ?v) ?w] => rewrite (cao_set_bi_valid s v w)
  | |- context [set_high_water (cset_ao ?s ?v) ?w] => rewrite (cao_set_high_water s v w)
  | |- context [set_self_blk (cset_ao ?s ?v) ?w] => rewrite (cao_set_self_blk s v w)
  | |- context [set_window_blk (cset_ao ?s ?v) ?w] => rewrite (cao_set_window_blk s v w)
  | |- context [set_prev_blk (cset_ao ?s ?v) ?w] => rewrite (cao_set_prev_blk s v w)
  | |- context [set_head_blk (cset_ao ?s ?v) ?w] => rewrite (cao_set_head_blk s v w)
  | |- context [set_pending_buf_blk (cset_ao ?s ?v) ?w] => rewrite (cao_set_pending_buf_blk s v w)
  | |- context [cset_input (cset_avail_out ?st ?v) ?w] => rewrite (cao_cset_input st v w)
  | |- context [cset_next_in (cset_avail_out ?st ?v) ?w] => rewrite (cao_cset_next_in st v w)
  | |- context [cset_avail_in (cset_avail_out ?st ?v) ?w] => rewrite (cao_cset_avail_in st v w)
  | |- context [cset_out_rev (cset_avail_out ?st ?v) ?w] => rewrite (cao_cset_out_rev st v w)
  | |- context [cset_total_in (cset_avail_out ?st ?v) ?w] => rewrite (cao_cset_total_in st v w)
  | |- context [cset_total_out (cset_avail_out ?st ?v) ?w] => rewrite (cao_cset_total_out st v w)
  | |- context [cset_msg (cset_avail_out ?st ?v) ?w] => rewrite (cao_cset_msg st v w)
  | |- context [cset_data_type (cset_avail_out ?st ?v) ?w] => rewrite (cao_cset_data_type st v w)
  | |- context [cset_adler (cset_avail_out ?st ?v) ?w] => rewrite (cao_cset_adler st v w)
  | |- context [set_strm (cset_ao ?s ?v) (cset_avail_out ?st ?v)] => rewrite (set_strm_cao s v st)
  | |- context [update_hash (cset_ao ?s ?v) ?h ?c] => rewrite (update_hash_cao s v h c)
  | |- context [deflateStateCheck (cset_ao ?s ?v)] => rewrite (deflateStateCheck_cao s v)
  | |- context [slide_hash (cset_ao ?s ?v)] => rewrite (slide_hash_cao s v)
  | |- context [clear_hash (cset_ao ?s ?v)] => rewrite (clear_hash_cao s v)
  end.
Ltac cao := repeat cao1.

Definition zc_ao (zc : ZCall) (ao : Z) : ZCall := mkZCall (zc_input zc) ao (zc_strm zc).

Definition sd_bad (s0 : deflate_state) : bool :=
  (ds_wrap s0 =? 2) || ((ds_wrap s0 =? 1) && negb (ds_status s0 =? INIT_STATE)) || negb (ds_lookahead s0 =? 0).

Definition sd_s2 (s0 : deflate_state) (dict : list Z) : deflate_state :=
  set_wrap (if ds_wrap s0 =? 1
            then set_strm s0 (cset_adler (ds_strm s0) (adler32_upd (cs_adler (ds_strm s0)) dict))
            else s0) 0.

Definition sd_clear (s2 : deflate_state) : deflate_state :=
  set_insert (set_block_start (set_strstart (clear_hash s2) 0) 0) 0.

Definition sd_split (wrap : Z) (s2 : deflate_state) (dict : list Z) : deflate_state * list Z :=
  if ds_w_size s2 <=? zlength dict
  then (let s := if wrap =? 0 then sd_clear s2 else s2 in (s, zskipn (zlength dict - ds_w_size s) dict))
  else (s2, dict).

Definition sd_s4 (s3 : deflate_state) (dict' : list Z) : deflate_state :=
  set_strm s3 (cset_avail_in (cset_next_in (cset_input (ds_strm s3) (arr_of_list dict')) 0) (zlength dict')).

Definition sd_fin (wrap : Z) (saved : cstrm) (s6 : deflate_state) : deflate_state * ZRet :=
  let s := set_strstart s6 (ds_strstart s6 + ds_lookahead s6) in
  let s := set_block_start s (ds_strstart s) in
  let s := set_insert s (ds_lookahead s) in
  let s := set_lookahead s 0 in
  let s := set_prev_length s (MIN_MATCH - 1) in
  let s := set_match_length s (MIN_MATCH - 1) in
  let s := set_match_available s 0 in
  let st := ds_strm s in
  let st := cset_input (cset_next_in (cset_avail_in st (cs_avail_in saved)) (cs_next_in saved)) (cs_input saved) in
  let s := set_strm s st in
  let s := set_wrap s wrap in
  (s, zret_of_cs (ds_strm s) Z_OK).

Definition sd_tail (wrap : Z) (s3 : deflate_state) (dict' : list Z) : deflate_state * ZRet :=
  sd_fin wrap (ds_strm s3) (setdict_outer (Z.to_nat (zlength dict' + 2)) (fill_window (sd_s4 s3 dict'))).

Lemma sdm_unfold : forall s zc dict,
  deflateSetDictionary_m s zc dict =
  let s0 := set_strm s (cstrm_of_call zc) in
  if deflateStateCheck s0 then (s0, zret_of_cs (cstrm_of_call zc) Z_STREAM_ERROR)
  else if sd_bad s0 then (s0, zret_of_cs (cstrm_of_call zc) Z_STREAM_ERROR)
  else let '(s3, dict') := sd_split (ds_wrap s0) (sd_s2 s0 dict) dict in sd_tail (ds_wrap s0) s3 dict'.
Proof.
  intros s zc dict. unfold deflateSetDictionary_m, sd_split, sd_tail, sd_s4, sd_fin, sd_s2, sd_bad, sd_clear. cbv zeta.
  destruct (deflateStateCheck _); [reflexivity|].
  destruct (_ || _); [reflexivity|].
  destruct (ds_w_size _ <=? zlength dict); reflexivity.
Qed.

Definition LA (s : deflate_state) : Z := ds_lookahead s + cs_avail_in (ds_strm s).
Definition AI (s : deflate_state) : Z := cs_avail_in (ds_strm s).

Lemma fill_window_insert_LA : forall n s str,
  ds_lookahead (fill_window_insert n s str) = ds_lookahead s /\ ds_strm (fill_window_insert n s str) = ds_strm s.
Proof.
  induction n as [|n IH]; intros s str; cbn [fill_window_insert]; [split; reflexivity|].
  destruct (negb _); [|split; reflexivity]. cbv zeta.
  destruct (_ <? _); [split; reflexivity|].
  match goal with |- _ (fill_window_insert _ ?t _) = _ /\ _ => destruct (IH t (str + 1)) as [A B]; rewrite A, B end.
  split; reflexivity.
Qed.

Lemma fw_slide_LA : forall s ws m,
  ds_lookahead (fw_slide s ws m) = ds_lookahead s /\ ds_strm (fw_slide s ws m) = ds_strm s.
Proof. intros. unfold fw_slide. cbv zeta. destruct (_ <? _); split; reflexivity. Qed.

Lemma fw_insert_LA : forall s, ds_lookahead (fw_insert s) = ds_lookahead s /\ ds_strm (fw_insert s) = ds_strm s.
Proof.
  intros s. unfold fw_insert. cbv zeta. destruct (_ <=? _); [|split; reflexivity].
  match goal with |- context [fill_window_insert ?n ?t ?str] => destruct (fill_window_insert_LA n t str) as [A B]; rewrite A, B end.
  split; reflexivity.
Qed.

Lemma read_buf_LA : forall s off m, 0 <= AI s -> 0 <= m ->
  ds_lookahead (fst (read_buf s (RB_window off) m)) = ds_lookahead s
  /\ AI (fst (read_buf s (RB_window off) m)) = AI s - snd (read_buf s (RB_window off) m)
  /\ 0 <= snd (read_buf s (RB_window off) m) <= AI s.
Proof.
  ltac2:(KReplay.run1z (kr_t_RefDeflateDictM ()) [] "##g[p%1p%2p%3p'2g0000S10g001VS11Q11g01;@S12g00FOS13g01;\S14f2O1O2Q12Q13f1O2S15g0081S16!s\$0<iS17f2g00R4S18g00SVS19f4O1O1S1:O2f2Q1:n010!s#$2!tJ%;!tB%=8f3Q18Q19f5!sW%<O2g01=ZS1=g01>>S1>f3Q1<!tS&<f3O2Q17!s:&O3Q17f4!si&6O1!t|%6Q1=Q1>f5!s?&7!t&%?!sk&?f5!t4$>ZS1@!uR%!sZ$1f1f7!sY&9!sY%A!u/3B!sj&BQ1AO2O2f1Q1>f6!s\&8!s\%CO2Q!vu'?5S1Dg01?US1EO1g01@AS1FQ!s3'aS1G!sP%A?S1HQ11f2O2S1If!s:$]Q11O1O4S1Jg01B;S1K!s8$g01BYS1Lg01C=S1M!s;'ChS1Ng01DGS1OQ1Og01DgS1Pg01EGS1QQ!sQ&Q1NQ!sG$Q!sB%kS1R!tU%FVS1S!xK%cjS1TO2S1Ug01G9Q!s>&1G`S1VQ1TO!y$$WO4g01HES1XO7g01HeS1YQ1OO1Q1L!t>7Q!tU9Q!tP'IG!v\$3O2S1Zg01IjS1[Q1UO4Q1XO7S1\Q!t/&g01JQS1]!su9\!t7@Q1UQ1[Q1W!s}&O7O8O8g01K5!s[,PO2S1^g01KWf0f2g01LIS1_Q16g00U4S1`!y`$LcS1a!s;$1M=f0f2O2Q1`O3dg01Mi!uD%f1O3O4S1bi204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123i244__x2!s4$4!y|%Q1>f0f!{`$5Q!{8'!y\%cQ12f2f3O2O2pB1000!s++123!s+$4f0!z|&:!z|%df8f1f6O4i257__arith!tY$5i261H!tH$6f0O1!t7$Cf6!{T&D!{:$Q!{B&Q!{2%!td$!zq%!x|<!x=+Q!x8aU!x8-Q1^Q1b!w%%!vu%!vl%!vd%!s[$!vD$0O2S1e!vT$5Q12f!u$$!vJ-123f0Q1df7O2!u{%!uv,i271bn2002127!#3+%11000!s'$i282b!tJ%8!s+$7!t4$eQ12f0!#4l$2g01NHf!{R%g01NjS1fQ1a!vW$Q13O3g00QWS1g!sJ&O2Q1gf2!s2$Q16Q!sT+3!sT$!t/$a!}r%IiS1hg009nS1iQ10!ui$6g00:K!s4%O2S1jf1g00:kS1k!s;%f:Q1!zd$lQ!s9'g01OMS1mg00B5S1nf:g01PlS1o!t7%DoS1pf:O1f9g01RDS1q!s\%S^S1rg01U=S1s!yv&g002nS1tQ1df5O!za$u!}}$VaS1vQ1uO1f5O4S1wO4O2S1xg01XBS1yg01YfS1z!|s%[IS1{Q1gg01\gS1|Q1xO1S1}g00cLS1~!#4J&20g01^ES21Q1ug01_fS22g01aES23!t<$S24Q1w!vx%6Q!s{$Q1}Q1~Q!#58&1S25O2Q!si'bdS26Q!s\-u!#8q,100!s401S27g002QS28Q1vQ27!uV$2O2S29g01dAS2:Q28g01eXS2;Q29!sG&!zD$!v%$2<!#9z/1S2=O3S2>O1Q1h!}j$!xf,!~#%Q2>O!|7$tQ1dg01g:S2?!xq&!sc%@!#<%$!#;C&2@!#:t$2@Q1dO2!s$%f1!yr&4!yr$S2AQ1_!y\%!s+$7f8!sT$!s,$!#;m12BO2!sd&5Q2BO3S2CeQ2C!#4^&!#312J!#3&C!~]@Z!#7o/S2D!#3WC!#3T@g01gWS2E!#9j,2F!srYWQ2Eg01h>S2!#:t$WQ1ZO3!s}&!szY!ue%Z!sj'2DO7!#5KF!#9%05!yK+f1f1O3S2H!s8,2Q1t!#3m%!y>/!#3}$c!y6%!#9?=<!|E%IQ1hf<O1f9O3!#97&97heq_len!s7$9!zx-hQ!#4V+lO3S2J!{H?J!{H,Q!{C+!s^%K!{C2K!{C&K!{C-ei2:2L0!v1$:f0O1g01haQ2AO1Q20!{I$6!tj1mQ1nf<Q1o!s7$p!uN$;Q1q!s5$rQ!#58$<!tb%2If7O2S2LO2S2MO1!~Y$MO1S2Nf7O4S2OO4O2S2PQ1yQ1z!#4$$f0Q21Q2MQ22Q23!sV&QQ2O!#4K1|Q2PO1Q!#4C&2MQ26Q!sO+S2RQ2M!#4A@SQ!#4<%SO1f7!s\%TQ2:Q28Q2;Q2T!s=&1!sA%U!wN%<!wN8U!wN$2L!w8-f7!w7$f7Q2I!sh%VO2O2f0!#3F29!yE&;!yE%WO2f9Q2W!#3R2X!#3R'6Q2XO3S2YeQ2Y!{/'!#3U5!|x%If!#?k&3O2O4!#3iC!}A]!#G=%i:!#9n'!}S+!se@2!#4g0O7S2[!#4iB!#47Y!#4+'2ZO3S2\Q2EQ2\!#3I'[!#3GLi2;4__x!s4%;S2]!wO-@Q!#EH&!yR$Q1@Q!#3],Q1t!#Eb$S2^Q2^!yI/3!yI%3f!}V&!#3e6!s+$;S2_f0f8!yQ&=!yQ%`Q1hf=!zu$4!#C+&!#3e4!}y$;!}y,;O1f:!}y3;!}y&Wf6O2S2aO2S2b!}y&bO1f6O4S2c!}v%d!}v&21Q2b!}n'bO1Q2c!{_%e!|x'e!s`$!s:$f!|x-f!s=&!|x&g!|x%;!|x8g!|x%a!vU/6!vU%6Q2W!#50'!#3'&d!#3'&!#4{:=!v$,=O1f<!v$3=!v$&`f8O2S2hO2S2i!v$&iO1f8O4S2jO4O2!#4u5iQ26!v,$iO1Q2j!x|$2i!#4F0S2k!v>'k!sv$!u{$l!v>-l!s=&!v>&m!v>%=!v>8m!v>%h!v>/8!v>%8Q2`!v>'!#454:Q2IO2!s,$!#4%2n!#4%'7Q2nO3S2oeQ2oQ2]Q!zE$!#4p&!#BN%hf>!v6%!zB/S2p!wC3!#8G'2R!uw'R!#71+q!uw-q!#710rO!#71=r!#71+!#6p$eQ!tI?M!t2$N!tD's!tD-s!tD1t!tD?t!tD4n0112701!#9e$!#Li$!s:7!ti1!#>:&2<O3S2uO!#>:=u!#>:6!s^%v!#>:1v!#>:%v!#>:-!#>4+i2<1ri2=1ei2>1nn10212712<01021112=1112>!t~%!s+$<i2?4H!#@N&?i2@3!s3'@!uG916Q1j!}K$;!#Aw%!#N&&4Q13O4!s6+!}M&4!}M,4O1f3!}M34!ur&:Q1;!wf%w!}K&!s-$;O4S2x!#4N$y!}O/!~v'yO1S2zQ!#M;'!}e$w!#4l&wO1S2{Q2xO!#?\/2z!#?W+w!~9$!sJ+2w!#?T@|!{I'|!tm%!u%$}!z+-}!s>'!#9&%;O4!#L`2~O3S30!y&%4!y&730!y&+:!y&-!s^$1!y&13!#cW%31Q1:!y&+!x&8g00UTf4g00W0f3O1f2O3S3!s'$3!t[-S34!t^43!t^7!sa%5!t^25O2S36!ta$5!ta3!t$04!s}$!s{$4!xu$!sq,!sf,!s@$!sj+i2A2Hm!{W$Ai2B3Hai!s3$Bi2C1!s>%Ci2D3off!s3$Di2E1s!s1$Eo").
Qed.

Lemma fill_window_body_LA : forall s ws, 0 <= AI s ->
  LA (fst (fill_window_body s ws)) = LA s /\ 0 <= AI (fst (fill_window_body s ws)) <= AI s.
Proof.
  intros s ws Hai. rewrite fill_window_body_eq.
  match goal with |- context [fw_slide s ws ?m] =>
    destruct (fw_slide_LA s ws m) as [E1l E1s]; revert E1l E1s; generalize (fw_slide s ws m) as s1; intros s1 E1l E1s end.
  unfold LA, AI in *.
  destruct (_ <=? ds_strstart s).
  - rewrite E1s. destruct (Z.eqb_spec (cs_avail_in (ds_strm s)) 0) as [A0|A0]; [cbn [fst]; rewrite E1l, E1s; lia|].
    match goal with |- context [read_buf s1 (RB_window ?off) ?m] =>
      destruct (read_buf_LA s1 off m ltac:(unfold AI; rewrite E1s; lia) ltac:(apply wrap32_range)) as (R1 & R2 & R3);
      destruct (read_buf s1 (RB_window off) m) as [s2 n] end.
    unfold AI in *. cbn [fst snd] in *.
    destruct (fw_insert_LA (set_lookahead s2 (ds_lookahead s2 + n))) as [F1 F2]. rewrite F1, F2. dsred. rewrite E1s in R2, R3. lia.
  - destruct (Z.eqb_spec (cs_avail_in (ds_strm s)) 0) as [A0|A0]; [cbn [fst]; lia|].
    match goal with |- context [read_buf s (RB_window ?off) ?m] =>
      destruct (read_buf_LA s off m ltac:(unfold AI; lia) ltac:(apply wrap32_range)) as (R1 & R2 & R3);
      destruct (read_buf s (RB_window off) m) as [s2 n] end.
    unfold AI in *. cbn [fst snd] in *.
    destruct (fw_insert_LA (set_lookahead s2 (ds_lookahead s2 + n))) as [F1 F2]. rewrite F1, F2. dsred. lia.
Qed.

Lemma fill_window_loop_LA : forall f s ws, 0 <= AI s ->
  LA (fill_window_loop f s ws) = LA s /\ 0 <= AI (fill_window_loop f s ws) <= AI s.
Proof.
  induction f as [|f IH]; intros s ws Hai; cbn [fill_window_loop]; [lia|].
  destruct (fill_window_body_LA s ws Hai) as [B1 B2].
  destruct (fill_window_body s ws) as [s1 brk]. cbn [fst] in B1, B2.
  destruct brk; [lia|]. destruct (_ && _); [|lia].
  destruct (IH s1 ws ltac:(lia)) as [C1 C2]. lia.
Qed.

Lemma fill_window_high_LA : forall s, LA (fill_window_high s) = LA s /\ AI (fill_window_high s) = AI s.
Proof.
  intros s. unfold fill_window_high. cbv zeta.
  destruct (_ <? ds_window_size s); [|split; reflexivity].
  destruct (_ <? ds_strstart s + ds_lookahead s); [split; reflexivity|].
  destruct (_ <? _); split; reflexivity.
Qed.

Lemma fill_window_LA : forall s, 0 <= AI s ->
  LA (fill_window s) = LA s /\ 0 <= AI (fill_window s) <= AI s.
Proof.
  intros s Hai. unfold fill_window. cbv zeta.
  destruct (fill_window_high_LA (fill_window_loop 263 s (ds_w_size s))) as [A B]. rewrite A, B.
  apply fill_window_loop_LA. exact Hai.
Qed.

Definition sdput3 (s t : deflate_state) : deflate_state :=
  set_head (set_prev (set_ins_h s (ds_ins_h t)) (ds_prev t)) (ds_head t).

Lemma setdict_inner_eq : forall k s str n,
  fst (setdict_inner k s str n) = sdput3 s (fst (setdict_inner k s str n))
  /\ (k = Z.to_nat n -> 1 <= n -> snd (setdict_inner k s str n) = str + n).
Proof.
  ltac2:(KReplay.run1z_chk (kr_t_RefDeflateDictM ()) [] "#$gxp%1p%2p%3p%4p'2p'3g01i_S10g01j>Q10g0000S11g001VS12Q12g01>ZS13g01LcS14Q!sD$9nS15Q11!sG%j_S16f3f2f1f0O4O3S17g01l>S18f2Q17O2O3Q14Q10f3g00]6S19f0O1O3g01;@S1:g00cLS1;g00cjS1<O1f1O2S1=!s]$2g01g:S1>!tA%Q16f5f4f3f2O4O3g002QS1?!s6$2S1@O3pB1000!s+%O2i201npB1120i213str!s3$1i221s!s1$2S1Ai231kpB0123!t5'2g01m^S1B!tT$1Q!uj,0:kS1C!s4%f2f1!ul%DQ!ug%D!ug,g01n9S1EQ!uh'S1FQ!uM'Q!uH,!sr'4f3O4O3Q!u<3!sE$!tS0!sZ,0!u~%S1GQ18f0Q1GO2O3f!u7&nXS1H!uE%!s%@H!s+'!sSG!s%;H!s%4!sA2!s2+!sn?g01olS1Ig021?S1JQ1IO1Q!s-:g01[Ig01LIS1K!v0$8g021afqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f!zY+!{s$rS1L!wx5Q1Lp+026O4O3O2O2i247ds_strm!z?$4i25Bds_pending_buf_bl!z[%5i26;ds_head!s;+6i27;ds_prev!s;+7i28=ds_window!s=+8i29;ds_sel!s|,9i2:=ds_high_water!s=$:i2;;ds_bi_valid!s;$;i2<9!s;%buf!s9$<i2=9ds_insert!s9$=i2>:ds_matches!s:$>i2?=!u_$atic_len!s=$?i2@:ds_opt!s:+@i2A:ds_sym_en!tG%Ai2B;!s:&nex!t6%Bi2C>ds_lit_bufsize!s>$Ci2D8ds_depth!s8$Di2E!vX&p_max!s;$Ei2F!s;+!tK'Fi2G7!s;&!s7$Gi2H!u~$l_coun!tH%Hi2I>!s;%max_cod!tH%Ii2J=ds_d!s=1Ji2K=ds_!sT2Ki2L=!sl%tree_dl!s=$Li2M!s=/fc!s=$Mi2N?ds_dyn_d!sV/Ni2O!s?1!sX&Oi2P!s?'l!sX/Pi2Q!s?1!sX&Qi2R=ds_nice!x,%!s=$Ri2S=ds_good!s=-Si2T!w[$trategy!s;$Ti2U8ds_leve!t<%Ui2VA!x}$x_lazy!sh-Vi2WC!sA&chain_leng!w{&Wi2X>!{@'!s>-Xi2Y<ds_lookahea!y8%Yi2Z>!z3'_sta!zK&Zi2[!ts&!s;,[i2\B!sS+availabl!w\%\i2]=!tE'!ty,]i2^?!sY+!t]-^i2_!xz%ock!tG-_i2`!|f$ash_shif!s=%`i2a<!s='mas!};%ai2b!s<+bit!|C%bi2c!s<+!{E+ci2d8!}$%_!tQ%di2e!zs&!v'%ei2f7!u:&!s7$fi2g>!~o,!sr+gi2h9!s>+!s9$hi2i!s9$!tl,ii2j!s9%!ti+ji2k!s9%!sr+ki2l!{L$ast_flus!tk%li2m9ds_metho!tm%mi2n:ds_gzinde!}D%ni2o9!s:$!u<+oi2p7ds_wr!}B&pi2q:!#5s+!s:$qi2r>!#6/,ou!w-%ri2sC!#6G1!ty+si2t>!sC1!s>$ti2u9!#4T%u!u_%u!#9C~!#9CLi2v1dn0112v0001r112u12t12s12r12q12p12o12n12m12l12k12j12i12h12g12f12e12d12c12b12a12`12_12^12]12\12[12Z12Y12X12W12V12U12T12S12R12Q12P12O12N12M12L12K12J12I12H12G12F12E12D12C12B12A12@12?12>12=12<12;12:129128127126125124Q1FQ1=g023GS1M!#An$Q!#Ai$2O1!#B$%2g00FOS1Ng023nS1OQ1Nf2O2O3S1Pg024KS1Q!s_$2!sh%O1g0250S1R!sf%O1!sD$0g025P!#B^&Rf1O1Q1R!#Bz$!#Ez%1f0O3g025m!s1$2O3i2w1!#50$wi2x1!zk%xS1S!tu$NQ1K!st$NO2!u'&!s5$!tq$0O2!sT'Tf2!tc$6PS1U!sH$0!#A%&9Q12f0!sO%Q1RQ1Tg0275S1Vf2f2!t-%!ud$<O<f1O4Q!uj$7bS1WQ1Nf3O2g028DS1XQ13g01>>S1Y!s@&!ub'O!s6&S1Zf3O!s?$3Q1:f3!u/&!sL%ZQ1N!#?|$!sX&4O2Q12p-0p-!t}&g028^S1[g01?US1\g029>S1]g029jS1^!sI%:SS1_!sW$EO2S1`Q!s?';<S1a!s1&e!s-%<FQ1<O1O2S1bQ!s\$g02<dS1cQ1cQ1EO1O1S1d!#G}$a!s{$!sN&!sF+2O3O3!w}$=CS1eO2g01?5S1fQ1\!#K0%@AS1g!s5$g01@aS1h!sg$h!#EH$A?S1i!w,&S1jf!s:$]S1k!yR$O4f2Q!sF%!tu$lO4g01B;S1m!sF$g01BYS1ng01C=S1o!s;'ChS1pg01DGS1qQ1qg01DgS1rg02=oS1sQ!sQ&Q1pQ!sG$Q1rg01JQS1t!sB:EGS1u!sB;kS1v!uF%IGS1w!zU'S1xg01G9g01FVS1y!sI%i:!w=+z!uF$HES1{O7Q!t-9Q!t%$Q!sd'G`S1|Q1|!sj%!sl$}g01gWS1~Q1zO4Q1{O7S20O7Q!uC9!t6Bzg01IjS21Q1x!st+2g02>SS23!s`7f4O6O7O7g01HeS24Q1qO1Q1n!tKVxQ1~Q1}!tF&Q!sr`!wM%;!w3'25Q21!v@/6!t,+!uM:5O6O8O8O8g01K5!sI,rO2S27g01KWf0f2Q1Kg0081S28g00U4S29!~7%28g01M=f0f2O2Q29O3dg01Mi!y5%f1O3O4S2:i2y4__ffpB212yi2z8__varmap!s8$zi2{5__wit!s5${i2|4__x1pB012|i2}4__x!#5D$}i2~4__p!sB%~i304__p!sB$30!#3R-Q1XQ13Q!#4[$0!#45&!#7%$!#4P'0!{&$f2!#4D$!#4V$Nf!~k$:!vv'f2O2f6!#S9-!s++12|!s+$}!s+$~pB1130f0!#T2;8f7!#T2$?f7f6O2S2;!#9{&f1Q1NO3S2<f1f6f2f3f4O7i317__arithpB2131i322z1!s2$2i332H!s2%3!s+'0!tg$0000O4!uZ$!#U016Q1E!#YE,2=!#VW$2=!#5X$!#V@7!sZ$!#Xc'!#V?3O2!#A+$!#9[$!w^%!#9x$A!sh'2g01NHg002nS2>f0!zq/?!wI$g01NjS2@!tK&!s<%3g00QWS2A!s6&2S2BO2Q2AQ2>f1!sk/C!#9`$28Q!si,>f!|%0D!v~&E!v56!{<$:!#U:$2O2S2Fg02?7S2G!#=\$6f8g02?US2Hg02A4S2Ig00]VS2Jf6g00`NS2K!s0$amS2Lf6O1g00_6S2M!#?F$DoS2Nf6O1Q1?f5Q2>g00XL!tm/O!#9^$S2PO2S2Qg02BSS2R!#:O$CkS2SQ2QO1g02EIS2Tf5g02EgS2U!s=$O2Q!t9&2GGS2V!s;$Q2PO3O4O2S2WQ!sq$Q2VQ2W!s@$g02HeS2Xf5O1!sJ%Y!tj%!tb-ZQ2>f4!s8/[O4S2\!#Vm+2YQ2ZO4S2]n010!s#$20101O3S2^Q18f6Q2^!#]J+Q1cf8O1Q19f4O!sK$_!|w/5O2S2`!z>328Q2FQ2Gf3!wQ%:Q2HQ2IQ2Jf8Q2Kf8Q2L!s|$!ux$Q2N!t1%?f7Q!vt,aO2S2b!u|'SQ2bO1Q2Tf7Q2U!s3$!v`'!vA$!sC$a!v['c!v[-c!s@$Q2Xf7!vV'd!t:%!vD-eQ2>f6!s8/fO4S2g!vV-dQ2eO4S2h!vV3Q2;!|m3f1!{9,3!s|/i!{9&jQ!#b#'2Y!w<&YO2S2kO3Q2_Q!vr+2e!t,4Q!#]q$2kO2!sQ'!#GO'cf:!ws%6!ws%l!wa'?Q1R!sB%!t['!#CY%6O2O3S2mQ!#GX2Q!#GS-S!t%+2Q1?!~m1!#Xv$xS2o!t2&O1Q1U!#H/$Q!#8#%c!st$RQ2og02J<S2pf:!t`+!#GW$!sa%2O<!u5&Q1T!s,%!#GECQ1Vf6f6!#G@%6!#G@,2mg02J`S2qf;O1!zw$NQ1Rf;!uw%WQ1Nf8O!#9o08!#GL18O2S2rf8!#9z,8!#GL-2r!#GL29O!#cH-!#EK$Q!#ED%!#E9$Q1jf1Q!#D}'S2sQ!#Dj%!#?;W!#?'%y!t$$|!w_+t!#@?eg01h>S2u!t5$tQ25O3S2vQ1~!#Bf+!t,,!sn@2KES2!#A4$!tw%<O2S2x!sy&yQ1~Q!sE%2xQ2tO3S2!#AK&O8O8Q27Q2:!#?s$!#?g$!#?^$!#?V$!#?N$!w8'=Q2E!{^+!#9I0{!s8$f3O2!|b1!#>X-f0f;f<f5f7O4!#=Y$!#=S$!#=G$i344cstr!s4$4!#=[I!#5g&Q29O1Q2\Q!#6|6|!~f&|O2!~c2!#6W3!sn&gQ!#4<Gei351EpB0135f0O1g01haQ2jO1f7!#8^$Q2[O3!u-7\O3S2}Q18!sN$}!#qs,8Q19Q2[!#S1$!#8_'Q2>!#:/0~!|\,!u;+gO3Q1?Q2eQ2f!wO3!|r&!#A:2f9!#99+7Q2Kf7Q2Lf7!#99-7O1Q1?f6!#99+30O2S31!#99+31!#99$6Q2U!s3$!#99-!sC$30!#99%32!#99+32!s@$Q2Xf6!#99%33!t:%!#6L+2~O4O3S34Q18Q33Q34!vK-9!vK$~!vK4f!v<516f;!ub,9Q2Kf9Q2Lf9!ub/9!ub%8!ub-5O2S36!ub-6!ub%8!ub$6!ub26O1Q35!ub'7!ub-7!s@$Q2Xf8!ub'8!t:%!xD,39Q2>!#<//3:O4S3;!xG%39Q3:!xG3!yt7gO3S3<Q18f8Q3<!{]%l!#?E-7!v>8<!v>,:Q2Kf:Q2Lf:!v>/:!v>%9!v>-=O2S3>!v>->!v>%9!v>$>!v>2>O1Q3=!v>'?!v>-?!s@$Q2Xf9!v>%!t7%!xw->!vJ1@!#J^&9f8!{T5!#KA%!v4-3;O3S3A!y]$8Q3A!y]-<Q19Q3@!}&6!tO-S3B!vT8>!vT,<Q2Kf<Q2Lf<!vT/<!vT%;!vT-CO2S3D!vT-D!vT%;!vT$D!vT2DO1Q3C!vT'E!vT-E!s@$Q2Xf;!yl'F!t:%!u--GQ2>f:!s8/HO4S3I!yl&GQ3H!yl5B!#335=!ua,;Q2Kf;Q2Lf;!ua/;!ua%:!ua-JO2S3K!ua-K!ua%:!ua$K!ua2KO1Q3J!ua'L!ua-L!s@$Q2Xf:!ua'M!t:%!y:,3B!#33$NQ18f;Q3NO2S3O!#HB-=O1Q19!yz$3S3P!{{/:O2S3Q!xP6?!um,=Q2Kf=Q2L!so$!um+!s|$?f<!um-RO2S3S!um-S!um%<!um$S!um2SO1Q3R!um'T!um-T!s@$Q2Xf<!{~,<!x;/UQ2>!x_1V!u|%W!sQ$f;!xK5!xH$!vD$Q3M!vE$O3g02Kh!uk$4Q11O1g02Lb!s0$!|R-IO3S3X!s^$FQ3X!|v%8f<!s2$S3YQ3Yg02MR!t-$YO2O9i365lemmapB0136f!#En$1Q3OO2O2Q3PQ3Qg02N>!w3$?Q3UQ3V!#Co%4Q1!t/$?f=f<O2O3i371z!so$7!#Hk/?!xD%;!#i@+!#Hh%!s?$!y5+!#Du$!v-$S3Z!#HhE?O1Q!#HM$?!#HMAQ2pf!t@,!#HH&?!wV%[!#HK$!|'$T!s,%!#HKG;f;!#HK%;!#HK+S3\Q3Z!uu+f@Q19Q2>!y&1]O1S3^O3S3_!#5$1=!sM/`!#5$7B!{V,@Q2Kf@Q2Lf@!{V/@!{V%?!{V-aO2S3!#Pe,3!#Pe%?!{V$!#Pe1!sC$3!#Pe&3!#Pe,3c!s@$Q2X!v[$!{V&?!u'/dQ2>f>!s8/e!#8Y%Q3dQ3e!{U,S3f!{X-!wX$!u0$OQ1NQ3]O2O3Q!sI'S3gg02N\Q!vP13]O2S3h!vD6A!vD,?Q2Kf?Q2L!yG%!vD'!xy$?f>!vD-iO2S3j!vD-j!vD%>!vD$j!vD2jO1Q3i!vD'k!vD-k!s@$Q2Xf>!vD,!v20lQ3`!v5+!s3$!v5-m!v/2TQ!yH%nO3!#ao$f1f1!#39&012!#zO$xQ!v#8@!v#,>Q2Kf>Q2Lf>!v#/>!v#%=!v#-oO2S3p!v#-p!v#%=!v#$p!v#2pO1Q3o!v#'q!v#-q!s@$Q2Xf=!v#,!{J0rQ3]!v#+r!xe&O2S3s!~_Bf@!v>+K!vK,O2Q3^Q3n!}yIQ3]Q3]!sg&!tI$<O<g02OFQ3mQ3sQ1Kp-0Q3s!}?$!s1$mQ3sO3eO3O6f3O4S3tQ3gQ2qfAO!#Sp,A!uS%u!#Ss$!{\$S3v!#Sw-!s:$!wu'O!sK,wQ!t'$!#Sz%Q3e!#S{-3w!#S{'S3x!s^&2>!}7/O2S3!#Pw$WQ1Nf@O2S3z!#U@/@!tF1!sI%{f@!#U@,@!tC0{!tC-|!s[&AO2S3!#Q1'!#UF4!#U1-!#Tr?!#RZ$yQ2vO3Q1~Q!#R]'!#RYN!#9I&2nQ2C!y{%0f1!|a&!#R@-CfDO2!#ho&82z!s2%8i392H!s2%9!#RT-!#RL$i3:2B0!s2$!t^$33Q3Wf2g02O!#\W$0f?Q19Q3VO1S3~!#;&+!#9e%!xL%VO2S40O3!{=C!#:E'3[Q3~Q40!{1K!s%$!{1&V!{1%Q!#:'$!zb03uQ3vQ3xQ!y=%3zQ3|Q!x9$!#3b$!#nY0!s%%[Q1\Q1]!#z^$!#yu6!s%%dO1S41O1S42!{f$43O3!sZ'!sQ$42O2S44!sn94!sY$5O3Q1`!#zh$Q1!|2$!tL143!se344!t5+45!sc3!#{C&O3!#\z2!s+%iQ12f4O2f2!#]/+f1!s>&3O2O4!#]:C!#z`7!#x>:!#u596O6Q!#xu>22!s`;7!#x>$!#^+C!ttg8O6!~,Bt!}z$u!vy$z!#]{$46!#]g&!#{KX46Q!#{F-!tj;9!u~J!u5@y!#{9O!#zT,!sH9g02PWS47!ukX!#bK-O6!#bMGQ2x!wF$t!#ay,!s$%!#6LFi3;4__x3pB013;i3<4__x4!s4$<!sH$~!s2$0i3=4__p!sN%=i3>4__p!sN%>!#3J<XQ13f4!#5@$f3f2!#9e,!$'#$f5!#gs$!sO$7!sO&2Q2i!#;U,!#m`$2f8!#{N,2{f5O3!#mR,f!#w9%2Q;S48!#E9-f5f6!#d03!s+5!#{t/3;!s+$<!#|$-!s+$=!s+$>!#|4&!$2c$!#=t&2>fC!#='-Q2<!#<m%CO2f1fCf3Q1RfGO1f2f4f7f8f?O=p!#eN+8!#:+:!#9~-O4!#80P!s%$!#k`2l!#kKe2x!|AJ!{rW!#kM%!#jR%49!|$Y!tv$49!#j{K!vJ$!#V}+!$&w'Q!#}Z$3Q!yq,!#O$,DO2!yc5f0fC!xO$3!xOT2O6!#k,0i3?1B!|z$?i3@1A!s1$@!$<T$n211100001012!s/$00i3A1a!ss$A!#kh=g00dOS4:O!#km:4;!#km$4;O!#kmD!sn%!#kmJp!#kh'i3B1bi3C1ri3D1en10213B13C01021113D1112!#Bh$B!s+$C!#n4?BO1Q16f4!#Lp+2Q2Kf2Q2Lf2!#Lp-!yI$?f1!#Lp+4<O2S4=!#Lp+4=!#Lp$1Q2U!s3$!#Lp-!sC$4<!#Lp%4!#eF'VQ4>!s@$Q2Xf1!#^V%4?!t:%!#Ls+4@Q2?O4!#|d+4?Q4@O4!wL5A!$/+$4!#dM,Q1cf4O1!$^\+4B!$/B5!v3,AQ!$,8$!uj$6f6!v;,4Q2Kf4Q2L!sv$!v;+!t'$?f3!v;-CO2S4!#dN,4!#dN%3!v;$!#dN1!sC$4!#dN&4!#dN,4E!s@$Q2Xf3!v;'F!t:%!v;-GQ2D!v;0FQ4G!v;5!$1e6!$2w9!vO$!$2{,4H!vu&H!vu$!v_8!s^%6O1!$3#Ri3E2IH!{K$E!s8$3f0O4!s0%o").
Qed.

Lemma setdict_outer_S : forall f s,
  setdict_outer (S f) s =
  if MIN_MATCH <=? ds_lookahead s
  then let n := ds_lookahead s - (MIN_MATCH - 1) in
       let r := setdict_inner (Z.to_nat n) s (ds_strstart s) n in
       setdict_outer f (fill_window (set_lookahead (set_strstart (fst r) (snd r)) (MIN_MATCH - 1)))
  else s.
Proof.
  intros f s. cbn [setdict_outer]. destruct (_ <=? _); [|reflexivity].
  cbv zeta. destruct (setdict_inner _ _ _ _); reflexivity.
Qed.

Definition csput0 (c d : cstrm) : cstrm :=
  mkCS (cs_input c) (cs_next_in d) (cs_avail_in d) (cs_out_rev c) (cs_avail_out c) (cs_total_in d)
       (cs_total_out c) (cs_msg c) (cs_data_type c) (cs_adler c).

Definition CSK0 (s t : deflate_state) : Prop := ds_strm t = csput0 (ds_strm s) (ds_strm t) /\ ds_wrap t = 0.

