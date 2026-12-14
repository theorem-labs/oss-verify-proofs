(* [comment removed for export] *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees DeflateLz Deflate DeflateInvHash DeflateInvKeep OverlayFBS.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import AdlerModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import DeflateInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import DeflInvTally.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_DeflInvFw () := KReplay.lz_vm "##|GI47Corelib7Numbers7BinNums1Z00!sD,4Init9Datatypes4bool00I:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state!t/i9DeflInvFw4dwin!u+jFillWinModel5fw_wf!t#i:!v,&Inv4dcfg!s|t5dinvR00K!xh?1!xh25Logic2eq00C!xbs9ds_w_size!t%t<ds_hash!t+%56Stdlib6ZArith6BinInt1Z2l!tHu7ds_wrapC!vf73not!t@t8ds_level!wgxstatus!t%t:BUSY_STATE!t&g6ZIface7arr_len!w&ucs_input!yFxstrm!}-83and00!z~>t!sB<3pow!~H@2!sD=8positive!sKI3!y4ucs_next_i!x9u;cs_avail_in!v\=add!tHxtotal!uMw8cs_adlerC!#9+p8!s{$_ok!s~r:dcfg_size!#3ct>ds_lit_buf!#8N?3mul!uMr7cf_wrap!}1@3!tCr6di_ins!#8Nwinser!#5Mt;!#5M$sta!t'i!wI/di_lo!zoi!#?;3lookahead!u'r5di_sl!s{vm!|mymatch_!x,w5di_ih!#5vt!{2%_h!t}vhw!t}t=ds_high_wat!#7ztcf_hbits!|1xhash_!t+$!#@a68eq_ind_r!#7<<div!sC=sub!#5>tMIN_MATCHK!#Bd;1!#A@F1!u-<7div_pos!sG<>pow_pos_nonneg!#D=74True!#D>=:pow!sf&K!#To;list01I4!sj&9micromega:ZM!s1';!t#%!vz$!#Uc>!sr$0K!sr56VarMap1t03!sD@1!sD@2I!sD?!tF75Tauto8GFormula08!sh6=Ring!ua+7!sQ'0C!su;5eKind!u|=uni!t\?4ki!yV%!t|D5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!x38!sp22K!v>A!uvG3!sj<6option02!tWE4!sIE3!xY<8B!tZ&!sH6!|--CZ!sT$Checker_soundK!#Y/:1!v8=bool01!t:A=!t:0!sR6!{x&4find!x=I5!#3H;Bdiv_lt_upper_b!uN%!vmC5!#;Dxash_shif!#?Gr9cf_h!t#l>!t#,Keep6ct_w!#OEh!#IW1cty!t~v3u8a!#<>tds_window!u$v7ct_prev!t%v4u16!v+u7ds!u#{7ct_!#KSj!u&4!t#k!u&25ct_in!#DJ76!#DJ$!tCg!#aG-ge!#Kjscf_wl!s{vp!s{whlK!y6g!#o_5!#>}I1!#5ercf_wsz!s|r8cf_wmask!s~vhmask!#<8D7!#[}=N!#BA>list!#AS7!#IK:2!x$D5Psatz06!sOK!tl=3nat!sEC1!t5K5!sOK7!v+N!tLL!#E3>3Pol01".
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition zapin (st : cstrm) : cstrm := cset_next_in (cset_avail_in (cset_adler (cset_total_in st 0) 0) 0) 0.
(*                          zlib 1.4's fill_window also writes slid (slide_hash), so fwzap zeroes it too *)
Definition fwzap (s : deflate_state) : deflate_state := set_slid (set_strm (set_high_water (set_lookahead (set_ins_h (set_prev (set_head (set_insert (set_block_start (set_strstart (set_match_start (set_window s arr0) 0) 0) 0) 0) arr0) arr0) 0) 0) 0) (zapin (ds_strm s))) 0.

Lemma fw_status : forall s s', fwzap s' = fwzap s -> ds_status s' = ds_status s.
Proof. intros s s' H. apply (f_equal ds_status) in H. destruct s, s'. exact H. Qed.
Lemma fw_pending_buf : forall s s', fwzap s' = fwzap s -> ds_pending_buf s' = ds_pending_buf s.
Proof. intros s s' H. apply (f_equal ds_pending_buf) in H. destruct s, s'. exact H. Qed.
Lemma fw_pending_buf_size : forall s s', fwzap s' = fwzap s -> ds_pending_buf_size s' = ds_pending_buf_size s.
Proof. intros s s' H. apply (f_equal ds_pending_buf_size) in H. destruct s, s'. exact H. Qed.
Lemma fw_pending_out : forall s s', fwzap s' = fwzap s -> ds_pending_out s' = ds_pending_out s.
Proof. intros s s' H. apply (f_equal ds_pending_out) in H. destruct s, s'. exact H. Qed.
Lemma fw_pending : forall s s', fwzap s' = fwzap s -> ds_pending s' = ds_pending s.
Proof. intros s s' H. apply (f_equal ds_pending) in H. destruct s, s'. exact H. Qed.
Lemma fw_wrap : forall s s', fwzap s' = fwzap s -> ds_wrap s' = ds_wrap s.
Proof. intros s s' H. apply (f_equal ds_wrap) in H. destruct s, s'. exact H. Qed.
Lemma fw_gzhead : forall s s', fwzap s' = fwzap s -> ds_gzhead s' = ds_gzhead s.
Proof. intros s s' H. apply (f_equal ds_gzhead) in H. destruct s, s'. exact H. Qed.
(* [comment removed for export] *)
Lemma fw_method : forall s s', fwzap s' = fwzap s -> ds_method s' = ds_method s.
Proof. intros s s' H. apply (f_equal ds_method) in H. destruct s, s'. exact H. Qed.
Lemma fw_last_flush : forall s s', fwzap s' = fwzap s -> ds_last_flush s' = ds_last_flush s.
Proof. intros s s' H. apply (f_equal ds_last_flush) in H. destruct s, s'. exact H. Qed.
Lemma fw_w_size : forall s s', fwzap s' = fwzap s -> ds_w_size s' = ds_w_size s.
Proof. intros s s' H. apply (f_equal ds_w_size) in H. destruct s, s'. exact H. Qed.
Lemma fw_w_bits : forall s s', fwzap s' = fwzap s -> ds_w_bits s' = ds_w_bits s.
Proof. intros s s' H. apply (f_equal ds_w_bits) in H. destruct s, s'. exact H. Qed.
Lemma fw_w_mask : forall s s', fwzap s' = fwzap s -> ds_w_mask s' = ds_w_mask s.
Proof. intros s s' H. apply (f_equal ds_w_mask) in H. destruct s, s'. exact H. Qed.
Lemma fw_window_size : forall s s', fwzap s' = fwzap s -> ds_window_size s' = ds_window_size s.
Proof. intros s s' H. apply (f_equal ds_window_size) in H. destruct s, s'. exact H. Qed.
Lemma fw_hash_size : forall s s', fwzap s' = fwzap s -> ds_hash_size s' = ds_hash_size s.
Proof. intros s s' H. apply (f_equal ds_hash_size) in H. destruct s, s'. exact H. Qed.
Lemma fw_hash_bits : forall s s', fwzap s' = fwzap s -> ds_hash_bits s' = ds_hash_bits s.
Proof. intros s s' H. apply (f_equal ds_hash_bits) in H. destruct s, s'. exact H. Qed.
Lemma fw_hash_mask : forall s s', fwzap s' = fwzap s -> ds_hash_mask s' = ds_hash_mask s.
Proof. intros s s' H. apply (f_equal ds_hash_mask) in H. destruct s, s'. exact H. Qed.
Lemma fw_hash_shift : forall s s', fwzap s' = fwzap s -> ds_hash_shift s' = ds_hash_shift s.
Proof. intros s s' H. apply (f_equal ds_hash_shift) in H. destruct s, s'. exact H. Qed.
Lemma fw_match_length : forall s s', fwzap s' = fwzap s -> ds_match_length s' = ds_match_length s.
Proof. intros s s' H. apply (f_equal ds_match_length) in H. destruct s, s'. exact H. Qed.
Lemma fw_prev_match : forall s s', fwzap s' = fwzap s -> ds_prev_match s' = ds_prev_match s.
Proof. intros s s' H. apply (f_equal ds_prev_match) in H. destruct s, s'. exact H. Qed.
Lemma fw_match_available : forall s s', fwzap s' = fwzap s -> ds_match_available s' = ds_match_available s.
Proof. intros s s' H. apply (f_equal ds_match_available) in H. destruct s, s'. exact H. Qed.
Lemma fw_prev_length : forall s s', fwzap s' = fwzap s -> ds_prev_length s' = ds_prev_length s.
Proof. intros s s' H. apply (f_equal ds_prev_length) in H. destruct s, s'. exact H. Qed.
Lemma fw_max_chain_length : forall s s', fwzap s' = fwzap s -> ds_max_chain_length s' = ds_max_chain_length s.
Proof. intros s s' H. apply (f_equal ds_max_chain_length) in H. destruct s, s'. exact H. Qed.
Lemma fw_max_lazy_match : forall s s', fwzap s' = fwzap s -> ds_max_lazy_match s' = ds_max_lazy_match s.
Proof. intros s s' H. apply (f_equal ds_max_lazy_match) in H. destruct s, s'. exact H. Qed.
Lemma fw_level : forall s s', fwzap s' = fwzap s -> ds_level s' = ds_level s.
Proof. intros s s' H. apply (f_equal ds_level) in H. destruct s, s'. exact H. Qed.
Lemma fw_strategy : forall s s', fwzap s' = fwzap s -> ds_strategy s' = ds_strategy s.
Proof. intros s s' H. apply (f_equal ds_strategy) in H. destruct s, s'. exact H. Qed.
Lemma fw_good_match : forall s s', fwzap s' = fwzap s -> ds_good_match s' = ds_good_match s.
Proof. intros s s' H. apply (f_equal ds_good_match) in H. destruct s, s'. exact H. Qed.
Lemma fw_nice_match : forall s s', fwzap s' = fwzap s -> ds_nice_match s' = ds_nice_match s.
Proof. intros s s' H. apply (f_equal ds_nice_match) in H. destruct s, s'. exact H. Qed.
Lemma fw_dyn_ltree_fc : forall s s', fwzap s' = fwzap s -> ds_dyn_ltree_fc s' = ds_dyn_ltree_fc s.
Proof. intros s s' H. apply (f_equal ds_dyn_ltree_fc) in H. destruct s, s'. exact H. Qed.
Lemma fw_dyn_ltree_dl : forall s s', fwzap s' = fwzap s -> ds_dyn_ltree_dl s' = ds_dyn_ltree_dl s.
Proof. intros s s' H. apply (f_equal ds_dyn_ltree_dl) in H. destruct s, s'. exact H. Qed.
Lemma fw_dyn_dtree_fc : forall s s', fwzap s' = fwzap s -> ds_dyn_dtree_fc s' = ds_dyn_dtree_fc s.
Proof. intros s s' H. apply (f_equal ds_dyn_dtree_fc) in H. destruct s, s'. exact H. Qed.
Lemma fw_dyn_dtree_dl : forall s s', fwzap s' = fwzap s -> ds_dyn_dtree_dl s' = ds_dyn_dtree_dl s.
Proof. intros s s' H. apply (f_equal ds_dyn_dtree_dl) in H. destruct s, s'. exact H. Qed.
Lemma fw_bl_tree_fc : forall s s', fwzap s' = fwzap s -> ds_bl_tree_fc s' = ds_bl_tree_fc s.
Proof. intros s s' H. apply (f_equal ds_bl_tree_fc) in H. destruct s, s'. exact H. Qed.
Lemma fw_bl_tree_dl : forall s s', fwzap s' = fwzap s -> ds_bl_tree_dl s' = ds_bl_tree_dl s.
Proof. intros s s' H. apply (f_equal ds_bl_tree_dl) in H. destruct s, s'. exact H. Qed.
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma fw_bl_count : forall s s', fwzap s' = fwzap s -> ds_bl_count s' = ds_bl_count s.
Proof. intros s s' H. apply (f_equal ds_bl_count) in H. destruct s, s'. exact H. Qed.
Lemma fw_heap : forall s s', fwzap s' = fwzap s -> ds_heap s' = ds_heap s.
Proof. intros s s' H. apply (f_equal ds_heap) in H. destruct s, s'. exact H. Qed.
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma fw_depth : forall s s', fwzap s' = fwzap s -> ds_depth s' = ds_depth s.
Proof. intros s s' H. apply (f_equal ds_depth) in H. destruct s, s'. exact H. Qed.
Lemma fw_lit_bufsize : forall s s', fwzap s' = fwzap s -> ds_lit_bufsize s' = ds_lit_bufsize s.
Proof. intros s s' H. apply (f_equal ds_lit_bufsize) in H. destruct s, s'. exact H. Qed.
Lemma fw_sym_next : forall s s', fwzap s' = fwzap s -> ds_sym_next s' = ds_sym_next s.
Proof. intros s s' H. apply (f_equal ds_sym_next) in H. destruct s, s'. exact H. Qed.
Lemma fw_sym_end : forall s s', fwzap s' = fwzap s -> ds_sym_end s' = ds_sym_end s.
Proof. intros s s' H. apply (f_equal ds_sym_end) in H. destruct s, s'. exact H. Qed.
Lemma fw_opt_len : forall s s', fwzap s' = fwzap s -> ds_opt_len s' = ds_opt_len s.
Proof. intros s s' H. apply (f_equal ds_opt_len) in H. destruct s, s'. exact H. Qed.
Lemma fw_static_len : forall s s', fwzap s' = fwzap s -> ds_static_len s' = ds_static_len s.
Proof. intros s s' H. apply (f_equal ds_static_len) in H. destruct s, s'. exact H. Qed.
Lemma fw_matches : forall s s', fwzap s' = fwzap s -> ds_matches s' = ds_matches s.
Proof. intros s s' H. apply (f_equal ds_matches) in H. destruct s, s'. exact H. Qed.
Lemma fw_bi_buf : forall s s', fwzap s' = fwzap s -> ds_bi_buf s' = ds_bi_buf s.
Proof. intros s s' H. apply (f_equal ds_bi_buf) in H. destruct s, s'. exact H. Qed.
Lemma fw_bi_valid : forall s s', fwzap s' = fwzap s -> ds_bi_valid s' = ds_bi_valid s.
Proof. intros s s' H. apply (f_equal ds_bi_valid) in H. destruct s, s'. exact H. Qed.
(* [comment removed for export] *)
Lemma fw_window_blk : forall s s', fwzap s' = fwzap s -> ds_window_blk s' = ds_window_blk s.
Proof. intros s s' H. apply (f_equal ds_window_blk) in H. destruct s, s'. exact H. Qed.
Lemma fw_prev_blk : forall s s', fwzap s' = fwzap s -> ds_prev_blk s' = ds_prev_blk s.
Proof. intros s s' H. apply (f_equal ds_prev_blk) in H. destruct s, s'. exact H. Qed.
Lemma fw_head_blk : forall s s', fwzap s' = fwzap s -> ds_head_blk s' = ds_head_blk s.
Proof. intros s s' H. apply (f_equal ds_head_blk) in H. destruct s, s'. exact H. Qed.
Lemma fw_pending_buf_blk : forall s s', fwzap s' = fwzap s -> ds_pending_buf_blk s' = ds_pending_buf_blk s.
Proof. intros s s' H. apply (f_equal ds_pending_buf_blk) in H. destruct s, s'. exact H. Qed.
Lemma fw_cs_input : forall s s', fwzap s' = fwzap s -> cs_input (ds_strm s') = cs_input (ds_strm s).
Proof. intros s s' H. apply (f_equal (fun q => cs_input (ds_strm q))) in H. destruct s, s'. cbn in H. destruct ds_strm, ds_strm0. exact H. Qed.
Lemma fw_cs_out_rev : forall s s', fwzap s' = fwzap s -> cs_out_rev (ds_strm s') = cs_out_rev (ds_strm s).
Proof. intros s s' H. apply (f_equal (fun q => cs_out_rev (ds_strm q))) in H. destruct s, s'. cbn in H. destruct ds_strm, ds_strm0. exact H. Qed.
Lemma fw_cs_avail_out : forall s s', fwzap s' = fwzap s -> cs_avail_out (ds_strm s') = cs_avail_out (ds_strm s).
Proof. intros s s' H. apply (f_equal (fun q => cs_avail_out (ds_strm q))) in H. destruct s, s'. cbn in H. destruct ds_strm, ds_strm0. exact H. Qed.
Lemma fw_cs_total_out : forall s s', fwzap s' = fwzap s -> cs_total_out (ds_strm s') = cs_total_out (ds_strm s).
Proof. intros s s' H. apply (f_equal (fun q => cs_total_out (ds_strm q))) in H. destruct s, s'. cbn in H. destruct ds_strm, ds_strm0. exact H. Qed.
(* [comment removed for export] *)
Lemma fw_cs_data_type : forall s s', fwzap s' = fwzap s -> cs_data_type (ds_strm s') = cs_data_type (ds_strm s).
Proof. intros s s' H. apply (f_equal (fun q => cs_data_type (ds_strm q))) in H. destruct s, s'. cbn in H. destruct ds_strm, ds_strm0. exact H. Qed.

Lemma fwz_set_window : forall s v, fwzap (set_window s v) = fwzap s.
Proof. intros s v. destruct s. reflexivity. Qed.
Lemma fwz_set_match_start : forall s v, fwzap (set_match_start s v) = fwzap s.
Proof. intros s v. destruct s. reflexivity. Qed.
Lemma fwz_set_strstart : forall s v, fwzap (set_strstart s v) = fwzap s.
Proof. intros s v. destruct s. reflexivity. Qed.
Lemma fwz_set_block_start : forall s v, fwzap (set_block_start s v) = fwzap s.
Proof. intros s v. destruct s. reflexivity. Qed.
Lemma fwz_set_insert : forall s v, fwzap (set_insert s v) = fwzap s.
Proof. intros s v. destruct s. reflexivity. Qed.
Lemma fwz_set_head : forall s v, fwzap (set_head s v) = fwzap s.
Proof. intros s v. destruct s. reflexivity. Qed.
Lemma fwz_set_prev : forall s v, fwzap (set_prev s v) = fwzap s.
Proof. intros s v. destruct s. reflexivity. Qed.
Lemma fwz_set_ins_h : forall s v, fwzap (set_ins_h s v) = fwzap s.
Proof. intros s v. destruct s. reflexivity. Qed.
Lemma fwz_set_lookahead : forall s v, fwzap (set_lookahead s v) = fwzap s.
Proof. intros s v. destruct s. reflexivity. Qed.
Lemma fwz_set_high_water : forall s v, fwzap (set_high_water s v) = fwzap s.
Proof. intros s v. destruct s. reflexivity. Qed.
Lemma fwz_cset_next_in : forall s v, fwzap (set_strm s (cset_next_in (ds_strm s) v)) = fwzap s.
Proof. intros s v. destruct s. cbn. destruct ds_strm. reflexivity. Qed.
Lemma fwz_cset_avail_in : forall s v, fwzap (set_strm s (cset_avail_in (ds_strm s) v)) = fwzap s.
Proof. intros s v. destruct s. cbn. destruct ds_strm. reflexivity. Qed.
Lemma fwz_cset_adler : forall s v, fwzap (set_strm s (cset_adler (ds_strm s) v)) = fwzap s.
Proof. intros s v. destruct s. cbn. destruct ds_strm. reflexivity. Qed.
Lemma fwz_cset_total_in : forall s v, fwzap (set_strm s (cset_total_in (ds_strm s) v)) = fwzap s.
Proof. intros s v. destruct s. cbn. destruct ds_strm. reflexivity. Qed.
#[export] Hint Rewrite fwz_set_window fwz_set_match_start fwz_set_strstart fwz_set_block_start fwz_set_insert fwz_set_head fwz_set_prev fwz_set_ins_h fwz_set_lookahead fwz_set_high_water fwz_cset_next_in fwz_cset_avail_in fwz_cset_adler fwz_cset_total_in : fwz.

Local Ltac fwz := autorewrite with fwz; try reflexivity.

(*                          zlib 1.4's slid store (slide_hash ends with slid := 1); fwzap never reads slid *)
Lemma fwz_set_slid : forall s v, fwzap (set_slid s v) = fwzap s.
Proof. intros s v. destruct s. reflexivity. Qed.
#[export] Hint Rewrite fwz_set_slid : fwz.

Lemma fwz_slide_hash : forall s, fwzap (slide_hash s) = fwzap s.
Proof. intros s. unfold slide_hash. fwz. Qed.
Lemma fwz_fw_slide : forall s ws more, fwzap (fw_slide s ws more) = fwzap s.
Proof. intros s ws more. unfold fw_slide. rewrite fwz_slide_hash. destruct (_ <? _); fwz. Qed.
Lemma fwz_read_buf : forall s off size, fwzap (fst (read_buf s (RB_window off) size)) = fwzap s.
Proof.
  intros s off size. unfold read_buf.
  destruct (_ =? 0); cbn [fst]; [reflexivity|].
  destruct s; cbn. destruct ds_strm; cbn. destruct (ds_wrap =? 1); [| destruct (ds_wrap =? 2)]; reflexivity.
Qed.
Lemma fwz_fill_window_insert : forall f s str, fwzap (fill_window_insert f s str) = fwzap s.
Proof.
  induction f as [|f IH]; intros s str; cbn [fill_window_insert]; [reflexivity|].
  destruct (negb (ds_insert s =? 0)); [| reflexivity].
  match goal with |- fwzap (if ?c then ?x else _) = _ => assert (E : fwzap x = fwzap s) by fwz; destruct c; [exact E | rewrite IH; exact E] end.
Qed.
Lemma fwz_fw_insert : forall s, fwzap (fw_insert s) = fwzap s.
Proof. intros s. unfold fw_insert. destruct (_ <=? _); [rewrite fwz_fill_window_insert|]; fwz. Qed.
Lemma fwz_fill_window_body : forall s ws, fwzap (fst (fill_window_body s ws)) = fwzap s.
Proof.
  intros s ws. rewrite fill_window_body_eq.
  destruct (ws + (ds_w_size s - MIN_LOOKAHEAD) <=? ds_strstart s).
  - destruct (cs_avail_in (ds_strm (fw_slide s ws (fw_more s))) =? 0); cbn [fst]; [apply fwz_fw_slide|].
    destruct (read_buf (fw_slide s ws (fw_more s)) _ _) as [s2 n] eqn:E. cbn [fst].
    rewrite fwz_fw_insert, fwz_set_lookahead. apply (f_equal fst) in E. cbn [fst] in E. rewrite <- E, fwz_read_buf. apply fwz_fw_slide.
  - destruct (cs_avail_in (ds_strm s) =? 0); cbn [fst]; [reflexivity|].
    destruct (read_buf s _ _) as [s2 n] eqn:E. cbn [fst].
    rewrite fwz_fw_insert, fwz_set_lookahead. apply (f_equal fst) in E. cbn [fst] in E. rewrite <- E. apply fwz_read_buf.
Qed.
Lemma fwz_fill_window_loop : forall f s ws, fwzap (fill_window_loop f s ws) = fwzap s.
Proof.
  induction f as [|f IH]; intros s ws; cbn [fill_window_loop]; [reflexivity|].
  destruct (fill_window_body s ws) as [s1 brk] eqn:E. pose proof (fwz_fill_window_body s ws) as B. rewrite E in B. cbn [fst] in B.
  destruct brk; [exact B|]. destruct (_ && _); [rewrite IH|]; exact B.
Qed.
Lemma fwz_fill_window_high : forall s, fwzap (fill_window_high s) = fwzap s.
Proof.
  intros s. unfold fill_window_high.
  destruct (_ <? _); [| reflexivity]. destruct (_ <? _); [fwz|]. destruct (_ <? _); fwz.
Qed.
Lemma fwz_fill_window : forall s, fwzap (fill_window s) = fwzap s.
Proof. intros s. unfold fill_window. rewrite fwz_fill_window_high. apply fwz_fill_window_loop. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma fw_slide_fields : forall s ws more,
  let s' := fw_slide s ws more in
  ds_strstart s' = ds_strstart s - ws /\ ds_block_start s' = ds_block_start s - ws
  /\ ds_match_start s' = wrap32 (ds_match_start s - ws) /\ ds_lookahead s' = ds_lookahead s
  /\ ds_high_water s' = ds_high_water s /\ ds_ins_h s' = ds_ins_h s
  /\ ds_insert s' = (if ds_strstart s - ws <? ds_insert s then ds_strstart s - ws else ds_insert s)
  /\ ds_head s' = slide_hash_loop (Z.to_nat (ds_hash_size s)) (ds_head s) (ds_hash_size s) (ds_w_size s)
  /\ ds_prev s' = slide_hash_loop (Z.to_nat (ds_w_size s)) (ds_prev s) (ds_w_size s) (ds_w_size s)
  /\ ds_strm s' = ds_strm s /\ ds_w_size s' = ds_w_size s /\ ds_hash_size s' = ds_hash_size s
  /\ ds_window s' = arr_blit (ds_window s) 0 (ds_window s) ws (wrap32 (ws - more)).
Proof.
  intros s ws more. unfold fw_slide, slide_hash. cbv zeta.
  destruct s; dsr. destruct (_ <? _); dsr; repeat split; reflexivity.
Qed.

Lemma read_buf_fields : forall s off size,
  let '(s', n) := read_buf s (RB_window off) size in
  let st := ds_strm s in let st' := ds_strm s' in
  n = (if (if size <? cs_avail_in st then size else cs_avail_in st) =? 0 then 0 else (if size <? cs_avail_in st then size else cs_avail_in st))
  /\ cs_avail_in st' = cs_avail_in st - n /\ cs_next_in st' = cs_next_in st + n
  /\ cs_total_in st' = (if n =? 0 then cs_total_in st else wrap64 (cs_total_in st + n))
  /\ cs_input st' = cs_input st /\ cs_out_rev st' = cs_out_rev st /\ cs_avail_out st' = cs_avail_out st
  /\ cs_total_out st' = cs_total_out st /\ cs_data_type st' = cs_data_type st /\ cs_msg st' = cs_msg st
  /\ (ds_wrap s = 0 -> cs_adler st' = cs_adler st)
  /\ (ds_wrap s = 1 -> n <> 0 -> cs_adler st' = adler32_upd (cs_adler st) (arr_slice (cs_input st) (cs_next_in st) n))
  /\ (ds_wrap s = 2 -> n <> 0 -> cs_adler st' = crc32_upd (cs_adler st) (arr_slice (cs_input st) (cs_next_in st) n))
  /\ ds_window s' = (if n =? 0 then ds_window s else arr_upd (ds_window s) off (arr_slice (cs_input st) (cs_next_in st) n))
  /\ fwzap s' = fwzap s
  /\ ds_strstart s' = ds_strstart s /\ ds_block_start s' = ds_block_start s /\ ds_match_start s' = ds_match_start s
  /\ ds_lookahead s' = ds_lookahead s /\ ds_high_water s' = ds_high_water s /\ ds_ins_h s' = ds_ins_h s
  /\ ds_insert s' = ds_insert s /\ ds_head s' = ds_head s /\ ds_prev s' = ds_prev s /\ ds_wrap s' = ds_wrap s.
Proof.
  intros s off size. unfold read_buf.
  set (len := if size <? cs_avail_in (ds_strm s) then size else cs_avail_in (ds_strm s)).
  destruct (Z.eqb_spec len 0) as [Z0|Z0].
  - cbn [fst snd]. rewrite Z.eqb_refl. repeat split; try reflexivity; intros; try reflexivity; try lia.
    all: match goal with H : ?x <> ?x |- _ => destruct (H eq_refl) end.
  - replace (len =? 0) with false by (symmetry; apply Z.eqb_neq; exact Z0).
    destruct s; dsr. destruct ds_strm; dsr.
    destruct (Z.eqb_spec ds_wrap 1) as [W1|W1]; [| destruct (Z.eqb_spec ds_wrap 2) as [W2|W2]]; dsr;
      repeat split; try reflexivity; intros; try reflexivity; try lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition fwi_step (s : deflate_state) (str : Z) : deflate_state :=
  let h := update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1))) in
  let s := set_ins_h s h in
  let s := set_prev s (arr_set (ds_prev s) (Z.land str (ds_w_mask s)) (arr_get (ds_head s) h)) in
  let s := set_head s (arr_set (ds_head s) h (wrap16 str)) in
  set_insert s (ds_insert s - 1).

Lemma fill_window_insert_step' : forall f s str,
  fill_window_insert (S f) s str
  = if negb (ds_insert s =? 0)
    then (let s1 := fwi_step s str in
          if ds_lookahead s1 + ds_insert s1 <? MIN_MATCH then s1 else fill_window_insert f s1 (str + 1))
    else s.
Proof. intros f s str. reflexivity. Qed.

Lemma fwi_step_fields : forall s str,
  let s' := fwi_step s str in
  let h := update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1))) in
  ds_ins_h s' = h /\ ds_insert s' = ds_insert s - 1
  /\ ds_prev s' = arr_set (ds_prev s) (Z.land str (ds_w_mask s)) (arr_get (ds_head s) h)
  /\ ds_head s' = arr_set (ds_head s) h (wrap16 str)
  /\ ds_strstart s' = ds_strstart s /\ ds_lookahead s' = ds_lookahead s /\ ds_block_start s' = ds_block_start s
  /\ ds_match_start s' = ds_match_start s /\ ds_high_water s' = ds_high_water s /\ ds_window s' = ds_window s
  /\ ds_strm s' = ds_strm s /\ ds_w_size s' = ds_w_size s /\ ds_hash_size s' = ds_hash_size s
  /\ ds_w_mask s' = ds_w_mask s /\ ds_hash_mask s' = ds_hash_mask s /\ ds_hash_shift s' = ds_hash_shift s
  /\ fwzap s' = fwzap s.
Proof. intros s str. unfold fwi_step. destruct s; dsr. repeat split; reflexivity. Qed.

(* [comment removed for export] *)
Record fwi_rel (s s' : deflate_state) : Prop := MkFWI {
  fi_z : fwzap s' = fwzap s;
  fi_str : ds_strstart s' = ds_strstart s; fi_look : ds_lookahead s' = ds_lookahead s;
  fi_bs : ds_block_start s' = ds_block_start s; fi_ms : ds_match_start s' = ds_match_start s;
  fi_hw : ds_high_water s' = ds_high_water s; fi_win : ds_window s' = ds_window s; fi_strm : ds_strm s' = ds_strm s;
  fi_ws : ds_w_size s' = ds_w_size s; fi_hs : ds_hash_size s' = ds_hash_size s;
  fi_wm : ds_w_mask s' = ds_w_mask s; fi_hm : ds_hash_mask s' = ds_hash_mask s; fi_hsh : ds_hash_shift s' = ds_hash_shift s;
  fi_hl : arr_len (ds_head s') = arr_len (ds_head s); fi_pl : arr_len (ds_prev s') = arr_len (ds_prev s);
  fi_ins : 0 <= ds_insert s -> 0 <= ds_insert s' <= ds_insert s }.

Lemma fwi_rel_refl : forall s, fwi_rel s s.
Proof. intros s. constructor; try reflexivity. lia. Qed.
Lemma fwi_rel_trans : forall a b c, fwi_rel a b -> fwi_rel b c -> fwi_rel a c.
Proof. intros a b c [A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16] [B1 B2 B3 B4 B5 B6 B7 B8 B9 B10 B11 B12 B13 B14 B15 B16]; constructor; try congruence. intros H. specialize (A16 H). specialize (B16 ltac:(lia)). lia. Qed.
Lemma fwi_rel_step : forall s str, 0 < ds_insert s -> fwi_rel s (fwi_step s str).
Proof.
  intros s str Hi. destruct (fwi_step_fields s str) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17).
  constructor; try assumption. - rewrite E4. apply arr_len_set. - rewrite E3. apply arr_len_set. - rewrite E2. lia.
Qed.

Lemma fill_window_insert_rel : forall f s str, 0 <= ds_insert s -> fwi_rel s (fill_window_insert f s str).
Proof.
  induction f as [|f IH]; intros s str Hi; [apply fwi_rel_refl|].
  rewrite fill_window_insert_step'. destruct (Z.eqb_spec (ds_insert s) 0) as [Z0|Z0]; cbn [negb]; [apply fwi_rel_refl|].
  pose proof (fwi_rel_step s str ltac:(lia)) as R1. cbv zeta.
  destruct (_ <? MIN_MATCH); [exact R1|].
  eapply fwi_rel_trans; [exact R1|]. apply IH. pose proof (fi_ins _ _ R1 Hi). lia.
Qed.

(* [comment removed for export] *)
Lemma update_hash_range16 : forall s h c, 0 <= ds_hash_mask s < 2 ^ 16 -> 0 <= update_hash s h c < 2 ^ 16.
Proof. intros s h c Hm. unfold update_hash. pose proof (land_mask_range (Z.lxor (wrap32 (Z.shiftl h (ds_hash_shift s))) c) _ (proj1 Hm)). lia. Qed.

Lemma fill_window_insert_ih : forall f s str, 0 <= ds_hash_mask s < 2 ^ 16 -> 0 <= ds_ins_h s < 2 ^ 16 ->
  0 <= ds_ins_h (fill_window_insert f s str) < 2 ^ 16.
Proof.
  induction f as [|f IH]; intros s str Hm Hi; [exact Hi|].
  rewrite fill_window_insert_step'. destruct (negb (ds_insert s =? 0)); [| exact Hi]. cbv zeta.
  destruct (fwi_step_fields s str) as (E1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E15 & _).
  assert (R : 0 <= ds_ins_h (fwi_step s str) < 2 ^ 16) by (rewrite E1; apply update_hash_range16; exact Hm).
  destruct (_ <? MIN_MATCH); [exact R|]. apply IH; [rewrite E15; exact Hm | exact R].
Qed.

(* [comment removed for export] *)
Lemma fill_window_insert_hash : forall f s str Ins,
  hc_inv Ins (ds_strstart s) (ds_w_size s) (ds_head s) (ds_prev s) (ds_hash_size s) ->
  str = ds_strstart s - ds_insert s -> 0 <= str -> 0 <= ds_insert s -> ds_strstart s <= 65536 ->
  arr_len (ds_prev s) = ds_w_size s -> arr_len (ds_head s) = ds_hash_size s -> 0 < ds_w_size s -> 0 < ds_hash_size s ->
  ds_hash_mask s = ds_hash_size s - 1 -> ds_w_mask s = ds_w_size s - 1 -> (exists k, 0 <= k /\ ds_w_size s = 2 ^ k) ->
  exists Ins', hc_inv Ins' (ds_strstart s) (ds_w_size s) (ds_head (fill_window_insert f s str)) (ds_prev (fill_window_insert f s str)) (ds_hash_size s).
Proof.
  induction f as [|f IH]; intros s str Ins HC Estr Hstr Hins Hss Lp Lh Hws Hhs Hhm Hwm Hpow.
  - exists Ins. exact HC.
  - rewrite fill_window_insert_step'. destruct (Z.eqb_spec (ds_insert s) 0) as [Z0|Z0]; cbn [negb]; [exists Ins; exact HC|]. cbv zeta.
    destruct (fwi_step_fields s str) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17).
    set (h := update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1)))) in *.
    assert (Hh : 0 <= h < ds_hash_size s).
    { subst h. pose proof (update_hash_lt s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1))) ltac:(rewrite Hhm, Lh; lia)). rewrite Lh in H. exact H. }
    assert (Hland : Z.land str (ds_w_mask s) = str mod ds_w_size s).
    { destruct Hpow as (k & Hk & Ek). rewrite Hwm, Ek. replace (2 ^ k - 1) with (Z.ones k) by (unfold Z.ones; rewrite Z.shiftl_1_l; lia). apply Z.land_ones. exact Hk. }
    assert (HC1 : hc_inv (fun q => Ins q \/ q = str) (ds_strstart s) (ds_w_size s) (ds_head (fwi_step s str)) (ds_prev (fwi_step s str)) (ds_hash_size s)).
    { rewrite E3, E4, Hland. apply (hc_inv_insert Ins (ds_strstart s)); try assumption; try lia;
        try (rewrite wrap16_id by lia; reflexivity); try (rewrite Lp; apply Z.mod_pos_bound; exact Hws); rewrite ?Lh; lia. }
    destruct (_ <? MIN_MATCH); [eexists; exact HC1|].
    rewrite <- E5, <- E12, <- E13 in HC1.
    destruct (IH (fwi_step s str) (str + 1) _ HC1) as [Ins' HC']; rewrite ?E2, ?E3, ?E4, ?E5, ?E12, ?E13, ?E14, ?E15, ?arr_len_set; try assumption; try lia.
    exists Ins'. rewrite E5, E12, E13 in HC'. exact HC'.
Qed.

(* [comment removed for export] *)
Lemma fw_insert_facts : forall s,
  0 <= ds_insert s <= ds_strstart s -> 0 <= ds_hash_mask s < 2 ^ 16 -> 0 <= ds_ins_h s < 2 ^ 16 ->
  (forall i, 0 <= i < arr_len (ds_window s) -> 0 <= arr_get (ds_window s) i < 256) ->
  let s' := fw_insert s in
  fwi_rel s s' /\ 0 <= ds_ins_h s' < 2 ^ 16.
Proof.
  intros s Hins Hm Hih Hwb. unfold fw_insert.
  destruct (MIN_MATCH <=? ds_lookahead s + ds_insert s); [| split; [apply fwi_rel_refl | exact Hih]].
  set (s2 := set_ins_h (set_ins_h s _) _).
  assert (R2 : fwi_rel s s2) by (subst s2; constructor; dsr; try reflexivity; lia).
  assert (I2 : 0 <= ds_ins_h s2 < 2 ^ 16).
  { subst s2. dsr. apply update_hash_range16. dsr. exact Hm. }
  replace (Z.to_nat (ds_insert s2)) with (Z.to_nat (ds_insert s)) by (subst s2; dsr; reflexivity).
  split.
  - eapply fwi_rel_trans; [exact R2|]. apply fill_window_insert_rel. subst s2; dsr; lia.
  - apply fill_window_insert_ih; [subst s2; dsr; exact Hm | exact I2].
Qed.

Lemma fw_insert_hash : forall s Ins,
  hc_inv Ins (ds_strstart s) (ds_w_size s) (ds_head s) (ds_prev s) (ds_hash_size s) ->
  0 <= ds_insert s <= ds_strstart s -> ds_strstart s <= 65536 ->
  arr_len (ds_prev s) = ds_w_size s -> arr_len (ds_head s) = ds_hash_size s -> 0 < ds_w_size s -> 0 < ds_hash_size s ->
  ds_hash_mask s = ds_hash_size s - 1 -> ds_w_mask s = ds_w_size s - 1 -> (exists k, 0 <= k /\ ds_w_size s = 2 ^ k) ->
  exists Ins', hc_inv Ins' (ds_strstart s) (ds_w_size s) (ds_head (fw_insert s)) (ds_prev (fw_insert s)) (ds_hash_size s).
Proof.
  intros s Ins HC Hins Hss Lp Lh Hws Hhs Hhm Hwm Hpow. unfold fw_insert.
  destruct (MIN_MATCH <=? ds_lookahead s + ds_insert s); [| exists Ins; exact HC].
  set (s2 := set_ins_h (set_ins_h s _) _).
  replace (Z.to_nat (ds_insert s2)) with (Z.to_nat (ds_insert s)) by (subst s2; dsr; reflexivity).
  destruct (fill_window_insert_hash (Z.to_nat (ds_insert s)) s2 (ds_strstart s - ds_insert s) Ins) as [Ins' HC'];
    try (subst s2; dsr; first [exact HC | assumption | lia]).
  exists Ins'. subst s2. dsr in HC'. exact HC'.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Record fwt (s0 s : deflate_state) : Prop := MkFWT {
  t_z : fwzap s = fwzap s0;
  t_bs : ds_strstart s - ds_block_start s = ds_strstart s0 - ds_block_start s0;
  t_ms : wrap32 (ds_strstart s - 1 - ds_match_start s) = wrap32 (ds_strstart s0 - 1 - ds_match_start s0);
  t_hw : ds_high_water s = ds_high_water s0;
  t_ih : 0 <= ds_ins_h s0 < 2 ^ 16 -> 0 <= ds_ins_h s < 2 ^ 16;
  t_str1 : 1 <= ds_strstart s0 -> 1 <= ds_strstart s;
  t_cons : ds_lookahead s + cs_avail_in (ds_strm s) = ds_lookahead s0 + cs_avail_in (ds_strm s0);
  t_look : ds_lookahead s0 <= ds_lookahead s;
  t_in : cs_next_in (ds_strm s) + cs_avail_in (ds_strm s) = cs_next_in (ds_strm s0) + cs_avail_in (ds_strm s0);
  t_ad0 : ds_wrap s0 = 0 -> cs_adler (ds_strm s) = cs_adler (ds_strm s0);
  t_ad2 : ds_wrap s0 = 2 -> 0 <= cs_adler (ds_strm s0) < 2 ^ 32 -> 0 <= cs_adler (ds_strm s) < 2 ^ 32;
  t_hash : (exists Ins, hc_inv Ins (ds_strstart s0) (ds_w_size s0) (ds_head s0) (ds_prev s0) (ds_hash_size s0)) ->
           exists Ins, hc_inv Ins (ds_strstart s) (ds_w_size s) (ds_head s) (ds_prev s) (ds_hash_size s);
  t_strle : ds_strstart s <= ds_strstart s0;
  (* [comment removed for export] *)
  t_nb : (ds_block_start s0 < 0 -> ds_w_size s0 - MIN_LOOKAHEAD <= ds_strstart s0) ->
         (ds_block_start s < 0 -> ds_w_size s - MIN_LOOKAHEAD <= ds_strstart s) }.

Lemma fwt_refl : forall s, fwt s s.
Proof. intros s. constructor; auto; try reflexivity; lia. Qed.

Lemma fwt_trans : forall a b c, ds_wrap b = ds_wrap a -> fwt a b -> fwt b c -> fwt a c.
Proof.
  intros a b c W [A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A10b A11 A12 A13] [B1 B2 B3 B4 B5 B6 B7 B8 B9 B10 B10b B11 B12 B13]; constructor.
  (* [comment removed for export] *)
  - congruence. - clear - A2 B2; lia. - congruence. - congruence.
  - intros H. exact (B5 (A5 H)).
  - intros H. exact (B6 (A6 H)).
  - clear - A7 B7; lia. - clear - A8 B8; lia. - clear - A9 B9; lia.
  - intros H. rewrite (B10 ltac:(congruence)). exact (A10 H).
  - intros H R. apply B10b; [congruence | exact (A10b H R)].
  - intros H. exact (B11 (A11 H)).
  - clear - A12 B12; lia.
  - intros H. exact (B13 (A13 H)).
Qed.

Lemma wrap32_sub_wrap32 : forall a b, wrap32 (a - wrap32 b) = wrap32 (a - b).
Proof. intros a b. rewrite !wrap32_mod. rewrite <- (Zminus_mod_idemp_r a b). reflexivity. Qed.

(* [comment removed for export] *)
Lemma fw_tail_facts : forall ws hs s1 more,
  fw_wf ws hs s1 -> more = 2 * ws - ds_lookahead s1 - ds_strstart s1 -> 0 < more ->
  cs_avail_in (ds_strm s1) <> 0 -> 0 <= ds_hash_mask s1 < 2 ^ 16 -> 0 <= ds_ins_h s1 < 2 ^ 16 ->
  (exists k, 0 <= k /\ ws = 2 ^ k) ->
  let '(s2, n) := read_buf s1 (RB_window (ds_strstart s1 + ds_lookahead s1)) more in
  let s4 := fw_insert (set_lookahead s2 (ds_lookahead s2 + n)) in
  fw_wf ws hs s4 /\ fwt s1 s4 /\ ds_wrap s4 = ds_wrap s1 /\ 0 <= ds_hash_mask s4 < 2 ^ 16 /\ 0 <= ds_ins_h s4 < 2 ^ 16
  /\ ds_lookahead s1 < ds_lookahead s4 /\ ds_strstart s4 = ds_strstart s1.
Proof.
  intros ws hs s1 more HW1 Hmore Hpos Hai Hhm Hih POW.
  pose proof (wf_wsr _ _ _ HW1) as Lws. pose proof (wf_sl _ _ _ HW1) as Vsl. pose proof (wf_look _ _ _ HW1) as Vlook.
  pose proof (wf_ws _ _ _ HW1) as Vws. pose proof (wf_ins _ _ _ HW1) as Vins. pose proof (wf_hs _ _ _ HW1) as Vhs. pose proof (wf_hsr _ _ _ HW1) as Lhs.
  pose proof (wf_hl _ _ _ HW1) as Vhl. pose proof (wf_pl _ _ _ HW1) as Vpl. pose proof (wf_hmask _ _ _ HW1) as Vhm. pose proof (wf_wmask _ _ _ HW1) as Vwm.
  destruct (read_buf_wf ws hs s1 (ds_strstart s1 + ds_lookahead s1) more HW1 eq_refl ltac:(lia) ltac:(lia))
    as (HW2 & HC2 & HL2 & HS2 & HI2 & _ & Hhm2 & Hwm2 & Hih2 & Hn & Hpos2 & HA2).
  pose proof (read_buf_fields s1 (ds_strstart s1 + ds_lookahead s1) more) as RF.
  destruct (read_buf s1 (RB_window (ds_strstart s1 + ds_lookahead s1)) more) as [s2 n]. cbn [fst snd] in *.
  destruct RF as (_ & RA & RN & RT & RI & _ & _ & _ & _ & _ & RAD0 & _ & RAD2 & _ & RZ & RS & RB & RM & RL & RH & RIH & RINS & RHD & RPV & RW).
  specialize (Hpos2 Hai Hpos).
  set (s3 := set_lookahead s2 (ds_lookahead s2 + n)).
  assert (HW3 : fw_wf ws hs s3) by (subst s3; destruct HW2; constructor; dsr; try assumption; lia).
  destruct (fw_insert_facts s3 ltac:(subst s3; dsr; lia) ltac:(subst s3; dsr; lia) ltac:(subst s3; dsr; lia)
              ltac:(subst s3; dsr; intros i Hi; apply (wf_wb _ _ _ HW2); rewrite <- (wf_wl _ _ _ HW2); exact Hi)) as [R4 I4].
  destruct (fw_insert_wf ws hs s3 HW3) as (HW4 & HC4 & HL4 & HS4 & HA4).
  remember (fw_insert s3) as s4 eqn:Es4.
  pose proof R4 as [Z4 S4 L4 B4 M4 W4 WI4 ST4 WS4 HS4' WM4 HM4 HSH4 HL4' PL4 IN4].
  split; [exact HW4|].
  split.
  { constructor.
    - rewrite Z4. subst s3. rewrite fwz_set_lookahead. exact RZ.
    - rewrite S4, B4. subst s3. dsr. rewrite RS, RB. reflexivity.
    - rewrite S4, M4. subst s3. dsr. rewrite RS, RM. reflexivity.
    - rewrite W4. subst s3. dsr. exact RH.
    - intros _. exact I4.
    - rewrite S4. subst s3. dsr. rewrite RS. intros H; exact H.
    - rewrite L4, ST4. subst s3. dsr. rewrite RA, RL. lia.
    - rewrite L4. subst s3. dsr. rewrite RL. lia.
    - rewrite ST4. subst s3. dsr. rewrite RN, RA. lia.
    - intros W0. rewrite ST4. subst s3. dsr. exact (RAD0 W0).
    - intros W0 A0. rewrite ST4. subst s3. dsr. rewrite (RAD2 W0 ltac:(lia)). apply crc32_upd_range.
      intros b Hb. pose proof (u8a_slice (cs_input (ds_strm s1)) (cs_next_in (ds_strm s1)) n (wf_ib _ _ _ HW1)
                    ltac:(intros _; pose proof (wf_ni _ _ _ HW1); pose proof (wf_inlen _ _ _ HW1); pose proof (wf_ai _ _ _ HW2); lia)) as BY.
      exact (proj1 (List.Forall_forall _ _) BY b Hb).
    - intros [Ins HC]. rewrite S4, WS4, HS4'.
      pose proof (wf_ws _ _ _ HW3) as Y1. pose proof (wf_hs _ _ _ HW3) as Y2. pose proof (wf_pl _ _ _ HW3) as Y3. pose proof (wf_hl _ _ _ HW3) as Y4.
      pose proof (wf_hmask _ _ _ HW3) as Y5. pose proof (wf_wmask _ _ _ HW3) as Y6. pose proof (wf_ins _ _ _ HW3) as Y7.
      pose proof (wf_sl _ _ _ HW3) as Y8. pose proof (wf_look _ _ _ HW3) as Y9.
      assert (ES3 : ds_strstart s3 = ds_strstart s1) by (subst s3; dsr; exact RS).
      assert (X1 : hc_inv Ins (ds_strstart s3) (ds_w_size s3) (ds_head s3) (ds_prev s3) (ds_hash_size s3)).
      { rewrite Y1, Y2, ES3. replace (ds_head s3) with (ds_head s1) by (subst s3; dsr; symmetry; exact RHD).
        replace (ds_prev s3) with (ds_prev s1) by (subst s3; dsr; symmetry; exact RPV). rewrite <- Vws, <- Vhs. exact HC. }
      destruct (fw_insert_hash s3 Ins X1 Y7) as [Ins' HC']; try (rewrite ?Y1, ?Y2, ?Y3, ?Y4, ?Y5, ?Y6; first [reflexivity | exact POW | lia]).
      exists Ins'. rewrite Es4. exact HC'.
    - rewrite S4. subst s3. dsr. rewrite RS. lia.
    - rewrite S4, B4, WS4. subst s3. dsr. rewrite RS, RB, (fw_w_size _ _ RZ). intros H; exact H. }
  split; [rewrite (proj1 (proj2 HC4)); subst s3; dsr; exact RW|].
  split; [rewrite HM4; subst s3; dsr; rewrite Hhm2; exact Hhm|].
  split; [exact I4|].
  split; [rewrite L4; subst s3; dsr; rewrite RL; lia|].
  rewrite S4. subst s3. dsr. exact RS.
Qed.

Lemma fw_body_facts : forall ws hs s,
  fw_wf ws hs s -> ds_lookahead s < MIN_LOOKAHEAD -> 0 <= ds_hash_mask s < 2 ^ 16 -> 0 <= ds_ins_h s < 2 ^ 16 ->
  (exists k, 0 <= k /\ ws = 2 ^ k) ->
  let '(s', brk) := fill_window_body s ws in
  fw_wf ws hs s' /\ fwt s s' /\ ds_wrap s' = ds_wrap s /\ 0 <= ds_hash_mask s' < 2 ^ 16 /\ 0 <= ds_ins_h s' < 2 ^ 16
  /\ ds_strstart s' + MIN_LOOKAHEAD < 2 * ws
  /\ (brk = true -> cs_avail_in (ds_strm s') = 0)
  /\ (brk = false -> ds_lookahead s < ds_lookahead s').
Proof.
  intros ws hs s HW Hlook Hhm Hih POW.
  rewrite fill_window_body_eq.
  pose proof (wf_wsr _ _ _ HW) as Lws. pose proof (wf_sl _ _ _ HW) as Vsl. pose proof (wf_look _ _ _ HW) as Vlook.
  pose proof (wf_ws _ _ _ HW) as Vws. pose proof (wf_wsz _ _ _ HW) as Vwsz. pose proof (wf_ins _ _ _ HW) as Vins.
  pose proof (wf_hs _ _ _ HW) as Vhs. pose proof (wf_hsr _ _ _ HW) as Lhs. pose proof (wf_hl _ _ _ HW) as Vhl. pose proof (wf_pl _ _ _ HW) as Vpl.
  unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *.
  assert (Hmore : fw_more s = 2 * ws - ds_lookahead s - ds_strstart s).
  { unfold fw_more. rewrite Vwsz. rewrite wrap32_id by lia. lia. }
  destruct (Z.leb_spec (ws + (ds_w_size s - (258 + 3 + 1))) (ds_strstart s)) as [Sl|Ns].
  - (* [comment removed for export] *)
    destruct (fw_slide_wf ws hs s (fw_more s) HW ltac:(lia) Hmore) as (HW1 & HC1 & HL1 & HS1).
    pose proof (fw_slide_fields s ws (fw_more s)) as SF. cbv zeta in SF.
    destruct SF as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13).
    remember (fw_slide s ws (fw_more s)) as s1 eqn:Es1.
    assert (T1 : fwt s s1).
    { constructor.
      - rewrite Es1. apply fwz_fw_slide.
      - rewrite F1, F2. lia.
      - rewrite F1, F3, wrap32_sub_wrap32. f_equal. lia.
      - exact F5.
      - rewrite F6. intros H; exact H.
      - rewrite F1. lia.
      - rewrite F4, F10. reflexivity.
      - rewrite F4. lia.
      - rewrite F10. reflexivity.
      - rewrite F10. reflexivity.
      - rewrite F10. intros _ H; exact H.
      - intros [Ins HC]. rewrite F1, F8, F9, F11, F12, Vws, Vhs. rewrite Vws, Vhs in HC.
        eexists. apply (hc_inv_slide Ins (ds_strstart s) ws (ds_head s) (ds_prev s) hs HC); try lia.
        + intros j Hj. apply (wf_hb _ _ _ HW). exact Hj.
        + intros j Hj. apply (wf_pb _ _ _ HW). exact Hj.
      - rewrite F1. lia.
      - rewrite F1, F2, F11. unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH. intros _ _. clear -Sl. lia. }
    assert (W1 : ds_wrap s1 = ds_wrap s) by exact (proj1 (proj2 HC1)).
    assert (HM1 : 0 <= ds_hash_mask s1 < 2 ^ 16) by (rewrite (fw_hash_mask _ _ (t_z _ _ T1)); exact Hhm).
    assert (IH1 : 0 <= ds_ins_h s1 < 2 ^ 16) by (rewrite F6; exact Hih).
    assert (Hm1 : wrap32 (fw_more s + ws) = 2 * ws - ds_lookahead s1 - ds_strstart s1).
    { rewrite Hmore, HL1, HS1. rewrite wrap32_id by lia. lia. }
    rewrite Hm1.
    destruct (Z.eqb_spec (cs_avail_in (ds_strm s1)) 0) as [A0|A0].
    + split; [exact HW1|]. split; [exact T1|]. split; [exact W1|]. split; [exact HM1|]. split; [exact IH1|].
      split; [rewrite HS1; lia|]. split; [intros _; exact A0 | intros X; discriminate X].
    + pose proof (fw_tail_facts ws hs s1 (2 * ws - ds_lookahead s1 - ds_strstart s1) HW1 eq_refl ltac:(rewrite HL1, HS1; lia) A0 HM1 IH1 POW) as TF.
      destruct (read_buf s1 (RB_window (ds_strstart s1 + ds_lookahead s1)) (2 * ws - ds_lookahead s1 - ds_strstart s1)) as [s2 n].
      cbv zeta in TF. destruct TF as (HW4 & T4 & W4 & HM4 & IH4 & L4 & S4). cbn [fst snd].
      split; [exact HW4|]. split; [exact (fwt_trans _ _ _ W1 T1 T4)|]. split; [congruence|]. split; [exact HM4|]. split; [exact IH4|].
      split; [rewrite S4, HS1; lia|]. split; [intros X; discriminate X | intros _; rewrite <- HL1; exact L4].
  - destruct (Z.eqb_spec (cs_avail_in (ds_strm s)) 0) as [A0|A0].
    + split; [exact HW|]. split; [apply fwt_refl|]. split; [reflexivity|]. split; [exact Hhm|]. split; [exact Hih|].
      split; [lia|]. split; [intros _; exact A0 | intros X; discriminate X].
    + pose proof (fw_tail_facts ws hs s (fw_more s) HW Hmore ltac:(lia) A0 Hhm Hih POW) as TF.
      destruct (read_buf s (RB_window (ds_strstart s + ds_lookahead s)) (fw_more s)) as [s2 n].
      cbv zeta in TF. destruct TF as (HW4 & T4 & W4 & HM4 & IH4 & L4 & S4). cbn [fst snd].
      split; [exact HW4|]. split; [exact T4|]. split; [exact W4|]. split; [exact HM4|]. split; [exact IH4|].
      split; [rewrite S4; lia|]. split; [intros X; discriminate X | intros _; exact L4].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma fw_loop_facts : forall ws hs f s,
  fw_wf ws hs s -> ds_lookahead s < MIN_LOOKAHEAD -> 0 <= ds_hash_mask s < 2 ^ 16 -> 0 <= ds_ins_h s < 2 ^ 16 ->
  (exists k, 0 <= k /\ ws = 2 ^ k) ->
  MIN_LOOKAHEAD - ds_lookahead s < Z.of_nat f ->
  let s' := fill_window_loop f s ws in
  fw_wf ws hs s' /\ fwt s s' /\ ds_wrap s' = ds_wrap s /\ 0 <= ds_ins_h s' < 2 ^ 16
  /\ ds_strstart s' + MIN_LOOKAHEAD < 2 * ws
  /\ (cs_avail_in (ds_strm s') = 0 \/ MIN_LOOKAHEAD <= ds_lookahead s').
Proof.
  intros ws hs f. induction f as [|f IH]; intros s HW Hlook Hhm Hih POW Hfuel.
  { exfalso. pose proof (wf_look _ _ _ HW). unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *. cbn in Hfuel. lia. }
  cbn [fill_window_loop].
  pose proof (fw_body_facts ws hs s HW Hlook Hhm Hih POW) as BF.
  destruct (fill_window_body s ws) as [s1 brk]. destruct BF as (HW1 & T1 & W1 & HM1 & IH1 & ST1 & Bt & Bf).
  destruct brk.
  - split; [exact HW1|]. split; [exact T1|]. split; [exact W1|]. split; [exact IH1|]. split; [exact ST1|]. left. exact (Bt eq_refl).
  - specialize (Bf eq_refl).
    destruct (Z.ltb_spec (ds_lookahead s1) MIN_LOOKAHEAD) as [L|L]; [| cbn [andb]].
    + destruct (Z.eqb_spec (cs_avail_in (ds_strm s1)) 0) as [A|A]; cbn [andb negb].
      * split; [exact HW1|]. split; [exact T1|]. split; [exact W1|]. split; [exact IH1|]. split; [exact ST1|]. left. exact A.
      * destruct (IH s1 HW1 L HM1 IH1 POW ltac:(rewrite Nat2Z.inj_succ in Hfuel; lia)) as (HW2 & T2 & W2 & IH2 & ST2 & EX2).
        split; [exact HW2|]. split; [exact (fwt_trans _ _ _ W1 T1 T2)|]. split; [congruence|]. split; [exact IH2|]. split; [exact ST2|]. exact EX2.
    + split; [exact HW1|]. split; [exact T1|]. split; [exact W1|]. split; [exact IH1|]. split; [exact ST1|]. right. exact L.
Qed.

Lemma fw_high_facts : forall ws hs s, fw_wf ws hs s ->
  let s' := fill_window_high s in
  fw_wf ws hs s' /\ fwzap s' = fwzap s /\ 0 <= ds_high_water s' <= Z.max (ds_high_water s) (2 * ws)
  /\ ds_strstart s' = ds_strstart s /\ ds_lookahead s' = ds_lookahead s /\ ds_block_start s' = ds_block_start s
  /\ ds_match_start s' = ds_match_start s /\ ds_ins_h s' = ds_ins_h s /\ ds_insert s' = ds_insert s
  /\ ds_head s' = ds_head s /\ ds_prev s' = ds_prev s /\ ds_strm s' = ds_strm s /\ ds_wrap s' = ds_wrap s
  /\ ds_w_size s' = ds_w_size s /\ ds_hash_size s' = ds_hash_size s.
Proof.
  intros ws hs s HW. pose proof (wf_wsz _ _ _ HW) as Vwsz. pose proof (wf_sl _ _ _ HW) as Vsl.
  pose proof (wf_look _ _ _ HW) as Vlook. pose proof (wf_hw _ _ _ HW) as Vhw. pose proof (wf_wsr _ _ _ HW) as Lws. pose proof (wf_ins _ _ _ HW) as Vins.
  cbv zeta. pose proof (fwz_fill_window_high s) as FZ. revert FZ.
  unfold fill_window_high, WIN_INIT, MAX_MATCH. rewrite Vwsz.
  assert (GEN : forall a n, 0 <= n -> 0 <= a -> a + n <= 2 * ws -> fw_wf ws hs (set_high_water (set_window s (arr_fill (ds_window s) a n 0)) (a + n))).
  { intros a n Hn Ha Han. pose proof (wf_wb _ _ _ HW) as WB. destruct HW; constructor; dsr; try assumption; try lia; try (rewrite arr_len_fill; assumption).
    intros i Hi. rewrite arr_get_fill. destruct (_ && _); [lia | apply WB; exact Hi]. }
  destruct (Z.ltb_spec (ds_high_water s) (2 * ws)) as [C1|C1].
  - destruct (Z.ltb_spec (ds_high_water s) (ds_strstart s + ds_lookahead s)) as [C2|C2].
    + set (init := if 258 <? 2 * ws - (ds_strstart s + ds_lookahead s) then 258 else 2 * ws - (ds_strstart s + ds_lookahead s)).
      assert (Hinit : 0 <= init <= 258 /\ ds_strstart s + ds_lookahead s + init <= 2 * ws) by (subst init; destruct (Z.ltb_spec 258 (2 * ws - (ds_strstart s + ds_lookahead s))); lia).
      rewrite (wrap32_id init) by lia. intros FZ.
      split. { apply GEN. all: lia. } split; [exact FZ|]. dsr. repeat split; try reflexivity. all: lia.
    + destruct (Z.ltb_spec (ds_high_water s) (ds_strstart s + ds_lookahead s + 258)) as [C3|C3].
      * set (init := if 2 * ws - ds_high_water s <? ds_strstart s + ds_lookahead s + 258 - ds_high_water s then 2 * ws - ds_high_water s else ds_strstart s + ds_lookahead s + 258 - ds_high_water s).
        assert (Hinit : 0 <= init <= 258 /\ ds_high_water s + init <= 2 * ws) by (subst init; destruct (Z.ltb_spec (2 * ws - ds_high_water s) (ds_strstart s + ds_lookahead s + 258 - ds_high_water s)); lia).
        rewrite (wrap32_id init) by lia. intros FZ.
        split. { apply GEN; dsr; lia. } split; [exact FZ|]. dsr. repeat split; try reflexivity. all: lia.
      * intros FZ. split; [exact HW|]. split; [exact FZ|]. repeat split; try reflexivity. all: lia.
  - intros FZ. split; [exact HW|]. split; [exact FZ|]. repeat split; try reflexivity. all: lia.
Qed.

(* [comment removed for export] *)
Record dwin (rm : Z) (fz : bool) (ws hs ILEN : Z) (s : deflate_state) : Prop := MkDWIN {
  dw_cfg : dcfg s;
  dw_inv : dinvR rm 0 fz s;
  dw_ws : ds_w_size s = ws;
  dw_hs : ds_hash_size s = hs;
  dw_wrap : 0 <= ds_wrap s;
  dw_lz : ds_level s <> 0;
  dw_busy : ds_status s = BUSY_STATE;
  dw_ilen : arr_len (cs_input (ds_strm s)) = ILEN;
  dw_ilen32 : 0 <= ILEN < 2 ^ 32;
  dw_ni : 0 <= cs_next_in (ds_strm s);
  dw_ai : 0 <= cs_avail_in (ds_strm s);
  dw_in : cs_next_in (ds_strm s) + cs_avail_in (ds_strm s) = ILEN;
  dw_ti : 0 <= cs_total_in (ds_strm s) < 2 ^ 64;
  dw_ad : 0 <= cs_adler (ds_strm s) < 2 ^ 32;
  dw_ad1 : ds_wrap s = 1 -> adler_ok (cs_adler (ds_strm s));
  dw_ad2 : ds_wrap s = 2 -> 0 <= cs_adler (ds_strm s) < 2 ^ 32 }.

Lemma adler_ok_canon : forall a, adler_ok a <-> adler_canon a.
Proof. intros a. unfold adler_ok, adler_canon, lo16, hi16, ZChecksum.ABASE. tauto. Qed.

Lemma dwin_fw_wf : forall rm fz ws hs ILEN s, dwin rm fz ws hs ILEN s -> fw_wf ws hs s.
Proof.
  ltac2:(KReplay.run1z (kr_t_DeflInvFw ()) [] "#%PIp%1p%2p%3p%4p'2p'3g0000S10g000NS11Q10!s%%g000ng002OS12f5f4f3f2f1f0O6Q12f6!s9,g003dS13!s8$2O3f0g005=fAO1g006SfGg007jS14fFfBO4g008HS15!t3%8bS16fCO1fFO3Q!s<':=S17fD!s<%g00;[S18Q14g00<7S19fEO1O2g00=P!sZ+=ifFO1Q14O3O1!s<+?CfG!tW$@^!t--B:S1:!s1%CMS1;g00DgS1<fHO1O1O2fI!tE$F@S1=Q!tH$fJ!t>$F[S1>fJg00G7S1?g00GTS1@g00H2S1Ag00HWS1BO1O1S1CQ1@Q1A!s%1!sB&DO1S1EO1S1FO1S1GO1S1HO2S1IO2O2Q!ud'I<S1JQ1<fJ!tg%!s?+JXS1KQ1<fK!s?'!uQ&L5S1LQ!s[%LO1O1Q!sN%L!uP&MO3Q!uK'g00LRS1MQ1<fM!tf%NO2Q1>Q1NQ1?Q!u8,!tn$OO1S1PO2S1Q!ts%!sm,MoS1RQ1<fN!sm%S!sm&SQ!uG'5!yn$9fOO1!s{$BO1!w&$OIQ!s`%P!to$1pB1000!sV,PO1Q1C!u'-!sU&Q!t7%T!t7&T!t7&!se%g00PafQf?!tt&!sa%!wS/!uB$UO1S1VO1S1WO1S1XQ16!s~$!w,%!s2$!x17AQ1W!t{%!s$%S1YO1S1Z!v3+!t=+!t&$[Q17!s}-7!s}/Y!sf%\!sa5!tj$]g00R;S1^!sf-!s2$Q!t<'!vE%!sz$g00S[S1_!w}$!sX&O3O2!t&2!u\$R!u\-R!su-!sL+!u'$!sL,!s2$Q!tv4]Q1^!sL-^!sr0!ti'!s:$!td'R!td,Q13fVfUfSO3f0!tl0T!tl-T!tl<U!tl-U!tl<!sL,!s2$!tl4U!tl/U!tl/!t<1V!t<-V!t<<!sL,!s2$!t<4V!t</V!t<'Q13fZfYfW!v$/!tD$X!tD-X!tD<Y!tD-Y!tD6Y!tD/Y!tD,!sl1Z!sl-Z!sl6Z!sl/!sS$O3Q13f^f]f[!u0/!st$\!st-\!st6]!st/]!st%g00T8f^fL!tk&8g00UOS1`!#68-aQ19f^!t++!s2$Q1CO2O2g00UmfdQ14fcf_fLO5!ta'4g00WCS1bf_!s`+!s2$g00X^S1c!s>%!si$Z;feQ14fdf`fMO5!sf+[RS1df`O!#9p$]0ffQ14fefafN!sL&LQ1cfaO1Q1dfa!t6%!uX%6!s5%!s_$^EfgQ14fffbfO!tp1_ZS1efb!s`%>Q!s2%!#5/%g00a:fhQ14fgfcfP!s`1bOS1ffc!s`+!s2$!#7i,FO1S1gO2S1h!ss&cifiQ14fhfdfQ!ss1e>S1ifd!vG+!s2$!uA,!s?$!sl&f]fefS!wu'!t9$EO1S1jg00h5S1kfe!sm+!s2$Q1g!sa&iS!#:O$j1S1lg00jNS1m!vb$kff!w_$jkS1nO2!#8}'2Q1nO2S1o!yY$!t~&f0O2S1pQ1>f0Q1HO2O2i201zpB0120g00lF!sO%Q1lQ!t//Q1@g00laS1q!yr+r!t</S1sQ1rO2S1t!vt&t!t/$g00mFQ!sC$g00mgS1u!v8$HO2S1v!sO$4!zO$S1w!tI'H!sh&4!x<$!#:C$!s+%S1x!sK'!sY$yg00nOS1zg00nkS1{!t&%f1O3pB0000i212Ha!uU$1S1|Q1yQ1z!si'!t'/!sF$}Q!tl&!xk$~Q!ta,g!ta,h!ta220!s|'!tL%g!tL,!tF&21!tF1h!tF222!tF'PO2S23!tF-P!tF,Q!tF34!tF1P!tF55!tF1Q!tF36!y/+Q1ffl!x6$27!{z&lO1!ty$S28!sJ'!y#'mO1Q!xm229O2f!sO+ffn!s<%:!ss&o!ss+;!tB-efp!sM%<!}x&p!}x&S2=!tB3q!tB6>O2f!ss-r!s<%?!ss&s!ss+@!tB-RQ1<ft!{$$2AO2S2BQ1>Q2A!sQ&C!tF3u!tF6DO2fU!sw0v!sw%EO2S2F!tN$!s=$wO1!tS+G!tS-MQ1<fx!sZ%HO2S2I!tS$H!wj$S2J!tS3y!tS6KO2fZ!sw0zO1!sA%L!tP$!s:${!tP%!s}$M!~f,}O2S2NQ1>f}!tm&O!tB3}!tB6PO2fb!sO%p+01@O2S2QQ1>p+01!v`'Rp-0p-!#M0+oOS2Sg00ooS2TO1g010[S2UQ!s3&1;S2VQ10Q!s+$g011YS2WQ10O1f2g0127S2XQ10f2O2S2YO4f1Q!sF&O4S2Zg012US2[!s8$g0133S2\g013WS2]!s;'4BS2^g014aS2_Q2_g015AS2`g015aS2aQ!sQ&Q2^Q!sG$Q!sB$6ES2b!sB;iS2c!u$%7TS2d!uf$jO2g0187S2eg018^S2f!s>$BO2S2gO4g019AS2hO7g019aS2i!t+7f4O6S2j!sK$:ES2kQ2_O1Q2\!sS7Q!u49Q!t%:5O6S2lQ!uM9Q!uH$Q!u'&AQ!#8;+2mO2Q2eQ!u^&CO2S2nO4Q2hO7O7S2oQ!tt+!t$@!se%4O2S2pQ!vC$:g!vc%;JS2q!sJ$g!sM'rO2S2rO3!s6'!zF,sO3S2t!tN'8O8g01;m!tG,`O2S2ug01<Of0!y]$=AQ11g01=[S2vO!#B9$1g01>;f!yq$Q2vO3dg01>g!tq%f1O3O4S2wi224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x2!s4$6i274__p!sB%7i284__p!sB%8!|D/!}^'jf0O2!tl$1=f4Q18f2!wB&xO2S2y!}i/f2!}d4z!#9$0pB1125!s+$6!s+$7!s+$8f0!sn$aQ19p+0!sc'{!s;$k!s8&!#;H%!sG'!s?,fKfRO6i297__arith!u|$9i2:3H1!uQ%:i2;3H1!ul%;f1f0O2n20010!s#$12!s/&i2<3H1!#:[$<i2=2H9!s2$=!sY?>2H8!sL$>i2?2H7!s2$?!sX?@2H6!sL$@i2A2H!tr%A!sX?B2H5!sL$Bi2C2H3!s2$C!sX?D7__sat33!v+$Di2E!s7&4!s7$Ei2F!s7&5!s7$Fi2G!s7&6!s7$Gi2H!s7&7!s7$Hi2I!s7&8!s7$IQ1vQ1xQ1|Q1}Q1~Q20Q21Q22Q23Q24Q25Q!#=v$27Q28!#?'&!|a$|f8Q2:Q!#<y$2<Q2=Q2|f=Q2?Q!#;q$2BQ2CQ2|fUQ2FQ!#:X$2IQ2JQ2|fZQ2LQ!#9B$2NQ2OQ2|fbQ2QQ2RQ2SQ2TO1Q!#8,%!#7O&Q!#7E%!~{Bpg01?FS2}Q2r!~:&Q2uQ2w!}1%!|}%!|t%Q2|f0!z%%!yz%!ysC!yl%!yfC!y`%!yZC!yT%!yNC!yH%!yBC!y7%!y+%!xy%!xn%!xc%!xX%S2~O4g01?m!#Go$Q1HQ2~!xnT29Q1_!se%O2S30O2!xv51>Q2>Q!sB$!x~41>Q2D!sB%!y-41>Q2K!sB%!y641>Q2P!sB%!y>&!#5B/!yJ4Z!yE,!#;8Pj!yvBg!#:`,gO2!#:]'Q!#<PB!#:|JtQ2}g01@YS31!s7$r!t='HO2O3!#:N,!{>;!yE$!#3s$!#4S$!#5#$!#8l2f2Q18f!u=&2Q2y!w'$z!w'$!#8AI!#8/%j!#7q+!#8/>!|y~!|y~!|yUO5O4!#Hv,o!#N=%o!#S3%eg01A<S32!#S{$1B[fffTO2O!#M`,!sC%!s_%!s2%!sc&g01D4fgg01ENS33flQ14fkfgfTO5!sD$FdS34g01H;S35fgO1!t2$IVfhQ33fmQ14flfhfU!sU&K1S36g01LIS37fh!sU&MbfiQ33fnQ14fmfifVO5O2Q!sP$O=S38fi!sP&PVfjQ33foQ14fnfjfW!sP%4Q1;Q1<fj!#f/$g01QoS39!z8$:Q10Q35fk!uX%!#@;'!#VQ$f1O2O2S3:!v++g01RKS3;!s]&nO1f1O3S3<!v>&<Q1[O!#hX'i2J1i!z`$J!x;$0f3!#Y@+!tA$g01S^S3=fkfY!w=%!tN/!sS,lO!#Ym%!w^-!tS'm!tS'>!tS&>!tS0!tN%Q!ug07!sw%!ug&!uV-!s|'7fo!s|'?!s|&?!#b^%!s|/!uL,!tq$g01U3S3@flfZ!uD76fm!u>%!t>6!vi+A!t>&A!t>6!u<18!su%!u<=8fp!s|'B!s|&B!u<@7fm!u<$VHS3Cfmf[!u<7!tz$!u<88!vT,D!t>&D!u<>6fnO!#vs$3f0fqfoO3i2K2ws!t_$K!sM'7!sM,Q16!t1$0!sR%L2h!sR%Lg01W]!sx+!vl%n!#<@J!~F+tO1O2S3E!~I&t!~I&S3F!#f9&6!#V>$!s,$O3f!sb-v!sb%G!sb&w!sb+H!#4-,ffx!sM%IQ!#Y>$xO!#Y>%3J!t1,y!t1%y!t1$D!sb,z!sb%K!sb&{!sb+L!t1-ef|!sM%M!sM$!s5$!#Tx$3N!t1,}!t1%}!t1$I!sb,~!sb%O!sb%!#Uj$!se'P!t4-RQ1<p+01AO1O1S3QO2S3R!uq$Q!sT&S!t;+!#9y'!s0'O3fa!so3C!so%TO2S3UQ!#Yg&p+01D!s@%V!s~&W!tT-M!sI&E!sI%XO2S3Y!tT$X!#Xq$3Z!tT0F!tT+F!tT$f!so3G!#Yh%3[Q!#Yh&p+01H!t-%\!s{&]!tQ+p+01JO2S3^!#Y'%J!tt&_!tF0J!tF+J!tF$n!sd,LO2S3`!sd&M!sd&aQ!#A~6XQ10f!tl$b!#HOIgg01Y6S3cQ2g!#HOA!|U$5S3!#@m$5Q10f0f0O3!#?X$S3ef!uC'NO1O1!#>~$i2M3H1!sb%Mi2N3H1!#Mc$N!#=rA!#?Zt!#?4B?!#?4D!#@$'B!#?Z`fIQ3=fnf\O2g01Y]!s1%Q3@!s:+[3!s:&!#4OI3EQ!#41+7!#41$7!#41'3GQ!#3k$3IQ!#3M+7!#3M$7!#3M'3KQ!#3/$3MQ!~i,7!~i%7!~i+3OQ!~H%3RQ!}{,7!}{+7!}{/3UQ!}G%3YQ!|z,7!|z+7!|z/3[Q!|I%3^Q!|/,7!|/+7!|//3`Q3aQ3dQ!z8%7!z82!z1%!z&~!z&~!z&o!yXR!#4e$!#\@$!yY'!#|P&!yl$\O2O2!yj6!s_3y!s_-y!s_,!y|5!s_3}!s_-}!s_,!z65!s_2p!#LB+8!zM/!se%!zH5!se6F!se1F!se,!zZ5!se6J!se1J!se,!zl'!#7[5!#7Q-!#R[P!#eME[!#fB%!#8&+!#S5K\!#S5'S3f!#S8-!t\Ws!tT13fO7!#RpB!tS$!w'%[f0O!#R]&\!#E,-!wD%f!w<%f1!#Dw45!~x/fdO2!~z~!~z~!~z|3C!#9h'\K!s1%f7f>f=f<f;!#3@W4Q1f!#3;&>!s2&!$'%%!#3;;!sZ$y!#B5$g!s]&y!s],!#39:!s]$}!t9-}!sZ,!#34:4Q1f!#3/,>!s5,!s`'!#3/:!s`'F!s`1F!s`,!#3&:!s`'J!s`1J!s`,!~}&!#^`=!#v-$Y!#u`-!#3=C!~IC}g01]cS3h!s7$ng01^FS3iQ!#<}$!#38'!#^hA!#f^@!~V0S3jQ!#u1Yj!#tnJ!#o2$3k!tG$!#t^&S3l!#4pD3!#b'E}Q!vL'Q3iQ1GO1O3S3m!t5+nO7S3oO8!#a#Q!#`v+>f0Q1h!#9<%4!#IB$p!#rj'3!#rj$3q!#5Y+4f3O2S3rQ1>f3!yf&!#aF1!#5c'!#aL-!#ra1N!vU%s!s5,!zd&NO1fAfBf^!#aH/!#B6~!#B6~!#B6z!#5h/!#6$,!#5t5i!#5t,!s2$Q!$Ie$!#5t>i!#B+&>!s2&!sZ'!#5q=i!#5q,!s2$!sZ'!#5q=i!#5q0!s5'!s`'!#5q=i!#5q0!s5'!s`'!#5q=i!#5q0!s5'!s`'!#5q+!|4-0g01^dS3tQ2Tg01_DS3ug01`0S3v!sD%`YS3w!s1%aBS3xQ!s%$g01aaS3y!#T[$zO1S3{O2Q!s['b@!s-&i!t4$CO2Q!sk$!sc$!#:>%|O3!s;'yO2S3}O3O3g01cRS3~O2!#7`&O3!#7b2!s+/!$-k%3!#T`%3O2S40O4f2!#8++!#88O!#5#\eQ!#nv%n!#6B+2m!ua$4!#8S+!#8UE!#7^9lQ!#6y0!$-Of6O6S42!uRA41!#FI,Z!#rX7!#8TkO!#;u,O7S43!#8NLi2O4__x!#Xa$O!#8\%B!#r]4!#e5'8!#ii&f2O!#id$2yQ1=f6Q18f4!$O0,!#8`'Q!#8`IO!#s411!$P<%!#8l'Q3s!s5,!#8v-i!#8v&Xf^fhO8!#8v~!#8v~!#8vxfS!#GnZKQ1<fuO1O1S44!#5u$44!#GrE!s^$!#5:$45!s^&5!#GsE!s^$}!s^%6!s^&6!#GwEK!#d2%!$8F$47!sa&7!#GxE!sa'F!sa%8!sa&8!#GyE!sa'J!sa%9!sa&9!#Gz;!s%%3tQ2TQ3u!#8C$!#8-,{!{J%!s</zO2S4:!s:'|Q!#8;$O3Q!#88LXQ10f4O2f4!#8%,!#851!#8b/4Q40O4!#8B[42!#6oH!#59?!$<C$!#8]$EO2S4;Q2gO3Q3c!s<'q!$>#+O2S4<!#JKI!#IvE!#JmD4;!#Kaf4<Q2}Q!#I1'!sr+!#I4&!#I8OOi2P4__x!s@%P!s+$7!z83!#I;&!$YD&!#ce&Lf4f1O2f3O3!#IH%2O2S4!#IU&!}@%f!}?%!{f+f!~7%f5!#Ii>!#8;BP!#J%'3s!$iI$!#8;&1S4>p+01O!#86-K!sG1?f^fpfqfrf1O:!#8B~!#8B~!#8Bx!#8@Q!$]q$J!#8='Q!#8=$:!y5$;!s=+!#8F9!sd-y!sd%5!sd2y!sd+!#8L4!sd-}!sd%6!sd2}!sd+!#8R4!sd,!#8O'Q!#8O$!sg,!s@+!#8[9!sj1F!sj%8!sj5F!sj+!#8d4!sj1J!sj%9!sj5J!sj+!#8m9!#8p4!#8O&g01d>!s-&!$Ig$`!#Vl%Q!#J3$}!#8iV5!#8i?40!#8W[!#Gb97O6!#Y@GD!#g_%n!#IxL!#9IEgQ3kO3S4@Q3c!#7ni!#:/+!#[@$4A!t&:!#8[?@Q2eQ4A!uc'!#8LQ!s+$Pi2Q4__x!s@%Q!s+$!#8R40Q1=f5Q!#Z`$!#8N&1f2O2f5!$|/&f4f6!#8Z%Lf3f4!sB$2!#7|QQ!#8&,!#7p3!{{1N!{{%Q4?Q4>f^fpftO9!#7w~!#7w~!#7wxfP!#I;Z9!#v@,!s2$!#><%!#I7>9!#v;,!s2$!sZ'!#I3=9!#v6,!s2$!sZ'!#I/=!$Tk+!s]%!s5&!s`'!#I-=9p!#v+/!s5'!s`'!#I,=9p!#v#/!s5'!s`'!#7=0!#v&l!#5d83!#5dCg!#gn04B!#FcP!#Vb;4B!$ILK!#3K'=f1!#UW%!#Dn$3pQ1=Q4=Q2x!$I:;!#Cc&!~Z'f^fwO4!~;~!~;~!~;|!$-i'9!$=s$CO3!#f\J!{<%32!#fS+!s2%!$tA%=Q!$lJ$2E!#cV&>!sY,w!sY-x!sY-!#uZ0hO!t7-!$m:$z!#HO$C!sd%4C!t&'E!sL'ff{!t&'1f!$=5$!sm1e!#gC,e!#v6'!t63~!t6%!$BG%4D!t6'!$n''!$=U&!sp'p!$=F$!ss7p!#Uw+E!sv&E!sN+!$<~$3T!t/'!$mG%Q3V!t$&R!$<u-!t,3M!#VC0F!t,&F!st$!tU6G!sN%G!sN&G!tD'g!tD'\!tD&!t#'IO!$ox&!st+p+01K!sM$!s0$!uh;K!t9%!$z=%4H!t9'o!sl,M!sl+N!sl$flfNO1!sr6!#N5%I!sr&I!#O`%!sP6O!sP%J!sP&J!tl;P!sN%!u>%Q4K!tl'0!sO3Q!#>`%!wQ/R!wQ-!#7PV3n!#6GM!#e&$!$+_E>f0!tb%!#5s'1>f2!#d48!$+M%!uG'TO1O1f>f?O!s}%9i2R3H1!#ef$Ri2S3H1!#Cw$S!#3v<i2T3Ad!tl%Ti2U3H1!#7l$U!#6l$!#4~AN!#6l$!sLB;!#6l$!sLB=!#6fG>!#6fG!#74$@!#6f`!%#P$!%E}$f3OOfpfYO6fqfZO6i2V2T!sN%Vi2W2TP!s2$Wi2X2TW!s2$Xi2Y2TI!s2$Y!sP%!sJ%!sD'Z3HS!si%Zi2[2HB!s2$[i2\2H!#;9$\!s+$C!s+$Ai2]2H!$>'$]i2^2H!u;%^i2_1!sm%_i2`3Wr!x<%`i2a3Shl!v$$ai2b2S!s2%b!vZB_i2c2Sh!s2$c!sR'11!sR;d2Sw!s2$d!sR?212_!sL$Ti2e3Ad!$p9$ei2f2Ad!s2$fi2g2Ti!s2$gi2h2In!s2$hi2i2A!s>%ii2j2N!s2%ji2k4Il3!$oD$ki2l2I!uW%li2m5Sbusy!s5$mi2n2L!%1w$ni2o2Wr!s2$oi2p3E!$S5%pi2q3E!$Sn%qi2r1I!s1$ri2s1C!s1$sf?!$30&f:f9f8f7!%K~-f0O@i2t6dw_cfgi2u6dw_invi2v5dw_wsi2w5dw_hsi2x7dw_wrapi2y5dw_lzi2z7dw_busyi2{7dw_ileni2|9!s1&32i2}5dw_nii2~5dw_aii305!t3$i315dw_tii32!sA$di336!s/$1i34!s0%2n6!w]&!s,&@112t12u12v12w12x12y12z12{12|12}12~130131132133134i351DpB0135i361!vL$36i374ILE!~j$3!#4,$L!s+$Ki382f!w@$38i392rm!s2$9o").
Qed.
Lemma dcfg_fw : forall a b, fwzap a = fwzap b -> arr_len (ds_window a) = arr_len (ds_window b) -> arr_len (ds_prev a) = arr_len (ds_prev b) -> arr_len (ds_head a) = arr_len (ds_head b) -> dcfg b -> dcfg a.
Proof.
  intros a b K EW EP EH C.
  pose proof (fw_status _ _ K) as E1.
  pose proof (fw_window_blk _ _ K) as E2.
  pose proof (fw_prev_blk _ _ K) as E3.
  pose proof (fw_head_blk _ _ K) as E4.
  pose proof (fw_pending_buf_blk _ _ K) as E5.
  pose proof (fw_w_bits _ _ K) as E6.
  pose proof (fw_w_size _ _ K) as E7.
  pose proof (fw_w_mask _ _ K) as E8.
  pose proof (fw_window_size _ _ K) as E9.
  pose proof (fw_hash_bits _ _ K) as E10.
  pose proof (fw_hash_size _ _ K) as E11.
  pose proof (fw_hash_mask _ _ K) as E12.
  pose proof (fw_hash_shift _ _ K) as E13.
  pose proof (fw_lit_bufsize _ _ K) as E14.
  pose proof (fw_pending_buf_size _ _ K) as E15.
  pose proof (fw_sym_end _ _ K) as E16.
  pose proof (fw_gzhead _ _ K) as E17.
  pose proof (fw_method _ _ K) as E18.
  pose proof (fw_level _ _ K) as E19.
  pose proof (fw_strategy _ _ K) as E20.
  pose proof (fw_wrap _ _ K) as E21.
  pose proof (fw_good_match _ _ K) as E22.
  pose proof (fw_max_lazy_match _ _ K) as E23.
  pose proof (fw_nice_match _ _ K) as E24.
  pose proof (fw_max_chain_length _ _ K) as E25.
  pose proof (fw_pending_buf _ _ K) as E26.
  pose proof (fw_dyn_ltree_fc _ _ K) as E27.
  pose proof (fw_dyn_ltree_dl _ _ K) as E28.
  pose proof (fw_dyn_dtree_fc _ _ K) as E29.
  pose proof (fw_dyn_dtree_dl _ _ K) as E30.
  pose proof (fw_bl_tree_fc _ _ K) as E31.
  pose proof (fw_bl_tree_dl _ _ K) as E32.
  pose proof (fw_bl_count _ _ K) as E33.
  pose proof (fw_heap _ _ K) as E34.
  pose proof (fw_depth _ _ K) as E35.
  destruct C; constructor; unfold deflateStateCheck, fbs_tree_lens, cfg_ok, cfg_okt in *; rewrite ?E1, ?E2, ?E3, ?E4, ?E5, ?E6, ?E7, ?E8, ?E9, ?E10, ?E11, ?E12, ?E13, ?E14, ?E15, ?E16, ?E17, ?E18, ?E19, ?E20, ?E21, ?E22, ?E23, ?E24, ?E25, ?E26, ?E27, ?E28, ?E29, ?E30, ?E31, ?E32, ?E33, ?E34, ?E35, ?EW, ?EP, ?EH; assumption.
Qed.

Lemma cty_fw : forall a b, fwzap a = fwzap b -> u8a (ds_window a) -> u16a (ds_prev a) -> u16a (ds_head a) -> cty b -> cty a.
Proof.
  intros a b K TW TP TH C.
  pose proof (fw_dyn_ltree_fc _ _ K) as Q_dyn_ltree_fc.
  pose proof (fw_dyn_ltree_dl _ _ K) as Q_dyn_ltree_dl.
  pose proof (fw_dyn_dtree_fc _ _ K) as Q_dyn_dtree_fc.
  pose proof (fw_dyn_dtree_dl _ _ K) as Q_dyn_dtree_dl.
  pose proof (fw_bl_tree_fc _ _ K) as Q_bl_tree_fc.
  pose proof (fw_bl_tree_dl _ _ K) as Q_bl_tree_dl.
  pose proof (fw_bl_count _ _ K) as Q_bl_count.
  pose proof (fw_depth _ _ K) as Q_depth.
  pose proof (fw_pending_buf _ _ K) as Q_pending_buf.
  pose proof (fw_cs_input _ _ K) as Q_in.
  destruct C; constructor; rewrite ?Q_dyn_ltree_fc, ?Q_dyn_ltree_dl, ?Q_dyn_dtree_fc, ?Q_dyn_dtree_dl, ?Q_bl_tree_fc, ?Q_bl_tree_dl, ?Q_bl_count, ?Q_depth, ?Q_pending_buf, ?Q_in; assumption.
Qed.
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Theorem fw_run : forall rm fz ws hs ILEN s, dwin rm fz ws hs ILEN s -> ds_lookahead s < MIN_LOOKAHEAD ->
  let s' := fill_window s in
  dwin rm fz ws hs ILEN s' /\ fwzap s' = fwzap s
  /\ ds_lookahead s <= ds_lookahead s'
  /\ ds_lookahead s' + cs_avail_in (ds_strm s') = ds_lookahead s + cs_avail_in (ds_strm s)
  /\ (cs_avail_in (ds_strm s') = 0 \/ MIN_LOOKAHEAD <= ds_lookahead s')
  /\ ds_strstart s' + MIN_LOOKAHEAD < 2 * ws
  /\ ds_strstart s' - ds_block_start s' = ds_strstart s - ds_block_start s
  (* [comment removed for export] *)
  /\ wrap32 (ds_strstart s' - 1 - ds_match_start s') = wrap32 (ds_strstart s - 1 - ds_match_start s)
  /\ cs_next_in (ds_strm s') + cs_avail_in (ds_strm s') = cs_next_in (ds_strm s) + cs_avail_in (ds_strm s)
  /\ ((ds_block_start s < 0 -> ds_w_size s - MIN_LOOKAHEAD <= ds_strstart s) ->
      (ds_block_start s' < 0 -> ds_w_size s' - MIN_LOOKAHEAD <= ds_strstart s')).
Proof.
  intros rm fz ws hs ILEN s D Hlook.
  pose proof (dwin_fw_wf _ _ _ _ _ _ D) as HW.
  pose proof D as [C I Ews Ehs Wr Lz Sbusy Il Il32 Ni Ai In Ti Ad Ad1 Ad2].
  pose proof (dcfg_sizes s C) as (Sw & Sh & Sl & Shl).
  assert (POW : exists k, 0 <= k /\ ws = 2 ^ k).
  { exists (ds_w_bits s). pose proof (cf_wbits _ C) as X. split; [clear -X; lia|]. rewrite <- Ews. exact (cf_wsize _ C). }
  assert (Hhm : 0 <= ds_hash_mask s < 2 ^ 16) by (rewrite (cf_hmask _ C); clear -Sh; lia).
  pose proof (di_ih _ _ _ _ I) as Hih. pose proof (di_look _ _ _ _ I) as Vlook.
  pose proof (fw_loop_facts ws hs 263 s HW Hlook Hhm Hih POW ltac:(unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH; change (Z.of_nat 263) with 263; lia)) as LF.
  unfold fill_window. rewrite Ews. cbv zeta in LF.
  remember (fill_window_loop 263 s ws) as s1 eqn:Es1.
  destruct LF as (HW1 & T1 & W1 & IH1 & ST1 & EX1).
  pose proof (fw_high_facts ws hs s1 HW1) as HF. cbv zeta in HF.
  remember (fill_window_high s1) as s2 eqn:Es2.
  destruct HF as (HW2 & Z2 & HWM2 & S2 & L2 & B2 & M2 & IH2 & IN2 & HD2 & PV2 & SM2 & W2 & WS2 & HS2).
  destruct T1 as [Z1 Tbs Tms Thw Tih Tstr1 Tcons Tlook Tin Tad0 Tad2 Thash Tstrle Tnb].
  assert (Z20 : fwzap s2 = fwzap s) by congruence.
  (* [comment removed for export] *)
  assert (C2 : dcfg s2).
  { apply (dcfg_fw s2 s Z20); [rewrite (wf_wl _ _ _ HW2), (cf_wl _ C), Ews | rewrite (wf_pl _ _ _ HW2), (cf_pl _ C), Ews | rewrite (wf_hl _ _ _ HW2), (cf_hl _ C), Ehs |]; try reflexivity. exact C. }
  assert (T2 : cty s2).
  { apply (cty_fw s2 s Z20); [ | | | exact (di_cty _ _ _ _ I)]; unfold u8a, u16a.
    - rewrite (wf_wl _ _ _ HW2). exact (wf_wb _ _ _ HW2).
    - rewrite (wf_pl _ _ _ HW2). exact (wf_pb _ _ _ HW2).
    - rewrite (wf_hl _ _ _ HW2). exact (wf_hb _ _ _ HW2). }
  pose proof I as [_ Istr Ilook Isl Iins Ibs Ibs0 Ihw Iih Ims Ipm Iml Ipl Ima Ima1 Imt Ifast Ifastpl Islow Islow1 Ihash Isyms Iroom Ibv Ibb Ipend Ipout Ipop Ipo0 Ipobv Ilf Ilive Iinit Igz Ineg Ilk0 Isn0 Iinw Ifl Imas Ips].
  assert (I2 : dinvR rm 0 fz s2).
  { pose proof (fw_level _ _ Z20) as QL. pose proof (fw_strategy _ _ Z20) as QS. pose proof (fw_match_length _ _ Z20) as QML.
    pose proof (fw_prev_length _ _ Z20) as QPL. pose proof (fw_prev_match _ _ Z20) as QPM. pose proof (fw_match_available _ _ Z20) as QMA.
    pose proof (fw_matches _ _ Z20) as QMT. pose proof (fw_sym_next _ _ Z20) as QSN. pose proof (fw_sym_end _ _ Z20) as QSE.
    pose proof (fw_bi_valid _ _ Z20) as QBV. pose proof (fw_bi_buf _ _ Z20) as QBB. pose proof (fw_pending _ _ Z20) as QPD.
    pose proof (fw_pending_out _ _ Z20) as QPO. pose proof (fw_lit_bufsize _ _ Z20) as QLB. pose proof (fw_last_flush _ _ Z20) as QLF.
    pose proof (fw_status _ _ Z20) as QST. pose proof (fw_wrap _ _ Z20) as QW.
    constructor.
    - exact T2.
    - pose proof (wf_ins _ _ _ HW2) as X. clear -X. lia.
    - exact (wf_look _ _ _ HW2).
    - rewrite WS2, (wf_ws _ _ _ HW1). exact (wf_sl _ _ _ HW2).
    - exact (wf_ins _ _ _ HW2).
    - rewrite S2, B2. clear -Tbs Ibs. lia.
    - rewrite QL. intros Hz. exfalso. exact (Lz Hz).
    - rewrite WS2, (wf_ws _ _ _ HW1). rewrite Thw in HWM2. rewrite Ews in Ihw. clear -HWM2 Ihw. lia.
    - rewrite IH2. exact IH1.
    - exact (wf_ms _ _ _ HW2).
    - rewrite QPM. exact Ipm.
    - rewrite QML. exact Iml.
    - rewrite QPL. exact Ipl.
    - rewrite QMA. exact Ima.
    - rewrite QMA, S2, QL. intros Hm HL. apply Tstr1. exact (Ima1 Hm HL).
    - rewrite QMT. exact Imt.
    - unfold lz_strat. rewrite QL, QS, QML. exact Ifast.
    - unfold fastpl_ok, lz_strat. rewrite QL, QS, QPL. exact Ifastpl.
    - unfold lz_strat in *. rewrite QL, QS, QML, S2, M2, L2, WS2, (wf_ws _ _ _ HW1), Tms.
      intros Fz A B Cm. destruct (Islow Fz A B Cm) as (X1 & X2 & X3). rewrite Ews in X2. split; [apply Tstr1; exact X1|]. split; [exact X2|]. clear -X3 Tlook. lia.
    - unfold slow1_ok, lz_strat. rewrite QL, QS, QML. exact Islow1.
    - rewrite QL. intros Hl. apply dhashb0. unfold dhash. rewrite S2, WS2, HD2, PV2, HS2. apply Thash. exact (dhashb0' _ (Ihash Hl)).
    - destruct Isyms as (syms & DS & COV). exists syms. split.
      + eapply dsyms_keep; [exact DS | ..];
          [exact QSN | exact (fw_pending_buf _ _ Z20) | exact QLB | | exact (fw_dyn_ltree_fc _ _ Z20)
          | exact (fw_dyn_dtree_fc _ _ Z20) | exact (fw_bl_tree_fc _ _ Z20) | exact (fw_opt_len _ _ Z20) | exact (fw_static_len _ _ Z20)].
        rewrite WS2, (wf_ws _ _ _ HW1), Ews. reflexivity.
      + rewrite QL, QMA, S2, B2, Tbs. exact COV.
    - rewrite QSN, QSE. exact Iroom.
    - rewrite QBV. exact Ibv.
    - rewrite QBB. exact Ibb.
    - rewrite QPD. exact Ipend.
    - rewrite QPO. exact Ipout.
    - rewrite QPO, QPD, QBV, QLB. exact Ipop.
    - rewrite QPD, QPO. exact Ipo0.
    - rewrite QPO, QBV. exact Ipobv.
    - rewrite QLF. exact Ilf.
    - rewrite QST. exact Ilive.
    - unfold init_ok in Iinit |- *. rewrite QST, QPD, QW, QSN. exact Iinit.
    - rewrite QST, QW. exact Igz.
    - rewrite QW. intros Hn. exfalso. clear -Hn Wr. lia.
    - rewrite QL. intros L0. exfalso. exact (Lz L0).
    - rewrite QL. intros L0. exfalso. exact (Lz L0).
    - rewrite QST, QW. intros E. pose proof (Iinw E). clear -H. lia.
    - rewrite QST, Sbusy. unfold BUSY_STATE, FINISH_STATE. intros E; discriminate E.
    - unfold lz_strat. rewrite QMA, QL, QS. exact Imas.
    - rewrite QPD, QSN. exact Ips. }
  split.
  { constructor; try assumption.
    - rewrite WS2, (wf_ws _ _ _ HW1). reflexivity.
    - rewrite HS2, (wf_hs _ _ _ HW1). reflexivity.
    - rewrite W2, W1. exact Wr.
    - rewrite (fw_level _ _ Z20). exact Lz.
    - rewrite (fw_status _ _ Z20). exact Sbusy.
    - rewrite (fw_cs_input _ _ Z20). exact Il.
    - exact (wf_ni _ _ _ HW2).
    - pose proof (wf_ai _ _ _ HW2) as X. clear -X. lia.
    - rewrite SM2, Tin. exact In.
    - exact (wf_ti _ _ _ HW2).
    - pose proof (wf_wrap _ _ _ HW2) as WW. pose proof (wf_ad1 _ _ _ HW2) as A1. pose proof (wf_ad2 _ _ _ HW2) as A2.
      assert (W3 : ds_wrap s2 = 0 \/ ds_wrap s2 = 1 \/ ds_wrap s2 = 2) by (clear -WW; lia).
      destruct W3 as [W0 | [W0 | W0]].
      + rewrite SM2, Tad0 by (rewrite <- W1, <- W2; exact W0). exact Ad.
      + pose proof (A1 W0) as CA. unfold adler_canon in CA. clear -CA. lia.
      + rewrite SM2. apply Tad2; [congruence | apply Ad2; congruence].
    - intros W0. apply adler_ok_canon. exact (wf_ad1 _ _ _ HW2 W0).
    - intros W0. rewrite SM2. apply Tad2; [congruence | apply Ad2; congruence]. }
  split; [exact Z20|]. rewrite L2, S2, B2, SM2, M2, WS2. split; [exact Tlook|]. split; [exact Tcons|]. split; [exact EX1|]. split; [exact ST1|].
  split; [exact Tbs|]. split; [exact Tms|]. split; [exact Tin|]. rewrite (fw_w_size _ _ Z1) in Tnb |- *. rewrite ?Ews in Tnb |- *. exact Tnb.
Qed.
