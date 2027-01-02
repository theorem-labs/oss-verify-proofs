(*              (Part D, E15 M5, GZH_BLIND;                     shape (A),           owner): the deflate model reads
   a state's gzhead only as a zero test (DeflateGz.deflate_gzip_header_g), so deflate_core_g run on a state whose gzhead
   holds another value of the same zero-ness gives the same result with that value in gzhead. E7 at gzhead <> 0 needs
   it: srep_def's twin keys the header record by its ID, the walk's run state holds its ADDRESS (ZdDeflRepU's
   set_gzhead ds gh).
   GENERATED bottom-up from the model's call tree (                  ,                       ,                  ,
                       ,                    ): one commutation lemma per state function, in the rewrite base gzsw; the
   few bodies the walk cannot pair (N-tuple matches, the two readers of gzhead) are written by hand in
                     *.v and placed bottom-up like the rest. The two readers of gzhead go through copies with the
   zero test as a parameter (deflate_gzip_header_gz / deflate_core_gz), so the premise forms need no "gzhead kept"
   lemma. The results: gzh_blind_core / gzh_blind_gm (last file). Model level, lia-neutral: no `::=`, no global
   opacity change. *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees TreesTab DeflateLz DeflateBlk Deflate DeflateGz AdlerModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_DeflateGzSw0 () := KReplay.lz_vm "#$i^I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00I47Corelib7Numbers7BinNums1Z00C!sD+4Init5Logic8eq_ind_rC!tpx:set_gzhead!t/y8put_byteC56Stdlib6ZArith6BinInt1Z4landK!v8?2!sD=8positive01!sKG3I!w&72eq00K!s@;1!v7tGzSw0=gzsw_!v<D6shift!xlm6ZIface6wrap16!vRG2!tJl5Trees9put_short!z0y;ds_bi_valid!x]29Datatypes4bool00!w=<3eqb!xfy@!xf$!tr-!u|y9!t0%buf!#3?}!t/%!}r@1!tMy<!tM&!v`%!x4<leb!sC=su!xQz>!xQ-!wGw!t3-!|Z}!t3$?!t3$!xY,!t4yA!t4/!{zq!#3y$8bi_flush!s~r=tr!s~%_bits!v;yB!v;$!t7y!#8[-32!#3/yds_pending!t/y7ds_strm!#CIx5cstrm!#8x>ltb!#5:ycs_avail_ou!#;ry7cs_emit!yhs9arr_slice!u-y>!yk,!#;%|!t3/!wH|?set!t40!y~<ad!#>iy>cset_tota!z$q!#3d-64!|2}!u0u!v=6!}?~tate8set_strm!t,y;!y|-!#:Ex?!#A&&!t4~w0<!t4'!vIp!zg&3arr!u,yC!v;2!#B%|!t84!zpw!t8$D!#C;'!t9~!t9%=!t9+!|0x!#NU,!|5w9!t5&Lz=!#CI$!t/};update_ha!#Fim!#4V0ds_ins_h!}3s7arr_ge!#6]y9ds_window!t-zMIN_MATCH!z\y!#P`'!u;z!|u-!xOt!|u6!ze-!#Z@<prod00!wvzset!u]z!#KZ'!#e&}set_prev!};xs!};{7ds!u+q!~A5_mask!w;~headK!zpA!#gUy3gzP!#3b~!{w}!#C?0!{|x!#5z1!xty!u>1!{/x!#@|1!t2~!t2+!wV}!t2%gzP_pai!#H#l!#B,,insert_string!#9?;3nat!#v[3!sE,7nat_in!u{m:!to&BlkC!#xN&fas!|m$ertK!tv@!#jM~strsta!#q,~!t0|!#>z,!t5~!t5%A!#K4-!vO~@set_match_lengt!#?qy?ds!t41!#:];neg!#owy!#i:$!}e0!t7yD!y9'!vv~!t9&E!y=+!t:/!~<A!#k%y=ds_high_wate!$+Wy>!#KC'_size!vryC!#LU0!t8~B!#?v'!vV~tate<ds_looka!#J,}WIN_INIT!t,y:set!#Q-r!#K6%8arr_fill!zrzset!xO~!#8}-!xT~!t6&!#|y+!#UZ~C!#DG+!vVu!#CA+@fill!~D'high!t2vB!t2/!#9r$!y}y9!#Y%$e!#?wz!#LG'!u;~!~D%!u<~!z~-!t4%I!x`u6rb_dst!#[{z;!#|~'in!t0y=!#sq,!t2{8cs_inp!#twz:cs_next_in!#`i<li!wlp!#]T-up!#<Ty7ds_wrap!vU|et_adl!#6mw;!t#$32!v<}8cs!u4|9crc!u2~e<!wB$!zs&!~7~!$$7%!t2{;!$%A'!t0v!#^;0!{np!xW,8read!#{bo!#?X9loop!t2~!t2$bodyK!$J]@1!sFB2!x5y!#Qp$!tz3!#Un<and!$:@y=MIN_LOOKAHEAD!t2l!$P6%bi!uV$up!$=px7tree_i!#tRn!u/%@build_!t,$loop!#aJy4Freq!#6Py!#h$%p_le!#5Dz!#mb$!t0q!$Id%!s~$!#u]n!zO&depth!#v^}set_Le!#8Ky9gzsw_!yJx!#f\0!yN|!#f\1!t6~!#od'!y`t!t20!#P#%!yl|!#>3,!yq&".
Local Open Scope Z_scope.
Lemma gzsw_ds_status : forall s g, ds_status (set_gzhead s g) = ds_status s.
Proof. reflexivity. Qed.
Lemma gzsw_set_status : forall s g v, set_status (set_gzhead s g) v = set_gzhead (set_status s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_pending_buf : forall s g, ds_pending_buf (set_gzhead s g) = ds_pending_buf s.
Proof. reflexivity. Qed.
Lemma gzsw_set_pending_buf : forall s g v, set_pending_buf (set_gzhead s g) v = set_gzhead (set_pending_buf s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_pending_buf_size : forall s g, ds_pending_buf_size (set_gzhead s g) = ds_pending_buf_size s.
Proof. reflexivity. Qed.
Lemma gzsw_set_pending_buf_size : forall s g v, set_pending_buf_size (set_gzhead s g) v = set_gzhead (set_pending_buf_size s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_pending_out : forall s g, ds_pending_out (set_gzhead s g) = ds_pending_out s.
Proof. reflexivity. Qed.
Lemma gzsw_set_pending_out : forall s g v, set_pending_out (set_gzhead s g) v = set_gzhead (set_pending_out s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_pending : forall s g, ds_pending (set_gzhead s g) = ds_pending s.
Proof. reflexivity. Qed.
Lemma gzsw_set_pending : forall s g v, set_pending (set_gzhead s g) v = set_gzhead (set_pending s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_wrap : forall s g, ds_wrap (set_gzhead s g) = ds_wrap s.
Proof. reflexivity. Qed.
Lemma gzsw_set_wrap : forall s g v, set_wrap (set_gzhead s g) v = set_gzhead (set_wrap s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_gzhead : forall s g, ds_gzhead (set_gzhead s g) = g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_gzindex : forall s g, ds_gzindex (set_gzhead s g) = ds_gzindex s.
Proof. reflexivity. Qed.
Lemma gzsw_set_gzindex : forall s g v, set_gzindex (set_gzhead s g) v = set_gzhead (set_gzindex s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_method : forall s g, ds_method (set_gzhead s g) = ds_method s.
Proof. reflexivity. Qed.
Lemma gzsw_set_method : forall s g v, set_method (set_gzhead s g) v = set_gzhead (set_method s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_last_flush : forall s g, ds_last_flush (set_gzhead s g) = ds_last_flush s.
Proof. reflexivity. Qed.
Lemma gzsw_set_last_flush : forall s g v, set_last_flush (set_gzhead s g) v = set_gzhead (set_last_flush s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_w_size : forall s g, ds_w_size (set_gzhead s g) = ds_w_size s.
Proof. reflexivity. Qed.
Lemma gzsw_set_w_size : forall s g v, set_w_size (set_gzhead s g) v = set_gzhead (set_w_size s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_w_bits : forall s g, ds_w_bits (set_gzhead s g) = ds_w_bits s.
Proof. reflexivity. Qed.
Lemma gzsw_set_w_bits : forall s g v, set_w_bits (set_gzhead s g) v = set_gzhead (set_w_bits s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_w_mask : forall s g, ds_w_mask (set_gzhead s g) = ds_w_mask s.
Proof. reflexivity. Qed.
Lemma gzsw_set_w_mask : forall s g v, set_w_mask (set_gzhead s g) v = set_gzhead (set_w_mask s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_window : forall s g, ds_window (set_gzhead s g) = ds_window s.
Proof. reflexivity. Qed.
Lemma gzsw_set_window : forall s g v, set_window (set_gzhead s g) v = set_gzhead (set_window s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_window_size : forall s g, ds_window_size (set_gzhead s g) = ds_window_size s.
Proof. reflexivity. Qed.
Lemma gzsw_set_window_size : forall s g v, set_window_size (set_gzhead s g) v = set_gzhead (set_window_size s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_prev : forall s g, ds_prev (set_gzhead s g) = ds_prev s.
Proof. reflexivity. Qed.
Lemma gzsw_set_prev : forall s g v, set_prev (set_gzhead s g) v = set_gzhead (set_prev s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_head : forall s g, ds_head (set_gzhead s g) = ds_head s.
Proof. reflexivity. Qed.
Lemma gzsw_set_head : forall s g v, set_head (set_gzhead s g) v = set_gzhead (set_head s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_ins_h : forall s g, ds_ins_h (set_gzhead s g) = ds_ins_h s.
Proof. reflexivity. Qed.
Lemma gzsw_set_ins_h : forall s g v, set_ins_h (set_gzhead s g) v = set_gzhead (set_ins_h s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_hash_size : forall s g, ds_hash_size (set_gzhead s g) = ds_hash_size s.
Proof. reflexivity. Qed.
Lemma gzsw_set_hash_size : forall s g v, set_hash_size (set_gzhead s g) v = set_gzhead (set_hash_size s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_hash_bits : forall s g, ds_hash_bits (set_gzhead s g) = ds_hash_bits s.
Proof. reflexivity. Qed.
Lemma gzsw_set_hash_bits : forall s g v, set_hash_bits (set_gzhead s g) v = set_gzhead (set_hash_bits s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_hash_mask : forall s g, ds_hash_mask (set_gzhead s g) = ds_hash_mask s.
Proof. reflexivity. Qed.
Lemma gzsw_set_hash_mask : forall s g v, set_hash_mask (set_gzhead s g) v = set_gzhead (set_hash_mask s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_hash_shift : forall s g, ds_hash_shift (set_gzhead s g) = ds_hash_shift s.
Proof. reflexivity. Qed.
Lemma gzsw_set_hash_shift : forall s g v, set_hash_shift (set_gzhead s g) v = set_gzhead (set_hash_shift s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_block_start : forall s g, ds_block_start (set_gzhead s g) = ds_block_start s.
Proof. reflexivity. Qed.
Lemma gzsw_set_block_start : forall s g v, set_block_start (set_gzhead s g) v = set_gzhead (set_block_start s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_match_length : forall s g, ds_match_length (set_gzhead s g) = ds_match_length s.
Proof. reflexivity. Qed.
Lemma gzsw_set_match_length : forall s g v, set_match_length (set_gzhead s g) v = set_gzhead (set_match_length s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_prev_match : forall s g, ds_prev_match (set_gzhead s g) = ds_prev_match s.
Proof. reflexivity. Qed.
Lemma gzsw_set_prev_match : forall s g v, set_prev_match (set_gzhead s g) v = set_gzhead (set_prev_match s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_match_available : forall s g, ds_match_available (set_gzhead s g) = ds_match_available s.
Proof. reflexivity. Qed.
Lemma gzsw_set_match_available : forall s g v, set_match_available (set_gzhead s g) v = set_gzhead (set_match_available s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_strstart : forall s g, ds_strstart (set_gzhead s g) = ds_strstart s.
Proof. reflexivity. Qed.
Lemma gzsw_set_strstart : forall s g v, set_strstart (set_gzhead s g) v = set_gzhead (set_strstart s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_match_start : forall s g, ds_match_start (set_gzhead s g) = ds_match_start s.
Proof. reflexivity. Qed.
Lemma gzsw_set_match_start : forall s g v, set_match_start (set_gzhead s g) v = set_gzhead (set_match_start s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_lookahead : forall s g, ds_lookahead (set_gzhead s g) = ds_lookahead s.
Proof. reflexivity. Qed.
Lemma gzsw_set_lookahead : forall s g v, set_lookahead (set_gzhead s g) v = set_gzhead (set_lookahead s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_prev_length : forall s g, ds_prev_length (set_gzhead s g) = ds_prev_length s.
Proof. reflexivity. Qed.
Lemma gzsw_set_prev_length : forall s g v, set_prev_length (set_gzhead s g) v = set_gzhead (set_prev_length s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_max_chain_length : forall s g, ds_max_chain_length (set_gzhead s g) = ds_max_chain_length s.
Proof. reflexivity. Qed.
Lemma gzsw_set_max_chain_length : forall s g v, set_max_chain_length (set_gzhead s g) v = set_gzhead (set_max_chain_length s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_max_lazy_match : forall s g, ds_max_lazy_match (set_gzhead s g) = ds_max_lazy_match s.
Proof. reflexivity. Qed.
Lemma gzsw_set_max_lazy_match : forall s g v, set_max_lazy_match (set_gzhead s g) v = set_gzhead (set_max_lazy_match s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_level : forall s g, ds_level (set_gzhead s g) = ds_level s.
Proof. reflexivity. Qed.
Lemma gzsw_set_level : forall s g v, set_level (set_gzhead s g) v = set_gzhead (set_level s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_strategy : forall s g, ds_strategy (set_gzhead s g) = ds_strategy s.
Proof. reflexivity. Qed.
Lemma gzsw_set_strategy : forall s g v, set_strategy (set_gzhead s g) v = set_gzhead (set_strategy s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_good_match : forall s g, ds_good_match (set_gzhead s g) = ds_good_match s.
Proof. reflexivity. Qed.
Lemma gzsw_set_good_match : forall s g v, set_good_match (set_gzhead s g) v = set_gzhead (set_good_match s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_nice_match : forall s g, ds_nice_match (set_gzhead s g) = ds_nice_match s.
Proof. reflexivity. Qed.
Lemma gzsw_set_nice_match : forall s g v, set_nice_match (set_gzhead s g) v = set_gzhead (set_nice_match s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_dyn_ltree_fc : forall s g, ds_dyn_ltree_fc (set_gzhead s g) = ds_dyn_ltree_fc s.
Proof. reflexivity. Qed.
Lemma gzsw_set_dyn_ltree_fc : forall s g v, set_dyn_ltree_fc (set_gzhead s g) v = set_gzhead (set_dyn_ltree_fc s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_dyn_ltree_dl : forall s g, ds_dyn_ltree_dl (set_gzhead s g) = ds_dyn_ltree_dl s.
Proof. reflexivity. Qed.
Lemma gzsw_set_dyn_ltree_dl : forall s g v, set_dyn_ltree_dl (set_gzhead s g) v = set_gzhead (set_dyn_ltree_dl s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_dyn_dtree_fc : forall s g, ds_dyn_dtree_fc (set_gzhead s g) = ds_dyn_dtree_fc s.
Proof. reflexivity. Qed.
Lemma gzsw_set_dyn_dtree_fc : forall s g v, set_dyn_dtree_fc (set_gzhead s g) v = set_gzhead (set_dyn_dtree_fc s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_dyn_dtree_dl : forall s g, ds_dyn_dtree_dl (set_gzhead s g) = ds_dyn_dtree_dl s.
Proof. reflexivity. Qed.
Lemma gzsw_set_dyn_dtree_dl : forall s g v, set_dyn_dtree_dl (set_gzhead s g) v = set_gzhead (set_dyn_dtree_dl s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_bl_tree_fc : forall s g, ds_bl_tree_fc (set_gzhead s g) = ds_bl_tree_fc s.
Proof. reflexivity. Qed.
Lemma gzsw_set_bl_tree_fc : forall s g v, set_bl_tree_fc (set_gzhead s g) v = set_gzhead (set_bl_tree_fc s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_bl_tree_dl : forall s g, ds_bl_tree_dl (set_gzhead s g) = ds_bl_tree_dl s.
Proof. reflexivity. Qed.
Lemma gzsw_set_bl_tree_dl : forall s g v, set_bl_tree_dl (set_gzhead s g) v = set_gzhead (set_bl_tree_dl s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_l_max_code : forall s g, ds_l_max_code (set_gzhead s g) = ds_l_max_code s.
Proof. reflexivity. Qed.
Lemma gzsw_set_l_max_code : forall s g v, set_l_max_code (set_gzhead s g) v = set_gzhead (set_l_max_code s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_d_max_code : forall s g, ds_d_max_code (set_gzhead s g) = ds_d_max_code s.
Proof. reflexivity. Qed.
Lemma gzsw_set_d_max_code : forall s g v, set_d_max_code (set_gzhead s g) v = set_gzhead (set_d_max_code s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_bl_max_code : forall s g, ds_bl_max_code (set_gzhead s g) = ds_bl_max_code s.
Proof. reflexivity. Qed.
Lemma gzsw_set_bl_max_code : forall s g v, set_bl_max_code (set_gzhead s g) v = set_gzhead (set_bl_max_code s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_bl_count : forall s g, ds_bl_count (set_gzhead s g) = ds_bl_count s.
Proof. reflexivity. Qed.
Lemma gzsw_set_bl_count : forall s g v, set_bl_count (set_gzhead s g) v = set_gzhead (set_bl_count s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_heap : forall s g, ds_heap (set_gzhead s g) = ds_heap s.
Proof. reflexivity. Qed.
Lemma gzsw_set_heap : forall s g v, set_heap (set_gzhead s g) v = set_gzhead (set_heap s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_heap_len : forall s g, ds_heap_len (set_gzhead s g) = ds_heap_len s.
Proof. reflexivity. Qed.
Lemma gzsw_set_heap_len : forall s g v, set_heap_len (set_gzhead s g) v = set_gzhead (set_heap_len s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_heap_max : forall s g, ds_heap_max (set_gzhead s g) = ds_heap_max s.
Proof. reflexivity. Qed.
Lemma gzsw_set_heap_max : forall s g v, set_heap_max (set_gzhead s g) v = set_gzhead (set_heap_max s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_depth : forall s g, ds_depth (set_gzhead s g) = ds_depth s.
Proof. reflexivity. Qed.
Lemma gzsw_set_depth : forall s g v, set_depth (set_gzhead s g) v = set_gzhead (set_depth s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_lit_bufsize : forall s g, ds_lit_bufsize (set_gzhead s g) = ds_lit_bufsize s.
Proof. reflexivity. Qed.
Lemma gzsw_set_lit_bufsize : forall s g v, set_lit_bufsize (set_gzhead s g) v = set_gzhead (set_lit_bufsize s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_sym_next : forall s g, ds_sym_next (set_gzhead s g) = ds_sym_next s.
Proof. reflexivity. Qed.
Lemma gzsw_set_sym_next : forall s g v, set_sym_next (set_gzhead s g) v = set_gzhead (set_sym_next s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_sym_end : forall s g, ds_sym_end (set_gzhead s g) = ds_sym_end s.
Proof. reflexivity. Qed.
Lemma gzsw_set_sym_end : forall s g v, set_sym_end (set_gzhead s g) v = set_gzhead (set_sym_end s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_opt_len : forall s g, ds_opt_len (set_gzhead s g) = ds_opt_len s.
Proof. reflexivity. Qed.
Lemma gzsw_set_opt_len : forall s g v, set_opt_len (set_gzhead s g) v = set_gzhead (set_opt_len s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_static_len : forall s g, ds_static_len (set_gzhead s g) = ds_static_len s.
Proof. reflexivity. Qed.
Lemma gzsw_set_static_len : forall s g v, set_static_len (set_gzhead s g) v = set_gzhead (set_static_len s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_matches : forall s g, ds_matches (set_gzhead s g) = ds_matches s.
Proof. reflexivity. Qed.
Lemma gzsw_set_matches : forall s g v, set_matches (set_gzhead s g) v = set_gzhead (set_matches s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_insert : forall s g, ds_insert (set_gzhead s g) = ds_insert s.
Proof. reflexivity. Qed.
Lemma gzsw_set_insert : forall s g v, set_insert (set_gzhead s g) v = set_gzhead (set_insert s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_bi_buf : forall s g, ds_bi_buf (set_gzhead s g) = ds_bi_buf s.
Proof. reflexivity. Qed.
Lemma gzsw_set_bi_buf : forall s g v, set_bi_buf (set_gzhead s g) v = set_gzhead (set_bi_buf s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_bi_valid : forall s g, ds_bi_valid (set_gzhead s g) = ds_bi_valid s.
Proof. reflexivity. Qed.
Lemma gzsw_set_bi_valid : forall s g v, set_bi_valid (set_gzhead s g) v = set_gzhead (set_bi_valid s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_high_water : forall s g, ds_high_water (set_gzhead s g) = ds_high_water s.
Proof. reflexivity. Qed.
Lemma gzsw_set_high_water : forall s g v, set_high_water (set_gzhead s g) v = set_gzhead (set_high_water s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_self_blk : forall s g, ds_self_blk (set_gzhead s g) = ds_self_blk s.
Proof. reflexivity. Qed.
Lemma gzsw_set_self_blk : forall s g v, set_self_blk (set_gzhead s g) v = set_gzhead (set_self_blk s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_window_blk : forall s g, ds_window_blk (set_gzhead s g) = ds_window_blk s.
Proof. reflexivity. Qed.
Lemma gzsw_set_window_blk : forall s g v, set_window_blk (set_gzhead s g) v = set_gzhead (set_window_blk s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_prev_blk : forall s g, ds_prev_blk (set_gzhead s g) = ds_prev_blk s.
Proof. reflexivity. Qed.
Lemma gzsw_set_prev_blk : forall s g v, set_prev_blk (set_gzhead s g) v = set_gzhead (set_prev_blk s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_head_blk : forall s g, ds_head_blk (set_gzhead s g) = ds_head_blk s.
Proof. reflexivity. Qed.
Lemma gzsw_set_head_blk : forall s g v, set_head_blk (set_gzhead s g) v = set_gzhead (set_head_blk s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_pending_buf_blk : forall s g, ds_pending_buf_blk (set_gzhead s g) = ds_pending_buf_blk s.
Proof. reflexivity. Qed.
Lemma gzsw_set_pending_buf_blk : forall s g v, set_pending_buf_blk (set_gzhead s g) v = set_gzhead (set_pending_buf_blk s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_strm : forall s g, ds_strm (set_gzhead s g) = ds_strm s.
Proof. reflexivity. Qed.
Lemma gzsw_set_strm : forall s g v, set_strm (set_gzhead s g) v = set_gzhead (set_strm s v) g.
Proof. reflexivity. Qed.
#[export] Hint Rewrite gzsw_ds_status gzsw_set_status gzsw_ds_pending_buf gzsw_set_pending_buf gzsw_ds_pending_buf_size gzsw_set_pending_buf_size : gzsw.
#[export] Hint Rewrite gzsw_ds_pending_out gzsw_set_pending_out gzsw_ds_pending gzsw_set_pending gzsw_ds_wrap gzsw_set_wrap : gzsw.
#[export] Hint Rewrite gzsw_ds_gzindex gzsw_set_gzindex gzsw_ds_method gzsw_set_method gzsw_ds_last_flush gzsw_set_last_flush : gzsw.
#[export] Hint Rewrite gzsw_ds_w_size gzsw_set_w_size gzsw_ds_w_bits gzsw_set_w_bits gzsw_ds_w_mask gzsw_set_w_mask : gzsw.
#[export] Hint Rewrite gzsw_ds_window gzsw_set_window gzsw_ds_window_size gzsw_set_window_size gzsw_ds_prev gzsw_set_prev : gzsw.
#[export] Hint Rewrite gzsw_ds_head gzsw_set_head gzsw_ds_ins_h gzsw_set_ins_h gzsw_ds_hash_size gzsw_set_hash_size : gzsw.
#[export] Hint Rewrite gzsw_ds_hash_bits gzsw_set_hash_bits gzsw_ds_hash_mask gzsw_set_hash_mask gzsw_ds_hash_shift gzsw_set_hash_shift : gzsw.
#[export] Hint Rewrite gzsw_ds_block_start gzsw_set_block_start gzsw_ds_match_length gzsw_set_match_length gzsw_ds_prev_match gzsw_set_prev_match : gzsw.
#[export] Hint Rewrite gzsw_ds_match_available gzsw_set_match_available gzsw_ds_strstart gzsw_set_strstart gzsw_ds_match_start gzsw_set_match_start : gzsw.
#[export] Hint Rewrite gzsw_ds_lookahead gzsw_set_lookahead gzsw_ds_prev_length gzsw_set_prev_length gzsw_ds_max_chain_length gzsw_set_max_chain_length : gzsw.
#[export] Hint Rewrite gzsw_ds_max_lazy_match gzsw_set_max_lazy_match gzsw_ds_level gzsw_set_level gzsw_ds_strategy gzsw_set_strategy : gzsw.
#[export] Hint Rewrite gzsw_ds_good_match gzsw_set_good_match gzsw_ds_nice_match gzsw_set_nice_match gzsw_ds_dyn_ltree_fc gzsw_set_dyn_ltree_fc : gzsw.
#[export] Hint Rewrite gzsw_ds_dyn_ltree_dl gzsw_set_dyn_ltree_dl gzsw_ds_dyn_dtree_fc gzsw_set_dyn_dtree_fc gzsw_ds_dyn_dtree_dl gzsw_set_dyn_dtree_dl : gzsw.
#[export] Hint Rewrite gzsw_ds_bl_tree_fc gzsw_set_bl_tree_fc gzsw_ds_bl_tree_dl gzsw_set_bl_tree_dl gzsw_ds_l_max_code gzsw_set_l_max_code : gzsw.
#[export] Hint Rewrite gzsw_ds_d_max_code gzsw_set_d_max_code gzsw_ds_bl_max_code gzsw_set_bl_max_code gzsw_ds_bl_count gzsw_set_bl_count : gzsw.
#[export] Hint Rewrite gzsw_ds_heap gzsw_set_heap gzsw_ds_heap_len gzsw_set_heap_len gzsw_ds_heap_max gzsw_set_heap_max : gzsw.
#[export] Hint Rewrite gzsw_ds_depth gzsw_set_depth gzsw_ds_lit_bufsize gzsw_set_lit_bufsize gzsw_ds_sym_next gzsw_set_sym_next : gzsw.
#[export] Hint Rewrite gzsw_ds_sym_end gzsw_set_sym_end gzsw_ds_opt_len gzsw_set_opt_len gzsw_ds_static_len gzsw_set_static_len : gzsw.
#[export] Hint Rewrite gzsw_ds_matches gzsw_set_matches gzsw_ds_insert gzsw_set_insert gzsw_ds_bi_buf gzsw_set_bi_buf : gzsw.
#[export] Hint Rewrite gzsw_ds_bi_valid gzsw_set_bi_valid gzsw_ds_high_water gzsw_set_high_water gzsw_ds_self_blk gzsw_set_self_blk : gzsw.
#[export] Hint Rewrite gzsw_ds_window_blk gzsw_set_window_blk gzsw_ds_prev_blk gzsw_set_prev_blk gzsw_ds_head_blk gzsw_set_head_blk : gzsw.
#[export] Hint Rewrite gzsw_ds_pending_buf_blk gzsw_set_pending_buf_blk gzsw_ds_strm gzsw_set_strm : gzsw.
(* 66 fields *)

(* ===================================================================== *)
(** ** The pair wrapper; pulling set_gzhead out of a branch *)
(* ===================================================================== *)

(** a pair-valued function's result with set_gzhead on its state: one copy of the call (its body when unfolded) *)
Definition gzP {T : Type} (g : Z) (p : deflate_state * T) : deflate_state * T := (set_gzhead (fst p) g, snd p).
Lemma gzsw_gzP_pair : forall {T} g (a : deflate_state) (b : T), gzP g (a, b) = (set_gzhead a g, b).
Proof. reflexivity. Qed.
Lemma gzsw_if : forall (c : bool) (a b : deflate_state) g,
  (if c then set_gzhead a g else set_gzhead b g) = set_gzhead (if c then a else b) g.
Proof. intros [] a b g; reflexivity. Qed.
Lemma gzsw_ifp : forall {T} (c : bool) (a b : deflate_state) (x y : T) g,
  (if c then (set_gzhead a g, x) else (set_gzhead b g, y)) = gzP g (if c then (a, x) else (b, y)).
Proof. intros T [] a b x y g; reflexivity. Qed.
(* fst / snd of a pair by rewriting: `cbn [fst snd]` also zeta-expands every let of the goal (build_tree_loop2,
           the walk's lets were gone after gzpairs, and the right side's recursive call was destructed before IH) *)
Lemma gzsw_fst_pair : forall {A B} (a : A) (b : B), fst (a, b) = a.
Proof. reflexivity. Qed.
Lemma gzsw_snd_pair : forall {A B} (a : A) (b : B), snd (a, b) = b.
Proof. reflexivity. Qed.
#[export] Hint Rewrite @gzsw_gzP_pair @gzsw_fst_pair @gzsw_snd_pair : gzsw.

(* ===================================================================== *)
(** ** The walk: one outermost let / pair match at a time (no zeta blow-up), conditions split only at the top *)
(* ===================================================================== *)

(* push set_gzhead out of the applications that are not under a binder, and out of branches *)
Ltac gzpush0 :=
  repeat progress (autorewrite with gzsw; cbv beta iota; repeat rewrite gzsw_if; repeat rewrite gzsw_ifp).
(* a callee's result pair (an application, never an if / match), on both sides: name it *)
(* never a gzP application itself: `fst (gzP g (f w))` destructed as a pair lost its link to the right side's
   `fst (f w)` (deflate_slow_insert,        trace GzTrcA1); its argument is taken by the gzP branch instead *)
Ltac gzpairs :=
  repeat (match goal with
          | |- context [fst ?p] => lazymatch p with (_, _) => fail | gzP _ _ => fail | ?h _ => destruct p | _ => fail end
          | |- context [snd ?p] => lazymatch p with (_, _) => fail | gzP _ _ => fail | ?h _ => destruct p | _ => fail end
          | |- context [gzP _ ?p] => lazymatch p with (_, _) => fail | gzP _ _ => fail | ?h _ => destruct p | _ => fail end
          end; autorewrite with gzsw; cbv beta iota).
(* a tree id only where a match on it is visible: a tree-id PARAMETER destructed everywhere tripled every walk
   (build_tree 176 s -> 58 s) *)
Ltac gzvars :=
  repeat match goal with
  | |- context [match ?t with TL => _ | TD => _ | TB => _ end] => is_var t; destruct t
  | x : option _ |- _ => destruct x
  | x : block_state |- _ => destruct x
  | x : loop_out |- _ => destruct x
  | x : rb_dst |- _ => destruct x
  | x : bool |- _ => destruct x
  | x : _ * _ |- _ => destruct x
  | x : _ + _ |- _ => destruct x
  end.
Ltac gzsums :=
  repeat match goal with
  | |- context [extra_loop ?a ?b ?c ?d ?e] =>
      lazymatch c with set_gzhead _ _ => fail | _ => destruct (extra_loop a b c d e) as [[[? ?] ?] | ?] end
  | |- context [str_loop ?a ?b ?c ?d ?e] =>
      lazymatch d with set_gzhead _ _ => fail | _ => destruct (str_loop a b c d e) as [[? ?] | ?] end
  end.
Ltac gzifs := repeat match goal with |- context [if ?c then _ else _] => destruct c end.
(* the outermost let of the left side and its twin on the right: rewrite the value, name it, step in *)
Ltac gzlet g :=
  match goal with
  | |- (let x := ?v in _) = ?R =>
      match R with
      | context [let y := ?v0 in _] =>
          (* the left side's value in v0's form; `rewrite E` also turns the left side's OTHER occurrences of v (in
             the let body: `ds_strstart (set_gzhead s g)` beside `let scan := ds_strstart ..`) into v0's form, so
             the generalize below abstracts both sides alike (longest_match,         the bodies were read BEFORE the
             rewrite, the change restored the unpushed form, and v0 was abstracted on the right side only) *)
          let E := fresh "E" in
          first [ assert (E : v = set_gzhead v0 g) by (gzsolve3 g)
                | assert (E : v = gzP g v0) by (gzsolve3 g)
                | assert (E : v = v0) by (gzsolve3 g) ];
          try rewrite E; clear E;
          (* both lets consumed, read AFTER the rewrite: `change` to the whole new goal (convertible by zeta), never
             `change .. with`, which matches syntactically and silently does nothing *)
          match goal with
          | |- (let x := ?v1 in @?b x) = ?R1 =>
              match R1 with
              | context C [let y := v0 in @?b0 y] =>
                  let R2 := context C [b0 v0] in
                  let R3 := eval cbv beta in R2 in
                  let L := eval cbv beta in (b v1) in
                  change (L = R3)
              end
          end;
          let w := fresh "w" in generalize v0; intro w
      end
  end
(* the outermost pair match of the left side (a `let '(..) :=` over an if or a let) and its twin: the scrutinee by
   itself, then destruct it *)
with gzmatch g :=
  match goal with
  | |- (match ?e with (_, _) => _ end) = ?R =>
      match R with
      | context [match ?e0 with (_, _) => _ end] =>
          first [ let E := fresh "E" in assert (E : e = gzP g e0) by (gzsolve3 g); try rewrite E; clear E;
                  let a := fresh "a" in let b := fresh "b" in destruct e0 as [a b]
                | let E := fresh "E" in assert (E : e = e0) by (gzsolve3 g); try rewrite E; clear E;
                  let a := fresh "a" in let b := fresh "b" in destruct e0 as [a b]
                | (* an N-tuple callee (N > 2; deflate_stored_body,       ): its rule's right side is a match on
                     the call itself, so push the left scrutinee alone; when it then holds e0, case on e0 *)
                  lazymatch e0 with ?h _ => idtac | _ => fail end;
                  let ee := fresh "ee" in let E := fresh "E" in
                  remember e as ee eqn:E; autorewrite with gzsw in E; cbv beta iota in E; subst ee;
                  lazymatch goal with |- (match ?e1 with (_, _) => _ end) = _ =>
                    lazymatch e1 with context [e0] => idtac | _ => fail end end;
                  destruct e0 ];
          autorewrite with gzsw; cbv beta iota
      end
  end
(* a condition at the top of the left side and its twin on the right: the condition by itself, then split it *)
with gzif2 g :=
  match goal with
  | |- (if ?c then _ else _) = ?R =>
      match R with
      | context [if ?c0 then _ else _] =>
          let E := fresh "E" in assert (E : c = c0) by (gzsolve3 g); try rewrite E; clear E;
          destruct c0; cbv beta iota
      end
  end
(* walk v5 (      ): never push over a left side whose head is a let / if / pair match. rewrite sees through
   let-bound variables, so a whole-goal push after a let's value became set_gzhead-headed inlined the let into its
   body (gen_bitlen_loop3i lost its let alone; build_bl_tree's doubled uses blew up past 40 s). Lets / pair matches /
   conditions at the top are taken by gzlet / gzmatch / gzif2, each proving its piece on a small goal; the
   whole-goal push runs only when none applies (build_bl_tree 40+ -> 1.0 s, gen_bitlen 23 -> 1.4 s) *)
with gzwalk g :=
  repeat progress (first [ gzlet g | gzmatch g | gzif2 g | progress gzvars | (gzpush0; gzpairs; gzsums) ])
with gzsolve3 g :=
  gzwalk g;
  first [ reflexivity
        | cbv beta iota zeta delta [gzP]; gzpush0; gzpairs; gzvars; gzpush0; cbn [fst snd]; reflexivity
        | gzifs; cbv beta iota zeta delta [gzP]; gzpush0; gzpairs; gzvars; gzpush0; cbn [fst snd]; reflexivity ].
(* IH only on a left side whose head is not a let / if / pair match: rewrite sees through let-bound variables, so
   an IH rewrite inside a let body consumed the left side's let alone (gen_bitlen_loop3i,        trace GzDbgZ1) *)
Ltac gzih IH :=
  match goal with
  | |- (let _ := _ in _) = _ => idtac
  | |- (if _ then _ else _) = _ => idtac
  | |- (match _ with (_, _) => _ end) = _ => idtac
  | |- _ => try rewrite IH
  end.
Ltac gzsolve3_ih g IH :=
  repeat progress (first [ gzlet g | gzmatch g | gzif2 g | progress gzvars | (gzpush0; gzih IH; gzpairs; gzsums) ]);
  first [ reflexivity
        | cbv beta iota zeta delta [gzP]; repeat progress (gzpush0; try rewrite IH); gzpairs; gzvars; gzpush0;
          cbn [fst snd]; reflexivity
        | gzifs; cbv beta iota zeta delta [gzP]; repeat progress (gzpush0; try rewrite IH); gzpairs; gzvars;
          gzpush0; cbn [fst snd]; reflexivity ].

(* the brute form, for the hand-picked bodies the walk cannot pair (an N-tuple match over an if or a let, N > 2):
   the caller unfolds WITH zeta; then rewrite, and case on one closed scrutinee at a time (a callee's result under
   gzP or a pair match, never an if / match term; or a condition), both sides at once since the left side's
   scrutinees are already in the right side's form after the rewrite. IH (if any) is tried before each case split. *)
Ltac gzbrute_step :=
  match goal with
  | x : _ * _ |- _ => destruct x
  | |- context [gzP _ ?p] => lazymatch p with (_, _) => fail | ?h _ => destruct p | _ => fail end
  | |- context [match ?p with (_, _) => _ end] => lazymatch p with (_, _) => fail | ?h _ => destruct p | _ => fail end
  | |- context [if ?c then _ else _] => destruct c
  end.
Ltac gzbrute :=
  repeat progress (gzpush0; try gzbrute_step); first [ reflexivity | cbv beta iota delta [gzP]; reflexivity ].
Ltac gzbrute_ih IH :=
  repeat progress (gzpush0; try rewrite IH; try gzbrute_step);
  first [ reflexivity | cbv beta iota delta [gzP]; reflexivity ].

(* ===================================================================== *)
(** ** The model's state functions, bottom-up (generated) *)
(* ===================================================================== *)

Lemma gzsw_deflateStateCheck : forall (s : deflate_state) (g : Z),
  deflateStateCheck (set_gzhead s g) = (deflateStateCheck s).
Proof. intros; cbv beta iota delta [deflateStateCheck]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_deflateStateCheck : gzsw.
Lemma gzsw_clear_hash : forall (s : deflate_state) (g : Z),
  clear_hash (set_gzhead s g) = set_gzhead (clear_hash s) g.
Proof. intros; cbv beta iota delta [clear_hash]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_clear_hash : gzsw.
Lemma gzsw_put_byte : forall (s : deflate_state) (c : Z) (g : Z),
  put_byte (set_gzhead s g) c = set_gzhead (put_byte s c) g.
Proof. intros; cbv beta iota delta [put_byte]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_put_byte : gzsw.
Lemma gzsw_put_short : forall (s : deflate_state) (w : Z) (g : Z),
  put_short (set_gzhead s g) w = set_gzhead (put_short s w) g.
Proof. ltac2:(KReplay.run1z (kr_t_DeflateGzSw0 ()) [] "##-np%1p'2g0000S10g001VS11Q11g0024S12Q!s<$2RS13g0043S14f2g005RS15f1g0060S16g006NS17Q!s%4g0073S18O1!s$1S19O2S1:O2f0O2S1;!t8%7XS1<Q10f0Q13Q14f3Q15f2Q!sT%=O2S1>f1O2S1?O3i201dpB0120g0082S1@Q10Q1;O2Q!sl$Q1;Q1;O3eQ14Q13f!t:&AQ1:O2S1Bg008LS1Cf2Q1:f0O3O6!s_'B!s_$Q!ux$Q1?!s+$!tg'0Q14f0g00:0S1Dg00:PS1Ef4O1Q!v%$;gS1FQ!s%&!up+S1GO2S1HO2S1Ii211spB2121!u_&4Q15f3!u_$O!tC%I!sF%f2O2O3!u]%!s>$!sD%!s[$0Q1DQ1Ef3O1Q!t,%JO2f2O2S1K!u%0!sT$1Q1HO2f3!sv/!vP%K!vP,KQ1K!vP,0f!t\$JO2Q1Cf0Q1Jf2O3O6i222w0!sk$2Q1>O1!sV&3f1O2Q1=!xE$6i231E!u<$3!t,%g00<LS1LQ1A!sO%3Q1Lf2f1!xu%O3ei241g!s~$4i251w!s1$5!s+$1o").
Qed.
#[export] Hint Rewrite gzsw_put_short : gzsw.
Lemma gzsw_bi_flush : forall (s : deflate_state) (g : Z),
  bi_flush (set_gzhead s g) = set_gzhead (bi_flush s) g.
Proof. ltac2:(KReplay.run1z (kr_t_DeflateGzSw0 ()) [] "##Kjp%1p%2p'2g0000S10g001VS11g0024S12Q!s1$=eS13f1O1!s5%7XS14g00?GS15g00?gS16f0g0060S17g00;gS18Q!s%'g0073O1O1O1S19!s,%:O2Q16Q13f2O1Q1:O2S1;O3i201zpB0120g0082S1<Q15!sP&1!sP+=O2Q14!s@$=Q1=O3eQ13g002RS1>f1f0O2S1?O1S1@g00@DS1A!s<%O6!s^'6Q1@!st$!sf$Q12!s<$;!s+$4Q10!s/$0!uL$<LS1BQ1>f3f2O2S1Cg00AkS1DQ1CO1S1EO2S1FQ!v\$CKS1G!s\$DlS1HO2S1I!s@%EJS1Jf0Q!s;%Ki211spB2121S1L!s/'M!tE%g00FmS1NQ17Q19O1S1OQ13!t=&PO2S1Qg0043S1RQ1CQ1EO2!u%$!tH%:0S1SQ1Df0O1Q1OO!u'$T!sG$J!sG$GJS1UQ13!sG0V!tR'W!s/%Q1Cn010!s#$2!y5%X!s701Q1>!t}%!wf&3!wf&Q1Bf3Q1Df3O1O2S1Y!sI$!uZ+Z!s['NQ!uM$!sM'[Q1R!s^-!sI$!tZ&f3!tY3\!s71f2O2O3i221b!yT$2!x9'!x<2Q!x7%4f3O2S1]Q1DQ1]O1S1^O2S1_!tw/!tt2!sN$O2S1`Q1RQ1]Q1^!tr1Q1]!tb1!vK:!tS$f4Q1Df4!sx%a!tE>!sJ'bQ1R!s[-!v;04!tF>0f3O2O3f0!{H$0!tT$!wd$EO2f2!so&4!te&>Q1a!v8%cO3i231d!vk$!|+%1!w`&!s0$4!sr,4f0O2f3O2Q1cO3!}r%Q1<!sG'Y!|B%d!}h&0Q1dQ1d!}h$Eg00GgS1e!|g%O6Q1Fg00IL!tn$f2O3!}e&0Q1F!s[$!u;'c!u,0!v[/!ta$5Q1Df5!vF+!sC&f4O2!to&3!s>$!v/+If4O2S1f!v'3Gf1!}e&gf5O2S1h!sf,!uW%f!uM,fQ1f!uM$GQ1>f0f4O2!sc&ig00K1S1jf0f4Q1H!uN/i!s\$!tZ'h!uN3K!uN-Gf!sw%!s?/f6!uJ;Kf6O2S1k!uJ3J!uJ&f7!s`/!uD%k!uD,kQ1k!uD$J!uD%!ss$l!s`$g00LWS1mf0f6!uD&i242w0!ss$4Q1gO1!u|&1f5!u|&f0O6i251E!u-$5i261w!sV$6Q1aO1Q1_f0O6!sC%!tR'M!u#$Z!~:%e!zC'3!zC/5!|7%f0O2Q1b!z=05Q1[O!#8u'[Q1[!sk$PQ1A!z-,!sC%Q!sC$!#8R&b!#3<5RQ1>f5!y=%nQ1DQ1nO1S1oO2S1p!sP$!}C&S1qQ1n!}91!#5~,!~4'!z[&R!zi-S1r!so1sf5!~%2!{#,2!tu'!tx96!zm%t!tx$t!t+%u!t+/Q1t!tr:!sj$f6Q1Df6!s_%v!s_/f6!tb25!#3e3!uK$oO2!{h%!z<1v!tg%w!z8,!#3`&5!#3`2Rf6f0O2!yX%w!#3`5r!wU%x!zs,xQ1x!xS$oQ1e!wu%O6Q1pg008L!td$f4!}3/p!sV$!u1'w!t{0!vJ/!t\$7Q1Df7!#6{3!}7<Gf0Q1S!wH$lO1S1yQ1OO2S1zO2f6!v85Gf1!sU%!#@u$!#='%{f7O2S1|!vN50!vN3!sg%f0!sb&f7O2Q!s_+!vV/T!~'%}!vV,}Q1}!vV$yQ1e!~K%O6!}y$lQ1zO2S1~Q1j!~N%z!v_/~!s_$!uk'|!v_3V!#4l2!uV$2!uV+!sK/f8!vg;Jf0Q1UQ13!#48$8O2S20O1S2!sm%S22O2f8!vp5Jf1!s^%!vp-f9O2S23!vm33!vm5!sd%!vm,9O2Q!s_+!vm/V!t`%4!vm+24Q24O3eQ21Q1A!u$%O6Q1JQ20Q2!um$mf0f8Q22O3O6!#64&{!#64,7O2S25!yU&25!u5,!#5z'!#6:&vO1Q1u!#6:4q!tj$s!#39$e!t}'n!xb,nQ1nO3en0112201020100!sj$2Q1`!sw5X!sw$\!#73%!s]01!s]'6!wk&2f1O!#IM&!sp3g00N?S26Q1?O!y0$26f1O!#Hk$3ei271g!uR$7!s+$1o").
Qed.
#[export] Hint Rewrite gzsw_bi_flush : gzsw.
Lemma gzsw_tr_flush_bits : forall (s : deflate_state) (g : Z),
  tr_flush_bits (set_gzhead s g) = set_gzhead (tr_flush_bits s) g.
Proof. intros; cbv beta iota delta [tr_flush_bits]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_tr_flush_bits : gzsw.
Lemma gzsw_flush_pending : forall (s : deflate_state) (g : Z),
  flush_pending (set_gzhead s g) = set_gzhead (flush_pending s) g.
Proof. ltac2:(KReplay.run1z (kr_t_DeflateGzSw0 ()) [] "##c+p%1p%2p'2g0000S10g001VS11g0024S12Q!s9$2RS13g00OWS14f1O1f0O2S15!sD%7XS16Q10f0Q13Q14f2O1f1O2S17O3i201dpB0120g0082S18Q10Q15O2Q!s\$Q15Q15O3eQ14Q13f!t&&9O1S1:g00Q4!s9%O6!sV':!sV$Q!tk$Q17!s+$!tN'0g00R]S1;g00T4S1<f0O1O1S1=Q!uK$UUS1>f1O1g00W3S1?g00?GS1@!sE%XQS1Ag00XnS1Bf0!u>%Q!s1'n010!s#$2!vL%CQ11Q1@!tD%?gS1Df0g00DlS1EO2S1Ff3g00ZQS1Gf1g00[oS1H!t7%]IS1If3!tV$^nS1Jf3!vt$4O2Q!tc$`SS1Kf4g00b9S1LQ1Jf4!t]%O!w[&bVS1M!s~$d;S1NQ1Lg00eRS1O!wh$2O2O1!st'g5S1P!tk$GJS1Q!uH'3!st%?g00hZS1Rf2!wC%S!t0%j9S1Tf0Q1QQ!vg%f5!tM&!ul%Q1D!s?&Q!ug%UQ1Kf0!s3$f0!vL3Vi211spB2121!s+%i222st!s2$2!s+%S1W!sG-2!si01i233len!sA$3!s\-3S1X!s\%!z>&3O1!tl$!s<&!v%$3!zB%!s>$2!w~$!u/&1!yS$1Q1;!s6%;Q1<f1!yK%YO3i241z!sb$4Q18!sO$=!zy&1Q1=Q1=!zy$<Q13f0!w;%S1Zg00k[S1[!s9&6!t2+Q1ZO!si$3!tU'Y!tQ'!z~$1Q1>Q13f3!w1$1S1\Q1?Q!z$-Q1FQ13f5f7O2S1]Q1Gf1Q!yl$Q1IQ1]O1Q1J!s-$!yd+Q1KQ13f6f8O2S1^Q!yd$Q1^O1S1_!yh+Q!wA?!w:5!w1$!vJ$2O1!vf&>!w@%!t~3f5!tt1f5!ts$f5!tr1f6!th%f6!{N-!tdRf4!xY+4!t;$!t&%>f2!tg&6Q1?f0!ty&O3i251c!sU$5!xL$!sR'!xP&!sa,!s<%3e!we&2!t7$1S1`g00mA!s6&6!s['`!sW+!tP,3!tP,!xX$?!v>$1Q1A!}D-!s1+!|K3a!xo1^!xf3^O1Q1_!xa37f9O2S1b!xa'b!vxW!xX$>f4!u6&!tX0f6!xI26!xI%6!xI27!xI&7!tOWf6!xC+5!sv$8!tN$!vV+2O2S1c!wy&@Q1cQ1cO3!sG&1!vw%S1d!sB$@!}@'@Q11f0Q1Bf3O1f5!w63eQ1eO3f0!~R'B!y+-!s5'!s<'3e!sL%f4!sG'f4f4O3ei261bn01126!t$'!uH$6i271E!s1$7!t^/!u1$!uJ&!t_3fQ1fO3!sK$!uu%F!ug,FQ1FO3Q1Df!#7/$!u`-!#7P%f0Q13f9f;O2S1gQ1Gf5!yS-gO1S1h!y8$!s1$if3O4O2S1j!ya,:f<O2S1k!ya'kO1S1lf!sM$mO2S1n!t;$Mf1Q1N!sK$!#9}$5!#9}'Q1P!#9B%!uY%6!#9s%Q1S!sa$!#9`08!y<+V!y<-1!~K-2S1o!yW=!zt$!uq%f9!ug1f9!zc%9!y1$!u8$p!zf&:!zf&:O!x<$O2S1q!tS$!t8>f;O2!yA+!w-$8f:O2S1rO!#@q'rQ1r!y>$!#8B$Jf8!#9q+?!tl0hf0!tc%Q1p!#4x+2g00ndS1sQ1I!sb%s!sb4f0!uK0!sf$i281a!sk$8!#56&Gf4!v$,!sq$!t\$f2!v$%tO!#5Q'tQ1t!u'$IQ1rO1S1ug0108!uU%O6!xu$!s>$vg011bS1w!sA,6!t:3uQ1v!t2'x!t#$!#5q&p!#5m2!z-$;f=O2S1y!z-'y!#?d&S1z!z$96!z$<7!z$@9!z$G{!s;/!yr$Gf6!vf,:!vf%!yM%!#5M+;!ye&;!u3,|!t8$!su0f<!#561!t\%3!zO&mO!sH$!s:$!#H5,|!v?%}!#@h+!yr':!yr,!sm';Q1Lf0!tR%f=O2Q!s^+4!zu+Q1q!~B%~!zv,~Q1~!xq$lQ1w!~b%O6Q1ng013LS20f:f<Q1mO3!#Hl+n!sY$!u;'}!u,0!w}$3!w},3!wc&1O2S21!x$6!~d$S2!x'=:!x'F!#9>%!~q%Kf<!w[&<!#42+0Q!sJ'f>!#DZ1!|C%Mf2!u+,2!z',S2!#8B&?Q24Q24O3!sV$!s\$22!sB,2Q22!sB&!xL+Rf4f0O2fBO2S25!xN3Rf5f!t0$6fCO2S27!te,!ww$2!#MX+25Q2!#MX$RQ13f4fBO!#I?$28g0157f4fBf0!wk-28!sW$!tZ&2!#MY1!w&3=!w&3S29!vp-Rf6f!vd'!s>&fD!#H@4!uL%!t$+!#GV$DO2S2:O1S2;!z:$2<O2fD!{S5Tf1!t_&1!t_'S2=fEO2S2>!{h3!#IO/!sf/f0!sa%fEO2Q!s^+!{h/!uo1<!sS$!tr$?!w3,?Q2?O3eQ2;Q1[!u:%O6Q1TQ2:Q2!u;$@g016!sA$Q2<!w=/@!sa$!w='>!w=3V!vt-Tf2!tX&2O!zT%!wI0fF!#LBD!#>X$D!vT&!#Na$2A!ul0@Q1UO!#?-'UQ1U!#L<-FO2O1S2B!u^%F!#8$'@Q1DQ2B!#?R%U!uH&@Q2A!#?]5K!#GV$HO2S2C!tS&DQ2C!#@o0!#=E'!u#&2!u#&Q1Kf2!s\&E!#AL2fH!u{+6!tK'!tN93fIO2S2F!sz%2F!tK:!sV$f3!t>&G!#HU2fI!#>$&!{6'2E!uO%H!zo22G!sR%!}h1H!y[,HQ2H!y[$DQ20f2fHQ1E!y@/D!sF&!s`&C!s`,CQ2CO3e!#E,,1!#E,&!vZ%!#Y;$GO!va'f0O6!sF$7i292w8!tb$9Q2=O1Q1T!sT%!uf$I!}P&2I!|r'!sa/:2w7!sa$:Q26O1!#3r%5fCO2f1!sQ1;2w6!sQ$;Q1P!}p&!#HX$9O2O2O1!sO'<2w5!sO$<Q21!s=,=2w4!s=$=Q1|O1Q1z!t+/>2w!vv%>Q1pO1Q1j!sD,!xk'x!#?/&gQ1LQ1i!#X8&!#>v64!#>v;5!#>v?7!#9qFJ!s;/!y~$t!#>Z%9!#9}%9!#Y~+0Q!sV1f:O2!xY,1!#M0,!v'+?2w2!v'$!#P]'d!#Ld'!z{1!v},@2w1!sZ$@!#Rf&1Q1\!w%/A2w0!sH$AQ1YO!#Xc%!y@%3!vL$1!sT/B1w!sS$B!#a2%O1!#`Y%!y/$!sR/!we%g018BS2KQ19O1!|<$K!#b2&O3ei2C1g!sv$C!s+$1o").
Qed.
#[export] Hint Rewrite gzsw_flush_pending : gzsw.
Lemma gzsw_update_hash : forall (s : deflate_state) (h : Z) (c : Z) (g : Z),
  update_hash (set_gzhead s g) h c = (update_hash s h c).
Proof. intros; cbv beta iota delta [update_hash]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_update_hash : gzsw.
Lemma gzsw_insert_string : forall (s : deflate_state) (str : Z) (g : Z),
  insert_string (set_gzhead s g) str = gzP g (insert_string s str).
Proof. ltac2:(KReplay.run1z (kr_t_DeflateGzSw0 ()) [] "##Icp%1p'2g0000S10g001VS11Q11g0024S12!s1$19cS13f2g01;BS14g002RS15f2f0O2S16O1S17g01<aS18!sY%>9S19Q!sA%:g00b9S1;f1g00GJg01?Yg0060g0073O1O2S1<O2S1=O3S1>O3!tP%7XS1?Q11f0Q13f3Q14f3O1Q!t1$Q19!s3%;f2Q!sc%@O3O3S1AO3i201zpB0120Q!u:$Q14f2O1!s0$?!s+$3f3f0!sq+Q15f3f!tV$BO1Q1@O3S1CO3Q1AO3!so+g00ndS1DQ19!st%D!st-!tl0f0!sj$!sg&i211a!sl$1g0082S1E!s\&2!tg+!uJ'!s3$=!u@%FO2!t/'FQ1FO3eQ1:g01A9!w@%O6Q!w=$B^!s6,3Q16Q17Q1>O3S1Gg01DBf2!s8%f0O4O6!sy'G!sy$!v>'A!v:%g01EiQ10Q1!v'$Hf0!x=%FIS1IQ15f5f3O2S1Jf0O2!sN$!x^&GiS1Kf0O1f1!x,&1IGS1Lf1g01JfS1M!s;%L>S1Nf1O1g005RS1Of6g01M\S1Pf1O1O2!ts$2Q10g01O<S1Qf0Q!sc$Q!t-&3g00:PS1Rf7O1!sR,P[S1S!u0%f0f2O4S1Ti221spB2122!s+%i232mh!s2$3S1U!s;'41!s:%4g01Q;S1VQ11f2Q13f4Q14f4!wg/!s3$;f3!z3$!xQ%1Q1If5!v0+U!t@-4O3!yW,1!w3$0Q15Q1If4f0O2f2O2S1W!s<$?Q10f!sD'5!zL%X!w5%YO3i251d!sp$5Q1E!sW$W!y6&0Q1WQ1W!y6$!wk$4f2O!}R&Zg01RUf4!y8$3!xl&0Q1Z!sW$!t_'Y!tO'!x_$!{~+!w7&!uZ&Lf1!wP'!x0$Q1Of7Q!w~4Q!wy55Q1Rf8!wt+Q1T!w[/!wU'[!s5%Q!wE%4Q1If6f2!sX&!sC&!vm+5!s<$2!}:$!t3$!}D-!}8%!u-%!u?'1!u?%S1\!sg&1Q!}<&!ua/2O3S1]!},,]Q1]!vu$KQ15f0f4O2O1S1^g01T:S1_!s9&6!tH/Q1^f2O3!s`$!|l'\!s+$!v~'1Q1L!#3x$7O2S1`!vt+Q1`O1S1aQ1Of8Q1P!s6$O2S1b!v|?6Q1Rf9!v|%S1c!w#/S1d!w&/!vy&6!uk,2O1f4!xN+3!xN,3!xN%8Q1Pf!#7H%e!tS-!s}0!{J;Lf2!uQ-5f2f6O2S1fO1S1g!yT'Q!s6%h!yX%S1iO!sM$!{x3!tk5ef!uh&j!ve%k!y0,!y,%N!#7K-!sl2f0Q1b!sg%f7O2Q!sd+1!wy'P!#9#-!tR;Of8!}|$!so60!}\'!v#2!s}%!|H&2!|H,!v:%l!~1,lQ1l!z:$hg01U]!v\%O6Q1gg01WB!s6,LQ1fQ1iO2S1mg01Xef2f6Q1i!~M/m!ss$!wb'k!v|'!~M'!yj47Q1Rf:!}h-!#6Y+4O4S1n!yv'o!}k08Q1Lf4!ub,4!ub%9Q1Pf4!ub$2!sx+o!~0;!vR%!ta/!}3%8O2S1pO1S1q!{Z-S1rO2f8!yH5Q!#4]+!~]%!uJ/S1sf9O2S1t!yL3!#3S/!sp2f0!sk0f9O2Q!sh+1!x_-c!t{%u!x<,uQ1u!x<$qQ1_!uC%O6Q1QQ1pQ1rO2S1vg01ZIf0f8Q1r!x&/v!sa$!v9't!x&3!w`,5O4S1w!wW0:Q1Q!z;,!~N%8Q1Rf;!xJ-w!wP;H!t++!wH%:O2!xm%x!sB$?!sH31f;O2f5O4f0O3i261p!sv$6!v8$HQ1x!v-&HQ1xQ1x!v-$!tu'nO3g01[m!s5$!y}%O6i272w!tc%7Q1sO1!vP$5f1!x'%y!y8-y!xP2f0O6i281E!uS$8i292w2!sp$9Q1jO!#7&$!#6y'a!~m,0O6!sY':2w1!sY$:Q1\!#>C+!zN$1f5O2!#9K$!sY/;2w0!sY$;Q1XO1Q1IQ1Jf1!s~1<1w!sJ$<Q1AO1Q13Q1BQ14Q!#ES$C!sx/!vN%g01]QS1zQ16f1O!xK'0Q1zf2f1!#?n$ei2=1g!s~$=i2>3str!s3$>!s+$2o").
Qed.
#[export] Hint Rewrite gzsw_insert_string : gzsw.
Lemma gzsw_deflate_fast_insert : forall (fuel : nat) (s : deflate_state) (g : Z),
  deflate_fast_insert fuel (set_gzhead s g) = set_gzhead (deflate_fast_insert fuel s) g.
Proof. ltac2:(KReplay.run1z (kr_t_DeflateGzSw0 ()) [] "##MKp%1p'2g01_2S10g01_QQ10g0000S11g001VS12g007XS13Q11g01`2S14f2g002RS15f1f0O2S16O2Q15Q14f2f1O2f0O2O3i201gpB1120i211s!s1$1S17i224fuelpB0122Q11Q!t5$82S18!s4$!su$3!s1%Q16O3e!s5'4g01aZS19Q!tB,Q19!tC,e!s{$0!s+$1Q10Q17!t/+24S1:!s4$5g01b9S1;f1g00b9S1<g01c\S1=Q16O1S1>g0060S1?g0073S1@O1O2S1A!t6%!sk$3Q11f0!tR$;f2Q1<Q1=f2O1Q1?Q!sV%O2S1Bf!s_$CO3i231d!tg$3Q1:Q12Q1=f1O1!s0$!uU%!sq+f0!sl/f1O2Q!si%41z!si$4Q!vJ&!sY$1!tL&1!tL3D!wf%E!vo,EQ1E!vo$>g01e>S1F!x3%O6Q1;!w6$AO2S1Gg01fef!uW$AO3O6!sf'G!sf$Q!vg&C!v$01g01EiS1H!w9%!s7%]QS1If0Q1=f0!vc%Jg01hMS1K!wD$GJS1Lg01j4S1M!u85N!sl$0?GS1O!sw%kZS1Pg00?gS1QQ1Mf0O1g00DlS1RO2O1S1SQ14f9f0O2f0n010!s#$20000pB2121i251xn2001125000120121124S1T!sH%!vv&3!vv&3!td1!uU$!sP&f2O2O3!xE'1!v7$!uv&O2S1Ug01Q;S1VQ12f2Q!v$&Q15f0f!sG$WO1S1XO2O3Q1U!vi$Uf0Q!sV%3Q1If1!xG&O2S1YO3S1ZO3i261p!tB$6!ya,0!ya,U!sg0!|$%Q1Z!tv&4Q1J!sJ$!wn+!sY-4f0O3S1[Q1[O3!xC$!sH$:Q!uA$P[S1\!s:'5f1f7!{w$4S1]!u5-f0!t8&6!zd$UQ1]O!t4+]Q1]!z?$!t=$7Q!sv'!tv$4S1^O3g01[mS1_!sG$!s>%O6!u1%!w/%!uJ%!x0&6!x0$1123!sF$2!tE$!uH-2Q1JO3S1`Q1`!tG$XQ1F!wE%O6Q1IQ1WQ1XO2S1ag01l8f0Q1Xf2!{[+UQ1a!sa$!u|%Q1Z!ua'1!va-!{g$N!s4$O!s+$!zC$:!zC=S1b!zA7!z8$!s|,Q1If2!#3_%O2Q!sZ9f4!zB+6Q1Y!xJ4!tv0!v4&5f0O3!u$6;!u$?c!u$Ff0Q!sN9f5O2!yi3Q!yd18O2S1df0O4!w%M?!u#=!t|<Kf2Q1LQ1M!#7V4e!t-3=!t-7S1f!~]&9O2S1g!wD,!#9W%Q1Kf1!t2%Q1dO1S1h!t6,S1iO2f8!#9>11Q!s{'Q!sw+!#8x'M!#8x4!u;%!#8x19!s{&!sp4!#9#-N!w/%j!#8d+jQ1jO!#4n'2!#6T%!t>'OQ1PQ1Qf0Q!#6`$!s5%!tc+!#6t%k!t80OQ1SO!se+SQ1S!}2$M!#5Q$:!sY%lg01maS1m!s9&6!t=/Q1l!t>+S!}4&OQ1k!s+$3!wm+f0!xt$Q15f2f<O2S1nO2S1oQ1n!wz1!uq$!xG%!u5'2!u5+!y`%!xp$pf2!s_1f<!#@]$71b!uW$7!tS'!tV6@Q15f3f=O2S1qO2Q1q!tS:!sU&f3O2S1rf3!tA2=!|:'!yf+p!uS%s!yJ05Q1r!sR%!yE'!xS%sO2Q1of>!v1%!#=T+oQ1s!wN$!sM%n!xp,nQ1nO3en01127!tU'i282b!|[%8!vT+!}a%;O!v[,f0O6i291E!sP$9i2:2w!#Ba$:Q1eO1!s=%!z&-!|p1<!|p9t!#<y,!~T%!s8&f8O2!u;$hQ1m!#3<$O6Q1KQ1dQ1iO2g01oLf1f8Q1i!#7l$VQ12f8Q1^O3Q!#9M$8!#9M/7i2;1a!s1$;!#9R11!#9R4I!ux%!x$$uQ1=Q1uO!#EW$6!uw'<1w!st$<Q1BO1Q1;!z]%!~Z$v!#?;$Q1v!#4&0!sf,!vH'G!s+$!#7a-J!#5W3!#3?$1!#H'$!s+$2!s;'0Q11!#CH$D!soDf7f4!#6GP!s@%i2=1f!yK$2!sY%1012=!ur$1!s+$2i2>Cdeflate_fast_insertp?1!st$>f7!tF41!tF81!#C&&w!y/-!uP%!s8&!#Iy%!v]'4g0218S1x!#CF$!#JO,!s8$!#JS9i2?2IH!s2$?!u8%f0O!#?^$2o").
Qed.
#[export] Hint Rewrite gzsw_deflate_fast_insert : gzsw.
Lemma gzsw_fill_window_high : forall (s : deflate_state) (g : Z),
  fill_window_high (set_gzhead s g) = set_gzhead (fill_window_high s) g.
Proof. ltac2:(KReplay.run1z (kr_t_DeflateGzSw0 ()) [] "#$2<p%1p%2p%3p'2g0000S10g001VS11g0024S12Q11g021WS13f1O1!s5$07XS14g00?GS15g00XQS16f0g023;S17g002RS18f2f1O2S19O1S1:O2Q16Q13f2O1Q17f2O!sC$;O3i201zpB0120Q!t@$Q17!t;&Q14Q15!s_,f0O2Q1;O3!sU%g0082S1<!sJ,!s]$!sd$O2S1=O2!sh'=Q1=O3eQ17Q18f!so$S1>O1S1?g024`S1@!s<%O6Q13Q!sA%Ag026JS1B!sA,!t^+AQ1?O2!s|$!u+$5Q1;!s+$4Q10!s/$0f0g00b9S1Cg01c\S1DQ18f3f2O2S1EO1S1Fg0283S1GQ!s6%HO2S1I!uo$5!sm$!t[%8f4f3O2S1JO1S1Kf0O2g00GJS1L!uG$J!v8'!s^%1Q16g029VS1M!u_%NQ1Mf0n010!s#$2!x\%O!xL%;5S1PQ18f6f5O2S1Qg02<VS1R!sE$1>9S1SQ1QO1S1Tf2g00R]S1Uf0O1g00DlS1VO5O2Q10g02=oS1Wf0Q1Cf3f1O!u`$Xi211spB2121i224init!s4$2!s+%!ub-KQ1Cf0Q1MO2S1YO2Q1LQ1YQ1K!uS1Q!un&8f5f4O2S1ZO1S1[!vJ$!s1$\O2S1]!v2%]!uo3!sj$PQ1QQ!uY$Q1T!s_$!uW$^Q!uP%Q!uK+Q!uF&Q13f0O1!uK'_!uF%!u>1J!t7-10!tE11i234curr!sS$3S1`Q1E!sV1Q18!xf/f3!{3%3O1O2!tP$D!s9%G!s9%S1a!y@2f4!xw'LQ17!s4,1Q!xZ$Q1Pf6!uk'Sf6O1f2!uf6X!uQ7!t31Q!wc/!s8$!wg7f5O1Q13f5!t|%b!t[%b!wV9!th2Q13!s,%!tm4!w@6f4!sx1!w?1!w7'cf3!w61f2O2O3i241bpB0124!}y'!}|2!wB%!|u$S1dQ1G!s1$O2S1e!wG1\!||%f!uu$[!wB3Q18f7f6O2S1g!ub+Q1gO1S1h!wPV\!wL0\!|19!{<$iQ1^O2S1j!ta%j!{x;!te+h!{x$!th$k!wIIQ1Z!{c?!wJ%!|04!{X+!w''!ys%G!yh%S1l!{G35!{9%S1m!yy,!{J47!y`,7!{JZ5!{J45!{J:!zj,O2S1n!t[%n!{J:!th1Q13!s,%!{JH5!{JE!{n0100f3O2O3f!#<E'G!#3F$!#<E$1!w8$d!u#%l!#<A&!sQ'D!sQ3f0!w^+!sU0<!sE$aO2!sP'aQ1aO3eQ1Fg01e>!#;6$O6Q1Hg02?T!s6,!sU%I!sU$!tE'l!tA'!y$$!xj/^!#5/'i!|g78f7O2S1o!|g-oO1S1p!xmV^!xi0^!|g9!|'$qQ1kO2S1r!ta%r!|g;!te+p!|g$!th$s!|gKQ!|gG8!|N&!zw$G!zl1!{;'6!#8l/6!|H68!z^,8!|HZ6!|H46!|H:!{h,O2S1t!t[%t!|H:!th1Q13!s,%!|HH6!|HGO2!{:,1!zM'!~g&!#E^+f0f!uC$!vn+!u2$u!{u05Q1mO!#EO'mQ1m!{u$\Q1B!#@>$!#Dv+f!sC$!#Dn&u!s+$!#9p0LQ1q!#D_$v!wp/Q18f9f8O2S1w!{Y-wO1S1xf4!#@T;f5!#@O&y!vG5S1z!x9-kQ1Cf2!#Bj%{O2S1|!t]${!{Z$!x>5!{=&}Q1sO2S1~!x>%~!{y;!u,+x!{y$wO1S20!{yKg!{y1S21!xC1!#B$27O1f2!{`+!s4&S2!{c19!yy,9O1!vc8!vS723!t93Q!vM$24!vM'!{J&!vQ5!{1-O2S25!vQ$25!{i:!tn1Q13!s,%!{iH7!sx1S2!{z11f6!{f+4!zG'!zJ7}f3O2S27!zJ3:f9O2S2!}\,Q28O1S29f5!zJ=6!zJ&2:!xR7!vr+sQ1Cf3!zG%2;O2S2<Q1LQ2;!z$$!zG7wO1Q20O2S2=!vq%=!zD:!u#+29Q13!u&&>!zDKo!#7?>!#@i/!x['!v\%?!z50:!xE,:O1!vN7!v>B!#5a$!v8%@!v8'!yk&!z26!yR,O2S2A!v?%A!z2:!tk1Q13!s,%!z2H8!#6u>f7!#@%0!#8]%!#?V'Lf0f3O2Q2?!#?Q122!#6Z%1Q22Q22O3eQ1qQ1@!#H&$!#??+v!sC$!t-&!w:&!#??,!z{-;f:O2S2B!z{-BO1S2Cf6!ua/S2DO2S2E!{%/7!{%'F!wi78!w9,f4O!#3t0;!vx,;O1!t81O2S2G!xh$!s}6f8!#:I1!#9i$NO!#9i'NQ1NO3!x`$Mf!xT$H!~/-!y#&f0Q1M!#M$/!~v$IQ2I!w^%!#C_$M!w4+1MQ1M!w4$<Q1!#6M%4!s0$f2O3eS2Jn01124!sr'!t|$4i251E!s1$!tL+OQ1OO3!s1$!yS%8!v-%2DO2f:!yg&!wp'!sB$<!vJ,<O1f7Q1U!#[0$!vJ&Kf!{c$LO3i261d!v:$6Q12g00ndS2M!w'&Q2M!#5%&!s}/f0!sx3f;O2Q!su%71a!su$7!um$!s`$2G!yF%!w8'0Q2NQ2NO3eQ2Cg01A9S2O!yk%O6Q2Eg02A<S2Pf;f:Q2DO3!zb&0Q2E!s^$!u~&2L!up0!y{,9!#3=$QO2S2R!y#%!u8&=!v7,=O1f8Q1U!#_F$!#3B+!sW&f<!yL+6!t&$!wA+!t3&8!#;Y$SO2f<O2S2T!wM3Wf1Q2QO2f=!sp/!v3$2T!v%,TQ2T!y<$WQ18f0f<O2Q2SO2g02BbS2Uf0f<Q2SO3O6i282w2!sp$8Q2KO!}F'<!x=%V!}F-VO1S2W!wn40O6!yr%i292w1!sq$9!#5G%2H!{e$!{G1O1!sV':2w0!sV$:Q2?O1Q27!st,!y<'z!x]$3!#;c$e!#DC+!#4Y,!#DC$Q2!yH$@!#D6124!}K+24Q24!sk$kQ1B!#4Z/5Q1|!sC$!#D6%2@Q!#<j7Cf4!#;K%X!#:|%Y!~++!#;C+28O1Q2>O2S2Z!#8&$Z!#;C:!#5G&2CQ13!#5J%[!#8'HS2\Q1w!#;F0!#BS29O1Q2XO2Q1LQ2X!#9j,]!u,5!#9T,O2S2!#OS$2^!#:49!#6:0Q13!s,%!u/I_f9!s{1!#6O,4!wC'!wF95!wF&`!w#&a!wF7!ve$bQ2[O2S2cf!wo$dQ2c!#eV32e!wO'!{P'2W!wO$!{S$f!#?lI28!wL:!u+%2`!vu-g!w?6!v_,O2S2h!t~%iQ2h!t~5j!wE&!#750Q13!s,%!#>SG:!wB29!#>E0!#FR%!#>E+Q2`!xz%g!#>F2]!#>F+]Q2]O3eQ20Q1B!#M-$!#>F'2Y!sC$!#>F&g!t''!#V_,!x+/!wB$kQ2fO2S2l!tI%l!#L2:8f=!#6'$m!#4Y,mO1S2n!x7$!s1$o!#=p2p!x:<!#>o%Cf6!#<g%!w^&!w}6!w?,O2S2q!tw%q!|>:!#8u0Q13!s,%!te1r!wz=!#Rz9;O!#qZ1LQ2kf0O2!#S&&2q!#?e$s!#\L27!sb6f0!uG+!sf$!s\/!#6L$i!#6L+iQ2i!x`$bQ1@!#<Z+[Q1B!s4+!sQ&d!sQ$!#6Z&s!~:'!#A=,!xh%!ws$tQ2oO2S2uf2!vh3!wF1!vf,O2S2vf2O2Q2v!s\3S2w!#3`+!tI%!tL918f>f=O2S2xO1S2y!yU$!s1$zO2!#C+2!sb1f>!tY%>!tY%{!sT3!|m1=!|m3y!yQ%{!wi5!sQ2!wf%!t4$!sU0!}D%v!}D,vQ2v!wb$tQ1@!|0%O6Q2oQ1B!|>'|!}U,u!sT'!#Dm-1!#Dm&!y\$l!y\%}!#=711Q2eQ2j!#as+!#>5$s!z5$!wN3~!uA'!~V'PQ2x!}l-xO1S30Q2z!#4vBQ18Q2w!si%f>!|g,!wL,!shC!#Bi,!|^1!w7-0!to03!u'$!#A0-!#D-%!tN<!#GD,31!yo$32!xP00!#Dp12n!~u6S33!#D=$Q!#D:,3!#D+,2Q!#H'$=!#H'4!ti&!yL+!#C@1=O2!sp,!#H'-r!y8$3!#Ap&0Q34Q34!y8$nQ2O!yf+1PQ2mQ33O2Q2Pf=f<Q33O3!z#%!yv+0Q2p!sd$!uj&3!#J{0!#x'33O2O2S35!wu%!u@&?!w',?!w'%!s,$!#H82!s\'f>!#H8@!#}h%0f>O2S36O1S37f!tE$8O2f>O!#Ln3Wf!#kq$3f1!tq'f?O2S39!wO/!yY%0!yY0!sc+!#SS$!s^%Q!s^+0!w=,!u~22!sS$!to$:!wO,:Q3:O3eQ37Q1B!u7%O6Q1WQ36Q38O2Q2Uf0f>Q38O3O6!t1$8Q3!xc$!{30!|t&!#I>6!s[$9Q2~O!~-+}!~_$!#>u1!sW1:Q2gO1Q2a!#I932\!yk$_!#Cj$e!ug'w!uK+1wQ1wO3e!#4'%1!#4'/2<!sw5!y+$26!#J2%!s]01!#4b+1^f1!#Kf0;1w!tz$;Q1lO1Q1e!#K54`!wP$c!#z5$!tz+E!tz,EQ1E!tz;1!$+Y$9O1Q1:!tI/!sc%g02DLS3;Q1!}B$8Q3;!ye$0!t:$i2<1g!tm$<!s+$1o").
Qed.
#[export] Hint Rewrite gzsw_fill_window_high : gzsw.
Lemma gzsw_fill_window_insert : forall (fuel : nat) (s : deflate_state) (str : Z) (g : Z),
  fill_window_insert fuel (set_gzhead s g) str = set_gzhead (fill_window_insert fuel s str) g.
Proof. ltac2:(KReplay.run1z (kr_t_DeflateGzSw0 ()) [] "##k:p%1p%2p'2g01_2S10g01_QQ10g0000S11g001VS12Q12g007XS13Q11g02F0S14f3g002RS15f2f0O2S16f1O3Q15Q14f3f2f1O3f0O2O3i201gpB1120i213str!s3$1i221s!s1$2S17i234fuelpB0123Q11Q!tI'82S18!s7$6O2Q!tT$Q16Q16O3e!s5'4g01aZS19Q!tV/Q19!tW/e!t&$0!s+$1!s+$2Q10Q17!t</24S1:!s1$2GVS1;f2O!sC%3g00?GS1<g01kZS1=g00?gS1>f0g00DlS1?O!sR$=Q1>Q1;f3O1Q!s:%S1@O3i241z!tD$4Q18Q1<!sP,2!sP-A!uZ&<Q1AQ1A!uZ$;Q16O1S1Bg02I6S1C!w:%O6!sP'!so%B!sk+D!s`$Q1:!sD$@!s+$!vG%<Q11f0g019cS1EQ15f4f2O2S1Fg01;BS1GQ1FO1S1Hg01<aS1I!v&$1>9S1J!sA&Kg00b9S1L!xs$GJS1Mg01?YS1Ng0060S1Og0073S1PO1O2S1QO2S1RO3S1SO3S1T!sy%FIS1UQ15f5f3O2S1Vf0O2!yy$1IGS1W!tu$JfS1X!sV%L>S1Yf0O1g005RS1Zf5g01M\S1[f0O1O2Q!t{'GiS1\f0O1f1O3S1]O4!t#'O<S1^f0Q!sz$Q!sK&2g00:PS1_f6O1!sR&Q1Lf7Q1OQ!u:%!y#%J[S1`f1Q1MQ1;f1O1!sG,O2S1a!w$+g00XQS1bQ1Lg0283S1cf0O1Q1;!tx'NO2S1df0Q14f<f0f1O3n010!s#$20000pB2122!s+$1!s2-2S1e!s/%i251h!s1$5S1fQ1F!sf-100!{h$<!t`$!y}'4!y}+Q1Ef4Q1G!s9%I!v&$J!s3%RO3O3S1g!s:$Uf5!w[&Q!tE'!t@'hf4!t?1f2!~K%61b!{L$6!z7'!z:2Q1EQ1VQ1GQ1V!tL-!s4&Lf4Q!yF%iO3S1jO3S1k!tZ%Q15f6f4O!#3v%l!sz$W!x;,!y2$Q1Zf6Q!y$,!xj'Q!xe6Q1_f7!x`08!x`0Q!x@-Q!ws'=!wsQm!vT/Q1V!wk:!v5$f5Q1Gf5!wY/!s3$i!wY%n!wY&6!uv%o!td$!t-0f5!wY23O2O3f0!~g$2!xc&HQ1SO3!#5%$Q12f0Q1nO3!#4G&!sO%!y/&!sI&!ti$f0Q1jO3!sS1g00ndS1p!yT+p!sX-!uC0f0!u>&!sg$i271a!sl$7Q18!sW$gO!t<+gQ1gO3eQ1Kg01A9!#4P$O6Q1Hg01B^!s6,Tg01DB!uK'f2O4!#5i%2Q1T!sk$!uG'n!uC'!w0$!yd'7f5O2S1q!{J+!yd77!yd+S1r!ygE8!yg09!ygE>!ygQs!yg15Q1Ef6Q1Gf6!yN/!s3$Lf5!|Z$!w=%!yR$7!ua+!sn0f4O2!xE,2!vT$1!t'$of4O2S1t!s6$!v^'5!sq%!v1$u!vb%vO3i281d!sj$8Q!#=G%tO!#=G'tQ1t!xC$lg01RUf6f4f0O3!ww&1Q1l!sG$!tI'v!t?0!wa:8Q!#8I0!wO'3O3!wl=4Q1_f9!wl%S1w!wo&:!woE?!woQx!s/%!vL&8f2!t_&!s>&f6!w9+!vJ%:!|L$!tr$!|V'1Q1WQ15f1f7O2S1y!uw+Q1yO1S1z!u{'!s6$O2S1{!||'!uz,5Q1Wf1!vZ,1!vZ-1!vZ11!vZ%S1|!v;%}!tF%~!tv&7!y--!wU/Q15f0f6O2S20O1S2!|E+Q!s6%2O2S23!wi12O3S24O4S25O!v&$!x^0~!v8,!v5%Y!v52!uK/f0Q1{Q!u&%f7O2Q!u#22!y<&!s0$!se5!v2/!|+%!sp64!{8'5!zH7rQ24!sZ$!uz$!#E|+26Q26O3eQ22g01U]!vD%O6Q21g01WB!s6+1WQ20Q25O2g01Xef0f6Q25!|+%\!vd&7g01T:S28!s\,!y9'2!t_'21Q!w/+27f2!xr&26!|g,~Q!|g2!|/45Q1_f:!#4u/;!|+,S29!|/;@!|/IS2:!|%-Wf2!vl,2!wN%9Q1[f2!zZ12O1f4!~6,!sj'f8!|U5!wm%!uN/!z`%8O2S2;O1S2<!~d-S2=O!sm$!v70!sg$!y8+!|%%!v7/S2>f9O2S2?!zi3\!zi5!sp+f0!sk0f9O2Q!sh+7!yz-w!t{%@!ya,@Q2@!ya$<Q!xq$8!xq%^Q2;Q2=O2S2Ag01ZIf0f8Q2=!#6X,2A!sa$!v9&2?!xo3Lf<!xM/B!xM;A!xMCS2C!xG-^!xG,!x+%6Q1_f;!yn,!sT'f:!x128!z}$9!ur&2Q29Q29!#:a%!xM+`f2!#HV$Q15f2f<O2S2DO1S2E!uC/FO!sA$!xI3`f3!#I;%3O!#I;02Gf!vk$H!xE02Q!#Oo-!tQ,3Q1Mf0!sg/f=O2Q!sd+!#3=-!u#+!so%!sY-!u2$I!xY,IQ2I!xY$EQ1C!uR%O6Q1`Q2DQ2FO2S2Jg02L<f2f<Q2F!xY/J!sa$!xY'H!xY3!x>0C!#8t$!x>1S2K!x2-`f4!u&&4!u&1!t,$!sP&f>!}952!#LY%!vO'<Q1bQ1LQ1c!#:n$?O2S2LO1S2M!#6r$NO2!sI+!#75$;!#:<&NO2S2N!#Ey2c!t,6f0!s]1Q!s]/!#Sy$dO!sX+dQ1dO3e!tb&0f>O2S2OO1S2Pg02?T!s9%O6Q1;Q!s>%QQ1C!s<,!uM-2PQ2Q!u=+d!#T%'2N!#Lm55f2f@O2S2RQ14fDQ2Rf4O3S2S!wP1!wG$!ww%!v6'!yO$;!#5p&NO2f2!si$f2!sh%T!sh1f@!w_+6!tY'!t\63fAO2S2UQ14fEQ2Uf5!y'3!tY+f0f3!sM$f3f5O3S2V!t@2A!#K7&!xx$2R!{;,RQ2R!w4$!}x'2T!u|%W!zc05Q2V!sl%!#Dx/2WO2Q2SfCf2f4f@!{Y/SQ2WO3en01126!tW&!#9`$6!wd'M!x1$L!vU,0O6i291E!sM$9i2:2w4!t>$:Q2GO1Q1`!v7%!~i$X!#3n%2X!}n20O6!sg';2w!u#%;Q2BO1!s='<2w2!s=$<Q2>O1Q1^!{e%9O2S2Y!#:=+2Y!#9U1!t&/=2w!#]D$=Q1}O!#DB$!#D9'zQ!#Cz&Q1\Q1y!#F|+!si/>2w!#^5$>Q1uO1Q1UQ1qf1!sK1?1w!sJ$?Q1nO1Q1k!sC,!yK'f!xx$h!#UA$e!#53&F!xT+1FQ1F!wS,1!#Q=$!wS'!#W-%!vy%1O2S2ZO!#W8&!t:5!{a%DQ1EQ16Q1GQ1!#LP-!s4&Lf1!#V,$2[!#LT+Q2Z!#O8?3!#Uv2S2\!sS$!#O884!#>0&]!sK$Lf5!#9X-^Q!#;u7!#6n$2Q11!#cs$!#cn$!s+$3!sD-0Q11f2f!sb+AQ1Ef2Q1G!~J%!#O5&2O1Q!uX%S2_!u[%f3f0O2S2`!{k$!u6$!to%!t`9f:f6!#L-N!s+-5f2!#VU0i2@1f!xQ$3!sm%1112@!yR$!#e,%!s+$3i2ABfill_window_insertp?100012Af:!t_61!t_;S2a!tb/Q16!#YA9Q1AQ!vC%!v:&a!uB?!#g@%!z3'4g0218S2b!#;7$!#gr-!s:%!#gvAi2B2IH!s2$B!u{%f0O!#3a$3o").
Qed.
#[export] Hint Rewrite gzsw_fill_window_insert : gzsw.
Lemma gzsw_read_buf : forall (s : deflate_state) (dst : rb_dst) (size : Z) (g : Z),
  read_buf (set_gzhead s g) dst size = gzP g (read_buf s dst size).
Proof. ltac2:(KReplay.run1z_chk (kr_t_DeflateGzSw0 ()) [] "##xqp%1p%2p'2g0000S10g02MbS11g001VS12Q12Q!s4$7XS13g00W3S14g00UUS15g002RS16f4f1O2O1S17Q15f4O1O3f2Q12g0024S18Q14Q15f5O1!s0$3Q14f0Q15f6O1O3i201cpB0120g0082S19!sW,O2!sV%!sf+!s<%3eQ15Q16f5f2O2O1g00mAS1:!s6&6i213off!s|$1f0O1Q!tT+3!tT4!u#$!tO%Q!tJ+3!tJ1!s\$!s<%!tJ+3f0O2S1;O1S1<Q1:!s7%O6i221rn0112200021012100!sr'<!sn+!tb,4!tb'g01EiS1=Q10Q12O2S1>f0Q14g02O>S1?!uA%2g00?GS1@!s1%XQS1Af5!t\%Bf5f0n010!s#$2!xG%C!x7$@Q1>g00?gS1Df0g00DlS1EO2S1Fg01P[S1G!tF%Q16f8f5O2Q1EO4g02P`S1Hf2g00GJS1IQ1?f2O1!ud$2S1J!to$0[oS1K!t`$2RDS1Lf0O1g02ScS1Mf0O1f1O4S1Ng02UDS1OQ12O1Q!ua&4Q1>Q1!s5,O2S1Pf9Q!t`&4g02;5S1QQ16f;f8O2S1Rg02UdS1S!tA$1>9S1TQ1RO1f0f1O4O2f2O4!sg+Q16f:f7O2g00ZQS1Uf!u5$S1VO4i233dst!wx$3!wx0@!s`$Dg02W<S1Wf1!z$$60S1Xg0073S1YO1O2S1Zg02XZS1[f0g02Z;S1\g02[ZS1]!uq$2O2O2!sv+Q!sq%Q!sl$;gQ!sl$1S1^O2S1_Q!sl&]9S1`Q!sg/!xG3!xU3a!vH%^VS1b!xO$b9S1cQ!wE&5!tR%4g02`9S1d!sH$d;S1eQ1cg02a]S1f!sP$6O2!{d%!v^+2g00hZS1gf4!vU%hf7O4i242stpB2124!s+/S1ii251xi261sn2001125000121126124i275bytes!sV$7!s\%!uD01i283len!sA$8!s+-4g01Q;S1jQ12f2!#3]-!|''Q!{U-Q1F!u9+f8!{5$Q!zn$Q1NQ!zB;!z7/Q1Qf;Q!y{$Q1Tf;!yu:f:Q1VO4!yY6i!uv7!um=!uf5O3!#4K+4!tn$3!t[$?!yY%!s,$O3f4!s;$9!sA&!x-$!#5T-!s?'0O1O2!#4J8!sF'!sM'!s9%!t>%@Q1Af6f!{R$kQ1kO3f6!t?'!sB$7!z`%!tA2@Q1B!t=;@Q1BQ1BO3Q1k!s4$@!tT'@Q12f0f8f3!{G3lQ1lO3f0!u}+f8f8O3f8!us+f9!un5f7!ui<f7f7O3e!sv,3f3!sv14!sv62!sv=2f2O3ei291b!sI$9!u3'!x;$9i2:1E!s1$:!ud'CQ1C!w23Df1Q!#7@$mQ1m!t_/!sC$2!sC$!w47F!w4>FQ1FO3Q1m!w4->!|5%f0Q!#8J-<f9!#8J%S1nQ1Hf7Q1If5f3!#8>$o!zG$K!sS$L!tL%!#3h$4O4S1p!|f>=!|f/Q16f?f<O2S1q!|p+Q1q!#7h=>f;O2S1r!|{;a!sN$bf0Q!#5M+8!#5M%Q1df0Q1e!sA$!#5>$9!#5>4Q1hf:O4!#5&6s!~$QQ!#4Q$9!w$4f<!vy&tQ!vi&!vQLf?!#49+?!#49:>!v<;!u7RO3!|y/>Q1n!uI,t!sC$:!tY$8!sC$!yU-=f:O2S1u!u]&v!sF$3!sL1r!sC$f0O3i2;1p!{0$;!{+$>Q1v!#BX%>Q1vQ1v!}W$!tH$:!vc,=!sg$O3g01[mS1w!sE$!s<'6!#D#1!tH/R!te&x!te-nf0!#6c%!tR+x!tR,xQ1x!tR,8!tR,;!tR&S1yQ!tP%8!s:'6!}=-112101!st-y!#3y,4!xs$o!vl+!#EV$Hf8Q1If6f4O!#6V6!sH$6Q1If4!#6v$S1z!~X;4Q1zQ1zO3!#95,!z+'!}z'1!}z%1O1f5O4S1{Q1{O3f<!t`'!sV3!s3$Mf2O1f6O!#5x4!sU'p!tb;!sG+Q1pO!s6-!tl%P!{a&0!#342Af>O2S1|!#34,|O1S1}f0f2O4S1~O2S20f4O4S21!#3@/@f=O2S22Q1Uf3f1O2S23O4S2!|67jQ14f=!tS7fA!}6,A!}6$2O4O2S25!tB%6!}<,@Q!t/%7!t/4!|I$>!|I'P!tu/Q25f>O2!ss%!sC%3!sI1!u~$Bf?O2S29!u~,29O1f1f3!~l$5!|g%!{6'8!sb$6!u5&~O2f>O2!s:$!t&0f0f5!#6m0Q1QfB!ug,B!t1-?!t5%S2:O3i2<1d!t;$<Q18g00ndS2;!vA&Q2;!u:4!t#/f0!sz3Q!sz%=1a!sz$=!yh$PQ28!}G&PQ28Q28!|Q$}g01A9!y-%O6Q20g02A<fAf>Q1~O3O6!x;&>Q26O3!}Z$!s3$!wu$!#3+3!tr/qQ1Uf2f0O2S2<O4S2=!wT,24!#351PQ2=!tl,=Q2=!#35&4f<!w#,?Q!sq%>!tY+<!s:&!#35'1!#350!{p'>!xp022!xg-2!#8U,3O4Q2=!{8;<!ss7f@!xO,@!sq3>!zz8!vJ'!|50?Q26Q!{S6S2?O3!vY'>!#:~-f!#Mv'ZQ1[f0Q1\!#L[&4!#MD-!#L~$Q!#Ly+4!#LyD!s_$!#>E0;!#>E<<!#>E8=!#>E72@!#<46!#8j%>!#=W5@!w50!|^20!}i,!y>,AQ1U!#8#%!#4M5!tO9!#JD';Q2?!w6$!tW+!w?3!x$&?f0O3!wI<5!wI@5!wIX<!wI==!wI9>!wI9A!wI>?!yz2!sS9!#@j&!sN%!#7,2f1fBO2S2Bf0O4!z{S9!vX@9!vXX@!vX=A!vX9B!vX7!vU>C!u$'DQ1W!#=v$X!#W>$2Q1[f1!uW&1O1f7O2O2S2!sX6^!sS+`!sS2Df1!#Wa?2E!ul6>!sb%F!uo9?!uo%S2G!ur1g!#^H$f@!ux7!|5-!#F63Q1gf1Q1dQ1b!xK<6!xK@6!xKES2H!uX%Q2H!{y'S2I!uQ+Q2I!#4@+O2S2JfBO2f<O4S2K!#F0,!wA,Q16f2fCO2O1S2L!w}-!wh/2L!wd%!wOCQ14Q!w7%!vu4!#eD$FO2!v|7S2M!s/%!#?_12!#^%'2!u02f0!ty9f0!txN!tC&!x432!x4&2E!w2'E!#3j%2S2N!w2-N!#4%+O!vb$f=O4S2OO3i2>1z!u?$>!#Lp+!zd%!tD+2OO3fD!tE$9!yb63!yb1!|5$3!|g32!ys&2!#Q`+!sU3^!sP+`!sP0f2!z#AP!us'P!|Z,Q!us-Q!s=&!us%DO2f>!#IB5>Q2K!#I='!#@,1>Q2H!}n6=!#4\<>!#4\6!yq$4fE!yq&?!}o7Q2KO3eQ1WQ2BO1g02c?!#7L$!#Cj%2fB!sx,2Jf<O4!#BD%2fB!s7'!#D=&!sQ+4f1f0!sP+4fB!s6&!#DH$9!#EW$!#gP$!#6:%;01!#6:$<12!#Zr$;!#A8+1Q!#Jn5f0O6!sO$:i2?2w!|+%?Q1{O1!s='@2w!w=%@Q1o!s='!|>'z!vK$!#Yd53O4S2R!#V9=<!#Dd/1r!#MM,r!#Y[;u!#YRN7!xX=8!#:689!#=h8S!#WAB!#T'+!v-$!unMf>!#BP+>!#Y%:=!uk:!tfEO3O3e!s_$9010201!#fA%9!xJ'A2w1!xJ$A!~8$2Q1kf6!#512!xy,B2w0!sU$B!#fY&!sA+C1w!s@$C!#tb&1Q17!yt,!yF%g02dbS2TQ1;f2f1O3!vW&0Q2Tf3!s9%!u&$i2D1g!sv$Di2E4size!s4$E!s+$!zd%6o").
Qed.
#[export] Hint Rewrite gzsw_read_buf : gzsw.
Lemma gzsw_slide_hash : forall (s : deflate_state) (g : Z),
  slide_hash (set_gzhead s g) = set_gzhead (slide_hash s) g.
Proof. intros; cbv beta iota delta [slide_hash]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_slide_hash : gzsw.
(*              speed edition (          ): fill_window_body (DeflateLz.v l.141-166, 4.8 s by gzsolve3) in stages, by
   hand. Each stage is a stretch of the model text; the split lemma is cbv delta + reflexivity. *)
#[local] Hint Rewrite gzsw_ds_strstart gzsw_ds_insert gzsw_ds_window gzsw_set_ins_h gzsw_update_hash gzsw_ds_ins_h
  gzsw_fill_window_insert : gz0.
(* l.151 *)
Local Definition gzsw0_fwAi (s : deflate_state) : deflate_state :=
  if Z.ltb (ds_strstart s) (ds_insert s) then set_insert s (ds_strstart s) else s.
(* l.147-152: the slide *)
Local Definition gzsw0_fwA (s : deflate_state) (wsize more : Z) : deflate_state :=
      let s := set_window s (arr_blit (ds_window s) 0 (ds_window s) wsize (wrap32 (wsize - more))) in
      let s := set_match_start s (wrap32 (ds_match_start s - wsize)) in
      let s := set_strstart s (ds_strstart s - wsize) in
      let s := set_block_start s (ds_block_start s - wsize) in
      slide_hash (gzsw0_fwAi s).
(* l.161-164: the hash insert *)
Local Definition gzsw0_fwI (s : deflate_state) : deflate_state :=
        let str := ds_strstart s - ds_insert s in
        let s := set_ins_h s (arr_get (ds_window s) str) in
        let s := set_ins_h s (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + 1))) in
        fill_window_insert (Z.to_nat (ds_insert s)) s str.
(* l.159-166 *)
Local Definition gzsw0_fwC (s : deflate_state) : deflate_state * bool :=
  (if Z.leb MIN_MATCH (ds_lookahead s + ds_insert s) then gzsw0_fwI s else s, false).
(* l.155-166: the read *)
Local Definition gzsw0_fwB (s : deflate_state) (more : Z) : deflate_state * bool :=
  if Z.eqb (cs_avail_in (ds_strm s)) 0 then (s, true)
  else
    let '(s, n) := read_buf s (RB_window (ds_strstart s + ds_lookahead s)) more in
    gzsw0_fwC (set_lookahead s (ds_lookahead s + n)).

Lemma gzsw0_fw_split : forall s wsize,
  fill_window_body s wsize
  = let more := wrap32 (ds_window_size s - ds_lookahead s - ds_strstart s) in
    let '(s, more) :=
      if Z.leb (wsize + (ds_w_size s - MIN_LOOKAHEAD)) (ds_strstart s) then (gzsw0_fwA s wsize more, wrap32 (more + wsize))
      else (s, more) in
    gzsw0_fwB s more.
Proof.
  intros. cbv beta delta [fill_window_body gzsw0_fwAi gzsw0_fwA gzsw0_fwI gzsw0_fwC gzsw0_fwB]. reflexivity.
Qed.

Lemma gzsw0_fwAi_gz : forall s g, gzsw0_fwAi (set_gzhead s g) = set_gzhead (gzsw0_fwAi s) g.
Proof.
  intros. cbv beta delta [gzsw0_fwAi]. rewrite gzsw_ds_strstart, gzsw_ds_insert.
  destruct (Z.ltb (ds_strstart s) (ds_insert s)); [apply gzsw_set_insert|reflexivity].
Qed.
Lemma gzsw0_fwA_gz : forall s wsize more g, gzsw0_fwA (set_gzhead s g) wsize more = set_gzhead (gzsw0_fwA s wsize more) g.
Proof.
  intros. cbv beta delta [gzsw0_fwA]. cbv zeta.
  rewrite gzsw_ds_window, gzsw_set_window, gzsw_ds_match_start, gzsw_set_match_start, gzsw_ds_strstart, gzsw_set_strstart,
    gzsw_ds_block_start, gzsw_set_block_start, gzsw0_fwAi_gz.
  apply gzsw_slide_hash.
Qed.
Lemma gzsw0_fwI_gz : forall s g, gzsw0_fwI (set_gzhead s g) = set_gzhead (gzsw0_fwI s) g.
Proof. intros. cbv beta delta [gzsw0_fwI]. cbv zeta. autorewrite with gz0. reflexivity. Qed.
Lemma gzsw0_fwC_gz : forall s g, gzsw0_fwC (set_gzhead s g) = gzP g (gzsw0_fwC s).
Proof.
  intros. cbv beta delta [gzsw0_fwC]. rewrite gzsw_ds_lookahead, gzsw_ds_insert.
  destruct (Z.leb MIN_MATCH (ds_lookahead s + ds_insert s)); [rewrite gzsw0_fwI_gz|]; rewrite gzsw_gzP_pair; reflexivity.
Qed.
Lemma gzsw0_fwB_gz : forall s more g, gzsw0_fwB (set_gzhead s g) more = gzP g (gzsw0_fwB s more).
Proof.
  intros. cbv beta delta [gzsw0_fwB]. rewrite gzsw_ds_strm.
  destruct (Z.eqb (cs_avail_in (ds_strm s)) 0); [rewrite gzsw_gzP_pair; reflexivity|].
  rewrite gzsw_ds_strstart, gzsw_ds_lookahead, gzsw_read_buf.
  destruct (read_buf s (RB_window (ds_strstart s + ds_lookahead s)) more) as [s1 n].
  cbv beta iota delta [gzP]; cbn [fst snd]. rewrite gzsw_ds_lookahead, gzsw_set_lookahead. apply gzsw0_fwC_gz.
Qed.

Lemma gzsw_fill_window_body : forall (s : deflate_state) (wsize : Z) (g : Z),
  fill_window_body (set_gzhead s g) wsize = gzP g (fill_window_body s wsize).
Proof.
  intros. rewrite !gzsw0_fw_split. cbv zeta.
  rewrite gzsw_ds_window_size, gzsw_ds_lookahead, gzsw_ds_strstart, gzsw_ds_w_size.
  destruct (Z.leb (wsize + (ds_w_size s - MIN_LOOKAHEAD)) (ds_strstart s)); cbv beta iota;
    [rewrite gzsw0_fwA_gz|]; apply gzsw0_fwB_gz.
Qed.
#[export] Hint Rewrite gzsw_fill_window_body : gzsw.
Lemma gzsw_fill_window_loop : forall (fuel : nat) (s : deflate_state) (wsize : Z) (g : Z),
  fill_window_loop fuel (set_gzhead s g) wsize = set_gzhead (fill_window_loop fuel s wsize) g.
Proof. ltac2:(KReplay.run1z (kr_t_DeflateGzSw0 ()) [] "##K5p%1p'2g01_2S10g01_QQ10g0000S11g001VS12Q12g007XS13Q11g02f>S14f3g002RS15f2f0O2S16f1O3Q15Q14f3f2f1O3f0O2O3i201gpB1120i215wsize!s5$1i221s!s1$2S17i234fuelpB0123Q11Q!tK'82S18!s7$6O2Q!tV$Q16Q16O3e!s5'4g01aZS19Q!tX/Q19!tY/e!t&$0!s+$1!s+$2Q10Q17!t</24S1:g01EiS1;!ui$0?GS1<O2S1=g01Q;S1>Q1<f0g02gbS1?!t1$2S1@O3S1AQ1=!tc$=f0Q!sO%1Q1?f3f2O2S1BO3S1CO3i241p!tQ$4Q1@!sZ$;!tT$<!sc%!sa&2f0O3S1DQ1DO3f0!sH':Q!tY$P[S1E!s:'5f1f5O2S1Ff0O4S1G!tW-f0O3!t;'!t/+!s`-2f6O2!s]%HQ1H!t9%8!sL1Fg02iFS1IO4O2!sD9fS1JO4O2i251bn0112500020000!tC'GQ1G!w}$!uU$5!sh+f1!tM%KO3g01[mS1L!sG$!s>%O6!u4$5i261d!s1$6!s?$2n2001124000121126125pB2!u_$!t?%AQ1A!t?$?!y0%2S1Mg02jFf2!si$3O6!sQ'M!sQ$!v|%Q1C!v^'1!wa-1f0!s-'f!s8&g02l2S1Ng00XQS1Og0283S1Pf1O!sB$PS1QO2g01kZS1Rg00?gS1Sg02O>S1Tg00UUS1Uf1O!sV$0DlS1VO2O!tx$WQ14f8!xG$3f1n010!s#$!vp$i273brk!w,$7!s;'S1Xi281x!v6&8!v6$0122127!{y$!u@,Q1?f4f3O2Q1X!sU7f2O2!yL,B!za4!v50!x>&3f0O3!v?3Q!u=%9f1f6!u=5!u63Y!u1Ff0Q!sN9f3O2!|63!{O01f6O2S1Zf0O4!xNJ!u5&=f1f:!u5C!u2<!sy$1f2!sy'NQ1OQ1Pf2O1Q1QO2Q1RQ1SQ1TQ1Uf2O1O1Q!xt%S1[O2S1\Q14f;f2f8O3f2!tQ1S1]!tT1f7O2S1^!x',:g00W3S1_Q!z#%Q1_!up'!tg%!~b%!s]$`!tq2Q1`!tr3f0!tm+O2!tg$Q1`f8O3S1aQ1`!v??Q1^O3i291c!tj$9!wi$2Q!|<%!s0$!te1!t\0f0!tV&[O2Q!t9K:1z!t9$:!zv'<!#5e$S1b!#5;%<Q1I!#5$%<Q1JO2!#4h2b!sa'!y:-5f3f8O2S1c!xA33!xA73!xA-O2S1dQ14f<Q1cf9O3Q1c!u?A!yW'0f!|k&Q!sg&f3f9O3f3!se?f8!{z$1Q!#<2%`!#<2+`Q1`O3e!uq'\!s@&<Q1\Q1\O3!t5$<!ut64f>Q15f5f:O2S1ef;O3Q1e!tT1!u,-!sW$f5f;O3S1ff5!sO1f:!}k':!t3$5!|}%4!|}$9O2S1g!s>$3!wA'Q1f!sZ%!#8X$!uO'g!zK%=Q15f4!s_%hf:O3S1if<f4f:f9!#8<'1Q1iQ1g!us'1Q1h!v5,hQ1hO3e!xu-100pB2125i2;1E!s1$;!v2/!vO$!zO5!tz$]f7O2!su,1!sA$1!sj5f0Q1Z!su'WQ14f:Q1Zf7O3Q1Z!y6K!#4b0:f1f7!#4bBf6!tm$!~I$ZO1g02?T!#5~$O6Q1U!s;&0mA!s;,>Q1<f6Q1KO3Q!#=>$6!#=>2<1a!s1$<!#=>11!#=>4?!|\%1O2f2O2f0O6!v;1!#9\-M!u`8!#8>$2Q11!#E/$!#E&$!s+$3!sD-0Q11f2f!sy2@!sy6f6f2f1f3!#8>Vi2=1f!sM$3!sM%1012=!#EJ-!s+$3i2>@fill_window_loopp?1!sq$>!vo$!tM31!tM21S1j!tP01!#>#9@Q!sO9!#G<%!w/'4g0218S1kf4O1!#Gn1!s:$!#GrAi2?2IH!s2$?!uZ%f0O4!s0%o").
Qed.
#[export] Hint Rewrite gzsw_fill_window_loop : gzsw.
Lemma gzsw_fill_window : forall (s : deflate_state) (g : Z),
  fill_window (set_gzhead s g) = set_gzhead (fill_window s) g.
Proof.
  intros. cbv beta delta [fill_window]. cbv zeta.
  rewrite gzsw_ds_w_size, gzsw_fill_window_loop, gzsw_fill_window_high. reflexivity.
Qed.
#[export] Hint Rewrite gzsw_fill_window : gzsw.
Lemma gzsw_bi_windup : forall (s : deflate_state) (g : Z),
  bi_windup (set_gzhead s g) = set_gzhead (bi_windup s) g.
Proof. ltac2:(KReplay.run1z (kr_t_DeflateGzSw0 ()) [] "##DEp%1p'2g0000S10g001VS11g0024S12Q!s1$=eS13f1O1!s5%7XS14g00?GS15g00XQS16g0060g00;gS17Q!s%$g0073O1!s$%S18f0O2Q16Q18Q13f2O1O2S19O3i201zpB0120g0082S1:Q15!sP,1!sP%;O2Q14!s@$;Q1;O3eQ13g002RS1<f1f0O2S1=O1S1>g00@DS1?!s<%O6!s^'!sx%>O2S1@!si$Q12!s?$9!s+$4Q10!s/$0f0g00<LS1AQ1<f3f2O2S1Bg00AkS1CQ1BO1S1DO2S1E!sW%Q!ux$DlS1FQ13!sG&GO2S1Hg0043S1IQ1BQ1DO2Q1Bn010!s#$2!w>%J!s71Q1<!s|+!uz&3O1O2Q1Af3Q1C!s4%S1K!sL-F!sL+S1LQ1I!sO-f3!t>3M!s73Nf2O2O3i211b!wP$1!v2'!v52Q!v0%4f3O2S1OQ1CQ1OO1S1PO2!t\2!s?$O2S1QQ1IQ1OQ!sJ%O!tJ1!up:!t8$f4Q1Cf4!sl%R!uc3!s>&SQ1I!sO-f4!t-?f3O2O3f0!xf$!t<%!vq$DO2f2O!s:%4!tM&<Q1R!u]%TO3i221d!v8$2!sb$1!v|&!s0$4!sr,4f0O2f3O2Q1TO3!{;%Q1:!sG'K!y`%U!{1&0Q1UQ1U!{1$Dg00GgS1V!z,%O6Q1Eg00IL!tn$f2O3!{-&0Q1E!s['!tX%3!tX/!{M%F!|{%S!tR05Q1L!|S,LQ1L!sk$GQ1?!tC,!sC%H!sC$!|,'S!xv6IQ1<f5f4O2S1W!xv$WO1S1XO2S1YQ1W!{9?!x-$5!{9%If5Q1C!s4%S1Zf5!wx24O2!u;&1!tW'!tZ96f5O2S1[!tZ$[!t'%[!yu>If6Q1Cf6!tG%\f6!tG25!yA4!ty$XO2f4!yA5\!tL%]!tz&!y<-5!y<3If6!y<$5O2Q!sW+!y</Z!vt%^!y<,^Q1^!wr$XQ1V!w<%O6Q1Yg008L!td$f4!y7/Y!sV'!sz%W!sp,WQ1WO3en01121!ub$100pB2!v}$Qf0O6i231E!s8$3!s['J!te$M!#3'$!sb'1!sb$1!sb'!#4X%Q1<f2f!vq$_O1S1`O2S1af0O6!sy1!xz%@Q1AQ1=!wy$=O1S1b!#3M2>!y:$!sJ$!sB$=!#3EGQ1;Q1Af!wF$1!xy%!z;1!s;&I!sI-f1!#3@?0O2!{w&!t5/9Q1Af2Q1C!#:n$!t53!s;&I!sI-f2!t5?S1cf1!yt20g00CKS1df0Q1FO2S1e!s;%EJS1f!s;+gi241s!w+$4S1h!s/%!ty$N!su$!s8&!x3%!zc'!{E/e!#4K$i!tK0<Q1df1!t1&j!#5f$k!sf,!yv%i!yv,iQ1i!z8$dQ1<f0!#6T$!sc$lg00K1f0f!s7$!zk-l!sY$!tW'k!ur1Q1g!u@-d!sc%2!s?/!#3$,!uG2g!|V%m!uG3f!uG&!~A%!uA1m!uA,mQ1m!uA$f!uA%4!uA&g00LWf0f4!u>&i252w0!sm$5Q1jO1!us&1!#8V$FO2!{e,i261w!sQ$6Q1cO1!yG'a!{o$_!{o$!|F$n!yc3`!{o&_Q!sB%_!zlB!|~0g02n4S1o!|t$!uz$of1O!#AT$3ei271g!tc$7!s+$4o").
Qed.
#[export] Hint Rewrite gzsw_bi_windup : gzsw.
Lemma gzsw_tree_dl : forall (s : deflate_state) (t : tree_id) (g : Z),
  tree_dl (set_gzhead s g) t = (tree_dl s t).
Proof. intros; cbv beta iota delta [tree_dl]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_tree_dl : gzsw.
Lemma gzsw_Len : forall (s : deflate_state) (t : tree_id) (n : Z) (g : Z),
  Len (set_gzhead s g) t n = (Len s t n).
Proof. intros; cbv beta iota delta [Len]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_Len : gzsw.
Lemma gzsw_build_bl_tree_loop : forall (fuel : nat) (s : deflate_state) (max_blindex : Z) (g : Z),
  build_bl_tree_loop fuel (set_gzhead s g) max_blindex = (build_bl_tree_loop fuel s max_blindex).
Proof. intros fuel; induction fuel as [|fuel IH]; intros s max_blindex g; cbv beta iota delta [build_bl_tree_loop]; fold build_bl_tree_loop; gzsolve3_ih g IH. Qed.
#[export] Hint Rewrite gzsw_build_bl_tree_loop : gzsw.
Lemma gzsw_tree_fc : forall (s : deflate_state) (t : tree_id) (g : Z),
  tree_fc (set_gzhead s g) t = (tree_fc s t).
Proof. intros; cbv beta iota delta [tree_fc]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_tree_fc : gzsw.
Lemma gzsw_Freq : forall (s : deflate_state) (t : tree_id) (n : Z) (g : Z),
  Freq (set_gzhead s g) t n = (Freq s t n).
Proof. intros; cbv beta iota delta [Freq]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_Freq : gzsw.
Lemma gzsw_depth_set : forall (s : deflate_state) (i : Z) (v : Z) (g : Z),
  depth_set (set_gzhead s g) i v = set_gzhead (depth_set s i v) g.
Proof. intros; cbv beta iota delta [depth_set]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_depth_set : gzsw.
Lemma gzsw_heap_set : forall (s : deflate_state) (i : Z) (v : Z) (g : Z),
  heap_set (set_gzhead s g) i v = set_gzhead (heap_set s i v) g.
Proof. intros; cbv beta iota delta [heap_set]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_heap_set : gzsw.
Lemma gzsw_max_code : forall (s : deflate_state) (t : tree_id) (g : Z),
  max_code (set_gzhead s g) t = (max_code s t).
Proof. intros; cbv beta iota delta [max_code]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_max_code : gzsw.
Lemma gzsw_set_tree_dl : forall (s : deflate_state) (t : tree_id) (a : arr) (g : Z),
  set_tree_dl (set_gzhead s g) t a = set_gzhead (set_tree_dl s t a) g.
Proof. intros; cbv beta iota delta [set_tree_dl]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_set_tree_dl : gzsw.
Lemma gzsw_set_Dad : forall (s : deflate_state) (t : tree_id) (n : Z) (v : Z) (g : Z),
  set_Dad (set_gzhead s g) t n v = set_gzhead (set_Dad s t n v) g.
Proof. intros; cbv beta iota delta [set_Dad]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_set_Dad : gzsw.
(* MANUAL post (zd/gzsw/gen/manual.v): set_Dad *)
(** the alias set_Len := set_Dad *)
Lemma gzsw_set_Len : forall (s : deflate_state) (t : tree_id) (n v : Z) (g : Z),
  set_Len (set_gzhead s g) t n v = set_gzhead (set_Len s t n v) g.
Proof. intros. unfold set_Len. apply gzsw_set_Dad. Qed.
#[export] Hint Rewrite gzsw_set_Len : gzsw.

Lemma gzsw_build_tree_loop1 : forall (fuel : nat) (s : deflate_state) (t : tree_id) (elems : Z) (n : Z) (max_code : Z) (g : Z),
  build_tree_loop1 fuel (set_gzhead s g) t elems n max_code = gzP g (build_tree_loop1 fuel s t elems n max_code).
Proof. ltac2:(KReplay.run1z (kr_t_DeflateGzSw0 ()) [] "##dKp%1p%2p'2g01_2S10g01_QQ10g0000S11g02oMS12g001VS13Q!s%'g007XS14g01EiS15Q11Q13O2S16g030mS17f6g002RS18f5f0O2S19f4f3f2f1O6g01Q;S1:Q13f0Q17f6f5!sD,O3O3i201gpB1120i218max_code!s8$1i221n!s1$2i235elems!s5$3i241t!s1$4i251!s<%5S1;i264fuelpB0126!t~$2Q!uH124S1<Q16g01P[S1=!uK%Q19f1O4S1>Q16Q14!s+$!sB+8f6f1O2f2O4f0O3i271p!t1$7g0082S1?!sV$>O2!sa'>Q1>O3eQ!us+!sr&f5!t5%@O3S1Ag01[mS1B!sJ$!sA%O6!si-A!si$!s5%7g01aZS1CQ!w%/!t/,7Q1C!v}3e!ts$0!s+$1!s+$2!s+$3!s+$4!s+$5Q10Q1;!vJ5Q1?g00?GS1Dg00XQS1Ef2f!xm$F!u_&DQ1FQ1FO3Q1Ef3f4O2!s:$D!u&'DQ16f0!s-%g01kZS1Gg00?gS1Hg032MS1IQ18f8!s}%Jf7f5O3g00DlS1KO2O1S1Lg033hS1MQ1Jg00b9S1Ng035KS1OQ1JO1g0060S1Pg0073S1QO1O2O2Q11g036mS1Rf0Q1Of0O1f6O3!s>%8ES1Sf0f7Q1K!s:$Q17f=f0f:f9Q1Nf8Q1PQ!sq%S1Tf8O6pB2125!s+%S1U!s/%g039^S1VQ!u1%Q1KO4!ss&;f0f8f7Q1Nf6!ss,f5O6S1W!sd%n010!s#$2000!y9,Q1Jf4O4S1X!sG-100!xY&3!vu1Q1GQ1HQ1If8!v\%Q!vW'YQ1Mf8Q1NQ1Of8O1!tT,!v<$Q!u;'Q1V!sb%!u5,!toAf8f4O4!tk1O3O!zD$<!u7$If7f6f4O3S1Z!s7$!yB%GQ1Hf0!to&Q1YO3i281z!zE$8Q1?!sK+Q1Z!u=+[!z&,[Q1[!{x$!yK$7f2O2S1\!t8']g03;<!tH%f2!|X+!sy+]!sy+^!sn$!t{$DQ1Y!zo6MQ18f9f4O2S1_!va%Q1_O1S1`!y0/aO2S1b!v4$!y|-7!yh&Sf0f8!yw/>f0f;f:Q1Nf9!sm/cf9!yw3d!s/'eQ1VQ1_f8f6!wf$S1f!st&<f0f9!xO$f7!st/gf6O6S1h!sh'i!x53!y]$4!yU39f8!|-%!wd&M!{p$Q1Of9!yR1S1j!tP$!tq+kQ1V!se%!tp&l!sF$!tO+m!tO1!#8F$91b!xf$9!wG'!wJ9:f5O2S1n!wJ'n!tZ3o!wD38O3S1p!wG+9!wG/?f0f<f;Q1Nf:!}K-:!wD3q!|$+Q1nf9!#3,$4S1r!#302Tf7O6S1s!|>9!w/$5!uH-!xj$Q1Of:!u=3t!t$$!tF,f:!tE-u!sC$!t38!}--1Q18!w}&aO2!#73$1!vs$1f0!sB$t!vk%vO3i2:1d!wF$:!}j'!xV&!}c%!sr'!zj$0!ty/f5O2Q1vO3!}l-!sT%j!|=%w!}f&1Q1wQ1w!}f$`g03<\S1x!|b%O6Q1bg03>Cf9f4Q1aO3!}c&1Q1b!s[$!uH'v!u:'!v_$!xX19!|v-:!xU$S1y!wh&@f0f=f<Q1Nf;!xX-;!xX3z!w8'!wr$6Q1M!y5$Q1Of;!#615!sU&O3!uv&:!s<$!wC+!tk%Q18f0f6O2S1{O1S1|f8O3f6!wV5Rf1Q1Of1!uB%S1}f7O2S1~!t',!wa'0!wa3Rf1f0f9O3f7O2Q!sY+!wV/p!tQ$20!wV+20Q20!wV$|Q1x!tq%O6Q1RQ1{Q!tt%S21g03?kf0!s7$f6!#6E'1Q21!se$!ue'~!w`3Sf0f;!||/Af0f>f=Q1Nf<!#4O,22f<O6S23!wJ&24!wJ0!uS$2Q1Of2O1f:!st%!sJ'!w?;yf8O2S25!w$3Sf1!tb&S26f9O2S27!sh,!vI$25!v?,5Q25!v?$S!x2%8O2!yp'28g03AO!z%&f8!v7/8!s]$!t]&27!v737fBf0f?f>Q1Nf=!v$/9f=O6S2:!uw0:Q1Sf2f<!vi+!sF'!us5!#D,&:Q23O3!#F8'f!#4&&;!tK%1!tK$!t<%!sk+7Q2!sX%!#IM%!#6}&!s_$<f0O3S2;Q2;!#3f$!sH%<!#G=21f?O2f0O4S2<!tM-f0!t3'S2=!w-$6Q2<!#GD'2<Q2<!#GD+?!#?@+1!sr%>O3Q!#G<$?!s9%O6!{E%!uu%!s:$2n200112700012112:!sF$2127!z;$!x0%:O2!zB$!z3%!~u$!s5'f:O6O6i2;2w!#GB$;Q26O1!xk&1f9O2!yR&f0O6i2<1E!t,$<i2=2w!#G{$=Q1}O1!|Q$8f1!}u$2?Q1OQ2?!~3%f0!#3x%<i2>1w!s[$>Q1tO1Q1o!sC,!wC'e!#=4+kO3!vA$!{J+lf4O2S2@!{J3uf5O2S2A!{>3@!{>,@Q2@!ss$fg03C4!#=C'f4O5!#6x+f!sL$!{,'A!{,5!#@N'cf8O6S2B!#6;2Vf;f:!#A&$!tG%B!zxC6Q1s!zx7!x2$>f1!t>-!zx-1s!zx<8!zx%CQ2C!zxB;!zx'DQ!zc,D!zc,DQ2D!zc,;Q!zT-;!zT[=Q1{!#>x,f<!#?/,f6O6!sx&>Q1uO1Q1r!y85i!y8,m!y8$n0112901020101!sS$9Q1L!s`5!#Cu$^Q1MQ1\!#B-&\!#;'5!#<Q,5!#<Q,6!#8&-!#ES'gf7!#<B12E!y,'VQ!#Hl$Q!#M-,:f0f7f6Q1Nf5!#5a-Ff4O6S2G!sb%!#B$72!u:'[Q1Mf7!#==%7!u85!tP-!#J,$!zO,!t-8!|x,!y:/\f3O4S2H!z[+Q1X!#5/+!yG'H!yG,HQ2H!yG,2!#5++7f3O4O3S2I!yV&2!s9&6!sa-I!x::!x37F!#I31!#Ui$2!#I4-Q1!#I5%Q19!xRA3O3S2J!xU+4!#;6%K!s8$!|O%!#Un-6!#Z;$!#Z6$!#Z,$!#Z$$!#Y{$!s+$6!s_70Q16f5!v4,4f0O4!uH;f5!uG0S2LQ1Mf5!xb&5!#Ge12M!xK$!u;$!u/$f:f3!z#&2Ff5!z`1!y3,!t3$!#H3$2NQ11f8f1f0f5f4Q1Nf3!z^/Of2!sl'!z[3@!#Ri0i2?1f!x8$6!sJ%1112?!yL$!#Yz;!s+$6i2@@build_tree_loop1p?100012@S2P!|K+!uJ5S2Q!}+-9!uN+!v0$Pf8!uL&!u=%S2R!u@4101Q1>!#Vp70!wk32LQ!w8&!tC'!v\$Q!s};@!#V&4!#]m-218S2S!~#%!#]q9!sE%!#]uWi2A2IH!s2$A!w,%f0O!sB%6o").
Qed.
#[export] Hint Rewrite gzsw_build_tree_loop1 : gzsw.
Lemma gzsw_set_tree_fc : forall (s : deflate_state) (t : tree_id) (a : arr) (g : Z),
  set_tree_fc (set_gzhead s g) t a = set_gzhead (set_tree_fc s t a) g.
Proof. intros; cbv beta iota delta [set_tree_fc]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_set_tree_fc : gzsw.
