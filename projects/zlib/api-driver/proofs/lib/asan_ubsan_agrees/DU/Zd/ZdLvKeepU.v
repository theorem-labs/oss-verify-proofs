(*         (S6.4 part 2,           ): deflate keeps the level. efl's DeflInvBk (the [lvk] frame of deflate_core:
   blocks and sizes) with [ds_level] added to the projection; every proof is DeflInvBk's (every primitive deflate_core
   runs keeps the level, as it keeps the blocks: kproj has it). DEQs' HZ after a deflate call needs it. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvKeep DeflateSetters.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import RefDeflatePost.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdLvKeepU () := KReplay.lz_vm "##BoI47Corelib4Init9Datatypes3nat00C!sE;7nat_indI:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00!tt,7Numbers7BinNums1Z!sD/!ts$5Logic2eq!s@4!u5,4prod00C!u4k4Prog3blk!t@<6option!tB^2DU2Zd9ZdLvKeepU3lvk!u7l9!wE&LzBfill_window_insertK!w#;1!y6<4negbC56Stdlib6ZArith6BinInt1Z3eqbC!yPx9ds!u'4!yJ61!y0=bool00!u1=lt!uN>add!uNy<ds_lookahea!t1z:set!vZ&!t/y8set_!u6}!t,$prev!ypz!v=&_h!}'v;update_hash!v<z!|#%!u4n6ZIface7arr_get!~-}!#4:$!}'=su!#3SzMIN_MATCH!#3S?2!sD=8positive03!w>xs!w>{7ds!|Z%!w<;4land!xb~_mask!uR}!#45o!wX&6wrap16C!#;t68eq_transK!#BO?2".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition lvk (s : deflate_state) :=
  (ds_self_blk s, ds_window_blk s, ds_prev_blk s, ds_head_blk s, ds_pending_buf_blk s, ds_w_size s, ds_hash_size s, ds_lit_bufsize s,
   ds_level s).

Lemma lvk_kp : forall a b, kproj a = kproj b -> lvk a = lvk b.
Proof.
  intros a b K. unfold lvk.
  rewrite (kp_self_blk _ _ K), (kp_window_blk _ _ K), (kp_prev_blk _ _ K), (kp_head_blk _ _ K), (kp_pending_buf_blk _ _ K),
          (kp_w_size _ _ K), (kp_hash_size _ _ K), (kp_lit_bufsize _ _ K), (kp_level _ _ K). reflexivity.
Qed.
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma lvk_tr_tally_lit : forall s c, lvk (fst (tr_tally_lit s c)) = lvk s.
Proof. intros s c. rewrite (lvk_kp _ _ (kp_tr_tally_lit s c)). reflexivity. Qed.
Lemma lvk_tr_tally_dist : forall s d l, lvk (fst (tr_tally_dist s d l)) = lvk s.
Proof. intros s d l. rewrite (lvk_kp _ _ (kp_tr_tally_dist s d l)). reflexivity. Qed.
Lemma lvk_tr_flush_block : forall s buf len last, lvk (tr_flush_block s buf len last) = lvk s.
Proof. intros. exact (lvk_kp _ _ (kp_tr_flush_block s buf len last)). Qed.
Lemma lvk_tr_stored_block : forall s buf len last, lvk (tr_stored_block s buf len last) = lvk s.
Proof. intros. exact (lvk_kp _ _ (kp_tr_stored_block s buf len last)). Qed.
Lemma lvk_tr_align : forall s, lvk (tr_align s) = lvk s.
Proof. intros. exact (lvk_kp _ _ (kp_tr_align s)). Qed.
Lemma lvk_bi_flush : forall s, lvk (bi_flush s) = lvk s.
Proof. intros. unfold bi_flush, put_short. destruct (_ =? _); [reflexivity|]. destruct (_ <=? _); reflexivity. Qed.
Lemma lvk_flush_pending : forall s, lvk (flush_pending s) = lvk s.
Proof.
  intros. unfold flush_pending, tr_flush_bits. cbv zeta.
  destruct (_ =? 0); [apply lvk_bi_flush|]. rewrite <- (lvk_bi_flush s). destruct (_ =? 0); reflexivity.
Qed.


Ltac lvkgoA1 :=
  lazymatch goal with
  | |- lvk ?x = lvk ?x => reflexivity
  | |- lvk (let x := ?t in @?E x) = lvk ?s0 =>
      first [ is_var t; change (lvk (E t) = lvk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hbk" in assert (H : lvk t = lvk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- lvk (fst (let x := ?t in @?E x)) = lvk ?s0 =>
      first [ is_var t; change (lvk (fst (E t)) = lvk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hbk" in assert (H : lvk t = lvk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- lvk (fst (?a, ?b)) = _ => change (lvk (fst (a, b))) with (lvk a)
  | |- lvk (set_bi_buf ?a ?v) = _ => change (lvk (set_bi_buf a v)) with (lvk a)
  | |- lvk (set_bi_valid ?a ?v) = _ => change (lvk (set_bi_valid a v)) with (lvk a)
  | |- lvk (set_bl_count ?a ?v) = _ => change (lvk (set_bl_count a v)) with (lvk a)
  | |- lvk (set_bl_max_code ?a ?v) = _ => change (lvk (set_bl_max_code a v)) with (lvk a)
  | |- lvk (set_bl_tree_dl ?a ?v) = _ => change (lvk (set_bl_tree_dl a v)) with (lvk a)
  | |- lvk (set_bl_tree_fc ?a ?v) = _ => change (lvk (set_bl_tree_fc a v)) with (lvk a)
  | |- lvk (set_block_start ?a ?v) = _ => change (lvk (set_block_start a v)) with (lvk a)
  | |- lvk (set_d_max_code ?a ?v) = _ => change (lvk (set_d_max_code a v)) with (lvk a)
  | |- lvk (set_depth ?a ?v) = _ => change (lvk (set_depth a v)) with (lvk a)
  | |- lvk (set_dyn_dtree_dl ?a ?v) = _ => change (lvk (set_dyn_dtree_dl a v)) with (lvk a)
  | |- lvk (set_dyn_dtree_fc ?a ?v) = _ => change (lvk (set_dyn_dtree_fc a v)) with (lvk a)
  | |- lvk (set_dyn_ltree_dl ?a ?v) = _ => change (lvk (set_dyn_ltree_dl a v)) with (lvk a)
  | |- lvk (set_dyn_ltree_fc ?a ?v) = _ => change (lvk (set_dyn_ltree_fc a v)) with (lvk a)
  | |- lvk (set_good_match ?a ?v) = _ => change (lvk (set_good_match a v)) with (lvk a)
  | |- lvk (set_gzhead ?a ?v) = _ => change (lvk (set_gzhead a v)) with (lvk a)
  | |- lvk (set_gzindex ?a ?v) = _ => change (lvk (set_gzindex a v)) with (lvk a)
  | |- lvk (set_hash_bits ?a ?v) = _ => change (lvk (set_hash_bits a v)) with (lvk a)
  | |- lvk (set_hash_mask ?a ?v) = _ => change (lvk (set_hash_mask a v)) with (lvk a)
  | |- lvk (set_hash_shift ?a ?v) = _ => change (lvk (set_hash_shift a v)) with (lvk a)
  | |- lvk (set_head ?a ?v) = _ => change (lvk (set_head a v)) with (lvk a)
  | |- lvk (set_heap ?a ?v) = _ => change (lvk (set_heap a v)) with (lvk a)
  | |- lvk (set_heap_len ?a ?v) = _ => change (lvk (set_heap_len a v)) with (lvk a)
  | |- lvk (set_heap_max ?a ?v) = _ => change (lvk (set_heap_max a v)) with (lvk a)
  | |- lvk (set_high_water ?a ?v) = _ => change (lvk (set_high_water a v)) with (lvk a)
  | |- lvk (set_ins_h ?a ?v) = _ => change (lvk (set_ins_h a v)) with (lvk a)
  | |- lvk (set_insert ?a ?v) = _ => change (lvk (set_insert a v)) with (lvk a)
  | |- lvk (set_l_max_code ?a ?v) = _ => change (lvk (set_l_max_code a v)) with (lvk a)
  | |- lvk (set_last_flush ?a ?v) = _ => change (lvk (set_last_flush a v)) with (lvk a)
  | |- lvk (set_level ?a ?v) = _ => change (lvk (set_level a v)) with (lvk a)
  | |- lvk (set_lookahead ?a ?v) = _ => change (lvk (set_lookahead a v)) with (lvk a)
  | |- lvk (set_match_available ?a ?v) = _ => change (lvk (set_match_available a v)) with (lvk a)
  | |- lvk (set_match_length ?a ?v) = _ => change (lvk (set_match_length a v)) with (lvk a)
  | |- lvk (set_match_start ?a ?v) = _ => change (lvk (set_match_start a v)) with (lvk a)
  | |- lvk (set_matches ?a ?v) = _ => change (lvk (set_matches a v)) with (lvk a)
  | |- lvk (set_max_chain_length ?a ?v) = _ => change (lvk (set_max_chain_length a v)) with (lvk a)
  | |- lvk (set_max_lazy_match ?a ?v) = _ => change (lvk (set_max_lazy_match a v)) with (lvk a)
  | |- lvk (set_method ?a ?v) = _ => change (lvk (set_method a v)) with (lvk a)
  | |- lvk (set_nice_match ?a ?v) = _ => change (lvk (set_nice_match a v)) with (lvk a)
  | |- lvk (set_opt_len ?a ?v) = _ => change (lvk (set_opt_len a v)) with (lvk a)
  | |- lvk (set_pending ?a ?v) = _ => change (lvk (set_pending a v)) with (lvk a)
  | |- lvk (set_pending_buf ?a ?v) = _ => change (lvk (set_pending_buf a v)) with (lvk a)
  | |- lvk (set_pending_buf_size ?a ?v) = _ => change (lvk (set_pending_buf_size a v)) with (lvk a)
  | |- lvk (set_pending_out ?a ?v) = _ => change (lvk (set_pending_out a v)) with (lvk a)
  | |- lvk (set_prev ?a ?v) = _ => change (lvk (set_prev a v)) with (lvk a)
  | |- lvk (set_slid ?a ?v) = _ => change (lvk (set_slid a v)) with (lvk a)
  | |- lvk (set_prev_length ?a ?v) = _ => change (lvk (set_prev_length a v)) with (lvk a)
  | |- lvk (set_prev_match ?a ?v) = _ => change (lvk (set_prev_match a v)) with (lvk a)
  | |- lvk (set_static_len ?a ?v) = _ => change (lvk (set_static_len a v)) with (lvk a)
  | |- lvk (set_status ?a ?v) = _ => change (lvk (set_status a v)) with (lvk a)
  | |- lvk (set_strategy ?a ?v) = _ => change (lvk (set_strategy a v)) with (lvk a)
  | |- lvk (set_strm ?a ?v) = _ => change (lvk (set_strm a v)) with (lvk a)
  | |- lvk (set_strstart ?a ?v) = _ => change (lvk (set_strstart a v)) with (lvk a)
  | |- lvk (set_sym_end ?a ?v) = _ => change (lvk (set_sym_end a v)) with (lvk a)
  | |- lvk (set_sym_next ?a ?v) = _ => change (lvk (set_sym_next a v)) with (lvk a)
  | |- lvk (set_w_bits ?a ?v) = _ => change (lvk (set_w_bits a v)) with (lvk a)
  | |- lvk (set_w_mask ?a ?v) = _ => change (lvk (set_w_mask a v)) with (lvk a)
  | |- lvk (set_window ?a ?v) = _ => change (lvk (set_window a v)) with (lvk a)
  | |- lvk (set_window_size ?a ?v) = _ => change (lvk (set_window_size a v)) with (lvk a)
  | |- lvk (set_wrap ?a ?v) = _ => change (lvk (set_wrap a v)) with (lvk a)
  | |- lvk (put_byte ?a ?v) = _ => change (lvk (put_byte a v)) with (lvk a)
  | |- lvk (putShortMSB ?a ?v) = _ => change (lvk (putShortMSB a v)) with (lvk a)
  | |- lvk (set_tree_fc ?a ?v ?w) = _ => change (lvk (set_tree_fc a v w)) with (lvk a)
  | |- lvk (set_tree_dl ?a ?v ?w) = _ => change (lvk (set_tree_dl a v w)) with (lvk a)
  | |- lvk (set_max_code ?a ?v ?w) = _ => change (lvk (set_max_code a v w)) with (lvk a)
  | |- lvk (sym_buf_set ?a ?v ?w) = _ => change (lvk (sym_buf_set a v w)) with (lvk a)
  | |- lvk (set_Freq ?a ?v ?w ?x) = _ => change (lvk (set_Freq a v w x)) with (lvk a)
  | |- lvk (tr_flush_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (lvk_tr_flush_block a x0 x1 x2))
  | |- lvk (tr_stored_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (lvk_tr_stored_block a x0 x1 x2))
  | |- lvk (tr_align ?a ) = _ => apply (eq_trans (lvk_tr_align a ))
  | |- lvk (flush_pending ?a ) = _ => apply (eq_trans (lvk_flush_pending a ))
  | |- lvk (bi_flush ?a ) = _ => apply (eq_trans (lvk_bi_flush a ))
  | |- lvk (fst (tr_tally_lit ?a ?x0)) = _ => apply (eq_trans (lvk_tr_tally_lit a x0))
  | |- lvk (fst (tr_tally_dist ?a ?x0 ?x1)) = _ => apply (eq_trans (lvk_tr_tally_dist a x0 x1))
  | |- lvk (match ?t with pair _ _ => _ end) = lvk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hbk" in assert (H : lvk (fst t) = lvk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- lvk (fst (match ?t with pair _ _ => _ end)) = lvk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hbk" in assert (H : lvk (fst t) = lvk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- lvk (match ?o with Some _ => _ | None => _ end) = _ => destruct o; cbv beta iota
  | |- lvk (fst (match ?o with Some _ => _ | None => _ end)) = _ => destruct o; cbv beta iota
  | |- lvk (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end) = _ => destruct o; cbv beta iota
  | |- lvk (fst (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end)) = _ => destruct o; cbv beta iota
  | |- lvk (match ?o with RB_window _ => _ | RB_next_out => _ end) = _ => destruct o; cbv beta iota
  | |- lvk (fst (match ?o with RB_window _ => _ | RB_next_out => _ end)) = _ => destruct o; cbv beta iota
  | |- lvk (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end) = _ => destruct o; cbv beta iota
  | |- lvk (fst (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end)) = _ => destruct o; cbv beta iota
  | |- lvk (if ?c then _ else _) = _ => destruct c
  | |- lvk (fst (if ?c then _ else _)) = _ => destruct c
  | |- lvk ?y = lvk _ => is_var y; assumption
  end.
Ltac lvkgoA := repeat lvkgoA1.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma lvk_insert_string : forall s str, lvk (fst (insert_string s str)) = lvk s.
Proof. intros. cbv beta delta [insert_string]. lvkgoA. Qed.
Lemma lvk_clear_hash : forall s, lvk (clear_hash s) = lvk s.
Proof. intros. cbv beta delta [clear_hash]. lvkgoA. Qed.
Lemma lvk_slide_hash : forall s, lvk (slide_hash s) = lvk s.
Proof. intros. cbv beta delta [slide_hash]. lvkgoA. Qed.
Lemma lvk_read_buf : forall s dst size, lvk (fst (read_buf s dst size)) = lvk s.
Proof. intros. cbv beta delta [read_buf]. lvkgoA. Qed.
Lemma lvk_fill_window_insert : forall f s str, lvk (fill_window_insert f s str) = lvk s.
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdLvKeepU ()) [] "##6jp%1p'2g0000S10g000OQ!s-$10S11g002VS12g0034S13g003NS14Q!s%7g003nS15g005@S16Q15O1O2Q!s0B2!s'4S17g005bS18g006oS19f2f1f0O3O1Q18f1O1O3i203strpB1120i211s!s1$1S1:i221fpB0122Q11Q!u6$8US1;Q17!sf'2!sF$0!s+$1Q10Q1:!sR,og009Mg009jS1<f1O1g00;JO2!s/%hS1=Q1=Q13!sw%!s2$1f0!s-%g00<HS1>g00<eS1?g00=BS1@g00>eS1Ag00@FS1Bg00AeS1Cg00CDS1Df3g00DdS1E!s0$FCS1Ff3!t@$GbS1G!tj%I:S1Hf!v#$?f2g00JZS1Ig00K7S1Jg00LWS1Kg00M5S1LO1O2S1MO2O3O3S1NO2S1Og00MZS1P!sw%O2S1QQ1O!t7$PPS1R!s}$PnS1S!s=$O2Q!tK'RNS1T!s;$Q1NO3O4O2S1UQ!sq$Q1TQ1U!s@$g00SlS1Vf2O1!sJ%WQ1IQ1<Q1WO1Q1KQ!th%O2S1XO1!s?$X!t7%JO2Q1XQ19f5!s-$?f2!sV,S1YO3S1Zn010!s#$20101f3!s600!y:%3O1O3f0Q1>Q1?Q1@Q1AQ1BQ1CQ1Df2Q1Ef2Q1Ff2O1!uT%Q1H!s3%?f1Q!vP,[O2S1\!uX'QQ1\O1Q1Rf1Q1S!s3$!v<'!uu$!sC$[!v7']!v7-]!s@$Q1V!z;$!sE$^!v2'^!v23_!v2&_!v2-!z/:!uK-4Q1Ef4Q1Ff4!uK/!s3$?f3!uK-`O2S1a!uK-a!uK%3!uK$a!uK2!sC$`!uK'b!uK-b!s@$Q1V!w4$!sE$c!uK'c!uK3dQ19f6Q1d!t\&!sB+!x,11!x,%4!x,'!}j'3!xo%eg00UC!u|'Z!sS$!yS$!sJ&f4!yM$YO2Q1eO6i231bn0112301020001pB2123!t#,2O1O2!sI-100!sI'!w4+9g00Ua!t-$!#452e!#3N-i242IH!s2$4!#4-$f0O!s0&o").
Qed.

Ltac lvkgoB1 :=
  lazymatch goal with
  | |- lvk ?x = lvk ?x => reflexivity
  | |- lvk (let x := ?t in @?E x) = lvk ?s0 =>
      first [ is_var t; change (lvk (E t) = lvk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hbk" in assert (H : lvk t = lvk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- lvk (fst (let x := ?t in @?E x)) = lvk ?s0 =>
      first [ is_var t; change (lvk (fst (E t)) = lvk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hbk" in assert (H : lvk t = lvk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- lvk (fst (?a, ?b)) = _ => change (lvk (fst (a, b))) with (lvk a)
  | |- lvk (set_bi_buf ?a ?v) = _ => change (lvk (set_bi_buf a v)) with (lvk a)
  | |- lvk (set_bi_valid ?a ?v) = _ => change (lvk (set_bi_valid a v)) with (lvk a)
  | |- lvk (set_bl_count ?a ?v) = _ => change (lvk (set_bl_count a v)) with (lvk a)
  | |- lvk (set_bl_max_code ?a ?v) = _ => change (lvk (set_bl_max_code a v)) with (lvk a)
  | |- lvk (set_bl_tree_dl ?a ?v) = _ => change (lvk (set_bl_tree_dl a v)) with (lvk a)
  | |- lvk (set_bl_tree_fc ?a ?v) = _ => change (lvk (set_bl_tree_fc a v)) with (lvk a)
  | |- lvk (set_block_start ?a ?v) = _ => change (lvk (set_block_start a v)) with (lvk a)
  | |- lvk (set_d_max_code ?a ?v) = _ => change (lvk (set_d_max_code a v)) with (lvk a)
  | |- lvk (set_depth ?a ?v) = _ => change (lvk (set_depth a v)) with (lvk a)
  | |- lvk (set_dyn_dtree_dl ?a ?v) = _ => change (lvk (set_dyn_dtree_dl a v)) with (lvk a)
  | |- lvk (set_dyn_dtree_fc ?a ?v) = _ => change (lvk (set_dyn_dtree_fc a v)) with (lvk a)
  | |- lvk (set_dyn_ltree_dl ?a ?v) = _ => change (lvk (set_dyn_ltree_dl a v)) with (lvk a)
  | |- lvk (set_dyn_ltree_fc ?a ?v) = _ => change (lvk (set_dyn_ltree_fc a v)) with (lvk a)
  | |- lvk (set_good_match ?a ?v) = _ => change (lvk (set_good_match a v)) with (lvk a)
  | |- lvk (set_gzhead ?a ?v) = _ => change (lvk (set_gzhead a v)) with (lvk a)
  | |- lvk (set_gzindex ?a ?v) = _ => change (lvk (set_gzindex a v)) with (lvk a)
  | |- lvk (set_hash_bits ?a ?v) = _ => change (lvk (set_hash_bits a v)) with (lvk a)
  | |- lvk (set_hash_mask ?a ?v) = _ => change (lvk (set_hash_mask a v)) with (lvk a)
  | |- lvk (set_hash_shift ?a ?v) = _ => change (lvk (set_hash_shift a v)) with (lvk a)
  | |- lvk (set_head ?a ?v) = _ => change (lvk (set_head a v)) with (lvk a)
  | |- lvk (set_heap ?a ?v) = _ => change (lvk (set_heap a v)) with (lvk a)
  | |- lvk (set_heap_len ?a ?v) = _ => change (lvk (set_heap_len a v)) with (lvk a)
  | |- lvk (set_heap_max ?a ?v) = _ => change (lvk (set_heap_max a v)) with (lvk a)
  | |- lvk (set_high_water ?a ?v) = _ => change (lvk (set_high_water a v)) with (lvk a)
  | |- lvk (set_ins_h ?a ?v) = _ => change (lvk (set_ins_h a v)) with (lvk a)
  | |- lvk (set_insert ?a ?v) = _ => change (lvk (set_insert a v)) with (lvk a)
  | |- lvk (set_l_max_code ?a ?v) = _ => change (lvk (set_l_max_code a v)) with (lvk a)
  | |- lvk (set_last_flush ?a ?v) = _ => change (lvk (set_last_flush a v)) with (lvk a)
  | |- lvk (set_level ?a ?v) = _ => change (lvk (set_level a v)) with (lvk a)
  | |- lvk (set_lookahead ?a ?v) = _ => change (lvk (set_lookahead a v)) with (lvk a)
  | |- lvk (set_match_available ?a ?v) = _ => change (lvk (set_match_available a v)) with (lvk a)
  | |- lvk (set_match_length ?a ?v) = _ => change (lvk (set_match_length a v)) with (lvk a)
  | |- lvk (set_match_start ?a ?v) = _ => change (lvk (set_match_start a v)) with (lvk a)
  | |- lvk (set_matches ?a ?v) = _ => change (lvk (set_matches a v)) with (lvk a)
  | |- lvk (set_max_chain_length ?a ?v) = _ => change (lvk (set_max_chain_length a v)) with (lvk a)
  | |- lvk (set_max_lazy_match ?a ?v) = _ => change (lvk (set_max_lazy_match a v)) with (lvk a)
  | |- lvk (set_method ?a ?v) = _ => change (lvk (set_method a v)) with (lvk a)
  | |- lvk (set_nice_match ?a ?v) = _ => change (lvk (set_nice_match a v)) with (lvk a)
  | |- lvk (set_opt_len ?a ?v) = _ => change (lvk (set_opt_len a v)) with (lvk a)
  | |- lvk (set_pending ?a ?v) = _ => change (lvk (set_pending a v)) with (lvk a)
  | |- lvk (set_pending_buf ?a ?v) = _ => change (lvk (set_pending_buf a v)) with (lvk a)
  | |- lvk (set_pending_buf_size ?a ?v) = _ => change (lvk (set_pending_buf_size a v)) with (lvk a)
  | |- lvk (set_pending_out ?a ?v) = _ => change (lvk (set_pending_out a v)) with (lvk a)
  | |- lvk (set_prev ?a ?v) = _ => change (lvk (set_prev a v)) with (lvk a)
  | |- lvk (set_slid ?a ?v) = _ => change (lvk (set_slid a v)) with (lvk a)
  | |- lvk (set_prev_length ?a ?v) = _ => change (lvk (set_prev_length a v)) with (lvk a)
  | |- lvk (set_prev_match ?a ?v) = _ => change (lvk (set_prev_match a v)) with (lvk a)
  | |- lvk (set_static_len ?a ?v) = _ => change (lvk (set_static_len a v)) with (lvk a)
  | |- lvk (set_status ?a ?v) = _ => change (lvk (set_status a v)) with (lvk a)
  | |- lvk (set_strategy ?a ?v) = _ => change (lvk (set_strategy a v)) with (lvk a)
  | |- lvk (set_strm ?a ?v) = _ => change (lvk (set_strm a v)) with (lvk a)
  | |- lvk (set_strstart ?a ?v) = _ => change (lvk (set_strstart a v)) with (lvk a)
  | |- lvk (set_sym_end ?a ?v) = _ => change (lvk (set_sym_end a v)) with (lvk a)
  | |- lvk (set_sym_next ?a ?v) = _ => change (lvk (set_sym_next a v)) with (lvk a)
  | |- lvk (set_w_bits ?a ?v) = _ => change (lvk (set_w_bits a v)) with (lvk a)
  | |- lvk (set_w_mask ?a ?v) = _ => change (lvk (set_w_mask a v)) with (lvk a)
  | |- lvk (set_window ?a ?v) = _ => change (lvk (set_window a v)) with (lvk a)
  | |- lvk (set_window_size ?a ?v) = _ => change (lvk (set_window_size a v)) with (lvk a)
  | |- lvk (set_wrap ?a ?v) = _ => change (lvk (set_wrap a v)) with (lvk a)
  | |- lvk (put_byte ?a ?v) = _ => change (lvk (put_byte a v)) with (lvk a)
  | |- lvk (putShortMSB ?a ?v) = _ => change (lvk (putShortMSB a v)) with (lvk a)
  | |- lvk (set_tree_fc ?a ?v ?w) = _ => change (lvk (set_tree_fc a v w)) with (lvk a)
  | |- lvk (set_tree_dl ?a ?v ?w) = _ => change (lvk (set_tree_dl a v w)) with (lvk a)
  | |- lvk (set_max_code ?a ?v ?w) = _ => change (lvk (set_max_code a v w)) with (lvk a)
  | |- lvk (sym_buf_set ?a ?v ?w) = _ => change (lvk (sym_buf_set a v w)) with (lvk a)
  | |- lvk (set_Freq ?a ?v ?w ?x) = _ => change (lvk (set_Freq a v w x)) with (lvk a)
  | |- lvk (tr_flush_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (lvk_tr_flush_block a x0 x1 x2))
  | |- lvk (tr_stored_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (lvk_tr_stored_block a x0 x1 x2))
  | |- lvk (tr_align ?a ) = _ => apply (eq_trans (lvk_tr_align a ))
  | |- lvk (flush_pending ?a ) = _ => apply (eq_trans (lvk_flush_pending a ))
  | |- lvk (bi_flush ?a ) = _ => apply (eq_trans (lvk_bi_flush a ))
  | |- lvk (clear_hash ?a ) = _ => apply (eq_trans (lvk_clear_hash a ))
  | |- lvk (slide_hash ?a ) = _ => apply (eq_trans (lvk_slide_hash a ))
  | |- lvk (fst (tr_tally_lit ?a ?x0)) = _ => apply (eq_trans (lvk_tr_tally_lit a x0))
  | |- lvk (fst (tr_tally_dist ?a ?x0 ?x1)) = _ => apply (eq_trans (lvk_tr_tally_dist a x0 x1))
  | |- lvk (fst (insert_string ?a ?x0)) = _ => apply (eq_trans (lvk_insert_string a x0))
  | |- lvk (fst (read_buf ?a ?x0 ?x1)) = _ => apply (eq_trans (lvk_read_buf a x0 x1))
  | |- lvk (fill_window_insert ?fu ?a ?x0) = _ => apply (eq_trans (lvk_fill_window_insert fu a x0))
  | |- lvk (match ?t with pair _ _ => _ end) = lvk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hbk" in assert (H : lvk (fst t) = lvk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- lvk (fst (match ?t with pair _ _ => _ end)) = lvk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hbk" in assert (H : lvk (fst t) = lvk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- lvk (match ?o with Some _ => _ | None => _ end) = _ => destruct o; cbv beta iota
  | |- lvk (fst (match ?o with Some _ => _ | None => _ end)) = _ => destruct o; cbv beta iota
  | |- lvk (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end) = _ => destruct o; cbv beta iota
  | |- lvk (fst (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end)) = _ => destruct o; cbv beta iota
  | |- lvk (match ?o with RB_window _ => _ | RB_next_out => _ end) = _ => destruct o; cbv beta iota
  | |- lvk (fst (match ?o with RB_window _ => _ | RB_next_out => _ end)) = _ => destruct o; cbv beta iota
  | |- lvk (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end) = _ => destruct o; cbv beta iota
  | |- lvk (fst (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end)) = _ => destruct o; cbv beta iota
  | |- lvk (if ?c then _ else _) = _ => destruct c
  | |- lvk (fst (if ?c then _ else _)) = _ => destruct c
  | |- lvk ?y = lvk _ => is_var y; assumption
  end.
Ltac lvkgoB := repeat lvkgoB1.

Lemma lvk_fill_window_body : forall s wsize, lvk (fst (fill_window_body s wsize)) = lvk s.
Proof. intros. cbv beta delta [fill_window_body]. lvkgoB. Qed.
Lemma lvk_fill_window_loop : forall f s wsize, lvk (fill_window_loop f s wsize) = lvk s.
Proof.
  induction f as [|f IH]; intros s wsize; [reflexivity|]. cbn [fill_window_loop].
  pose proof (lvk_fill_window_body s wsize) as X. destruct (fill_window_body s wsize) as [s1 b]. cbn [fst] in X.
  destruct b; [exact X|]. destruct (_ && _); [rewrite IH|]; exact X.
Qed.
Lemma lvk_fill_window_high : forall s, lvk (fill_window_high s) = lvk s.
Proof. intros. cbv beta delta [fill_window_high]. lvkgoB. Qed.
Lemma lvk_fill_window : forall s, lvk (fill_window s) = lvk s.
Proof. intros. cbv beta delta [fill_window]. cbv zeta. rewrite lvk_fill_window_high. apply lvk_fill_window_loop. Qed.
Lemma lvk_longest_match_body : forall s a b c d e f g,
  lvk (fst (fst (fst (fst (fst (fst (longest_match_body s a b c d e f g))))))) = lvk s.
Proof.
  intros. cbv beta delta [longest_match_body]. cbv zeta.
  repeat (first [ reflexivity | match goal with |- context [if ?c then _ else _] => destruct c end ]; cbn [fst snd]).
Qed.
Lemma lvk_longest_match_loop : forall fuel s a b c d e f g, lvk (fst (longest_match_loop fuel s a b c d e f g)) = lvk s.
Proof.
  induction fuel as [|fuel IH]; intros; [reflexivity|]. cbn [longest_match_loop].
  pose proof (lvk_longest_match_body s a b c d e f g) as X.
  destruct (longest_match_body s a b c d e f g) as [[[[[[s1 x1] x2] x3] x4] x5] cont]. cbn [fst] in X.
  destruct cont; [rewrite IH|]; exact X.
Qed.
Lemma lvk_longest_match : forall s cur, lvk (fst (longest_match s cur)) = lvk s.
Proof.
  intros. cbv beta delta [longest_match]. cbv zeta.
  match goal with |- context [lm_trips ?m s cur ?a ?b ?c ?d ?e ?f] => destruct (lm_trips_loop m s cur a b c d e f) as [?fuel ->] end.
  match goal with |- context [longest_match_loop ?n s cur ?a ?b ?c ?d ?e ?f] =>
    pose proof (lvk_longest_match_loop n s cur a b c d e f) as X; destruct (longest_match_loop n s cur a b c d e f) as [s1 bl] end.
  cbn [fst] in X. destruct (_ <=? _); exact X.
Qed.
Lemma lvk_flush_block_only : forall s last, lvk (flush_block_only s last) = lvk s.
Proof. intros. cbv beta delta [flush_block_only]. lvkgoB. Qed.

Ltac lvkgoC1 :=
  lazymatch goal with
  | |- lvk ?x = lvk ?x => reflexivity
  | |- lvk (let x := ?t in @?E x) = lvk ?s0 =>
      first [ is_var t; change (lvk (E t) = lvk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hbk" in assert (H : lvk t = lvk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- lvk (fst (let x := ?t in @?E x)) = lvk ?s0 =>
      first [ is_var t; change (lvk (fst (E t)) = lvk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hbk" in assert (H : lvk t = lvk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- lvk (fst (?a, ?b)) = _ => change (lvk (fst (a, b))) with (lvk a)
  | |- lvk (set_bi_buf ?a ?v) = _ => change (lvk (set_bi_buf a v)) with (lvk a)
  | |- lvk (set_bi_valid ?a ?v) = _ => change (lvk (set_bi_valid a v)) with (lvk a)
  | |- lvk (set_bl_count ?a ?v) = _ => change (lvk (set_bl_count a v)) with (lvk a)
  | |- lvk (set_bl_max_code ?a ?v) = _ => change (lvk (set_bl_max_code a v)) with (lvk a)
  | |- lvk (set_bl_tree_dl ?a ?v) = _ => change (lvk (set_bl_tree_dl a v)) with (lvk a)
  | |- lvk (set_bl_tree_fc ?a ?v) = _ => change (lvk (set_bl_tree_fc a v)) with (lvk a)
  | |- lvk (set_block_start ?a ?v) = _ => change (lvk (set_block_start a v)) with (lvk a)
  | |- lvk (set_d_max_code ?a ?v) = _ => change (lvk (set_d_max_code a v)) with (lvk a)
  | |- lvk (set_depth ?a ?v) = _ => change (lvk (set_depth a v)) with (lvk a)
  | |- lvk (set_dyn_dtree_dl ?a ?v) = _ => change (lvk (set_dyn_dtree_dl a v)) with (lvk a)
  | |- lvk (set_dyn_dtree_fc ?a ?v) = _ => change (lvk (set_dyn_dtree_fc a v)) with (lvk a)
  | |- lvk (set_dyn_ltree_dl ?a ?v) = _ => change (lvk (set_dyn_ltree_dl a v)) with (lvk a)
  | |- lvk (set_dyn_ltree_fc ?a ?v) = _ => change (lvk (set_dyn_ltree_fc a v)) with (lvk a)
  | |- lvk (set_good_match ?a ?v) = _ => change (lvk (set_good_match a v)) with (lvk a)
  | |- lvk (set_gzhead ?a ?v) = _ => change (lvk (set_gzhead a v)) with (lvk a)
  | |- lvk (set_gzindex ?a ?v) = _ => change (lvk (set_gzindex a v)) with (lvk a)
  | |- lvk (set_hash_bits ?a ?v) = _ => change (lvk (set_hash_bits a v)) with (lvk a)
  | |- lvk (set_hash_mask ?a ?v) = _ => change (lvk (set_hash_mask a v)) with (lvk a)
  | |- lvk (set_hash_shift ?a ?v) = _ => change (lvk (set_hash_shift a v)) with (lvk a)
  | |- lvk (set_head ?a ?v) = _ => change (lvk (set_head a v)) with (lvk a)
  | |- lvk (set_heap ?a ?v) = _ => change (lvk (set_heap a v)) with (lvk a)
  | |- lvk (set_heap_len ?a ?v) = _ => change (lvk (set_heap_len a v)) with (lvk a)
  | |- lvk (set_heap_max ?a ?v) = _ => change (lvk (set_heap_max a v)) with (lvk a)
  | |- lvk (set_high_water ?a ?v) = _ => change (lvk (set_high_water a v)) with (lvk a)
  | |- lvk (set_ins_h ?a ?v) = _ => change (lvk (set_ins_h a v)) with (lvk a)
  | |- lvk (set_insert ?a ?v) = _ => change (lvk (set_insert a v)) with (lvk a)
  | |- lvk (set_l_max_code ?a ?v) = _ => change (lvk (set_l_max_code a v)) with (lvk a)
  | |- lvk (set_last_flush ?a ?v) = _ => change (lvk (set_last_flush a v)) with (lvk a)
  | |- lvk (set_level ?a ?v) = _ => change (lvk (set_level a v)) with (lvk a)
  | |- lvk (set_lookahead ?a ?v) = _ => change (lvk (set_lookahead a v)) with (lvk a)
  | |- lvk (set_match_available ?a ?v) = _ => change (lvk (set_match_available a v)) with (lvk a)
  | |- lvk (set_match_length ?a ?v) = _ => change (lvk (set_match_length a v)) with (lvk a)
  | |- lvk (set_match_start ?a ?v) = _ => change (lvk (set_match_start a v)) with (lvk a)
  | |- lvk (set_matches ?a ?v) = _ => change (lvk (set_matches a v)) with (lvk a)
  | |- lvk (set_max_chain_length ?a ?v) = _ => change (lvk (set_max_chain_length a v)) with (lvk a)
  | |- lvk (set_max_lazy_match ?a ?v) = _ => change (lvk (set_max_lazy_match a v)) with (lvk a)
  | |- lvk (set_method ?a ?v) = _ => change (lvk (set_method a v)) with (lvk a)
  | |- lvk (set_nice_match ?a ?v) = _ => change (lvk (set_nice_match a v)) with (lvk a)
  | |- lvk (set_opt_len ?a ?v) = _ => change (lvk (set_opt_len a v)) with (lvk a)
  | |- lvk (set_pending ?a ?v) = _ => change (lvk (set_pending a v)) with (lvk a)
  | |- lvk (set_pending_buf ?a ?v) = _ => change (lvk (set_pending_buf a v)) with (lvk a)
  | |- lvk (set_pending_buf_size ?a ?v) = _ => change (lvk (set_pending_buf_size a v)) with (lvk a)
  | |- lvk (set_pending_out ?a ?v) = _ => change (lvk (set_pending_out a v)) with (lvk a)
  | |- lvk (set_prev ?a ?v) = _ => change (lvk (set_prev a v)) with (lvk a)
  | |- lvk (set_slid ?a ?v) = _ => change (lvk (set_slid a v)) with (lvk a)
  | |- lvk (set_prev_length ?a ?v) = _ => change (lvk (set_prev_length a v)) with (lvk a)
  | |- lvk (set_prev_match ?a ?v) = _ => change (lvk (set_prev_match a v)) with (lvk a)
  | |- lvk (set_static_len ?a ?v) = _ => change (lvk (set_static_len a v)) with (lvk a)
  | |- lvk (set_status ?a ?v) = _ => change (lvk (set_status a v)) with (lvk a)
  | |- lvk (set_strategy ?a ?v) = _ => change (lvk (set_strategy a v)) with (lvk a)
  | |- lvk (set_strm ?a ?v) = _ => change (lvk (set_strm a v)) with (lvk a)
  | |- lvk (set_strstart ?a ?v) = _ => change (lvk (set_strstart a v)) with (lvk a)
  | |- lvk (set_sym_end ?a ?v) = _ => change (lvk (set_sym_end a v)) with (lvk a)
  | |- lvk (set_sym_next ?a ?v) = _ => change (lvk (set_sym_next a v)) with (lvk a)
  | |- lvk (set_w_bits ?a ?v) = _ => change (lvk (set_w_bits a v)) with (lvk a)
  | |- lvk (set_w_mask ?a ?v) = _ => change (lvk (set_w_mask a v)) with (lvk a)
  | |- lvk (set_window ?a ?v) = _ => change (lvk (set_window a v)) with (lvk a)
  | |- lvk (set_window_size ?a ?v) = _ => change (lvk (set_window_size a v)) with (lvk a)
  | |- lvk (set_wrap ?a ?v) = _ => change (lvk (set_wrap a v)) with (lvk a)
  | |- lvk (put_byte ?a ?v) = _ => change (lvk (put_byte a v)) with (lvk a)
  | |- lvk (putShortMSB ?a ?v) = _ => change (lvk (putShortMSB a v)) with (lvk a)
  | |- lvk (set_tree_fc ?a ?v ?w) = _ => change (lvk (set_tree_fc a v w)) with (lvk a)
  | |- lvk (set_tree_dl ?a ?v ?w) = _ => change (lvk (set_tree_dl a v w)) with (lvk a)
  | |- lvk (set_max_code ?a ?v ?w) = _ => change (lvk (set_max_code a v w)) with (lvk a)
  | |- lvk (sym_buf_set ?a ?v ?w) = _ => change (lvk (sym_buf_set a v w)) with (lvk a)
  | |- lvk (set_Freq ?a ?v ?w ?x) = _ => change (lvk (set_Freq a v w x)) with (lvk a)
  | |- lvk (tr_flush_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (lvk_tr_flush_block a x0 x1 x2))
  | |- lvk (tr_stored_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (lvk_tr_stored_block a x0 x1 x2))
  | |- lvk (tr_align ?a ) = _ => apply (eq_trans (lvk_tr_align a ))
  | |- lvk (flush_pending ?a ) = _ => apply (eq_trans (lvk_flush_pending a ))
  | |- lvk (bi_flush ?a ) = _ => apply (eq_trans (lvk_bi_flush a ))
  | |- lvk (clear_hash ?a ) = _ => apply (eq_trans (lvk_clear_hash a ))
  | |- lvk (slide_hash ?a ) = _ => apply (eq_trans (lvk_slide_hash a ))
  | |- lvk (fill_window ?a ) = _ => apply (eq_trans (lvk_fill_window a ))
  | |- lvk (flush_block_only ?a ?x0) = _ => apply (eq_trans (lvk_flush_block_only a x0))
  | |- lvk (fst (tr_tally_lit ?a ?x0)) = _ => apply (eq_trans (lvk_tr_tally_lit a x0))
  | |- lvk (fst (tr_tally_dist ?a ?x0 ?x1)) = _ => apply (eq_trans (lvk_tr_tally_dist a x0 x1))
  | |- lvk (fst (insert_string ?a ?x0)) = _ => apply (eq_trans (lvk_insert_string a x0))
  | |- lvk (fst (read_buf ?a ?x0 ?x1)) = _ => apply (eq_trans (lvk_read_buf a x0 x1))
  | |- lvk (fst (longest_match ?a ?x0)) = _ => apply (eq_trans (lvk_longest_match a x0))
  | |- lvk (fill_window_insert ?fu ?a ?x0) = _ => apply (eq_trans (lvk_fill_window_insert fu a x0))
  | |- lvk (match ?t with pair _ _ => _ end) = lvk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hbk" in assert (H : lvk (fst t) = lvk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- lvk (fst (match ?t with pair _ _ => _ end)) = lvk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hbk" in assert (H : lvk (fst t) = lvk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- lvk (match ?o with Some _ => _ | None => _ end) = _ => destruct o; cbv beta iota
  | |- lvk (fst (match ?o with Some _ => _ | None => _ end)) = _ => destruct o; cbv beta iota
  | |- lvk (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end) = _ => destruct o; cbv beta iota
  | |- lvk (fst (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end)) = _ => destruct o; cbv beta iota
  | |- lvk (match ?o with RB_window _ => _ | RB_next_out => _ end) = _ => destruct o; cbv beta iota
  | |- lvk (fst (match ?o with RB_window _ => _ | RB_next_out => _ end)) = _ => destruct o; cbv beta iota
  | |- lvk (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end) = _ => destruct o; cbv beta iota
  | |- lvk (fst (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end)) = _ => destruct o; cbv beta iota
  | |- lvk (if ?c then _ else _) = _ => destruct c
  | |- lvk (fst (if ?c then _ else _)) = _ => destruct c
  | |- lvk ?y = lvk _ => is_var y; assumption
  end.
Ltac lvkgoC := repeat lvkgoC1.

Lemma lvk_flush_block : forall s last, lvk (fst (flush_block s last)) = lvk s.
Proof. intros. cbv beta delta [flush_block]. lvkgoC. Qed.
Lemma lvk_deflate_tail : forall s flush, lvk (fst (deflate_tail s flush)) = lvk s.
Proof. intros. cbv beta delta [deflate_tail]. lvkgoC; apply (eq_trans (lvk_flush_block _ _)); lvkgoC. Qed.

Ltac lvkgoD1 :=
  lazymatch goal with
  | |- lvk ?x = lvk ?x => reflexivity
  | |- lvk (let x := ?t in @?E x) = lvk ?s0 =>
      first [ is_var t; change (lvk (E t) = lvk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hbk" in assert (H : lvk t = lvk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- lvk (fst (let x := ?t in @?E x)) = lvk ?s0 =>
      first [ is_var t; change (lvk (fst (E t)) = lvk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hbk" in assert (H : lvk t = lvk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- lvk (fst (?a, ?b)) = _ => change (lvk (fst (a, b))) with (lvk a)
  | |- lvk (set_bi_buf ?a ?v) = _ => change (lvk (set_bi_buf a v)) with (lvk a)
  | |- lvk (set_bi_valid ?a ?v) = _ => change (lvk (set_bi_valid a v)) with (lvk a)
  | |- lvk (set_bl_count ?a ?v) = _ => change (lvk (set_bl_count a v)) with (lvk a)
  | |- lvk (set_bl_max_code ?a ?v) = _ => change (lvk (set_bl_max_code a v)) with (lvk a)
  | |- lvk (set_bl_tree_dl ?a ?v) = _ => change (lvk (set_bl_tree_dl a v)) with (lvk a)
  | |- lvk (set_bl_tree_fc ?a ?v) = _ => change (lvk (set_bl_tree_fc a v)) with (lvk a)
  | |- lvk (set_block_start ?a ?v) = _ => change (lvk (set_block_start a v)) with (lvk a)
  | |- lvk (set_d_max_code ?a ?v) = _ => change (lvk (set_d_max_code a v)) with (lvk a)
  | |- lvk (set_depth ?a ?v) = _ => change (lvk (set_depth a v)) with (lvk a)
  | |- lvk (set_dyn_dtree_dl ?a ?v) = _ => change (lvk (set_dyn_dtree_dl a v)) with (lvk a)
  | |- lvk (set_dyn_dtree_fc ?a ?v) = _ => change (lvk (set_dyn_dtree_fc a v)) with (lvk a)
  | |- lvk (set_dyn_ltree_dl ?a ?v) = _ => change (lvk (set_dyn_ltree_dl a v)) with (lvk a)
  | |- lvk (set_dyn_ltree_fc ?a ?v) = _ => change (lvk (set_dyn_ltree_fc a v)) with (lvk a)
  | |- lvk (set_good_match ?a ?v) = _ => change (lvk (set_good_match a v)) with (lvk a)
  | |- lvk (set_gzhead ?a ?v) = _ => change (lvk (set_gzhead a v)) with (lvk a)
  | |- lvk (set_gzindex ?a ?v) = _ => change (lvk (set_gzindex a v)) with (lvk a)
  | |- lvk (set_hash_bits ?a ?v) = _ => change (lvk (set_hash_bits a v)) with (lvk a)
  | |- lvk (set_hash_mask ?a ?v) = _ => change (lvk (set_hash_mask a v)) with (lvk a)
  | |- lvk (set_hash_shift ?a ?v) = _ => change (lvk (set_hash_shift a v)) with (lvk a)
  | |- lvk (set_head ?a ?v) = _ => change (lvk (set_head a v)) with (lvk a)
  | |- lvk (set_heap ?a ?v) = _ => change (lvk (set_heap a v)) with (lvk a)
  | |- lvk (set_heap_len ?a ?v) = _ => change (lvk (set_heap_len a v)) with (lvk a)
  | |- lvk (set_heap_max ?a ?v) = _ => change (lvk (set_heap_max a v)) with (lvk a)
  | |- lvk (set_high_water ?a ?v) = _ => change (lvk (set_high_water a v)) with (lvk a)
  | |- lvk (set_ins_h ?a ?v) = _ => change (lvk (set_ins_h a v)) with (lvk a)
  | |- lvk (set_insert ?a ?v) = _ => change (lvk (set_insert a v)) with (lvk a)
  | |- lvk (set_l_max_code ?a ?v) = _ => change (lvk (set_l_max_code a v)) with (lvk a)
  | |- lvk (set_last_flush ?a ?v) = _ => change (lvk (set_last_flush a v)) with (lvk a)
  | |- lvk (set_level ?a ?v) = _ => change (lvk (set_level a v)) with (lvk a)
  | |- lvk (set_lookahead ?a ?v) = _ => change (lvk (set_lookahead a v)) with (lvk a)
  | |- lvk (set_match_available ?a ?v) = _ => change (lvk (set_match_available a v)) with (lvk a)
  | |- lvk (set_match_length ?a ?v) = _ => change (lvk (set_match_length a v)) with (lvk a)
  | |- lvk (set_match_start ?a ?v) = _ => change (lvk (set_match_start a v)) with (lvk a)
  | |- lvk (set_matches ?a ?v) = _ => change (lvk (set_matches a v)) with (lvk a)
  | |- lvk (set_max_chain_length ?a ?v) = _ => change (lvk (set_max_chain_length a v)) with (lvk a)
  | |- lvk (set_max_lazy_match ?a ?v) = _ => change (lvk (set_max_lazy_match a v)) with (lvk a)
  | |- lvk (set_method ?a ?v) = _ => change (lvk (set_method a v)) with (lvk a)
  | |- lvk (set_nice_match ?a ?v) = _ => change (lvk (set_nice_match a v)) with (lvk a)
  | |- lvk (set_opt_len ?a ?v) = _ => change (lvk (set_opt_len a v)) with (lvk a)
  | |- lvk (set_pending ?a ?v) = _ => change (lvk (set_pending a v)) with (lvk a)
  | |- lvk (set_pending_buf ?a ?v) = _ => change (lvk (set_pending_buf a v)) with (lvk a)
  | |- lvk (set_pending_buf_size ?a ?v) = _ => change (lvk (set_pending_buf_size a v)) with (lvk a)
  | |- lvk (set_pending_out ?a ?v) = _ => change (lvk (set_pending_out a v)) with (lvk a)
  | |- lvk (set_prev ?a ?v) = _ => change (lvk (set_prev a v)) with (lvk a)
  | |- lvk (set_slid ?a ?v) = _ => change (lvk (set_slid a v)) with (lvk a)
  | |- lvk (set_prev_length ?a ?v) = _ => change (lvk (set_prev_length a v)) with (lvk a)
  | |- lvk (set_prev_match ?a ?v) = _ => change (lvk (set_prev_match a v)) with (lvk a)
  | |- lvk (set_static_len ?a ?v) = _ => change (lvk (set_static_len a v)) with (lvk a)
  | |- lvk (set_status ?a ?v) = _ => change (lvk (set_status a v)) with (lvk a)
  | |- lvk (set_strategy ?a ?v) = _ => change (lvk (set_strategy a v)) with (lvk a)
  | |- lvk (set_strm ?a ?v) = _ => change (lvk (set_strm a v)) with (lvk a)
  | |- lvk (set_strstart ?a ?v) = _ => change (lvk (set_strstart a v)) with (lvk a)
  | |- lvk (set_sym_end ?a ?v) = _ => change (lvk (set_sym_end a v)) with (lvk a)
  | |- lvk (set_sym_next ?a ?v) = _ => change (lvk (set_sym_next a v)) with (lvk a)
  | |- lvk (set_w_bits ?a ?v) = _ => change (lvk (set_w_bits a v)) with (lvk a)
  | |- lvk (set_w_mask ?a ?v) = _ => change (lvk (set_w_mask a v)) with (lvk a)
  | |- lvk (set_window ?a ?v) = _ => change (lvk (set_window a v)) with (lvk a)
  | |- lvk (set_window_size ?a ?v) = _ => change (lvk (set_window_size a v)) with (lvk a)
  | |- lvk (set_wrap ?a ?v) = _ => change (lvk (set_wrap a v)) with (lvk a)
  | |- lvk (put_byte ?a ?v) = _ => change (lvk (put_byte a v)) with (lvk a)
  | |- lvk (putShortMSB ?a ?v) = _ => change (lvk (putShortMSB a v)) with (lvk a)
  | |- lvk (set_tree_fc ?a ?v ?w) = _ => change (lvk (set_tree_fc a v w)) with (lvk a)
  | |- lvk (set_tree_dl ?a ?v ?w) = _ => change (lvk (set_tree_dl a v w)) with (lvk a)
  | |- lvk (set_max_code ?a ?v ?w) = _ => change (lvk (set_max_code a v w)) with (lvk a)
  | |- lvk (sym_buf_set ?a ?v ?w) = _ => change (lvk (sym_buf_set a v w)) with (lvk a)
  | |- lvk (set_Freq ?a ?v ?w ?x) = _ => change (lvk (set_Freq a v w x)) with (lvk a)
  | |- lvk (tr_flush_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (lvk_tr_flush_block a x0 x1 x2))
  | |- lvk (tr_stored_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (lvk_tr_stored_block a x0 x1 x2))
  | |- lvk (tr_align ?a ) = _ => apply (eq_trans (lvk_tr_align a ))
  | |- lvk (flush_pending ?a ) = _ => apply (eq_trans (lvk_flush_pending a ))
  | |- lvk (bi_flush ?a ) = _ => apply (eq_trans (lvk_bi_flush a ))
  | |- lvk (clear_hash ?a ) = _ => apply (eq_trans (lvk_clear_hash a ))
  | |- lvk (slide_hash ?a ) = _ => apply (eq_trans (lvk_slide_hash a ))
  | |- lvk (fill_window ?a ) = _ => apply (eq_trans (lvk_fill_window a ))
  | |- lvk (flush_block_only ?a ?x0) = _ => apply (eq_trans (lvk_flush_block_only a x0))
  | |- lvk (fst (tr_tally_lit ?a ?x0)) = _ => apply (eq_trans (lvk_tr_tally_lit a x0))
  | |- lvk (fst (tr_tally_dist ?a ?x0 ?x1)) = _ => apply (eq_trans (lvk_tr_tally_dist a x0 x1))
  | |- lvk (fst (insert_string ?a ?x0)) = _ => apply (eq_trans (lvk_insert_string a x0))
  | |- lvk (fst (read_buf ?a ?x0 ?x1)) = _ => apply (eq_trans (lvk_read_buf a x0 x1))
  | |- lvk (fst (longest_match ?a ?x0)) = _ => apply (eq_trans (lvk_longest_match a x0))
  | |- lvk (fill_window_insert ?fu ?a ?x0) = _ => apply (eq_trans (lvk_fill_window_insert fu a x0))
  | |- lvk (fst (flush_block ?a ?x0)) = _ => apply (eq_trans (lvk_flush_block a x0))
  | |- lvk (fst (deflate_tail ?a ?x0)) = _ => apply (eq_trans (lvk_deflate_tail a x0))
  | |- lvk (match ?t with pair _ _ => _ end) = lvk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hbk" in assert (H : lvk (fst t) = lvk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- lvk (fst (match ?t with pair _ _ => _ end)) = lvk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hbk" in assert (H : lvk (fst t) = lvk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- lvk (match ?o with Some _ => _ | None => _ end) = _ => destruct o; cbv beta iota
  | |- lvk (fst (match ?o with Some _ => _ | None => _ end)) = _ => destruct o; cbv beta iota
  | |- lvk (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end) = _ => destruct o; cbv beta iota
  | |- lvk (fst (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end)) = _ => destruct o; cbv beta iota
  | |- lvk (match ?o with RB_window _ => _ | RB_next_out => _ end) = _ => destruct o; cbv beta iota
  | |- lvk (fst (match ?o with RB_window _ => _ | RB_next_out => _ end)) = _ => destruct o; cbv beta iota
  | |- lvk (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end) = _ => destruct o; cbv beta iota
  | |- lvk (fst (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end)) = _ => destruct o; cbv beta iota
  | |- lvk (if ?c then _ else _) = _ => destruct c
  | |- lvk (fst (if ?c then _ else _)) = _ => destruct c
  | |- lvk ?y = lvk _ => is_var y; assumption
  end.
Ltac lvkgoD := repeat lvkgoD1.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma lvk_deflate_stored_body : forall s flush mb, lvk (fst (fst (deflate_stored_body s flush mb))) = lvk s.
Proof.
  intros. cbv beta delta [deflate_stored_body].
  (* [comment removed for export] *)
  repeat (lvkgoD1
          || lazymatch goal with
             | |- lvk (fst (fst (?a, ?b, ?c))) = _ => change (lvk (fst (fst (a, b, c)))) with (lvk a)
             | |- lvk (fst (fst (if ?c then _ else _))) = _ => destruct c
             | |- lvk (fst (fst (let x := ?t in @?E x))) = lvk ?s0 =>
                 first [ is_var t; change (lvk (fst (fst (E t))) = lvk s0); cbv beta
                       | lazymatch type of t with
                         | deflate_state => let H := fresh "Hbk" in assert (H : lvk t = lvk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
                         | _ => generalize t; let y := fresh "v" in intros y
                         end ]
             | |- lvk (fst (fst (match ?t with pair _ _ => _ end))) = lvk ?s0 =>
                 let H := fresh "Hbk" in assert (H : lvk (fst t) = lvk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
             end).
Qed.
Lemma lvk_deflate_stored_loop : forall fuel s flush mb, lvk (fst (deflate_stored_loop fuel s flush mb)) = lvk s.
Proof.
  induction fuel as [|fuel IH]; intros; [reflexivity|]. cbn [deflate_stored_loop].
  pose proof (lvk_deflate_stored_body s flush mb) as X. destruct (deflate_stored_body s flush mb) as [[s1 last] broke]. cbn [fst] in X.
  destruct broke; [exact X|]. destruct (last =? 0); [rewrite IH|]; exact X.
Qed.
Lemma lvk_deflate_stored_used : forall s used, lvk (deflate_stored_used s used) = lvk s.
Proof. intros. cbv beta delta [deflate_stored_used]. lvkgoD. Qed.
Lemma lvk_deflate_stored_fin : forall s flush, lvk (fst (deflate_stored_fin s flush)) = lvk s.
Proof. intros. cbv beta delta [deflate_stored_fin]. lvkgoD. Qed.
Lemma lvk_deflate_stored_slide : forall s hv, lvk (fst (deflate_stored_slide s hv)) = lvk s.
Proof. intros. cbv beta delta [deflate_stored_slide]. lvkgoD. Qed.

Ltac lvkgoE1 :=
  lazymatch goal with
  | |- lvk ?x = lvk ?x => reflexivity
  | |- lvk (let x := ?t in @?E x) = lvk ?s0 =>
      first [ is_var t; change (lvk (E t) = lvk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hbk" in assert (H : lvk t = lvk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- lvk (fst (let x := ?t in @?E x)) = lvk ?s0 =>
      first [ is_var t; change (lvk (fst (E t)) = lvk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hbk" in assert (H : lvk t = lvk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- lvk (fst (?a, ?b)) = _ => change (lvk (fst (a, b))) with (lvk a)
  | |- lvk (set_bi_buf ?a ?v) = _ => change (lvk (set_bi_buf a v)) with (lvk a)
  | |- lvk (set_bi_valid ?a ?v) = _ => change (lvk (set_bi_valid a v)) with (lvk a)
  | |- lvk (set_bl_count ?a ?v) = _ => change (lvk (set_bl_count a v)) with (lvk a)
  | |- lvk (set_bl_max_code ?a ?v) = _ => change (lvk (set_bl_max_code a v)) with (lvk a)
  | |- lvk (set_bl_tree_dl ?a ?v) = _ => change (lvk (set_bl_tree_dl a v)) with (lvk a)
  | |- lvk (set_bl_tree_fc ?a ?v) = _ => change (lvk (set_bl_tree_fc a v)) with (lvk a)
  | |- lvk (set_block_start ?a ?v) = _ => change (lvk (set_block_start a v)) with (lvk a)
  | |- lvk (set_d_max_code ?a ?v) = _ => change (lvk (set_d_max_code a v)) with (lvk a)
  | |- lvk (set_depth ?a ?v) = _ => change (lvk (set_depth a v)) with (lvk a)
  | |- lvk (set_dyn_dtree_dl ?a ?v) = _ => change (lvk (set_dyn_dtree_dl a v)) with (lvk a)
  | |- lvk (set_dyn_dtree_fc ?a ?v) = _ => change (lvk (set_dyn_dtree_fc a v)) with (lvk a)
  | |- lvk (set_dyn_ltree_dl ?a ?v) = _ => change (lvk (set_dyn_ltree_dl a v)) with (lvk a)
  | |- lvk (set_dyn_ltree_fc ?a ?v) = _ => change (lvk (set_dyn_ltree_fc a v)) with (lvk a)
  | |- lvk (set_good_match ?a ?v) = _ => change (lvk (set_good_match a v)) with (lvk a)
  | |- lvk (set_gzhead ?a ?v) = _ => change (lvk (set_gzhead a v)) with (lvk a)
  | |- lvk (set_gzindex ?a ?v) = _ => change (lvk (set_gzindex a v)) with (lvk a)
  | |- lvk (set_hash_bits ?a ?v) = _ => change (lvk (set_hash_bits a v)) with (lvk a)
  | |- lvk (set_hash_mask ?a ?v) = _ => change (lvk (set_hash_mask a v)) with (lvk a)
  | |- lvk (set_hash_shift ?a ?v) = _ => change (lvk (set_hash_shift a v)) with (lvk a)
  | |- lvk (set_head ?a ?v) = _ => change (lvk (set_head a v)) with (lvk a)
  | |- lvk (set_heap ?a ?v) = _ => change (lvk (set_heap a v)) with (lvk a)
  | |- lvk (set_heap_len ?a ?v) = _ => change (lvk (set_heap_len a v)) with (lvk a)
  | |- lvk (set_heap_max ?a ?v) = _ => change (lvk (set_heap_max a v)) with (lvk a)
  | |- lvk (set_high_water ?a ?v) = _ => change (lvk (set_high_water a v)) with (lvk a)
  | |- lvk (set_ins_h ?a ?v) = _ => change (lvk (set_ins_h a v)) with (lvk a)
  | |- lvk (set_insert ?a ?v) = _ => change (lvk (set_insert a v)) with (lvk a)
  | |- lvk (set_l_max_code ?a ?v) = _ => change (lvk (set_l_max_code a v)) with (lvk a)
  | |- lvk (set_last_flush ?a ?v) = _ => change (lvk (set_last_flush a v)) with (lvk a)
  | |- lvk (set_level ?a ?v) = _ => change (lvk (set_level a v)) with (lvk a)
  | |- lvk (set_lookahead ?a ?v) = _ => change (lvk (set_lookahead a v)) with (lvk a)
  | |- lvk (set_match_available ?a ?v) = _ => change (lvk (set_match_available a v)) with (lvk a)
  | |- lvk (set_match_length ?a ?v) = _ => change (lvk (set_match_length a v)) with (lvk a)
  | |- lvk (set_match_start ?a ?v) = _ => change (lvk (set_match_start a v)) with (lvk a)
  | |- lvk (set_matches ?a ?v) = _ => change (lvk (set_matches a v)) with (lvk a)
  | |- lvk (set_max_chain_length ?a ?v) = _ => change (lvk (set_max_chain_length a v)) with (lvk a)
  | |- lvk (set_max_lazy_match ?a ?v) = _ => change (lvk (set_max_lazy_match a v)) with (lvk a)
  | |- lvk (set_method ?a ?v) = _ => change (lvk (set_method a v)) with (lvk a)
  | |- lvk (set_nice_match ?a ?v) = _ => change (lvk (set_nice_match a v)) with (lvk a)
  | |- lvk (set_opt_len ?a ?v) = _ => change (lvk (set_opt_len a v)) with (lvk a)
  | |- lvk (set_pending ?a ?v) = _ => change (lvk (set_pending a v)) with (lvk a)
  | |- lvk (set_pending_buf ?a ?v) = _ => change (lvk (set_pending_buf a v)) with (lvk a)
  | |- lvk (set_pending_buf_size ?a ?v) = _ => change (lvk (set_pending_buf_size a v)) with (lvk a)
  | |- lvk (set_pending_out ?a ?v) = _ => change (lvk (set_pending_out a v)) with (lvk a)
  | |- lvk (set_prev ?a ?v) = _ => change (lvk (set_prev a v)) with (lvk a)
  | |- lvk (set_slid ?a ?v) = _ => change (lvk (set_slid a v)) with (lvk a)
  | |- lvk (set_prev_length ?a ?v) = _ => change (lvk (set_prev_length a v)) with (lvk a)
  | |- lvk (set_prev_match ?a ?v) = _ => change (lvk (set_prev_match a v)) with (lvk a)
  | |- lvk (set_static_len ?a ?v) = _ => change (lvk (set_static_len a v)) with (lvk a)
  | |- lvk (set_status ?a ?v) = _ => change (lvk (set_status a v)) with (lvk a)
  | |- lvk (set_strategy ?a ?v) = _ => change (lvk (set_strategy a v)) with (lvk a)
  | |- lvk (set_strm ?a ?v) = _ => change (lvk (set_strm a v)) with (lvk a)
  | |- lvk (set_strstart ?a ?v) = _ => change (lvk (set_strstart a v)) with (lvk a)
  | |- lvk (set_sym_end ?a ?v) = _ => change (lvk (set_sym_end a v)) with (lvk a)
  | |- lvk (set_sym_next ?a ?v) = _ => change (lvk (set_sym_next a v)) with (lvk a)
  | |- lvk (set_w_bits ?a ?v) = _ => change (lvk (set_w_bits a v)) with (lvk a)
  | |- lvk (set_w_mask ?a ?v) = _ => change (lvk (set_w_mask a v)) with (lvk a)
  | |- lvk (set_window ?a ?v) = _ => change (lvk (set_window a v)) with (lvk a)
  | |- lvk (set_window_size ?a ?v) = _ => change (lvk (set_window_size a v)) with (lvk a)
  | |- lvk (set_wrap ?a ?v) = _ => change (lvk (set_wrap a v)) with (lvk a)
  | |- lvk (put_byte ?a ?v) = _ => change (lvk (put_byte a v)) with (lvk a)
  | |- lvk (putShortMSB ?a ?v) = _ => change (lvk (putShortMSB a v)) with (lvk a)
  | |- lvk (set_tree_fc ?a ?v ?w) = _ => change (lvk (set_tree_fc a v w)) with (lvk a)
  | |- lvk (set_tree_dl ?a ?v ?w) = _ => change (lvk (set_tree_dl a v w)) with (lvk a)
  | |- lvk (set_max_code ?a ?v ?w) = _ => change (lvk (set_max_code a v w)) with (lvk a)
  | |- lvk (sym_buf_set ?a ?v ?w) = _ => change (lvk (sym_buf_set a v w)) with (lvk a)
  | |- lvk (set_Freq ?a ?v ?w ?x) = _ => change (lvk (set_Freq a v w x)) with (lvk a)
  | |- lvk (tr_flush_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (lvk_tr_flush_block a x0 x1 x2))
  | |- lvk (tr_stored_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (lvk_tr_stored_block a x0 x1 x2))
  | |- lvk (tr_align ?a ) = _ => apply (eq_trans (lvk_tr_align a ))
  | |- lvk (flush_pending ?a ) = _ => apply (eq_trans (lvk_flush_pending a ))
  | |- lvk (bi_flush ?a ) = _ => apply (eq_trans (lvk_bi_flush a ))
  | |- lvk (clear_hash ?a ) = _ => apply (eq_trans (lvk_clear_hash a ))
  | |- lvk (slide_hash ?a ) = _ => apply (eq_trans (lvk_slide_hash a ))
  | |- lvk (fill_window ?a ) = _ => apply (eq_trans (lvk_fill_window a ))
  | |- lvk (flush_block_only ?a ?x0) = _ => apply (eq_trans (lvk_flush_block_only a x0))
  | |- lvk (fst (tr_tally_lit ?a ?x0)) = _ => apply (eq_trans (lvk_tr_tally_lit a x0))
  | |- lvk (fst (tr_tally_dist ?a ?x0 ?x1)) = _ => apply (eq_trans (lvk_tr_tally_dist a x0 x1))
  | |- lvk (fst (insert_string ?a ?x0)) = _ => apply (eq_trans (lvk_insert_string a x0))
  | |- lvk (fst (read_buf ?a ?x0 ?x1)) = _ => apply (eq_trans (lvk_read_buf a x0 x1))
  | |- lvk (fst (longest_match ?a ?x0)) = _ => apply (eq_trans (lvk_longest_match a x0))
  | |- lvk (fill_window_insert ?fu ?a ?x0) = _ => apply (eq_trans (lvk_fill_window_insert fu a x0))
  | |- lvk (fst (flush_block ?a ?x0)) = _ => apply (eq_trans (lvk_flush_block a x0))
  | |- lvk (fst (deflate_tail ?a ?x0)) = _ => apply (eq_trans (lvk_deflate_tail a x0))
  | |- lvk (deflate_stored_used ?a ?x0) = _ => apply (eq_trans (lvk_deflate_stored_used a x0))
  | |- lvk (fst (deflate_stored_fin ?a ?x0)) = _ => apply (eq_trans (lvk_deflate_stored_fin a x0))
  | |- lvk (fst (deflate_stored_slide ?a ?x0)) = _ => apply (eq_trans (lvk_deflate_stored_slide a x0))
  | |- lvk (fst (deflate_stored_loop ?fu ?a ?x0 ?x1)) = _ => apply (eq_trans (lvk_deflate_stored_loop fu a x0 x1))
  | |- lvk (match ?t with pair _ _ => _ end) = lvk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hbk" in assert (H : lvk (fst t) = lvk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- lvk (fst (match ?t with pair _ _ => _ end)) = lvk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hbk" in assert (H : lvk (fst t) = lvk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- lvk (match ?o with Some _ => _ | None => _ end) = _ => destruct o; cbv beta iota
  | |- lvk (fst (match ?o with Some _ => _ | None => _ end)) = _ => destruct o; cbv beta iota
  | |- lvk (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end) = _ => destruct o; cbv beta iota
  | |- lvk (fst (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end)) = _ => destruct o; cbv beta iota
  | |- lvk (match ?o with RB_window _ => _ | RB_next_out => _ end) = _ => destruct o; cbv beta iota
  | |- lvk (fst (match ?o with RB_window _ => _ | RB_next_out => _ end)) = _ => destruct o; cbv beta iota
  | |- lvk (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end) = _ => destruct o; cbv beta iota
  | |- lvk (fst (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end)) = _ => destruct o; cbv beta iota
  | |- lvk (if ?c then _ else _) = _ => destruct c
  | |- lvk (fst (if ?c then _ else _)) = _ => destruct c
  | |- lvk ?y = lvk _ => is_var y; assumption
  end.
Ltac lvkgoE := repeat lvkgoE1.

Lemma lvk_deflate_stored_mid : forall s flush, lvk (fst (deflate_stored_mid s flush)) = lvk s.
Proof. intros. cbv beta delta [deflate_stored_mid]. lvkgoE. Qed.
Lemma lvk_deflate_stored : forall s flush, lvk (fst (deflate_stored s flush)) = lvk s.
Proof.
  intros. cbv beta delta [deflate_stored]. lvkgoE; apply (eq_trans (lvk_deflate_stored_mid _ _)); lvkgoE.
Qed.

Lemma lvk_deflate_fast_insert : forall f s, lvk (deflate_fast_insert f s) = lvk s.
Proof.
  induction f as [|f IH]; intros s; [reflexivity|]. cbn [deflate_fast_insert].
  lvkgoE; apply (eq_trans (IH _)); lvkgoE.
Qed.
Lemma lvk_deflate_slow_insert : forall f s mi, lvk (deflate_slow_insert f s mi) = lvk s.
Proof.
  induction f as [|f IH]; intros s mi; [reflexivity|]. cbn [deflate_slow_insert].
  lvkgoE; apply (eq_trans (IH _ _)); lvkgoE.
Qed.

Ltac lvkgoF1 :=
  lazymatch goal with
  | |- lvk ?x = lvk ?x => reflexivity
  | |- lvk (let x := ?t in @?E x) = lvk ?s0 =>
      first [ is_var t; change (lvk (E t) = lvk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hbk" in assert (H : lvk t = lvk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- lvk (fst (let x := ?t in @?E x)) = lvk ?s0 =>
      first [ is_var t; change (lvk (fst (E t)) = lvk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hbk" in assert (H : lvk t = lvk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- lvk (fst (?a, ?b)) = _ => change (lvk (fst (a, b))) with (lvk a)
  | |- lvk (set_bi_buf ?a ?v) = _ => change (lvk (set_bi_buf a v)) with (lvk a)
  | |- lvk (set_bi_valid ?a ?v) = _ => change (lvk (set_bi_valid a v)) with (lvk a)
  | |- lvk (set_bl_count ?a ?v) = _ => change (lvk (set_bl_count a v)) with (lvk a)
  | |- lvk (set_bl_max_code ?a ?v) = _ => change (lvk (set_bl_max_code a v)) with (lvk a)
  | |- lvk (set_bl_tree_dl ?a ?v) = _ => change (lvk (set_bl_tree_dl a v)) with (lvk a)
  | |- lvk (set_bl_tree_fc ?a ?v) = _ => change (lvk (set_bl_tree_fc a v)) with (lvk a)
  | |- lvk (set_block_start ?a ?v) = _ => change (lvk (set_block_start a v)) with (lvk a)
  | |- lvk (set_d_max_code ?a ?v) = _ => change (lvk (set_d_max_code a v)) with (lvk a)
  | |- lvk (set_depth ?a ?v) = _ => change (lvk (set_depth a v)) with (lvk a)
  | |- lvk (set_dyn_dtree_dl ?a ?v) = _ => change (lvk (set_dyn_dtree_dl a v)) with (lvk a)
  | |- lvk (set_dyn_dtree_fc ?a ?v) = _ => change (lvk (set_dyn_dtree_fc a v)) with (lvk a)
  | |- lvk (set_dyn_ltree_dl ?a ?v) = _ => change (lvk (set_dyn_ltree_dl a v)) with (lvk a)
  | |- lvk (set_dyn_ltree_fc ?a ?v) = _ => change (lvk (set_dyn_ltree_fc a v)) with (lvk a)
  | |- lvk (set_good_match ?a ?v) = _ => change (lvk (set_good_match a v)) with (lvk a)
  | |- lvk (set_gzhead ?a ?v) = _ => change (lvk (set_gzhead a v)) with (lvk a)
  | |- lvk (set_gzindex ?a ?v) = _ => change (lvk (set_gzindex a v)) with (lvk a)
  | |- lvk (set_hash_bits ?a ?v) = _ => change (lvk (set_hash_bits a v)) with (lvk a)
  | |- lvk (set_hash_mask ?a ?v) = _ => change (lvk (set_hash_mask a v)) with (lvk a)
  | |- lvk (set_hash_shift ?a ?v) = _ => change (lvk (set_hash_shift a v)) with (lvk a)
  | |- lvk (set_head ?a ?v) = _ => change (lvk (set_head a v)) with (lvk a)
  | |- lvk (set_heap ?a ?v) = _ => change (lvk (set_heap a v)) with (lvk a)
  | |- lvk (set_heap_len ?a ?v) = _ => change (lvk (set_heap_len a v)) with (lvk a)
  | |- lvk (set_heap_max ?a ?v) = _ => change (lvk (set_heap_max a v)) with (lvk a)
  | |- lvk (set_high_water ?a ?v) = _ => change (lvk (set_high_water a v)) with (lvk a)
  | |- lvk (set_ins_h ?a ?v) = _ => change (lvk (set_ins_h a v)) with (lvk a)
  | |- lvk (set_insert ?a ?v) = _ => change (lvk (set_insert a v)) with (lvk a)
  | |- lvk (set_l_max_code ?a ?v) = _ => change (lvk (set_l_max_code a v)) with (lvk a)
  | |- lvk (set_last_flush ?a ?v) = _ => change (lvk (set_last_flush a v)) with (lvk a)
  | |- lvk (set_level ?a ?v) = _ => change (lvk (set_level a v)) with (lvk a)
  | |- lvk (set_lookahead ?a ?v) = _ => change (lvk (set_lookahead a v)) with (lvk a)
  | |- lvk (set_match_available ?a ?v) = _ => change (lvk (set_match_available a v)) with (lvk a)
  | |- lvk (set_match_length ?a ?v) = _ => change (lvk (set_match_length a v)) with (lvk a)
  | |- lvk (set_match_start ?a ?v) = _ => change (lvk (set_match_start a v)) with (lvk a)
  | |- lvk (set_matches ?a ?v) = _ => change (lvk (set_matches a v)) with (lvk a)
  | |- lvk (set_max_chain_length ?a ?v) = _ => change (lvk (set_max_chain_length a v)) with (lvk a)
  | |- lvk (set_max_lazy_match ?a ?v) = _ => change (lvk (set_max_lazy_match a v)) with (lvk a)
  | |- lvk (set_method ?a ?v) = _ => change (lvk (set_method a v)) with (lvk a)
  | |- lvk (set_nice_match ?a ?v) = _ => change (lvk (set_nice_match a v)) with (lvk a)
  | |- lvk (set_opt_len ?a ?v) = _ => change (lvk (set_opt_len a v)) with (lvk a)
  | |- lvk (set_pending ?a ?v) = _ => change (lvk (set_pending a v)) with (lvk a)
  | |- lvk (set_pending_buf ?a ?v) = _ => change (lvk (set_pending_buf a v)) with (lvk a)
  | |- lvk (set_pending_buf_size ?a ?v) = _ => change (lvk (set_pending_buf_size a v)) with (lvk a)
  | |- lvk (set_pending_out ?a ?v) = _ => change (lvk (set_pending_out a v)) with (lvk a)
  | |- lvk (set_prev ?a ?v) = _ => change (lvk (set_prev a v)) with (lvk a)
  | |- lvk (set_slid ?a ?v) = _ => change (lvk (set_slid a v)) with (lvk a)
  | |- lvk (set_prev_length ?a ?v) = _ => change (lvk (set_prev_length a v)) with (lvk a)
  | |- lvk (set_prev_match ?a ?v) = _ => change (lvk (set_prev_match a v)) with (lvk a)
  | |- lvk (set_static_len ?a ?v) = _ => change (lvk (set_static_len a v)) with (lvk a)
  | |- lvk (set_status ?a ?v) = _ => change (lvk (set_status a v)) with (lvk a)
  | |- lvk (set_strategy ?a ?v) = _ => change (lvk (set_strategy a v)) with (lvk a)
  | |- lvk (set_strm ?a ?v) = _ => change (lvk (set_strm a v)) with (lvk a)
  | |- lvk (set_strstart ?a ?v) = _ => change (lvk (set_strstart a v)) with (lvk a)
  | |- lvk (set_sym_end ?a ?v) = _ => change (lvk (set_sym_end a v)) with (lvk a)
  | |- lvk (set_sym_next ?a ?v) = _ => change (lvk (set_sym_next a v)) with (lvk a)
  | |- lvk (set_w_bits ?a ?v) = _ => change (lvk (set_w_bits a v)) with (lvk a)
  | |- lvk (set_w_mask ?a ?v) = _ => change (lvk (set_w_mask a v)) with (lvk a)
  | |- lvk (set_window ?a ?v) = _ => change (lvk (set_window a v)) with (lvk a)
  | |- lvk (set_window_size ?a ?v) = _ => change (lvk (set_window_size a v)) with (lvk a)
  | |- lvk (set_wrap ?a ?v) = _ => change (lvk (set_wrap a v)) with (lvk a)
  | |- lvk (put_byte ?a ?v) = _ => change (lvk (put_byte a v)) with (lvk a)
  | |- lvk (putShortMSB ?a ?v) = _ => change (lvk (putShortMSB a v)) with (lvk a)
  | |- lvk (set_tree_fc ?a ?v ?w) = _ => change (lvk (set_tree_fc a v w)) with (lvk a)
  | |- lvk (set_tree_dl ?a ?v ?w) = _ => change (lvk (set_tree_dl a v w)) with (lvk a)
  | |- lvk (set_max_code ?a ?v ?w) = _ => change (lvk (set_max_code a v w)) with (lvk a)
  | |- lvk (sym_buf_set ?a ?v ?w) = _ => change (lvk (sym_buf_set a v w)) with (lvk a)
  | |- lvk (set_Freq ?a ?v ?w ?x) = _ => change (lvk (set_Freq a v w x)) with (lvk a)
  | |- lvk (tr_flush_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (lvk_tr_flush_block a x0 x1 x2))
  | |- lvk (tr_stored_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (lvk_tr_stored_block a x0 x1 x2))
  | |- lvk (tr_align ?a ) = _ => apply (eq_trans (lvk_tr_align a ))
  | |- lvk (flush_pending ?a ) = _ => apply (eq_trans (lvk_flush_pending a ))
  | |- lvk (bi_flush ?a ) = _ => apply (eq_trans (lvk_bi_flush a ))
  | |- lvk (clear_hash ?a ) = _ => apply (eq_trans (lvk_clear_hash a ))
  | |- lvk (slide_hash ?a ) = _ => apply (eq_trans (lvk_slide_hash a ))
  | |- lvk (fill_window ?a ) = _ => apply (eq_trans (lvk_fill_window a ))
  | |- lvk (flush_block_only ?a ?x0) = _ => apply (eq_trans (lvk_flush_block_only a x0))
  | |- lvk (fst (tr_tally_lit ?a ?x0)) = _ => apply (eq_trans (lvk_tr_tally_lit a x0))
  | |- lvk (fst (tr_tally_dist ?a ?x0 ?x1)) = _ => apply (eq_trans (lvk_tr_tally_dist a x0 x1))
  | |- lvk (fst (insert_string ?a ?x0)) = _ => apply (eq_trans (lvk_insert_string a x0))
  | |- lvk (fst (read_buf ?a ?x0 ?x1)) = _ => apply (eq_trans (lvk_read_buf a x0 x1))
  | |- lvk (fst (longest_match ?a ?x0)) = _ => apply (eq_trans (lvk_longest_match a x0))
  | |- lvk (fill_window_insert ?fu ?a ?x0) = _ => apply (eq_trans (lvk_fill_window_insert fu a x0))
  | |- lvk (fst (flush_block ?a ?x0)) = _ => apply (eq_trans (lvk_flush_block a x0))
  | |- lvk (fst (deflate_tail ?a ?x0)) = _ => apply (eq_trans (lvk_deflate_tail a x0))
  | |- lvk (deflate_stored_used ?a ?x0) = _ => apply (eq_trans (lvk_deflate_stored_used a x0))
  | |- lvk (fst (deflate_stored_fin ?a ?x0)) = _ => apply (eq_trans (lvk_deflate_stored_fin a x0))
  | |- lvk (fst (deflate_stored_slide ?a ?x0)) = _ => apply (eq_trans (lvk_deflate_stored_slide a x0))
  | |- lvk (fst (deflate_stored_loop ?fu ?a ?x0 ?x1)) = _ => apply (eq_trans (lvk_deflate_stored_loop fu a x0 x1))
  | |- lvk (deflate_fast_insert ?fu ?a) = _ => apply (eq_trans (lvk_deflate_fast_insert fu a))
  | |- lvk (deflate_slow_insert ?fu ?a ?x0) = _ => apply (eq_trans (lvk_deflate_slow_insert fu a x0))
  | |- lvk (match ?t with pair _ _ => _ end) = lvk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hbk" in assert (H : lvk (fst t) = lvk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- lvk (fst (match ?t with pair _ _ => _ end)) = lvk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hbk" in assert (H : lvk (fst t) = lvk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- lvk (match ?o with Some _ => _ | None => _ end) = _ => destruct o; cbv beta iota
  | |- lvk (fst (match ?o with Some _ => _ | None => _ end)) = _ => destruct o; cbv beta iota
  | |- lvk (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end) = _ => destruct o; cbv beta iota
  | |- lvk (fst (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end)) = _ => destruct o; cbv beta iota
  | |- lvk (match ?o with RB_window _ => _ | RB_next_out => _ end) = _ => destruct o; cbv beta iota
  | |- lvk (fst (match ?o with RB_window _ => _ | RB_next_out => _ end)) = _ => destruct o; cbv beta iota
  | |- lvk (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end) = _ => destruct o; cbv beta iota
  | |- lvk (fst (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end)) = _ => destruct o; cbv beta iota
  | |- lvk (if ?c then _ else _) = _ => destruct c
  | |- lvk (fst (if ?c then _ else _)) = _ => destruct c
  | |- lvk ?y = lvk _ => is_var y; assumption
  end.
Ltac lvkgoF := repeat lvkgoF1.

Lemma lvk_deflate_fast_body : forall s flush, lvk (fst (deflate_fast_body s flush)) = lvk s.
Proof. intros. cbv beta delta [deflate_fast_body]. lvkgoF. Qed.
Lemma lvk_deflate_slow_body : forall s flush, lvk (fst (deflate_slow_body s flush)) = lvk s.
Proof. intros. cbv beta delta [deflate_slow_body]. lvkgoF. Qed.
Lemma lvk_deflate_huff_body : forall s flush, lvk (fst (deflate_huff_body s flush)) = lvk s.
Proof. intros. cbv beta delta [deflate_huff_body]. lvkgoF. Qed.
Lemma lvk_deflate_rle_body : forall s flush, lvk (fst (deflate_rle_body s flush)) = lvk s.
Proof. intros. cbv beta delta [deflate_rle_body]. lvkgoF. Qed.

Lemma lvk_deflate_fast_loop : forall fuel s flush, lvk (fst (deflate_fast_loop fuel s flush)) = lvk s.
Proof.
  induction fuel as [|fuel IH]; intros; [reflexivity|]. cbn [deflate_fast_loop].
  pose proof (lvk_deflate_fast_body s flush) as X. destruct (deflate_fast_body s flush) as [s1 o]. cbn [fst] in X.
  destruct o; cbn [fst]; [rewrite IH; exact X | exact X | exact X].
Qed.
Lemma lvk_deflate_slow_loop : forall fuel s flush, lvk (fst (deflate_slow_loop fuel s flush)) = lvk s.
Proof.
  induction fuel as [|fuel IH]; intros; [reflexivity|]. cbn [deflate_slow_loop].
  pose proof (lvk_deflate_slow_body s flush) as X. destruct (deflate_slow_body s flush) as [s1 o]. cbn [fst] in X.
  destruct o; cbn [fst]; [rewrite IH; exact X | exact X | exact X].
Qed.
Lemma lvk_deflate_huff_loop : forall fuel s flush, lvk (fst (deflate_huff_loop fuel s flush)) = lvk s.
Proof.
  induction fuel as [|fuel IH]; intros; [reflexivity|]. cbn [deflate_huff_loop].
  pose proof (lvk_deflate_huff_body s flush) as X. destruct (deflate_huff_body s flush) as [s1 o]. cbn [fst] in X.
  destruct o; cbn [fst]; [rewrite IH; exact X | exact X | exact X].
Qed.
Lemma lvk_deflate_rle_loop : forall fuel s flush, lvk (fst (deflate_rle_loop fuel s flush)) = lvk s.
Proof.
  induction fuel as [|fuel IH]; intros; [reflexivity|]. cbn [deflate_rle_loop].
  pose proof (lvk_deflate_rle_body s flush) as X. destruct (deflate_rle_body s flush) as [s1 o]. cbn [fst] in X.
  destruct o; cbn [fst]; [rewrite IH; exact X | exact X | exact X].
Qed.

Ltac lvkgoG1 :=
  lazymatch goal with
  | |- lvk ?x = lvk ?x => reflexivity
  | |- lvk (let x := ?t in @?E x) = lvk ?s0 =>
      first [ is_var t; change (lvk (E t) = lvk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hbk" in assert (H : lvk t = lvk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- lvk (fst (let x := ?t in @?E x)) = lvk ?s0 =>
      first [ is_var t; change (lvk (fst (E t)) = lvk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hbk" in assert (H : lvk t = lvk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- lvk (fst (?a, ?b)) = _ => change (lvk (fst (a, b))) with (lvk a)
  | |- lvk (set_bi_buf ?a ?v) = _ => change (lvk (set_bi_buf a v)) with (lvk a)
  | |- lvk (set_bi_valid ?a ?v) = _ => change (lvk (set_bi_valid a v)) with (lvk a)
  | |- lvk (set_bl_count ?a ?v) = _ => change (lvk (set_bl_count a v)) with (lvk a)
  | |- lvk (set_bl_max_code ?a ?v) = _ => change (lvk (set_bl_max_code a v)) with (lvk a)
  | |- lvk (set_bl_tree_dl ?a ?v) = _ => change (lvk (set_bl_tree_dl a v)) with (lvk a)
  | |- lvk (set_bl_tree_fc ?a ?v) = _ => change (lvk (set_bl_tree_fc a v)) with (lvk a)
  | |- lvk (set_block_start ?a ?v) = _ => change (lvk (set_block_start a v)) with (lvk a)
  | |- lvk (set_d_max_code ?a ?v) = _ => change (lvk (set_d_max_code a v)) with (lvk a)
  | |- lvk (set_depth ?a ?v) = _ => change (lvk (set_depth a v)) with (lvk a)
  | |- lvk (set_dyn_dtree_dl ?a ?v) = _ => change (lvk (set_dyn_dtree_dl a v)) with (lvk a)
  | |- lvk (set_dyn_dtree_fc ?a ?v) = _ => change (lvk (set_dyn_dtree_fc a v)) with (lvk a)
  | |- lvk (set_dyn_ltree_dl ?a ?v) = _ => change (lvk (set_dyn_ltree_dl a v)) with (lvk a)
  | |- lvk (set_dyn_ltree_fc ?a ?v) = _ => change (lvk (set_dyn_ltree_fc a v)) with (lvk a)
  | |- lvk (set_good_match ?a ?v) = _ => change (lvk (set_good_match a v)) with (lvk a)
  | |- lvk (set_gzhead ?a ?v) = _ => change (lvk (set_gzhead a v)) with (lvk a)
  | |- lvk (set_gzindex ?a ?v) = _ => change (lvk (set_gzindex a v)) with (lvk a)
  | |- lvk (set_hash_bits ?a ?v) = _ => change (lvk (set_hash_bits a v)) with (lvk a)
  | |- lvk (set_hash_mask ?a ?v) = _ => change (lvk (set_hash_mask a v)) with (lvk a)
  | |- lvk (set_hash_shift ?a ?v) = _ => change (lvk (set_hash_shift a v)) with (lvk a)
  | |- lvk (set_head ?a ?v) = _ => change (lvk (set_head a v)) with (lvk a)
  | |- lvk (set_heap ?a ?v) = _ => change (lvk (set_heap a v)) with (lvk a)
  | |- lvk (set_heap_len ?a ?v) = _ => change (lvk (set_heap_len a v)) with (lvk a)
  | |- lvk (set_heap_max ?a ?v) = _ => change (lvk (set_heap_max a v)) with (lvk a)
  | |- lvk (set_high_water ?a ?v) = _ => change (lvk (set_high_water a v)) with (lvk a)
  | |- lvk (set_ins_h ?a ?v) = _ => change (lvk (set_ins_h a v)) with (lvk a)
  | |- lvk (set_insert ?a ?v) = _ => change (lvk (set_insert a v)) with (lvk a)
  | |- lvk (set_l_max_code ?a ?v) = _ => change (lvk (set_l_max_code a v)) with (lvk a)
  | |- lvk (set_last_flush ?a ?v) = _ => change (lvk (set_last_flush a v)) with (lvk a)
  | |- lvk (set_level ?a ?v) = _ => change (lvk (set_level a v)) with (lvk a)
  | |- lvk (set_lookahead ?a ?v) = _ => change (lvk (set_lookahead a v)) with (lvk a)
  | |- lvk (set_match_available ?a ?v) = _ => change (lvk (set_match_available a v)) with (lvk a)
  | |- lvk (set_match_length ?a ?v) = _ => change (lvk (set_match_length a v)) with (lvk a)
  | |- lvk (set_match_start ?a ?v) = _ => change (lvk (set_match_start a v)) with (lvk a)
  | |- lvk (set_matches ?a ?v) = _ => change (lvk (set_matches a v)) with (lvk a)
  | |- lvk (set_max_chain_length ?a ?v) = _ => change (lvk (set_max_chain_length a v)) with (lvk a)
  | |- lvk (set_max_lazy_match ?a ?v) = _ => change (lvk (set_max_lazy_match a v)) with (lvk a)
  | |- lvk (set_method ?a ?v) = _ => change (lvk (set_method a v)) with (lvk a)
  | |- lvk (set_nice_match ?a ?v) = _ => change (lvk (set_nice_match a v)) with (lvk a)
  | |- lvk (set_opt_len ?a ?v) = _ => change (lvk (set_opt_len a v)) with (lvk a)
  | |- lvk (set_pending ?a ?v) = _ => change (lvk (set_pending a v)) with (lvk a)
  | |- lvk (set_pending_buf ?a ?v) = _ => change (lvk (set_pending_buf a v)) with (lvk a)
  | |- lvk (set_pending_buf_size ?a ?v) = _ => change (lvk (set_pending_buf_size a v)) with (lvk a)
  | |- lvk (set_pending_out ?a ?v) = _ => change (lvk (set_pending_out a v)) with (lvk a)
  | |- lvk (set_prev ?a ?v) = _ => change (lvk (set_prev a v)) with (lvk a)
  | |- lvk (set_slid ?a ?v) = _ => change (lvk (set_slid a v)) with (lvk a)
  | |- lvk (set_prev_length ?a ?v) = _ => change (lvk (set_prev_length a v)) with (lvk a)
  | |- lvk (set_prev_match ?a ?v) = _ => change (lvk (set_prev_match a v)) with (lvk a)
  | |- lvk (set_static_len ?a ?v) = _ => change (lvk (set_static_len a v)) with (lvk a)
  | |- lvk (set_status ?a ?v) = _ => change (lvk (set_status a v)) with (lvk a)
  | |- lvk (set_strategy ?a ?v) = _ => change (lvk (set_strategy a v)) with (lvk a)
  | |- lvk (set_strm ?a ?v) = _ => change (lvk (set_strm a v)) with (lvk a)
  | |- lvk (set_strstart ?a ?v) = _ => change (lvk (set_strstart a v)) with (lvk a)
  | |- lvk (set_sym_end ?a ?v) = _ => change (lvk (set_sym_end a v)) with (lvk a)
  | |- lvk (set_sym_next ?a ?v) = _ => change (lvk (set_sym_next a v)) with (lvk a)
  | |- lvk (set_w_bits ?a ?v) = _ => change (lvk (set_w_bits a v)) with (lvk a)
  | |- lvk (set_w_mask ?a ?v) = _ => change (lvk (set_w_mask a v)) with (lvk a)
  | |- lvk (set_window ?a ?v) = _ => change (lvk (set_window a v)) with (lvk a)
  | |- lvk (set_window_size ?a ?v) = _ => change (lvk (set_window_size a v)) with (lvk a)
  | |- lvk (set_wrap ?a ?v) = _ => change (lvk (set_wrap a v)) with (lvk a)
  | |- lvk (put_byte ?a ?v) = _ => change (lvk (put_byte a v)) with (lvk a)
  | |- lvk (putShortMSB ?a ?v) = _ => change (lvk (putShortMSB a v)) with (lvk a)
  | |- lvk (set_tree_fc ?a ?v ?w) = _ => change (lvk (set_tree_fc a v w)) with (lvk a)
  | |- lvk (set_tree_dl ?a ?v ?w) = _ => change (lvk (set_tree_dl a v w)) with (lvk a)
  | |- lvk (set_max_code ?a ?v ?w) = _ => change (lvk (set_max_code a v w)) with (lvk a)
  | |- lvk (sym_buf_set ?a ?v ?w) = _ => change (lvk (sym_buf_set a v w)) with (lvk a)
  | |- lvk (set_Freq ?a ?v ?w ?x) = _ => change (lvk (set_Freq a v w x)) with (lvk a)
  | |- lvk (tr_flush_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (lvk_tr_flush_block a x0 x1 x2))
  | |- lvk (tr_stored_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (lvk_tr_stored_block a x0 x1 x2))
  | |- lvk (tr_align ?a ) = _ => apply (eq_trans (lvk_tr_align a ))
  | |- lvk (flush_pending ?a ) = _ => apply (eq_trans (lvk_flush_pending a ))
  | |- lvk (bi_flush ?a ) = _ => apply (eq_trans (lvk_bi_flush a ))
  | |- lvk (clear_hash ?a ) = _ => apply (eq_trans (lvk_clear_hash a ))
  | |- lvk (slide_hash ?a ) = _ => apply (eq_trans (lvk_slide_hash a ))
  | |- lvk (fill_window ?a ) = _ => apply (eq_trans (lvk_fill_window a ))
  | |- lvk (flush_block_only ?a ?x0) = _ => apply (eq_trans (lvk_flush_block_only a x0))
  | |- lvk (fst (tr_tally_lit ?a ?x0)) = _ => apply (eq_trans (lvk_tr_tally_lit a x0))
  | |- lvk (fst (tr_tally_dist ?a ?x0 ?x1)) = _ => apply (eq_trans (lvk_tr_tally_dist a x0 x1))
  | |- lvk (fst (insert_string ?a ?x0)) = _ => apply (eq_trans (lvk_insert_string a x0))
  | |- lvk (fst (read_buf ?a ?x0 ?x1)) = _ => apply (eq_trans (lvk_read_buf a x0 x1))
  | |- lvk (fst (longest_match ?a ?x0)) = _ => apply (eq_trans (lvk_longest_match a x0))
  | |- lvk (fill_window_insert ?fu ?a ?x0) = _ => apply (eq_trans (lvk_fill_window_insert fu a x0))
  | |- lvk (fst (flush_block ?a ?x0)) = _ => apply (eq_trans (lvk_flush_block a x0))
  | |- lvk (fst (deflate_tail ?a ?x0)) = _ => apply (eq_trans (lvk_deflate_tail a x0))
  | |- lvk (deflate_stored_used ?a ?x0) = _ => apply (eq_trans (lvk_deflate_stored_used a x0))
  | |- lvk (fst (deflate_stored_fin ?a ?x0)) = _ => apply (eq_trans (lvk_deflate_stored_fin a x0))
  | |- lvk (fst (deflate_stored_slide ?a ?x0)) = _ => apply (eq_trans (lvk_deflate_stored_slide a x0))
  | |- lvk (fst (deflate_stored_loop ?fu ?a ?x0 ?x1)) = _ => apply (eq_trans (lvk_deflate_stored_loop fu a x0 x1))
  | |- lvk (deflate_fast_insert ?fu ?a) = _ => apply (eq_trans (lvk_deflate_fast_insert fu a))
  | |- lvk (deflate_slow_insert ?fu ?a ?x0) = _ => apply (eq_trans (lvk_deflate_slow_insert fu a x0))
  | |- lvk (fst (deflate_fast_loop ?fu ?a ?x0)) = _ => apply (eq_trans (lvk_deflate_fast_loop fu a x0))
  | |- lvk (fst (deflate_slow_loop ?fu ?a ?x0)) = _ => apply (eq_trans (lvk_deflate_slow_loop fu a x0))
  | |- lvk (fst (deflate_huff_loop ?fu ?a ?x0)) = _ => apply (eq_trans (lvk_deflate_huff_loop fu a x0))
  | |- lvk (fst (deflate_rle_loop ?fu ?a ?x0)) = _ => apply (eq_trans (lvk_deflate_rle_loop fu a x0))
  | |- lvk (fst (deflate_stored ?a ?x0)) = _ => apply (eq_trans (lvk_deflate_stored a x0))
  | |- lvk (match ?t with pair _ _ => _ end) = lvk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hbk" in assert (H : lvk (fst t) = lvk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- lvk (fst (match ?t with pair _ _ => _ end)) = lvk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hbk" in assert (H : lvk (fst t) = lvk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- lvk (match ?o with Some _ => _ | None => _ end) = _ => destruct o; cbv beta iota
  | |- lvk (fst (match ?o with Some _ => _ | None => _ end)) = _ => destruct o; cbv beta iota
  | |- lvk (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end) = _ => destruct o; cbv beta iota
  | |- lvk (fst (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end)) = _ => destruct o; cbv beta iota
  | |- lvk (match ?o with RB_window _ => _ | RB_next_out => _ end) = _ => destruct o; cbv beta iota
  | |- lvk (fst (match ?o with RB_window _ => _ | RB_next_out => _ end)) = _ => destruct o; cbv beta iota
  | |- lvk (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end) = _ => destruct o; cbv beta iota
  | |- lvk (fst (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end)) = _ => destruct o; cbv beta iota
  | |- lvk (if ?c then _ else _) = _ => destruct c
  | |- lvk (fst (if ?c then _ else _)) = _ => destruct c
  | |- lvk ?y = lvk _ => is_var y; assumption
  end.
Ltac lvkgoG := repeat lvkgoG1.

Lemma lvk_deflate_fast : forall s flush, lvk (fst (deflate_fast s flush)) = lvk s.
Proof. intros. cbv beta delta [deflate_fast]. lvkgoG. Qed.
Lemma lvk_deflate_slow : forall s flush, lvk (fst (deflate_slow s flush)) = lvk s.
Proof. intros. cbv beta delta [deflate_slow]. lvkgoG. Qed.
Lemma lvk_deflate_huff : forall s flush, lvk (fst (deflate_huff s flush)) = lvk s.
Proof. intros. cbv beta delta [deflate_huff]. lvkgoG. Qed.
Lemma lvk_deflate_rle : forall s flush, lvk (fst (deflate_rle s flush)) = lvk s.
Proof. intros. cbv beta delta [deflate_rle]. lvkgoG. Qed.
Lemma lvk_run_compress_func : forall s flush, lvk (fst (run_compress_func s flush)) = lvk s.
Proof.
  intros. cbv beta delta [run_compress_func].
  destruct (_ =? 0); [apply lvk_deflate_stored|]. destruct (_ =? _); [apply lvk_deflate_huff|].
  destruct (_ =? _); [apply lvk_deflate_rle|]. destruct (_ <=? _); [apply lvk_deflate_fast | apply lvk_deflate_slow].
Qed.
Lemma lvk_err_return : forall s e, lvk (fst (err_return s e)) = lvk s.
Proof. reflexivity. Qed.
Lemma lvk_deflate_zlib_header : forall s, lvk (fst (deflate_zlib_header s)) = lvk s.
Proof. intros. cbv beta delta [deflate_zlib_header]. lvkgoG. Qed.
Lemma lvk_deflate_gzip_header : forall s, lvk (fst (deflate_gzip_header s)) = lvk s.
Proof. intros. cbv beta delta [deflate_gzip_header]. lvkgoG. Qed.
Lemma lvk_deflate_trailer : forall s, lvk (fst (deflate_trailer s)) = lvk s.
Proof. intros. cbv beta delta [deflate_trailer]. lvkgoG. Qed.

Ltac lvkgoH1 :=
  lazymatch goal with
  | |- lvk ?x = lvk ?x => reflexivity
  | |- lvk (let x := ?t in @?E x) = lvk ?s0 =>
      first [ is_var t; change (lvk (E t) = lvk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hbk" in assert (H : lvk t = lvk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- lvk (fst (let x := ?t in @?E x)) = lvk ?s0 =>
      first [ is_var t; change (lvk (fst (E t)) = lvk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hbk" in assert (H : lvk t = lvk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- lvk (fst (?a, ?b)) = _ => change (lvk (fst (a, b))) with (lvk a)
  | |- lvk (set_bi_buf ?a ?v) = _ => change (lvk (set_bi_buf a v)) with (lvk a)
  | |- lvk (set_bi_valid ?a ?v) = _ => change (lvk (set_bi_valid a v)) with (lvk a)
  | |- lvk (set_bl_count ?a ?v) = _ => change (lvk (set_bl_count a v)) with (lvk a)
  | |- lvk (set_bl_max_code ?a ?v) = _ => change (lvk (set_bl_max_code a v)) with (lvk a)
  | |- lvk (set_bl_tree_dl ?a ?v) = _ => change (lvk (set_bl_tree_dl a v)) with (lvk a)
  | |- lvk (set_bl_tree_fc ?a ?v) = _ => change (lvk (set_bl_tree_fc a v)) with (lvk a)
  | |- lvk (set_block_start ?a ?v) = _ => change (lvk (set_block_start a v)) with (lvk a)
  | |- lvk (set_d_max_code ?a ?v) = _ => change (lvk (set_d_max_code a v)) with (lvk a)
  | |- lvk (set_depth ?a ?v) = _ => change (lvk (set_depth a v)) with (lvk a)
  | |- lvk (set_dyn_dtree_dl ?a ?v) = _ => change (lvk (set_dyn_dtree_dl a v)) with (lvk a)
  | |- lvk (set_dyn_dtree_fc ?a ?v) = _ => change (lvk (set_dyn_dtree_fc a v)) with (lvk a)
  | |- lvk (set_dyn_ltree_dl ?a ?v) = _ => change (lvk (set_dyn_ltree_dl a v)) with (lvk a)
  | |- lvk (set_dyn_ltree_fc ?a ?v) = _ => change (lvk (set_dyn_ltree_fc a v)) with (lvk a)
  | |- lvk (set_good_match ?a ?v) = _ => change (lvk (set_good_match a v)) with (lvk a)
  | |- lvk (set_gzhead ?a ?v) = _ => change (lvk (set_gzhead a v)) with (lvk a)
  | |- lvk (set_gzindex ?a ?v) = _ => change (lvk (set_gzindex a v)) with (lvk a)
  | |- lvk (set_hash_bits ?a ?v) = _ => change (lvk (set_hash_bits a v)) with (lvk a)
  | |- lvk (set_hash_mask ?a ?v) = _ => change (lvk (set_hash_mask a v)) with (lvk a)
  | |- lvk (set_hash_shift ?a ?v) = _ => change (lvk (set_hash_shift a v)) with (lvk a)
  | |- lvk (set_head ?a ?v) = _ => change (lvk (set_head a v)) with (lvk a)
  | |- lvk (set_heap ?a ?v) = _ => change (lvk (set_heap a v)) with (lvk a)
  | |- lvk (set_heap_len ?a ?v) = _ => change (lvk (set_heap_len a v)) with (lvk a)
  | |- lvk (set_heap_max ?a ?v) = _ => change (lvk (set_heap_max a v)) with (lvk a)
  | |- lvk (set_high_water ?a ?v) = _ => change (lvk (set_high_water a v)) with (lvk a)
  | |- lvk (set_ins_h ?a ?v) = _ => change (lvk (set_ins_h a v)) with (lvk a)
  | |- lvk (set_insert ?a ?v) = _ => change (lvk (set_insert a v)) with (lvk a)
  | |- lvk (set_l_max_code ?a ?v) = _ => change (lvk (set_l_max_code a v)) with (lvk a)
  | |- lvk (set_last_flush ?a ?v) = _ => change (lvk (set_last_flush a v)) with (lvk a)
  | |- lvk (set_level ?a ?v) = _ => change (lvk (set_level a v)) with (lvk a)
  | |- lvk (set_lookahead ?a ?v) = _ => change (lvk (set_lookahead a v)) with (lvk a)
  | |- lvk (set_match_available ?a ?v) = _ => change (lvk (set_match_available a v)) with (lvk a)
  | |- lvk (set_match_length ?a ?v) = _ => change (lvk (set_match_length a v)) with (lvk a)
  | |- lvk (set_match_start ?a ?v) = _ => change (lvk (set_match_start a v)) with (lvk a)
  | |- lvk (set_matches ?a ?v) = _ => change (lvk (set_matches a v)) with (lvk a)
  | |- lvk (set_max_chain_length ?a ?v) = _ => change (lvk (set_max_chain_length a v)) with (lvk a)
  | |- lvk (set_max_lazy_match ?a ?v) = _ => change (lvk (set_max_lazy_match a v)) with (lvk a)
  | |- lvk (set_method ?a ?v) = _ => change (lvk (set_method a v)) with (lvk a)
  | |- lvk (set_nice_match ?a ?v) = _ => change (lvk (set_nice_match a v)) with (lvk a)
  | |- lvk (set_opt_len ?a ?v) = _ => change (lvk (set_opt_len a v)) with (lvk a)
  | |- lvk (set_pending ?a ?v) = _ => change (lvk (set_pending a v)) with (lvk a)
  | |- lvk (set_pending_buf ?a ?v) = _ => change (lvk (set_pending_buf a v)) with (lvk a)
  | |- lvk (set_pending_buf_size ?a ?v) = _ => change (lvk (set_pending_buf_size a v)) with (lvk a)
  | |- lvk (set_pending_out ?a ?v) = _ => change (lvk (set_pending_out a v)) with (lvk a)
  | |- lvk (set_prev ?a ?v) = _ => change (lvk (set_prev a v)) with (lvk a)
  | |- lvk (set_slid ?a ?v) = _ => change (lvk (set_slid a v)) with (lvk a)
  | |- lvk (set_prev_length ?a ?v) = _ => change (lvk (set_prev_length a v)) with (lvk a)
  | |- lvk (set_prev_match ?a ?v) = _ => change (lvk (set_prev_match a v)) with (lvk a)
  | |- lvk (set_static_len ?a ?v) = _ => change (lvk (set_static_len a v)) with (lvk a)
  | |- lvk (set_status ?a ?v) = _ => change (lvk (set_status a v)) with (lvk a)
  | |- lvk (set_strategy ?a ?v) = _ => change (lvk (set_strategy a v)) with (lvk a)
  | |- lvk (set_strm ?a ?v) = _ => change (lvk (set_strm a v)) with (lvk a)
  | |- lvk (set_strstart ?a ?v) = _ => change (lvk (set_strstart a v)) with (lvk a)
  | |- lvk (set_sym_end ?a ?v) = _ => change (lvk (set_sym_end a v)) with (lvk a)
  | |- lvk (set_sym_next ?a ?v) = _ => change (lvk (set_sym_next a v)) with (lvk a)
  | |- lvk (set_w_bits ?a ?v) = _ => change (lvk (set_w_bits a v)) with (lvk a)
  | |- lvk (set_w_mask ?a ?v) = _ => change (lvk (set_w_mask a v)) with (lvk a)
  | |- lvk (set_window ?a ?v) = _ => change (lvk (set_window a v)) with (lvk a)
  | |- lvk (set_window_size ?a ?v) = _ => change (lvk (set_window_size a v)) with (lvk a)
  | |- lvk (set_wrap ?a ?v) = _ => change (lvk (set_wrap a v)) with (lvk a)
  | |- lvk (put_byte ?a ?v) = _ => change (lvk (put_byte a v)) with (lvk a)
  | |- lvk (putShortMSB ?a ?v) = _ => change (lvk (putShortMSB a v)) with (lvk a)
  | |- lvk (set_tree_fc ?a ?v ?w) = _ => change (lvk (set_tree_fc a v w)) with (lvk a)
  | |- lvk (set_tree_dl ?a ?v ?w) = _ => change (lvk (set_tree_dl a v w)) with (lvk a)
  | |- lvk (set_max_code ?a ?v ?w) = _ => change (lvk (set_max_code a v w)) with (lvk a)
  | |- lvk (sym_buf_set ?a ?v ?w) = _ => change (lvk (sym_buf_set a v w)) with (lvk a)
  | |- lvk (set_Freq ?a ?v ?w ?x) = _ => change (lvk (set_Freq a v w x)) with (lvk a)
  | |- lvk (tr_flush_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (lvk_tr_flush_block a x0 x1 x2))
  | |- lvk (tr_stored_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (lvk_tr_stored_block a x0 x1 x2))
  | |- lvk (tr_align ?a ) = _ => apply (eq_trans (lvk_tr_align a ))
  | |- lvk (flush_pending ?a ) = _ => apply (eq_trans (lvk_flush_pending a ))
  | |- lvk (bi_flush ?a ) = _ => apply (eq_trans (lvk_bi_flush a ))
  | |- lvk (clear_hash ?a ) = _ => apply (eq_trans (lvk_clear_hash a ))
  | |- lvk (slide_hash ?a ) = _ => apply (eq_trans (lvk_slide_hash a ))
  | |- lvk (fill_window ?a ) = _ => apply (eq_trans (lvk_fill_window a ))
  | |- lvk (flush_block_only ?a ?x0) = _ => apply (eq_trans (lvk_flush_block_only a x0))
  | |- lvk (fst (tr_tally_lit ?a ?x0)) = _ => apply (eq_trans (lvk_tr_tally_lit a x0))
  | |- lvk (fst (tr_tally_dist ?a ?x0 ?x1)) = _ => apply (eq_trans (lvk_tr_tally_dist a x0 x1))
  | |- lvk (fst (insert_string ?a ?x0)) = _ => apply (eq_trans (lvk_insert_string a x0))
  | |- lvk (fst (read_buf ?a ?x0 ?x1)) = _ => apply (eq_trans (lvk_read_buf a x0 x1))
  | |- lvk (fst (longest_match ?a ?x0)) = _ => apply (eq_trans (lvk_longest_match a x0))
  | |- lvk (fill_window_insert ?fu ?a ?x0) = _ => apply (eq_trans (lvk_fill_window_insert fu a x0))
  | |- lvk (fst (flush_block ?a ?x0)) = _ => apply (eq_trans (lvk_flush_block a x0))
  | |- lvk (fst (deflate_tail ?a ?x0)) = _ => apply (eq_trans (lvk_deflate_tail a x0))
  | |- lvk (deflate_stored_used ?a ?x0) = _ => apply (eq_trans (lvk_deflate_stored_used a x0))
  | |- lvk (fst (deflate_stored_fin ?a ?x0)) = _ => apply (eq_trans (lvk_deflate_stored_fin a x0))
  | |- lvk (fst (deflate_stored_slide ?a ?x0)) = _ => apply (eq_trans (lvk_deflate_stored_slide a x0))
  | |- lvk (fst (deflate_stored_loop ?fu ?a ?x0 ?x1)) = _ => apply (eq_trans (lvk_deflate_stored_loop fu a x0 x1))
  | |- lvk (deflate_fast_insert ?fu ?a) = _ => apply (eq_trans (lvk_deflate_fast_insert fu a))
  | |- lvk (deflate_slow_insert ?fu ?a ?x0) = _ => apply (eq_trans (lvk_deflate_slow_insert fu a x0))
  | |- lvk (fst (deflate_fast_loop ?fu ?a ?x0)) = _ => apply (eq_trans (lvk_deflate_fast_loop fu a x0))
  | |- lvk (fst (deflate_slow_loop ?fu ?a ?x0)) = _ => apply (eq_trans (lvk_deflate_slow_loop fu a x0))
  | |- lvk (fst (deflate_huff_loop ?fu ?a ?x0)) = _ => apply (eq_trans (lvk_deflate_huff_loop fu a x0))
  | |- lvk (fst (deflate_rle_loop ?fu ?a ?x0)) = _ => apply (eq_trans (lvk_deflate_rle_loop fu a x0))
  | |- lvk (fst (deflate_stored ?a ?x0)) = _ => apply (eq_trans (lvk_deflate_stored a x0))
  | |- lvk (fst (run_compress_func ?a ?x0)) = _ => apply (eq_trans (lvk_run_compress_func a x0))
  | |- lvk (fst (err_return ?a ?x0)) = _ => apply (eq_trans (lvk_err_return a x0))
  | |- lvk (fst (deflate_zlib_header ?a)) = _ => apply (eq_trans (lvk_deflate_zlib_header a))
  | |- lvk (fst (deflate_gzip_header ?a)) = _ => apply (eq_trans (lvk_deflate_gzip_header a))
  | |- lvk (fst (deflate_trailer ?a)) = _ => apply (eq_trans (lvk_deflate_trailer a))
  | |- lvk (match ?t with pair _ _ => _ end) = lvk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hbk" in assert (H : lvk (fst t) = lvk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- lvk (fst (match ?t with pair _ _ => _ end)) = lvk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hbk" in assert (H : lvk (fst t) = lvk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- lvk (match ?o with Some _ => _ | None => _ end) = _ => destruct o; cbv beta iota
  | |- lvk (fst (match ?o with Some _ => _ | None => _ end)) = _ => destruct o; cbv beta iota
  | |- lvk (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end) = _ => destruct o; cbv beta iota
  | |- lvk (fst (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end)) = _ => destruct o; cbv beta iota
  | |- lvk (match ?o with RB_window _ => _ | RB_next_out => _ end) = _ => destruct o; cbv beta iota
  | |- lvk (fst (match ?o with RB_window _ => _ | RB_next_out => _ end)) = _ => destruct o; cbv beta iota
  | |- lvk (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end) = _ => destruct o; cbv beta iota
  | |- lvk (fst (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end)) = _ => destruct o; cbv beta iota
  | |- lvk (if ?c then _ else _) = _ => destruct c
  | |- lvk (fst (if ?c then _ else _)) = _ => destruct c
  | |- lvk ?y = lvk _ => is_var y; assumption
  end.
Ltac lvkgoH := repeat lvkgoH1.

Lemma lvk_deflate_blocks : forall s flush, lvk (fst (deflate_blocks s flush)) = lvk s.
Proof. intros. cbv beta delta [deflate_blocks]. lvkgoH. Qed.
Lemma lvk_deflate_core : forall s flush, lvk (fst (deflate_core s flush)) = lvk s.
Proof. intros. cbv beta delta [deflate_core]. lvkgoH; apply (eq_trans (lvk_deflate_blocks _ _)); lvkgoH. Qed.

Theorem level_deflate_core : forall s flush, ds_level (fst (deflate_core s flush)) = ds_level s.
Proof. intros s flush. exact (f_equal snd (lvk_deflate_core s flush)). Qed.
