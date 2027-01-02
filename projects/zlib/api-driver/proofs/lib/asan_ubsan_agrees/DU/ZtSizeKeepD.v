(*              (Part D E7.4,           ): deflate()'s model keeps the size fields deflateInit2_ sets (w_bits,
   w_mask, hash_bits, hash_mask, hash_shift, window_size, pending_buf_size). With DeflInvBk's dkeep (w_size, hash_size,
   lit_bufsize) and the run's lzk (the four array lengths), the twin's dsizes after deflate is its dsizes before, so the
   whole-call proof needs no model invariant for it. The lemmas are zmodel/DeflInvBk.v's [bk] lemmas with the projection
   renamed ([szk];                 after unit-d's           ), minus the seven setters' table rows. Image free. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvKeep DeflateSetters.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import RefDeflatePost.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ZtSizeKeepD () := KReplay.lz_vm "##ARI47Corelib4Init9Datatypes3nat00C!sE;7nat_indI:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00!tt,7Numbers7BinNums1Z!sD/!ts$5Logic2eq!s@4!u5,4prod00C9!u4Z2DU;ZtSizeKeepD3szkC!v$k9!v$&LzBfill_window_insertK!ub;1!wq<4negbC56Stdlib6ZArith6BinInt1Z3eqbC!x3x9ds!u'4!x,61!wk=bool00!u1=lt!uN>add!uNy<ds_lookahea!t1z:set!vZ&!t/y8set_!u6}!t,$prev!ypz!v=&_h!}'v;update_hash!v<z!|#%!u4n6ZIface7arr_get!~-}!#4:$!}'=su!#3SzMIN_MATCH!#3S?2!sD=8positive03!w>xs!w>{7ds!|Z%!w<;4land!xb~_mask!uR}!#45o!wX&6wrap16C!#;t68eq_transK!#A2?2".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition szk (s : deflate_state) :=
  (ds_w_bits s, ds_w_mask s, ds_hash_bits s, ds_hash_mask s, ds_hash_shift s,
   ds_window_size s, ds_pending_buf_size s).

Lemma szk_kp : forall a b, kproj a = kproj b -> szk a = szk b.
Proof.
  intros a b K. unfold szk.
  rewrite (kp_w_bits _ _ K), (kp_w_mask _ _ K), (kp_hash_bits _ _ K), (kp_hash_mask _ _ K), (kp_hash_shift _ _ K),
          (kp_window_size _ _ K), (kp_pending_buf_size _ _ K). reflexivity.
Qed.
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma szk_tr_tally_lit : forall s c, szk (fst (tr_tally_lit s c)) = szk s.
Proof. intros s c. rewrite (szk_kp _ _ (kp_tr_tally_lit s c)). reflexivity. Qed.
Lemma szk_tr_tally_dist : forall s d l, szk (fst (tr_tally_dist s d l)) = szk s.
Proof. intros s d l. rewrite (szk_kp _ _ (kp_tr_tally_dist s d l)). reflexivity. Qed.
Lemma szk_tr_flush_block : forall s buf len last, szk (tr_flush_block s buf len last) = szk s.
Proof. intros. exact (szk_kp _ _ (kp_tr_flush_block s buf len last)). Qed.
Lemma szk_tr_stored_block : forall s buf len last, szk (tr_stored_block s buf len last) = szk s.
Proof. intros. exact (szk_kp _ _ (kp_tr_stored_block s buf len last)). Qed.
Lemma szk_tr_align : forall s, szk (tr_align s) = szk s.
Proof. intros. exact (szk_kp _ _ (kp_tr_align s)). Qed.
Lemma szk_bi_flush : forall s, szk (bi_flush s) = szk s.
Proof. intros. unfold bi_flush, put_short. destruct (_ =? _); [reflexivity|]. destruct (_ <=? _); reflexivity. Qed.
Lemma szk_flush_pending : forall s, szk (flush_pending s) = szk s.
Proof.
  intros. unfold flush_pending, tr_flush_bits. cbv zeta.
  destruct (_ =? 0); [apply szk_bi_flush|]. rewrite <- (szk_bi_flush s). destruct (_ =? 0); reflexivity.
Qed.


Ltac szkgoA1 :=
  lazymatch goal with
  | |- szk ?x = szk ?x => reflexivity
  | |- szk (let x := ?t in @?E x) = szk ?s0 =>
      first [ is_var t; change (szk (E t) = szk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hszk" in assert (H : szk t = szk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- szk (fst (let x := ?t in @?E x)) = szk ?s0 =>
      first [ is_var t; change (szk (fst (E t)) = szk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hszk" in assert (H : szk t = szk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- szk (fst (?a, ?b)) = _ => change (szk (fst (a, b))) with (szk a)
  | |- szk (set_bi_buf ?a ?v) = _ => change (szk (set_bi_buf a v)) with (szk a)
  | |- szk (set_bi_valid ?a ?v) = _ => change (szk (set_bi_valid a v)) with (szk a)
  | |- szk (set_bl_count ?a ?v) = _ => change (szk (set_bl_count a v)) with (szk a)
  | |- szk (set_bl_max_code ?a ?v) = _ => change (szk (set_bl_max_code a v)) with (szk a)
  | |- szk (set_bl_tree_dl ?a ?v) = _ => change (szk (set_bl_tree_dl a v)) with (szk a)
  | |- szk (set_bl_tree_fc ?a ?v) = _ => change (szk (set_bl_tree_fc a v)) with (szk a)
  | |- szk (set_block_start ?a ?v) = _ => change (szk (set_block_start a v)) with (szk a)
  | |- szk (set_d_max_code ?a ?v) = _ => change (szk (set_d_max_code a v)) with (szk a)
  | |- szk (set_depth ?a ?v) = _ => change (szk (set_depth a v)) with (szk a)
  | |- szk (set_dyn_dtree_dl ?a ?v) = _ => change (szk (set_dyn_dtree_dl a v)) with (szk a)
  | |- szk (set_dyn_dtree_fc ?a ?v) = _ => change (szk (set_dyn_dtree_fc a v)) with (szk a)
  | |- szk (set_dyn_ltree_dl ?a ?v) = _ => change (szk (set_dyn_ltree_dl a v)) with (szk a)
  | |- szk (set_dyn_ltree_fc ?a ?v) = _ => change (szk (set_dyn_ltree_fc a v)) with (szk a)
  | |- szk (set_good_match ?a ?v) = _ => change (szk (set_good_match a v)) with (szk a)
  | |- szk (set_gzhead ?a ?v) = _ => change (szk (set_gzhead a v)) with (szk a)
  | |- szk (set_gzindex ?a ?v) = _ => change (szk (set_gzindex a v)) with (szk a)
  | |- szk (set_head ?a ?v) = _ => change (szk (set_head a v)) with (szk a)
  | |- szk (set_heap ?a ?v) = _ => change (szk (set_heap a v)) with (szk a)
  | |- szk (set_heap_len ?a ?v) = _ => change (szk (set_heap_len a v)) with (szk a)
  | |- szk (set_heap_max ?a ?v) = _ => change (szk (set_heap_max a v)) with (szk a)
  | |- szk (set_high_water ?a ?v) = _ => change (szk (set_high_water a v)) with (szk a)
  | |- szk (set_ins_h ?a ?v) = _ => change (szk (set_ins_h a v)) with (szk a)
  | |- szk (set_insert ?a ?v) = _ => change (szk (set_insert a v)) with (szk a)
  | |- szk (set_l_max_code ?a ?v) = _ => change (szk (set_l_max_code a v)) with (szk a)
  | |- szk (set_last_flush ?a ?v) = _ => change (szk (set_last_flush a v)) with (szk a)
  | |- szk (set_level ?a ?v) = _ => change (szk (set_level a v)) with (szk a)
  | |- szk (set_lookahead ?a ?v) = _ => change (szk (set_lookahead a v)) with (szk a)
  | |- szk (set_match_available ?a ?v) = _ => change (szk (set_match_available a v)) with (szk a)
  | |- szk (set_match_length ?a ?v) = _ => change (szk (set_match_length a v)) with (szk a)
  | |- szk (set_match_start ?a ?v) = _ => change (szk (set_match_start a v)) with (szk a)
  | |- szk (set_matches ?a ?v) = _ => change (szk (set_matches a v)) with (szk a)
  | |- szk (set_max_chain_length ?a ?v) = _ => change (szk (set_max_chain_length a v)) with (szk a)
  | |- szk (set_max_lazy_match ?a ?v) = _ => change (szk (set_max_lazy_match a v)) with (szk a)
  | |- szk (set_method ?a ?v) = _ => change (szk (set_method a v)) with (szk a)
  | |- szk (set_nice_match ?a ?v) = _ => change (szk (set_nice_match a v)) with (szk a)
  | |- szk (set_opt_len ?a ?v) = _ => change (szk (set_opt_len a v)) with (szk a)
  | |- szk (set_pending ?a ?v) = _ => change (szk (set_pending a v)) with (szk a)
  | |- szk (set_pending_buf ?a ?v) = _ => change (szk (set_pending_buf a v)) with (szk a)
  | |- szk (set_pending_out ?a ?v) = _ => change (szk (set_pending_out a v)) with (szk a)
  | |- szk (set_prev ?a ?v) = _ => change (szk (set_prev a v)) with (szk a)
  | |- szk (set_slid ?a ?v) = _ => change (szk (set_slid a v)) with (szk a)
  | |- szk (set_prev_length ?a ?v) = _ => change (szk (set_prev_length a v)) with (szk a)
  | |- szk (set_prev_match ?a ?v) = _ => change (szk (set_prev_match a v)) with (szk a)
  | |- szk (set_static_len ?a ?v) = _ => change (szk (set_static_len a v)) with (szk a)
  | |- szk (set_status ?a ?v) = _ => change (szk (set_status a v)) with (szk a)
  | |- szk (set_strategy ?a ?v) = _ => change (szk (set_strategy a v)) with (szk a)
  | |- szk (set_strm ?a ?v) = _ => change (szk (set_strm a v)) with (szk a)
  | |- szk (set_strstart ?a ?v) = _ => change (szk (set_strstart a v)) with (szk a)
  | |- szk (set_sym_end ?a ?v) = _ => change (szk (set_sym_end a v)) with (szk a)
  | |- szk (set_sym_next ?a ?v) = _ => change (szk (set_sym_next a v)) with (szk a)
  | |- szk (set_window ?a ?v) = _ => change (szk (set_window a v)) with (szk a)
  | |- szk (set_wrap ?a ?v) = _ => change (szk (set_wrap a v)) with (szk a)
  | |- szk (put_byte ?a ?v) = _ => change (szk (put_byte a v)) with (szk a)
  | |- szk (putShortMSB ?a ?v) = _ => change (szk (putShortMSB a v)) with (szk a)
  | |- szk (set_tree_fc ?a ?v ?w) = _ => change (szk (set_tree_fc a v w)) with (szk a)
  | |- szk (set_tree_dl ?a ?v ?w) = _ => change (szk (set_tree_dl a v w)) with (szk a)
  | |- szk (set_max_code ?a ?v ?w) = _ => change (szk (set_max_code a v w)) with (szk a)
  | |- szk (sym_buf_set ?a ?v ?w) = _ => change (szk (sym_buf_set a v w)) with (szk a)
  | |- szk (set_Freq ?a ?v ?w ?x) = _ => change (szk (set_Freq a v w x)) with (szk a)
  | |- szk (tr_flush_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (szk_tr_flush_block a x0 x1 x2))
  | |- szk (tr_stored_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (szk_tr_stored_block a x0 x1 x2))
  | |- szk (tr_align ?a ) = _ => apply (eq_trans (szk_tr_align a ))
  | |- szk (flush_pending ?a ) = _ => apply (eq_trans (szk_flush_pending a ))
  | |- szk (bi_flush ?a ) = _ => apply (eq_trans (szk_bi_flush a ))
  | |- szk (fst (tr_tally_lit ?a ?x0)) = _ => apply (eq_trans (szk_tr_tally_lit a x0))
  | |- szk (fst (tr_tally_dist ?a ?x0 ?x1)) = _ => apply (eq_trans (szk_tr_tally_dist a x0 x1))
  | |- szk (match ?t with pair _ _ => _ end) = szk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hszk" in assert (H : szk (fst t) = szk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- szk (fst (match ?t with pair _ _ => _ end)) = szk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hszk" in assert (H : szk (fst t) = szk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- szk (match ?o with Some _ => _ | None => _ end) = _ => destruct o; cbv beta iota
  | |- szk (fst (match ?o with Some _ => _ | None => _ end)) = _ => destruct o; cbv beta iota
  | |- szk (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end) = _ => destruct o; cbv beta iota
  | |- szk (fst (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end)) = _ => destruct o; cbv beta iota
  | |- szk (match ?o with RB_window _ => _ | RB_next_out => _ end) = _ => destruct o; cbv beta iota
  | |- szk (fst (match ?o with RB_window _ => _ | RB_next_out => _ end)) = _ => destruct o; cbv beta iota
  | |- szk (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end) = _ => destruct o; cbv beta iota
  | |- szk (fst (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end)) = _ => destruct o; cbv beta iota
  | |- szk (if ?c then _ else _) = _ => destruct c
  | |- szk (fst (if ?c then _ else _)) = _ => destruct c
  | |- szk ?y = szk _ => is_var y; assumption
  end.
Ltac szkgoA := repeat szkgoA1.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma szk_insert_string : forall s str, szk (fst (insert_string s str)) = szk s.
Proof. intros. cbv beta delta [insert_string]. szkgoA. Qed.
Lemma szk_clear_hash : forall s, szk (clear_hash s) = szk s.
Proof. intros. cbv beta delta [clear_hash]. szkgoA. Qed.
Lemma szk_slide_hash : forall s, szk (slide_hash s) = szk s.
Proof. intros. cbv beta delta [slide_hash]. szkgoA. Qed.
Lemma szk_read_buf : forall s dst size, szk (fst (read_buf s dst size)) = szk s.
Proof. intros. cbv beta delta [read_buf]. szkgoA. Qed.
Lemma szk_fill_window_insert : forall f s str, szk (fill_window_insert f s str) = szk s.
Proof.
  ltac2:(KReplay.run1z (kr_t_ZtSizeKeepD ()) [] "##6<p%1p'2g0000S10g000OQ!s-$10S11g002VS12g0034S13g003NS14Q!s%32Q12O!s'=S15g003nS16g005:S17f2f1f0O3O1Q16f1O1O3i203strpB1120i211s!s1$1S18i221fpB0122Q11Q!t`$6`S19Q15!sf'2!sF$0!s+$1Q10Q18!sR+7:g007Xg0085S1:f1O1g009UO2!s/$:3S1;Q1;Q13!sw%!s2$1f0!s-%g00:SS1<g00;0S1=g00;MS1>g00=0S1?g00>QS1@g00@0S1Ag00AOS1Bf3g00BoS1C!s0$DNS1Df3!t@$EmS1E!tj%GES1Ff!v#$=f2g00HeS1Gg00IBS1Hg00JbS1Ig00K@S1JO1O2S1KO2O3O3S1LO2S1Mg00KeS1N!sw%M=S1OQ1M!t7$N[S1P!s}$O9S1Q!s=$O2Q!tK'PYS1R!s;$Q1LO3O4O2S1SQ!sq$Q1RQ1S!s@$g00R7S1Tf2O1!sJ%UQ1GQ1:Q1UO1Q1IQ!th%O2S1VO1!s?$V!t7%HO2Q1VQ17f5!s-$=f2!sV,S1WO3S1Xn010!s#$20101f3!s600!y:%3O1O3f0Q1<Q1=Q1>Q1?Q1@Q1AQ1Bf2Q1Cf2Q1Df2O1!uT%Q1F!s3%=f1Q!vP,YO2S1Z!uX'OQ1ZO1Q1Pf1Q1Q!s3$!v<'!uu$!sC$Y!v7'[!v7-[!s@$Q1T!z;$!sE$\!v2'\!v23]!v2&]!v2-!z/:!uK-4Q1Cf4Q1Df4!uK/!s3$=f3!uK-^O2S1_!uK-_!uK%3!uK$_!uK2!sC$^!uK'`!uK-`!s@$Q1T!w4$!sE$a!uK'a!uK3bQ17f6Q1b!t\&!sB+!x,11!x,%4!x,'!}j'3!xo%cg00SN!u|'X!sS$!yS$!sJ&f4!yM$WO2Q1cO6i231bn0112301020001pB2123!t#,2O1O2!sI-100!sI'!w4+7g00Sl!t-$!#452e!#3N-i242IH!s2$4!#4-$f0O!s0&o").
Qed.

Ltac szkgoB1 :=
  lazymatch goal with
  | |- szk ?x = szk ?x => reflexivity
  | |- szk (let x := ?t in @?E x) = szk ?s0 =>
      first [ is_var t; change (szk (E t) = szk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hszk" in assert (H : szk t = szk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- szk (fst (let x := ?t in @?E x)) = szk ?s0 =>
      first [ is_var t; change (szk (fst (E t)) = szk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hszk" in assert (H : szk t = szk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- szk (fst (?a, ?b)) = _ => change (szk (fst (a, b))) with (szk a)
  | |- szk (set_bi_buf ?a ?v) = _ => change (szk (set_bi_buf a v)) with (szk a)
  | |- szk (set_bi_valid ?a ?v) = _ => change (szk (set_bi_valid a v)) with (szk a)
  | |- szk (set_bl_count ?a ?v) = _ => change (szk (set_bl_count a v)) with (szk a)
  | |- szk (set_bl_max_code ?a ?v) = _ => change (szk (set_bl_max_code a v)) with (szk a)
  | |- szk (set_bl_tree_dl ?a ?v) = _ => change (szk (set_bl_tree_dl a v)) with (szk a)
  | |- szk (set_bl_tree_fc ?a ?v) = _ => change (szk (set_bl_tree_fc a v)) with (szk a)
  | |- szk (set_block_start ?a ?v) = _ => change (szk (set_block_start a v)) with (szk a)
  | |- szk (set_d_max_code ?a ?v) = _ => change (szk (set_d_max_code a v)) with (szk a)
  | |- szk (set_depth ?a ?v) = _ => change (szk (set_depth a v)) with (szk a)
  | |- szk (set_dyn_dtree_dl ?a ?v) = _ => change (szk (set_dyn_dtree_dl a v)) with (szk a)
  | |- szk (set_dyn_dtree_fc ?a ?v) = _ => change (szk (set_dyn_dtree_fc a v)) with (szk a)
  | |- szk (set_dyn_ltree_dl ?a ?v) = _ => change (szk (set_dyn_ltree_dl a v)) with (szk a)
  | |- szk (set_dyn_ltree_fc ?a ?v) = _ => change (szk (set_dyn_ltree_fc a v)) with (szk a)
  | |- szk (set_good_match ?a ?v) = _ => change (szk (set_good_match a v)) with (szk a)
  | |- szk (set_gzhead ?a ?v) = _ => change (szk (set_gzhead a v)) with (szk a)
  | |- szk (set_gzindex ?a ?v) = _ => change (szk (set_gzindex a v)) with (szk a)
  | |- szk (set_head ?a ?v) = _ => change (szk (set_head a v)) with (szk a)
  | |- szk (set_heap ?a ?v) = _ => change (szk (set_heap a v)) with (szk a)
  | |- szk (set_heap_len ?a ?v) = _ => change (szk (set_heap_len a v)) with (szk a)
  | |- szk (set_heap_max ?a ?v) = _ => change (szk (set_heap_max a v)) with (szk a)
  | |- szk (set_high_water ?a ?v) = _ => change (szk (set_high_water a v)) with (szk a)
  | |- szk (set_ins_h ?a ?v) = _ => change (szk (set_ins_h a v)) with (szk a)
  | |- szk (set_insert ?a ?v) = _ => change (szk (set_insert a v)) with (szk a)
  | |- szk (set_l_max_code ?a ?v) = _ => change (szk (set_l_max_code a v)) with (szk a)
  | |- szk (set_last_flush ?a ?v) = _ => change (szk (set_last_flush a v)) with (szk a)
  | |- szk (set_level ?a ?v) = _ => change (szk (set_level a v)) with (szk a)
  | |- szk (set_lookahead ?a ?v) = _ => change (szk (set_lookahead a v)) with (szk a)
  | |- szk (set_match_available ?a ?v) = _ => change (szk (set_match_available a v)) with (szk a)
  | |- szk (set_match_length ?a ?v) = _ => change (szk (set_match_length a v)) with (szk a)
  | |- szk (set_match_start ?a ?v) = _ => change (szk (set_match_start a v)) with (szk a)
  | |- szk (set_matches ?a ?v) = _ => change (szk (set_matches a v)) with (szk a)
  | |- szk (set_max_chain_length ?a ?v) = _ => change (szk (set_max_chain_length a v)) with (szk a)
  | |- szk (set_max_lazy_match ?a ?v) = _ => change (szk (set_max_lazy_match a v)) with (szk a)
  | |- szk (set_method ?a ?v) = _ => change (szk (set_method a v)) with (szk a)
  | |- szk (set_nice_match ?a ?v) = _ => change (szk (set_nice_match a v)) with (szk a)
  | |- szk (set_opt_len ?a ?v) = _ => change (szk (set_opt_len a v)) with (szk a)
  | |- szk (set_pending ?a ?v) = _ => change (szk (set_pending a v)) with (szk a)
  | |- szk (set_pending_buf ?a ?v) = _ => change (szk (set_pending_buf a v)) with (szk a)
  | |- szk (set_pending_out ?a ?v) = _ => change (szk (set_pending_out a v)) with (szk a)
  | |- szk (set_prev ?a ?v) = _ => change (szk (set_prev a v)) with (szk a)
  | |- szk (set_slid ?a ?v) = _ => change (szk (set_slid a v)) with (szk a)
  | |- szk (set_prev_length ?a ?v) = _ => change (szk (set_prev_length a v)) with (szk a)
  | |- szk (set_prev_match ?a ?v) = _ => change (szk (set_prev_match a v)) with (szk a)
  | |- szk (set_static_len ?a ?v) = _ => change (szk (set_static_len a v)) with (szk a)
  | |- szk (set_status ?a ?v) = _ => change (szk (set_status a v)) with (szk a)
  | |- szk (set_strategy ?a ?v) = _ => change (szk (set_strategy a v)) with (szk a)
  | |- szk (set_strm ?a ?v) = _ => change (szk (set_strm a v)) with (szk a)
  | |- szk (set_strstart ?a ?v) = _ => change (szk (set_strstart a v)) with (szk a)
  | |- szk (set_sym_end ?a ?v) = _ => change (szk (set_sym_end a v)) with (szk a)
  | |- szk (set_sym_next ?a ?v) = _ => change (szk (set_sym_next a v)) with (szk a)
  | |- szk (set_window ?a ?v) = _ => change (szk (set_window a v)) with (szk a)
  | |- szk (set_wrap ?a ?v) = _ => change (szk (set_wrap a v)) with (szk a)
  | |- szk (put_byte ?a ?v) = _ => change (szk (put_byte a v)) with (szk a)
  | |- szk (putShortMSB ?a ?v) = _ => change (szk (putShortMSB a v)) with (szk a)
  | |- szk (set_tree_fc ?a ?v ?w) = _ => change (szk (set_tree_fc a v w)) with (szk a)
  | |- szk (set_tree_dl ?a ?v ?w) = _ => change (szk (set_tree_dl a v w)) with (szk a)
  | |- szk (set_max_code ?a ?v ?w) = _ => change (szk (set_max_code a v w)) with (szk a)
  | |- szk (sym_buf_set ?a ?v ?w) = _ => change (szk (sym_buf_set a v w)) with (szk a)
  | |- szk (set_Freq ?a ?v ?w ?x) = _ => change (szk (set_Freq a v w x)) with (szk a)
  | |- szk (tr_flush_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (szk_tr_flush_block a x0 x1 x2))
  | |- szk (tr_stored_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (szk_tr_stored_block a x0 x1 x2))
  | |- szk (tr_align ?a ) = _ => apply (eq_trans (szk_tr_align a ))
  | |- szk (flush_pending ?a ) = _ => apply (eq_trans (szk_flush_pending a ))
  | |- szk (bi_flush ?a ) = _ => apply (eq_trans (szk_bi_flush a ))
  | |- szk (clear_hash ?a ) = _ => apply (eq_trans (szk_clear_hash a ))
  | |- szk (slide_hash ?a ) = _ => apply (eq_trans (szk_slide_hash a ))
  | |- szk (fst (tr_tally_lit ?a ?x0)) = _ => apply (eq_trans (szk_tr_tally_lit a x0))
  | |- szk (fst (tr_tally_dist ?a ?x0 ?x1)) = _ => apply (eq_trans (szk_tr_tally_dist a x0 x1))
  | |- szk (fst (insert_string ?a ?x0)) = _ => apply (eq_trans (szk_insert_string a x0))
  | |- szk (fst (read_buf ?a ?x0 ?x1)) = _ => apply (eq_trans (szk_read_buf a x0 x1))
  | |- szk (fill_window_insert ?fu ?a ?x0) = _ => apply (eq_trans (szk_fill_window_insert fu a x0))
  | |- szk (match ?t with pair _ _ => _ end) = szk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hszk" in assert (H : szk (fst t) = szk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- szk (fst (match ?t with pair _ _ => _ end)) = szk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hszk" in assert (H : szk (fst t) = szk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- szk (match ?o with Some _ => _ | None => _ end) = _ => destruct o; cbv beta iota
  | |- szk (fst (match ?o with Some _ => _ | None => _ end)) = _ => destruct o; cbv beta iota
  | |- szk (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end) = _ => destruct o; cbv beta iota
  | |- szk (fst (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end)) = _ => destruct o; cbv beta iota
  | |- szk (match ?o with RB_window _ => _ | RB_next_out => _ end) = _ => destruct o; cbv beta iota
  | |- szk (fst (match ?o with RB_window _ => _ | RB_next_out => _ end)) = _ => destruct o; cbv beta iota
  | |- szk (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end) = _ => destruct o; cbv beta iota
  | |- szk (fst (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end)) = _ => destruct o; cbv beta iota
  | |- szk (if ?c then _ else _) = _ => destruct c
  | |- szk (fst (if ?c then _ else _)) = _ => destruct c
  | |- szk ?y = szk _ => is_var y; assumption
  end.
Ltac szkgoB := repeat szkgoB1.

Lemma szk_fill_window_body : forall s wsize, szk (fst (fill_window_body s wsize)) = szk s.
Proof. intros. cbv beta delta [fill_window_body]. szkgoB. Qed.
Lemma szk_fill_window_loop : forall f s wsize, szk (fill_window_loop f s wsize) = szk s.
Proof.
  induction f as [|f IH]; intros s wsize; [reflexivity|]. cbn [fill_window_loop].
  pose proof (szk_fill_window_body s wsize) as X. destruct (fill_window_body s wsize) as [s1 b]. cbn [fst] in X.
  destruct b; [exact X|]. destruct (_ && _); [rewrite IH|]; exact X.
Qed.
Lemma szk_fill_window_high : forall s, szk (fill_window_high s) = szk s.
Proof. intros. cbv beta delta [fill_window_high]. szkgoB. Qed.
Lemma szk_fill_window : forall s, szk (fill_window s) = szk s.
Proof. intros. cbv beta delta [fill_window]. cbv zeta. rewrite szk_fill_window_high. apply szk_fill_window_loop. Qed.
Lemma szk_longest_match_body : forall s a b c d e f g,
  szk (fst (fst (fst (fst (fst (fst (longest_match_body s a b c d e f g))))))) = szk s.
Proof.
  intros. cbv beta delta [longest_match_body]. cbv zeta.
  repeat (first [ reflexivity | match goal with |- context [if ?c then _ else _] => destruct c end ]; cbn [fst snd]).
Qed.
Lemma szk_longest_match_loop : forall fuel s a b c d e f g, szk (fst (longest_match_loop fuel s a b c d e f g)) = szk s.
Proof.
  induction fuel as [|fuel IH]; intros; [reflexivity|]. cbn [longest_match_loop].
  pose proof (szk_longest_match_body s a b c d e f g) as X.
  destruct (longest_match_body s a b c d e f g) as [[[[[[s1 x1] x2] x3] x4] x5] cont]. cbn [fst] in X.
  destruct cont; [rewrite IH|]; exact X.
Qed.
Lemma szk_longest_match : forall s cur, szk (fst (longest_match s cur)) = szk s.
Proof.
  intros. cbv beta delta [longest_match]. cbv zeta.
  match goal with |- context [lm_trips ?m s cur ?a ?b ?c ?d ?e ?f] => destruct (lm_trips_loop m s cur a b c d e f) as [?fuel ->] end.
  match goal with |- context [longest_match_loop ?n s cur ?a ?b ?c ?d ?e ?f] =>
    pose proof (szk_longest_match_loop n s cur a b c d e f) as X; destruct (longest_match_loop n s cur a b c d e f) as [s1 bl] end.
  cbn [fst] in X. destruct (_ <=? _); exact X.
Qed.
Lemma szk_flush_block_only : forall s last, szk (flush_block_only s last) = szk s.
Proof. intros. cbv beta delta [flush_block_only]. szkgoB. Qed.

Ltac szkgoC1 :=
  lazymatch goal with
  | |- szk ?x = szk ?x => reflexivity
  | |- szk (let x := ?t in @?E x) = szk ?s0 =>
      first [ is_var t; change (szk (E t) = szk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hszk" in assert (H : szk t = szk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- szk (fst (let x := ?t in @?E x)) = szk ?s0 =>
      first [ is_var t; change (szk (fst (E t)) = szk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hszk" in assert (H : szk t = szk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- szk (fst (?a, ?b)) = _ => change (szk (fst (a, b))) with (szk a)
  | |- szk (set_bi_buf ?a ?v) = _ => change (szk (set_bi_buf a v)) with (szk a)
  | |- szk (set_bi_valid ?a ?v) = _ => change (szk (set_bi_valid a v)) with (szk a)
  | |- szk (set_bl_count ?a ?v) = _ => change (szk (set_bl_count a v)) with (szk a)
  | |- szk (set_bl_max_code ?a ?v) = _ => change (szk (set_bl_max_code a v)) with (szk a)
  | |- szk (set_bl_tree_dl ?a ?v) = _ => change (szk (set_bl_tree_dl a v)) with (szk a)
  | |- szk (set_bl_tree_fc ?a ?v) = _ => change (szk (set_bl_tree_fc a v)) with (szk a)
  | |- szk (set_block_start ?a ?v) = _ => change (szk (set_block_start a v)) with (szk a)
  | |- szk (set_d_max_code ?a ?v) = _ => change (szk (set_d_max_code a v)) with (szk a)
  | |- szk (set_depth ?a ?v) = _ => change (szk (set_depth a v)) with (szk a)
  | |- szk (set_dyn_dtree_dl ?a ?v) = _ => change (szk (set_dyn_dtree_dl a v)) with (szk a)
  | |- szk (set_dyn_dtree_fc ?a ?v) = _ => change (szk (set_dyn_dtree_fc a v)) with (szk a)
  | |- szk (set_dyn_ltree_dl ?a ?v) = _ => change (szk (set_dyn_ltree_dl a v)) with (szk a)
  | |- szk (set_dyn_ltree_fc ?a ?v) = _ => change (szk (set_dyn_ltree_fc a v)) with (szk a)
  | |- szk (set_good_match ?a ?v) = _ => change (szk (set_good_match a v)) with (szk a)
  | |- szk (set_gzhead ?a ?v) = _ => change (szk (set_gzhead a v)) with (szk a)
  | |- szk (set_gzindex ?a ?v) = _ => change (szk (set_gzindex a v)) with (szk a)
  | |- szk (set_head ?a ?v) = _ => change (szk (set_head a v)) with (szk a)
  | |- szk (set_heap ?a ?v) = _ => change (szk (set_heap a v)) with (szk a)
  | |- szk (set_heap_len ?a ?v) = _ => change (szk (set_heap_len a v)) with (szk a)
  | |- szk (set_heap_max ?a ?v) = _ => change (szk (set_heap_max a v)) with (szk a)
  | |- szk (set_high_water ?a ?v) = _ => change (szk (set_high_water a v)) with (szk a)
  | |- szk (set_ins_h ?a ?v) = _ => change (szk (set_ins_h a v)) with (szk a)
  | |- szk (set_insert ?a ?v) = _ => change (szk (set_insert a v)) with (szk a)
  | |- szk (set_l_max_code ?a ?v) = _ => change (szk (set_l_max_code a v)) with (szk a)
  | |- szk (set_last_flush ?a ?v) = _ => change (szk (set_last_flush a v)) with (szk a)
  | |- szk (set_level ?a ?v) = _ => change (szk (set_level a v)) with (szk a)
  | |- szk (set_lookahead ?a ?v) = _ => change (szk (set_lookahead a v)) with (szk a)
  | |- szk (set_match_available ?a ?v) = _ => change (szk (set_match_available a v)) with (szk a)
  | |- szk (set_match_length ?a ?v) = _ => change (szk (set_match_length a v)) with (szk a)
  | |- szk (set_match_start ?a ?v) = _ => change (szk (set_match_start a v)) with (szk a)
  | |- szk (set_matches ?a ?v) = _ => change (szk (set_matches a v)) with (szk a)
  | |- szk (set_max_chain_length ?a ?v) = _ => change (szk (set_max_chain_length a v)) with (szk a)
  | |- szk (set_max_lazy_match ?a ?v) = _ => change (szk (set_max_lazy_match a v)) with (szk a)
  | |- szk (set_method ?a ?v) = _ => change (szk (set_method a v)) with (szk a)
  | |- szk (set_nice_match ?a ?v) = _ => change (szk (set_nice_match a v)) with (szk a)
  | |- szk (set_opt_len ?a ?v) = _ => change (szk (set_opt_len a v)) with (szk a)
  | |- szk (set_pending ?a ?v) = _ => change (szk (set_pending a v)) with (szk a)
  | |- szk (set_pending_buf ?a ?v) = _ => change (szk (set_pending_buf a v)) with (szk a)
  | |- szk (set_pending_out ?a ?v) = _ => change (szk (set_pending_out a v)) with (szk a)
  | |- szk (set_prev ?a ?v) = _ => change (szk (set_prev a v)) with (szk a)
  | |- szk (set_slid ?a ?v) = _ => change (szk (set_slid a v)) with (szk a)
  | |- szk (set_prev_length ?a ?v) = _ => change (szk (set_prev_length a v)) with (szk a)
  | |- szk (set_prev_match ?a ?v) = _ => change (szk (set_prev_match a v)) with (szk a)
  | |- szk (set_static_len ?a ?v) = _ => change (szk (set_static_len a v)) with (szk a)
  | |- szk (set_status ?a ?v) = _ => change (szk (set_status a v)) with (szk a)
  | |- szk (set_strategy ?a ?v) = _ => change (szk (set_strategy a v)) with (szk a)
  | |- szk (set_strm ?a ?v) = _ => change (szk (set_strm a v)) with (szk a)
  | |- szk (set_strstart ?a ?v) = _ => change (szk (set_strstart a v)) with (szk a)
  | |- szk (set_sym_end ?a ?v) = _ => change (szk (set_sym_end a v)) with (szk a)
  | |- szk (set_sym_next ?a ?v) = _ => change (szk (set_sym_next a v)) with (szk a)
  | |- szk (set_window ?a ?v) = _ => change (szk (set_window a v)) with (szk a)
  | |- szk (set_wrap ?a ?v) = _ => change (szk (set_wrap a v)) with (szk a)
  | |- szk (put_byte ?a ?v) = _ => change (szk (put_byte a v)) with (szk a)
  | |- szk (putShortMSB ?a ?v) = _ => change (szk (putShortMSB a v)) with (szk a)
  | |- szk (set_tree_fc ?a ?v ?w) = _ => change (szk (set_tree_fc a v w)) with (szk a)
  | |- szk (set_tree_dl ?a ?v ?w) = _ => change (szk (set_tree_dl a v w)) with (szk a)
  | |- szk (set_max_code ?a ?v ?w) = _ => change (szk (set_max_code a v w)) with (szk a)
  | |- szk (sym_buf_set ?a ?v ?w) = _ => change (szk (sym_buf_set a v w)) with (szk a)
  | |- szk (set_Freq ?a ?v ?w ?x) = _ => change (szk (set_Freq a v w x)) with (szk a)
  | |- szk (tr_flush_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (szk_tr_flush_block a x0 x1 x2))
  | |- szk (tr_stored_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (szk_tr_stored_block a x0 x1 x2))
  | |- szk (tr_align ?a ) = _ => apply (eq_trans (szk_tr_align a ))
  | |- szk (flush_pending ?a ) = _ => apply (eq_trans (szk_flush_pending a ))
  | |- szk (bi_flush ?a ) = _ => apply (eq_trans (szk_bi_flush a ))
  | |- szk (clear_hash ?a ) = _ => apply (eq_trans (szk_clear_hash a ))
  | |- szk (slide_hash ?a ) = _ => apply (eq_trans (szk_slide_hash a ))
  | |- szk (fill_window ?a ) = _ => apply (eq_trans (szk_fill_window a ))
  | |- szk (flush_block_only ?a ?x0) = _ => apply (eq_trans (szk_flush_block_only a x0))
  | |- szk (fst (tr_tally_lit ?a ?x0)) = _ => apply (eq_trans (szk_tr_tally_lit a x0))
  | |- szk (fst (tr_tally_dist ?a ?x0 ?x1)) = _ => apply (eq_trans (szk_tr_tally_dist a x0 x1))
  | |- szk (fst (insert_string ?a ?x0)) = _ => apply (eq_trans (szk_insert_string a x0))
  | |- szk (fst (read_buf ?a ?x0 ?x1)) = _ => apply (eq_trans (szk_read_buf a x0 x1))
  | |- szk (fst (longest_match ?a ?x0)) = _ => apply (eq_trans (szk_longest_match a x0))
  | |- szk (fill_window_insert ?fu ?a ?x0) = _ => apply (eq_trans (szk_fill_window_insert fu a x0))
  | |- szk (match ?t with pair _ _ => _ end) = szk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hszk" in assert (H : szk (fst t) = szk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- szk (fst (match ?t with pair _ _ => _ end)) = szk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hszk" in assert (H : szk (fst t) = szk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- szk (match ?o with Some _ => _ | None => _ end) = _ => destruct o; cbv beta iota
  | |- szk (fst (match ?o with Some _ => _ | None => _ end)) = _ => destruct o; cbv beta iota
  | |- szk (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end) = _ => destruct o; cbv beta iota
  | |- szk (fst (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end)) = _ => destruct o; cbv beta iota
  | |- szk (match ?o with RB_window _ => _ | RB_next_out => _ end) = _ => destruct o; cbv beta iota
  | |- szk (fst (match ?o with RB_window _ => _ | RB_next_out => _ end)) = _ => destruct o; cbv beta iota
  | |- szk (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end) = _ => destruct o; cbv beta iota
  | |- szk (fst (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end)) = _ => destruct o; cbv beta iota
  | |- szk (if ?c then _ else _) = _ => destruct c
  | |- szk (fst (if ?c then _ else _)) = _ => destruct c
  | |- szk ?y = szk _ => is_var y; assumption
  end.
Ltac szkgoC := repeat szkgoC1.

Lemma szk_flush_block : forall s last, szk (fst (flush_block s last)) = szk s.
Proof. intros. cbv beta delta [flush_block]. szkgoC. Qed.
Lemma szk_deflate_tail : forall s flush, szk (fst (deflate_tail s flush)) = szk s.
Proof. intros. cbv beta delta [deflate_tail]. szkgoC; apply (eq_trans (szk_flush_block _ _)); szkgoC. Qed.

Ltac szkgoD1 :=
  lazymatch goal with
  | |- szk ?x = szk ?x => reflexivity
  | |- szk (let x := ?t in @?E x) = szk ?s0 =>
      first [ is_var t; change (szk (E t) = szk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hszk" in assert (H : szk t = szk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- szk (fst (let x := ?t in @?E x)) = szk ?s0 =>
      first [ is_var t; change (szk (fst (E t)) = szk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hszk" in assert (H : szk t = szk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- szk (fst (?a, ?b)) = _ => change (szk (fst (a, b))) with (szk a)
  | |- szk (set_bi_buf ?a ?v) = _ => change (szk (set_bi_buf a v)) with (szk a)
  | |- szk (set_bi_valid ?a ?v) = _ => change (szk (set_bi_valid a v)) with (szk a)
  | |- szk (set_bl_count ?a ?v) = _ => change (szk (set_bl_count a v)) with (szk a)
  | |- szk (set_bl_max_code ?a ?v) = _ => change (szk (set_bl_max_code a v)) with (szk a)
  | |- szk (set_bl_tree_dl ?a ?v) = _ => change (szk (set_bl_tree_dl a v)) with (szk a)
  | |- szk (set_bl_tree_fc ?a ?v) = _ => change (szk (set_bl_tree_fc a v)) with (szk a)
  | |- szk (set_block_start ?a ?v) = _ => change (szk (set_block_start a v)) with (szk a)
  | |- szk (set_d_max_code ?a ?v) = _ => change (szk (set_d_max_code a v)) with (szk a)
  | |- szk (set_depth ?a ?v) = _ => change (szk (set_depth a v)) with (szk a)
  | |- szk (set_dyn_dtree_dl ?a ?v) = _ => change (szk (set_dyn_dtree_dl a v)) with (szk a)
  | |- szk (set_dyn_dtree_fc ?a ?v) = _ => change (szk (set_dyn_dtree_fc a v)) with (szk a)
  | |- szk (set_dyn_ltree_dl ?a ?v) = _ => change (szk (set_dyn_ltree_dl a v)) with (szk a)
  | |- szk (set_dyn_ltree_fc ?a ?v) = _ => change (szk (set_dyn_ltree_fc a v)) with (szk a)
  | |- szk (set_good_match ?a ?v) = _ => change (szk (set_good_match a v)) with (szk a)
  | |- szk (set_gzhead ?a ?v) = _ => change (szk (set_gzhead a v)) with (szk a)
  | |- szk (set_gzindex ?a ?v) = _ => change (szk (set_gzindex a v)) with (szk a)
  | |- szk (set_head ?a ?v) = _ => change (szk (set_head a v)) with (szk a)
  | |- szk (set_heap ?a ?v) = _ => change (szk (set_heap a v)) with (szk a)
  | |- szk (set_heap_len ?a ?v) = _ => change (szk (set_heap_len a v)) with (szk a)
  | |- szk (set_heap_max ?a ?v) = _ => change (szk (set_heap_max a v)) with (szk a)
  | |- szk (set_high_water ?a ?v) = _ => change (szk (set_high_water a v)) with (szk a)
  | |- szk (set_ins_h ?a ?v) = _ => change (szk (set_ins_h a v)) with (szk a)
  | |- szk (set_insert ?a ?v) = _ => change (szk (set_insert a v)) with (szk a)
  | |- szk (set_l_max_code ?a ?v) = _ => change (szk (set_l_max_code a v)) with (szk a)
  | |- szk (set_last_flush ?a ?v) = _ => change (szk (set_last_flush a v)) with (szk a)
  | |- szk (set_level ?a ?v) = _ => change (szk (set_level a v)) with (szk a)
  | |- szk (set_lookahead ?a ?v) = _ => change (szk (set_lookahead a v)) with (szk a)
  | |- szk (set_match_available ?a ?v) = _ => change (szk (set_match_available a v)) with (szk a)
  | |- szk (set_match_length ?a ?v) = _ => change (szk (set_match_length a v)) with (szk a)
  | |- szk (set_match_start ?a ?v) = _ => change (szk (set_match_start a v)) with (szk a)
  | |- szk (set_matches ?a ?v) = _ => change (szk (set_matches a v)) with (szk a)
  | |- szk (set_max_chain_length ?a ?v) = _ => change (szk (set_max_chain_length a v)) with (szk a)
  | |- szk (set_max_lazy_match ?a ?v) = _ => change (szk (set_max_lazy_match a v)) with (szk a)
  | |- szk (set_method ?a ?v) = _ => change (szk (set_method a v)) with (szk a)
  | |- szk (set_nice_match ?a ?v) = _ => change (szk (set_nice_match a v)) with (szk a)
  | |- szk (set_opt_len ?a ?v) = _ => change (szk (set_opt_len a v)) with (szk a)
  | |- szk (set_pending ?a ?v) = _ => change (szk (set_pending a v)) with (szk a)
  | |- szk (set_pending_buf ?a ?v) = _ => change (szk (set_pending_buf a v)) with (szk a)
  | |- szk (set_pending_out ?a ?v) = _ => change (szk (set_pending_out a v)) with (szk a)
  | |- szk (set_prev ?a ?v) = _ => change (szk (set_prev a v)) with (szk a)
  | |- szk (set_slid ?a ?v) = _ => change (szk (set_slid a v)) with (szk a)
  | |- szk (set_prev_length ?a ?v) = _ => change (szk (set_prev_length a v)) with (szk a)
  | |- szk (set_prev_match ?a ?v) = _ => change (szk (set_prev_match a v)) with (szk a)
  | |- szk (set_static_len ?a ?v) = _ => change (szk (set_static_len a v)) with (szk a)
  | |- szk (set_status ?a ?v) = _ => change (szk (set_status a v)) with (szk a)
  | |- szk (set_strategy ?a ?v) = _ => change (szk (set_strategy a v)) with (szk a)
  | |- szk (set_strm ?a ?v) = _ => change (szk (set_strm a v)) with (szk a)
  | |- szk (set_strstart ?a ?v) = _ => change (szk (set_strstart a v)) with (szk a)
  | |- szk (set_sym_end ?a ?v) = _ => change (szk (set_sym_end a v)) with (szk a)
  | |- szk (set_sym_next ?a ?v) = _ => change (szk (set_sym_next a v)) with (szk a)
  | |- szk (set_window ?a ?v) = _ => change (szk (set_window a v)) with (szk a)
  | |- szk (set_wrap ?a ?v) = _ => change (szk (set_wrap a v)) with (szk a)
  | |- szk (put_byte ?a ?v) = _ => change (szk (put_byte a v)) with (szk a)
  | |- szk (putShortMSB ?a ?v) = _ => change (szk (putShortMSB a v)) with (szk a)
  | |- szk (set_tree_fc ?a ?v ?w) = _ => change (szk (set_tree_fc a v w)) with (szk a)
  | |- szk (set_tree_dl ?a ?v ?w) = _ => change (szk (set_tree_dl a v w)) with (szk a)
  | |- szk (set_max_code ?a ?v ?w) = _ => change (szk (set_max_code a v w)) with (szk a)
  | |- szk (sym_buf_set ?a ?v ?w) = _ => change (szk (sym_buf_set a v w)) with (szk a)
  | |- szk (set_Freq ?a ?v ?w ?x) = _ => change (szk (set_Freq a v w x)) with (szk a)
  | |- szk (tr_flush_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (szk_tr_flush_block a x0 x1 x2))
  | |- szk (tr_stored_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (szk_tr_stored_block a x0 x1 x2))
  | |- szk (tr_align ?a ) = _ => apply (eq_trans (szk_tr_align a ))
  | |- szk (flush_pending ?a ) = _ => apply (eq_trans (szk_flush_pending a ))
  | |- szk (bi_flush ?a ) = _ => apply (eq_trans (szk_bi_flush a ))
  | |- szk (clear_hash ?a ) = _ => apply (eq_trans (szk_clear_hash a ))
  | |- szk (slide_hash ?a ) = _ => apply (eq_trans (szk_slide_hash a ))
  | |- szk (fill_window ?a ) = _ => apply (eq_trans (szk_fill_window a ))
  | |- szk (flush_block_only ?a ?x0) = _ => apply (eq_trans (szk_flush_block_only a x0))
  | |- szk (fst (tr_tally_lit ?a ?x0)) = _ => apply (eq_trans (szk_tr_tally_lit a x0))
  | |- szk (fst (tr_tally_dist ?a ?x0 ?x1)) = _ => apply (eq_trans (szk_tr_tally_dist a x0 x1))
  | |- szk (fst (insert_string ?a ?x0)) = _ => apply (eq_trans (szk_insert_string a x0))
  | |- szk (fst (read_buf ?a ?x0 ?x1)) = _ => apply (eq_trans (szk_read_buf a x0 x1))
  | |- szk (fst (longest_match ?a ?x0)) = _ => apply (eq_trans (szk_longest_match a x0))
  | |- szk (fill_window_insert ?fu ?a ?x0) = _ => apply (eq_trans (szk_fill_window_insert fu a x0))
  | |- szk (fst (flush_block ?a ?x0)) = _ => apply (eq_trans (szk_flush_block a x0))
  | |- szk (fst (deflate_tail ?a ?x0)) = _ => apply (eq_trans (szk_deflate_tail a x0))
  | |- szk (match ?t with pair _ _ => _ end) = szk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hszk" in assert (H : szk (fst t) = szk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- szk (fst (match ?t with pair _ _ => _ end)) = szk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hszk" in assert (H : szk (fst t) = szk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- szk (match ?o with Some _ => _ | None => _ end) = _ => destruct o; cbv beta iota
  | |- szk (fst (match ?o with Some _ => _ | None => _ end)) = _ => destruct o; cbv beta iota
  | |- szk (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end) = _ => destruct o; cbv beta iota
  | |- szk (fst (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end)) = _ => destruct o; cbv beta iota
  | |- szk (match ?o with RB_window _ => _ | RB_next_out => _ end) = _ => destruct o; cbv beta iota
  | |- szk (fst (match ?o with RB_window _ => _ | RB_next_out => _ end)) = _ => destruct o; cbv beta iota
  | |- szk (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end) = _ => destruct o; cbv beta iota
  | |- szk (fst (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end)) = _ => destruct o; cbv beta iota
  | |- szk (if ?c then _ else _) = _ => destruct c
  | |- szk (fst (if ?c then _ else _)) = _ => destruct c
  | |- szk ?y = szk _ => is_var y; assumption
  end.
Ltac szkgoD := repeat szkgoD1.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma szk_deflate_stored_body : forall s flush mb, szk (fst (fst (deflate_stored_body s flush mb))) = szk s.
Proof.
  intros. cbv beta delta [deflate_stored_body].
  (* [comment removed for export] *)
  repeat (szkgoD1
          || lazymatch goal with
             | |- szk (fst (fst (?a, ?b, ?c))) = _ => change (szk (fst (fst (a, b, c)))) with (szk a)
             | |- szk (fst (fst (if ?c then _ else _))) = _ => destruct c
             | |- szk (fst (fst (let x := ?t in @?E x))) = szk ?s0 =>
                 first [ is_var t; change (szk (fst (fst (E t))) = szk s0); cbv beta
                       | lazymatch type of t with
                         | deflate_state => let H := fresh "Hszk" in assert (H : szk t = szk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
                         | _ => generalize t; let y := fresh "v" in intros y
                         end ]
             | |- szk (fst (fst (match ?t with pair _ _ => _ end))) = szk ?s0 =>
                 let H := fresh "Hszk" in assert (H : szk (fst t) = szk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
             end).
Qed.
Lemma szk_deflate_stored_loop : forall fuel s flush mb, szk (fst (deflate_stored_loop fuel s flush mb)) = szk s.
Proof.
  induction fuel as [|fuel IH]; intros; [reflexivity|]. cbn [deflate_stored_loop].
  pose proof (szk_deflate_stored_body s flush mb) as X. destruct (deflate_stored_body s flush mb) as [[s1 last] broke]. cbn [fst] in X.
  destruct broke; [exact X|]. destruct (last =? 0); [rewrite IH|]; exact X.
Qed.
Lemma szk_deflate_stored_used : forall s used, szk (deflate_stored_used s used) = szk s.
Proof. intros. cbv beta delta [deflate_stored_used]. szkgoD. Qed.
Lemma szk_deflate_stored_fin : forall s flush, szk (fst (deflate_stored_fin s flush)) = szk s.
Proof. intros. cbv beta delta [deflate_stored_fin]. szkgoD. Qed.
Lemma szk_deflate_stored_slide : forall s hv, szk (fst (deflate_stored_slide s hv)) = szk s.
Proof. intros. cbv beta delta [deflate_stored_slide]. szkgoD. Qed.

Ltac szkgoE1 :=
  lazymatch goal with
  | |- szk ?x = szk ?x => reflexivity
  | |- szk (let x := ?t in @?E x) = szk ?s0 =>
      first [ is_var t; change (szk (E t) = szk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hszk" in assert (H : szk t = szk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- szk (fst (let x := ?t in @?E x)) = szk ?s0 =>
      first [ is_var t; change (szk (fst (E t)) = szk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hszk" in assert (H : szk t = szk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- szk (fst (?a, ?b)) = _ => change (szk (fst (a, b))) with (szk a)
  | |- szk (set_bi_buf ?a ?v) = _ => change (szk (set_bi_buf a v)) with (szk a)
  | |- szk (set_bi_valid ?a ?v) = _ => change (szk (set_bi_valid a v)) with (szk a)
  | |- szk (set_bl_count ?a ?v) = _ => change (szk (set_bl_count a v)) with (szk a)
  | |- szk (set_bl_max_code ?a ?v) = _ => change (szk (set_bl_max_code a v)) with (szk a)
  | |- szk (set_bl_tree_dl ?a ?v) = _ => change (szk (set_bl_tree_dl a v)) with (szk a)
  | |- szk (set_bl_tree_fc ?a ?v) = _ => change (szk (set_bl_tree_fc a v)) with (szk a)
  | |- szk (set_block_start ?a ?v) = _ => change (szk (set_block_start a v)) with (szk a)
  | |- szk (set_d_max_code ?a ?v) = _ => change (szk (set_d_max_code a v)) with (szk a)
  | |- szk (set_depth ?a ?v) = _ => change (szk (set_depth a v)) with (szk a)
  | |- szk (set_dyn_dtree_dl ?a ?v) = _ => change (szk (set_dyn_dtree_dl a v)) with (szk a)
  | |- szk (set_dyn_dtree_fc ?a ?v) = _ => change (szk (set_dyn_dtree_fc a v)) with (szk a)
  | |- szk (set_dyn_ltree_dl ?a ?v) = _ => change (szk (set_dyn_ltree_dl a v)) with (szk a)
  | |- szk (set_dyn_ltree_fc ?a ?v) = _ => change (szk (set_dyn_ltree_fc a v)) with (szk a)
  | |- szk (set_good_match ?a ?v) = _ => change (szk (set_good_match a v)) with (szk a)
  | |- szk (set_gzhead ?a ?v) = _ => change (szk (set_gzhead a v)) with (szk a)
  | |- szk (set_gzindex ?a ?v) = _ => change (szk (set_gzindex a v)) with (szk a)
  | |- szk (set_head ?a ?v) = _ => change (szk (set_head a v)) with (szk a)
  | |- szk (set_heap ?a ?v) = _ => change (szk (set_heap a v)) with (szk a)
  | |- szk (set_heap_len ?a ?v) = _ => change (szk (set_heap_len a v)) with (szk a)
  | |- szk (set_heap_max ?a ?v) = _ => change (szk (set_heap_max a v)) with (szk a)
  | |- szk (set_high_water ?a ?v) = _ => change (szk (set_high_water a v)) with (szk a)
  | |- szk (set_ins_h ?a ?v) = _ => change (szk (set_ins_h a v)) with (szk a)
  | |- szk (set_insert ?a ?v) = _ => change (szk (set_insert a v)) with (szk a)
  | |- szk (set_l_max_code ?a ?v) = _ => change (szk (set_l_max_code a v)) with (szk a)
  | |- szk (set_last_flush ?a ?v) = _ => change (szk (set_last_flush a v)) with (szk a)
  | |- szk (set_level ?a ?v) = _ => change (szk (set_level a v)) with (szk a)
  | |- szk (set_lookahead ?a ?v) = _ => change (szk (set_lookahead a v)) with (szk a)
  | |- szk (set_match_available ?a ?v) = _ => change (szk (set_match_available a v)) with (szk a)
  | |- szk (set_match_length ?a ?v) = _ => change (szk (set_match_length a v)) with (szk a)
  | |- szk (set_match_start ?a ?v) = _ => change (szk (set_match_start a v)) with (szk a)
  | |- szk (set_matches ?a ?v) = _ => change (szk (set_matches a v)) with (szk a)
  | |- szk (set_max_chain_length ?a ?v) = _ => change (szk (set_max_chain_length a v)) with (szk a)
  | |- szk (set_max_lazy_match ?a ?v) = _ => change (szk (set_max_lazy_match a v)) with (szk a)
  | |- szk (set_method ?a ?v) = _ => change (szk (set_method a v)) with (szk a)
  | |- szk (set_nice_match ?a ?v) = _ => change (szk (set_nice_match a v)) with (szk a)
  | |- szk (set_opt_len ?a ?v) = _ => change (szk (set_opt_len a v)) with (szk a)
  | |- szk (set_pending ?a ?v) = _ => change (szk (set_pending a v)) with (szk a)
  | |- szk (set_pending_buf ?a ?v) = _ => change (szk (set_pending_buf a v)) with (szk a)
  | |- szk (set_pending_out ?a ?v) = _ => change (szk (set_pending_out a v)) with (szk a)
  | |- szk (set_prev ?a ?v) = _ => change (szk (set_prev a v)) with (szk a)
  | |- szk (set_slid ?a ?v) = _ => change (szk (set_slid a v)) with (szk a)
  | |- szk (set_prev_length ?a ?v) = _ => change (szk (set_prev_length a v)) with (szk a)
  | |- szk (set_prev_match ?a ?v) = _ => change (szk (set_prev_match a v)) with (szk a)
  | |- szk (set_static_len ?a ?v) = _ => change (szk (set_static_len a v)) with (szk a)
  | |- szk (set_status ?a ?v) = _ => change (szk (set_status a v)) with (szk a)
  | |- szk (set_strategy ?a ?v) = _ => change (szk (set_strategy a v)) with (szk a)
  | |- szk (set_strm ?a ?v) = _ => change (szk (set_strm a v)) with (szk a)
  | |- szk (set_strstart ?a ?v) = _ => change (szk (set_strstart a v)) with (szk a)
  | |- szk (set_sym_end ?a ?v) = _ => change (szk (set_sym_end a v)) with (szk a)
  | |- szk (set_sym_next ?a ?v) = _ => change (szk (set_sym_next a v)) with (szk a)
  | |- szk (set_window ?a ?v) = _ => change (szk (set_window a v)) with (szk a)
  | |- szk (set_wrap ?a ?v) = _ => change (szk (set_wrap a v)) with (szk a)
  | |- szk (put_byte ?a ?v) = _ => change (szk (put_byte a v)) with (szk a)
  | |- szk (putShortMSB ?a ?v) = _ => change (szk (putShortMSB a v)) with (szk a)
  | |- szk (set_tree_fc ?a ?v ?w) = _ => change (szk (set_tree_fc a v w)) with (szk a)
  | |- szk (set_tree_dl ?a ?v ?w) = _ => change (szk (set_tree_dl a v w)) with (szk a)
  | |- szk (set_max_code ?a ?v ?w) = _ => change (szk (set_max_code a v w)) with (szk a)
  | |- szk (sym_buf_set ?a ?v ?w) = _ => change (szk (sym_buf_set a v w)) with (szk a)
  | |- szk (set_Freq ?a ?v ?w ?x) = _ => change (szk (set_Freq a v w x)) with (szk a)
  | |- szk (tr_flush_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (szk_tr_flush_block a x0 x1 x2))
  | |- szk (tr_stored_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (szk_tr_stored_block a x0 x1 x2))
  | |- szk (tr_align ?a ) = _ => apply (eq_trans (szk_tr_align a ))
  | |- szk (flush_pending ?a ) = _ => apply (eq_trans (szk_flush_pending a ))
  | |- szk (bi_flush ?a ) = _ => apply (eq_trans (szk_bi_flush a ))
  | |- szk (clear_hash ?a ) = _ => apply (eq_trans (szk_clear_hash a ))
  | |- szk (slide_hash ?a ) = _ => apply (eq_trans (szk_slide_hash a ))
  | |- szk (fill_window ?a ) = _ => apply (eq_trans (szk_fill_window a ))
  | |- szk (flush_block_only ?a ?x0) = _ => apply (eq_trans (szk_flush_block_only a x0))
  | |- szk (fst (tr_tally_lit ?a ?x0)) = _ => apply (eq_trans (szk_tr_tally_lit a x0))
  | |- szk (fst (tr_tally_dist ?a ?x0 ?x1)) = _ => apply (eq_trans (szk_tr_tally_dist a x0 x1))
  | |- szk (fst (insert_string ?a ?x0)) = _ => apply (eq_trans (szk_insert_string a x0))
  | |- szk (fst (read_buf ?a ?x0 ?x1)) = _ => apply (eq_trans (szk_read_buf a x0 x1))
  | |- szk (fst (longest_match ?a ?x0)) = _ => apply (eq_trans (szk_longest_match a x0))
  | |- szk (fill_window_insert ?fu ?a ?x0) = _ => apply (eq_trans (szk_fill_window_insert fu a x0))
  | |- szk (fst (flush_block ?a ?x0)) = _ => apply (eq_trans (szk_flush_block a x0))
  | |- szk (fst (deflate_tail ?a ?x0)) = _ => apply (eq_trans (szk_deflate_tail a x0))
  | |- szk (deflate_stored_used ?a ?x0) = _ => apply (eq_trans (szk_deflate_stored_used a x0))
  | |- szk (fst (deflate_stored_fin ?a ?x0)) = _ => apply (eq_trans (szk_deflate_stored_fin a x0))
  | |- szk (fst (deflate_stored_slide ?a ?x0)) = _ => apply (eq_trans (szk_deflate_stored_slide a x0))
  | |- szk (fst (deflate_stored_loop ?fu ?a ?x0 ?x1)) = _ => apply (eq_trans (szk_deflate_stored_loop fu a x0 x1))
  | |- szk (match ?t with pair _ _ => _ end) = szk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hszk" in assert (H : szk (fst t) = szk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- szk (fst (match ?t with pair _ _ => _ end)) = szk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hszk" in assert (H : szk (fst t) = szk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- szk (match ?o with Some _ => _ | None => _ end) = _ => destruct o; cbv beta iota
  | |- szk (fst (match ?o with Some _ => _ | None => _ end)) = _ => destruct o; cbv beta iota
  | |- szk (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end) = _ => destruct o; cbv beta iota
  | |- szk (fst (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end)) = _ => destruct o; cbv beta iota
  | |- szk (match ?o with RB_window _ => _ | RB_next_out => _ end) = _ => destruct o; cbv beta iota
  | |- szk (fst (match ?o with RB_window _ => _ | RB_next_out => _ end)) = _ => destruct o; cbv beta iota
  | |- szk (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end) = _ => destruct o; cbv beta iota
  | |- szk (fst (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end)) = _ => destruct o; cbv beta iota
  | |- szk (if ?c then _ else _) = _ => destruct c
  | |- szk (fst (if ?c then _ else _)) = _ => destruct c
  | |- szk ?y = szk _ => is_var y; assumption
  end.
Ltac szkgoE := repeat szkgoE1.

Lemma szk_deflate_stored_mid : forall s flush, szk (fst (deflate_stored_mid s flush)) = szk s.
Proof. intros. cbv beta delta [deflate_stored_mid]. szkgoE. Qed.
Lemma szk_deflate_stored : forall s flush, szk (fst (deflate_stored s flush)) = szk s.
Proof.
  intros. cbv beta delta [deflate_stored]. szkgoE; apply (eq_trans (szk_deflate_stored_mid _ _)); szkgoE.
Qed.

Lemma szk_deflate_fast_insert : forall f s, szk (deflate_fast_insert f s) = szk s.
Proof.
  induction f as [|f IH]; intros s; [reflexivity|]. cbn [deflate_fast_insert].
  szkgoE; apply (eq_trans (IH _)); szkgoE.
Qed.
Lemma szk_deflate_slow_insert : forall f s mi, szk (deflate_slow_insert f s mi) = szk s.
Proof.
  induction f as [|f IH]; intros s mi; [reflexivity|]. cbn [deflate_slow_insert].
  szkgoE; apply (eq_trans (IH _ _)); szkgoE.
Qed.

Ltac szkgoF1 :=
  lazymatch goal with
  | |- szk ?x = szk ?x => reflexivity
  | |- szk (let x := ?t in @?E x) = szk ?s0 =>
      first [ is_var t; change (szk (E t) = szk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hszk" in assert (H : szk t = szk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- szk (fst (let x := ?t in @?E x)) = szk ?s0 =>
      first [ is_var t; change (szk (fst (E t)) = szk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hszk" in assert (H : szk t = szk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- szk (fst (?a, ?b)) = _ => change (szk (fst (a, b))) with (szk a)
  | |- szk (set_bi_buf ?a ?v) = _ => change (szk (set_bi_buf a v)) with (szk a)
  | |- szk (set_bi_valid ?a ?v) = _ => change (szk (set_bi_valid a v)) with (szk a)
  | |- szk (set_bl_count ?a ?v) = _ => change (szk (set_bl_count a v)) with (szk a)
  | |- szk (set_bl_max_code ?a ?v) = _ => change (szk (set_bl_max_code a v)) with (szk a)
  | |- szk (set_bl_tree_dl ?a ?v) = _ => change (szk (set_bl_tree_dl a v)) with (szk a)
  | |- szk (set_bl_tree_fc ?a ?v) = _ => change (szk (set_bl_tree_fc a v)) with (szk a)
  | |- szk (set_block_start ?a ?v) = _ => change (szk (set_block_start a v)) with (szk a)
  | |- szk (set_d_max_code ?a ?v) = _ => change (szk (set_d_max_code a v)) with (szk a)
  | |- szk (set_depth ?a ?v) = _ => change (szk (set_depth a v)) with (szk a)
  | |- szk (set_dyn_dtree_dl ?a ?v) = _ => change (szk (set_dyn_dtree_dl a v)) with (szk a)
  | |- szk (set_dyn_dtree_fc ?a ?v) = _ => change (szk (set_dyn_dtree_fc a v)) with (szk a)
  | |- szk (set_dyn_ltree_dl ?a ?v) = _ => change (szk (set_dyn_ltree_dl a v)) with (szk a)
  | |- szk (set_dyn_ltree_fc ?a ?v) = _ => change (szk (set_dyn_ltree_fc a v)) with (szk a)
  | |- szk (set_good_match ?a ?v) = _ => change (szk (set_good_match a v)) with (szk a)
  | |- szk (set_gzhead ?a ?v) = _ => change (szk (set_gzhead a v)) with (szk a)
  | |- szk (set_gzindex ?a ?v) = _ => change (szk (set_gzindex a v)) with (szk a)
  | |- szk (set_head ?a ?v) = _ => change (szk (set_head a v)) with (szk a)
  | |- szk (set_heap ?a ?v) = _ => change (szk (set_heap a v)) with (szk a)
  | |- szk (set_heap_len ?a ?v) = _ => change (szk (set_heap_len a v)) with (szk a)
  | |- szk (set_heap_max ?a ?v) = _ => change (szk (set_heap_max a v)) with (szk a)
  | |- szk (set_high_water ?a ?v) = _ => change (szk (set_high_water a v)) with (szk a)
  | |- szk (set_ins_h ?a ?v) = _ => change (szk (set_ins_h a v)) with (szk a)
  | |- szk (set_insert ?a ?v) = _ => change (szk (set_insert a v)) with (szk a)
  | |- szk (set_l_max_code ?a ?v) = _ => change (szk (set_l_max_code a v)) with (szk a)
  | |- szk (set_last_flush ?a ?v) = _ => change (szk (set_last_flush a v)) with (szk a)
  | |- szk (set_level ?a ?v) = _ => change (szk (set_level a v)) with (szk a)
  | |- szk (set_lookahead ?a ?v) = _ => change (szk (set_lookahead a v)) with (szk a)
  | |- szk (set_match_available ?a ?v) = _ => change (szk (set_match_available a v)) with (szk a)
  | |- szk (set_match_length ?a ?v) = _ => change (szk (set_match_length a v)) with (szk a)
  | |- szk (set_match_start ?a ?v) = _ => change (szk (set_match_start a v)) with (szk a)
  | |- szk (set_matches ?a ?v) = _ => change (szk (set_matches a v)) with (szk a)
  | |- szk (set_max_chain_length ?a ?v) = _ => change (szk (set_max_chain_length a v)) with (szk a)
  | |- szk (set_max_lazy_match ?a ?v) = _ => change (szk (set_max_lazy_match a v)) with (szk a)
  | |- szk (set_method ?a ?v) = _ => change (szk (set_method a v)) with (szk a)
  | |- szk (set_nice_match ?a ?v) = _ => change (szk (set_nice_match a v)) with (szk a)
  | |- szk (set_opt_len ?a ?v) = _ => change (szk (set_opt_len a v)) with (szk a)
  | |- szk (set_pending ?a ?v) = _ => change (szk (set_pending a v)) with (szk a)
  | |- szk (set_pending_buf ?a ?v) = _ => change (szk (set_pending_buf a v)) with (szk a)
  | |- szk (set_pending_out ?a ?v) = _ => change (szk (set_pending_out a v)) with (szk a)
  | |- szk (set_prev ?a ?v) = _ => change (szk (set_prev a v)) with (szk a)
  | |- szk (set_slid ?a ?v) = _ => change (szk (set_slid a v)) with (szk a)
  | |- szk (set_prev_length ?a ?v) = _ => change (szk (set_prev_length a v)) with (szk a)
  | |- szk (set_prev_match ?a ?v) = _ => change (szk (set_prev_match a v)) with (szk a)
  | |- szk (set_static_len ?a ?v) = _ => change (szk (set_static_len a v)) with (szk a)
  | |- szk (set_status ?a ?v) = _ => change (szk (set_status a v)) with (szk a)
  | |- szk (set_strategy ?a ?v) = _ => change (szk (set_strategy a v)) with (szk a)
  | |- szk (set_strm ?a ?v) = _ => change (szk (set_strm a v)) with (szk a)
  | |- szk (set_strstart ?a ?v) = _ => change (szk (set_strstart a v)) with (szk a)
  | |- szk (set_sym_end ?a ?v) = _ => change (szk (set_sym_end a v)) with (szk a)
  | |- szk (set_sym_next ?a ?v) = _ => change (szk (set_sym_next a v)) with (szk a)
  | |- szk (set_window ?a ?v) = _ => change (szk (set_window a v)) with (szk a)
  | |- szk (set_wrap ?a ?v) = _ => change (szk (set_wrap a v)) with (szk a)
  | |- szk (put_byte ?a ?v) = _ => change (szk (put_byte a v)) with (szk a)
  | |- szk (putShortMSB ?a ?v) = _ => change (szk (putShortMSB a v)) with (szk a)
  | |- szk (set_tree_fc ?a ?v ?w) = _ => change (szk (set_tree_fc a v w)) with (szk a)
  | |- szk (set_tree_dl ?a ?v ?w) = _ => change (szk (set_tree_dl a v w)) with (szk a)
  | |- szk (set_max_code ?a ?v ?w) = _ => change (szk (set_max_code a v w)) with (szk a)
  | |- szk (sym_buf_set ?a ?v ?w) = _ => change (szk (sym_buf_set a v w)) with (szk a)
  | |- szk (set_Freq ?a ?v ?w ?x) = _ => change (szk (set_Freq a v w x)) with (szk a)
  | |- szk (tr_flush_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (szk_tr_flush_block a x0 x1 x2))
  | |- szk (tr_stored_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (szk_tr_stored_block a x0 x1 x2))
  | |- szk (tr_align ?a ) = _ => apply (eq_trans (szk_tr_align a ))
  | |- szk (flush_pending ?a ) = _ => apply (eq_trans (szk_flush_pending a ))
  | |- szk (bi_flush ?a ) = _ => apply (eq_trans (szk_bi_flush a ))
  | |- szk (clear_hash ?a ) = _ => apply (eq_trans (szk_clear_hash a ))
  | |- szk (slide_hash ?a ) = _ => apply (eq_trans (szk_slide_hash a ))
  | |- szk (fill_window ?a ) = _ => apply (eq_trans (szk_fill_window a ))
  | |- szk (flush_block_only ?a ?x0) = _ => apply (eq_trans (szk_flush_block_only a x0))
  | |- szk (fst (tr_tally_lit ?a ?x0)) = _ => apply (eq_trans (szk_tr_tally_lit a x0))
  | |- szk (fst (tr_tally_dist ?a ?x0 ?x1)) = _ => apply (eq_trans (szk_tr_tally_dist a x0 x1))
  | |- szk (fst (insert_string ?a ?x0)) = _ => apply (eq_trans (szk_insert_string a x0))
  | |- szk (fst (read_buf ?a ?x0 ?x1)) = _ => apply (eq_trans (szk_read_buf a x0 x1))
  | |- szk (fst (longest_match ?a ?x0)) = _ => apply (eq_trans (szk_longest_match a x0))
  | |- szk (fill_window_insert ?fu ?a ?x0) = _ => apply (eq_trans (szk_fill_window_insert fu a x0))
  | |- szk (fst (flush_block ?a ?x0)) = _ => apply (eq_trans (szk_flush_block a x0))
  | |- szk (fst (deflate_tail ?a ?x0)) = _ => apply (eq_trans (szk_deflate_tail a x0))
  | |- szk (deflate_stored_used ?a ?x0) = _ => apply (eq_trans (szk_deflate_stored_used a x0))
  | |- szk (fst (deflate_stored_fin ?a ?x0)) = _ => apply (eq_trans (szk_deflate_stored_fin a x0))
  | |- szk (fst (deflate_stored_slide ?a ?x0)) = _ => apply (eq_trans (szk_deflate_stored_slide a x0))
  | |- szk (fst (deflate_stored_loop ?fu ?a ?x0 ?x1)) = _ => apply (eq_trans (szk_deflate_stored_loop fu a x0 x1))
  | |- szk (deflate_fast_insert ?fu ?a) = _ => apply (eq_trans (szk_deflate_fast_insert fu a))
  | |- szk (deflate_slow_insert ?fu ?a ?x0) = _ => apply (eq_trans (szk_deflate_slow_insert fu a x0))
  | |- szk (match ?t with pair _ _ => _ end) = szk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hszk" in assert (H : szk (fst t) = szk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- szk (fst (match ?t with pair _ _ => _ end)) = szk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hszk" in assert (H : szk (fst t) = szk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- szk (match ?o with Some _ => _ | None => _ end) = _ => destruct o; cbv beta iota
  | |- szk (fst (match ?o with Some _ => _ | None => _ end)) = _ => destruct o; cbv beta iota
  | |- szk (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end) = _ => destruct o; cbv beta iota
  | |- szk (fst (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end)) = _ => destruct o; cbv beta iota
  | |- szk (match ?o with RB_window _ => _ | RB_next_out => _ end) = _ => destruct o; cbv beta iota
  | |- szk (fst (match ?o with RB_window _ => _ | RB_next_out => _ end)) = _ => destruct o; cbv beta iota
  | |- szk (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end) = _ => destruct o; cbv beta iota
  | |- szk (fst (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end)) = _ => destruct o; cbv beta iota
  | |- szk (if ?c then _ else _) = _ => destruct c
  | |- szk (fst (if ?c then _ else _)) = _ => destruct c
  | |- szk ?y = szk _ => is_var y; assumption
  end.
Ltac szkgoF := repeat szkgoF1.

Lemma szk_deflate_fast_body : forall s flush, szk (fst (deflate_fast_body s flush)) = szk s.
Proof. intros. cbv beta delta [deflate_fast_body]. szkgoF. Qed.
Lemma szk_deflate_slow_body : forall s flush, szk (fst (deflate_slow_body s flush)) = szk s.
Proof. intros. cbv beta delta [deflate_slow_body]. szkgoF. Qed.
Lemma szk_deflate_huff_body : forall s flush, szk (fst (deflate_huff_body s flush)) = szk s.
Proof. intros. cbv beta delta [deflate_huff_body]. szkgoF. Qed.
Lemma szk_deflate_rle_body : forall s flush, szk (fst (deflate_rle_body s flush)) = szk s.
Proof. intros. cbv beta delta [deflate_rle_body]. szkgoF. Qed.

Lemma szk_deflate_fast_loop : forall fuel s flush, szk (fst (deflate_fast_loop fuel s flush)) = szk s.
Proof.
  induction fuel as [|fuel IH]; intros; [reflexivity|]. cbn [deflate_fast_loop].
  pose proof (szk_deflate_fast_body s flush) as X. destruct (deflate_fast_body s flush) as [s1 o]. cbn [fst] in X.
  destruct o; cbn [fst]; [rewrite IH; exact X | exact X | exact X].
Qed.
Lemma szk_deflate_slow_loop : forall fuel s flush, szk (fst (deflate_slow_loop fuel s flush)) = szk s.
Proof.
  induction fuel as [|fuel IH]; intros; [reflexivity|]. cbn [deflate_slow_loop].
  pose proof (szk_deflate_slow_body s flush) as X. destruct (deflate_slow_body s flush) as [s1 o]. cbn [fst] in X.
  destruct o; cbn [fst]; [rewrite IH; exact X | exact X | exact X].
Qed.
Lemma szk_deflate_huff_loop : forall fuel s flush, szk (fst (deflate_huff_loop fuel s flush)) = szk s.
Proof.
  induction fuel as [|fuel IH]; intros; [reflexivity|]. cbn [deflate_huff_loop].
  pose proof (szk_deflate_huff_body s flush) as X. destruct (deflate_huff_body s flush) as [s1 o]. cbn [fst] in X.
  destruct o; cbn [fst]; [rewrite IH; exact X | exact X | exact X].
Qed.
Lemma szk_deflate_rle_loop : forall fuel s flush, szk (fst (deflate_rle_loop fuel s flush)) = szk s.
Proof.
  induction fuel as [|fuel IH]; intros; [reflexivity|]. cbn [deflate_rle_loop].
  pose proof (szk_deflate_rle_body s flush) as X. destruct (deflate_rle_body s flush) as [s1 o]. cbn [fst] in X.
  destruct o; cbn [fst]; [rewrite IH; exact X | exact X | exact X].
Qed.

Ltac szkgoG1 :=
  lazymatch goal with
  | |- szk ?x = szk ?x => reflexivity
  | |- szk (let x := ?t in @?E x) = szk ?s0 =>
      first [ is_var t; change (szk (E t) = szk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hszk" in assert (H : szk t = szk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- szk (fst (let x := ?t in @?E x)) = szk ?s0 =>
      first [ is_var t; change (szk (fst (E t)) = szk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hszk" in assert (H : szk t = szk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- szk (fst (?a, ?b)) = _ => change (szk (fst (a, b))) with (szk a)
  | |- szk (set_bi_buf ?a ?v) = _ => change (szk (set_bi_buf a v)) with (szk a)
  | |- szk (set_bi_valid ?a ?v) = _ => change (szk (set_bi_valid a v)) with (szk a)
  | |- szk (set_bl_count ?a ?v) = _ => change (szk (set_bl_count a v)) with (szk a)
  | |- szk (set_bl_max_code ?a ?v) = _ => change (szk (set_bl_max_code a v)) with (szk a)
  | |- szk (set_bl_tree_dl ?a ?v) = _ => change (szk (set_bl_tree_dl a v)) with (szk a)
  | |- szk (set_bl_tree_fc ?a ?v) = _ => change (szk (set_bl_tree_fc a v)) with (szk a)
  | |- szk (set_block_start ?a ?v) = _ => change (szk (set_block_start a v)) with (szk a)
  | |- szk (set_d_max_code ?a ?v) = _ => change (szk (set_d_max_code a v)) with (szk a)
  | |- szk (set_depth ?a ?v) = _ => change (szk (set_depth a v)) with (szk a)
  | |- szk (set_dyn_dtree_dl ?a ?v) = _ => change (szk (set_dyn_dtree_dl a v)) with (szk a)
  | |- szk (set_dyn_dtree_fc ?a ?v) = _ => change (szk (set_dyn_dtree_fc a v)) with (szk a)
  | |- szk (set_dyn_ltree_dl ?a ?v) = _ => change (szk (set_dyn_ltree_dl a v)) with (szk a)
  | |- szk (set_dyn_ltree_fc ?a ?v) = _ => change (szk (set_dyn_ltree_fc a v)) with (szk a)
  | |- szk (set_good_match ?a ?v) = _ => change (szk (set_good_match a v)) with (szk a)
  | |- szk (set_gzhead ?a ?v) = _ => change (szk (set_gzhead a v)) with (szk a)
  | |- szk (set_gzindex ?a ?v) = _ => change (szk (set_gzindex a v)) with (szk a)
  | |- szk (set_head ?a ?v) = _ => change (szk (set_head a v)) with (szk a)
  | |- szk (set_heap ?a ?v) = _ => change (szk (set_heap a v)) with (szk a)
  | |- szk (set_heap_len ?a ?v) = _ => change (szk (set_heap_len a v)) with (szk a)
  | |- szk (set_heap_max ?a ?v) = _ => change (szk (set_heap_max a v)) with (szk a)
  | |- szk (set_high_water ?a ?v) = _ => change (szk (set_high_water a v)) with (szk a)
  | |- szk (set_ins_h ?a ?v) = _ => change (szk (set_ins_h a v)) with (szk a)
  | |- szk (set_insert ?a ?v) = _ => change (szk (set_insert a v)) with (szk a)
  | |- szk (set_l_max_code ?a ?v) = _ => change (szk (set_l_max_code a v)) with (szk a)
  | |- szk (set_last_flush ?a ?v) = _ => change (szk (set_last_flush a v)) with (szk a)
  | |- szk (set_level ?a ?v) = _ => change (szk (set_level a v)) with (szk a)
  | |- szk (set_lookahead ?a ?v) = _ => change (szk (set_lookahead a v)) with (szk a)
  | |- szk (set_match_available ?a ?v) = _ => change (szk (set_match_available a v)) with (szk a)
  | |- szk (set_match_length ?a ?v) = _ => change (szk (set_match_length a v)) with (szk a)
  | |- szk (set_match_start ?a ?v) = _ => change (szk (set_match_start a v)) with (szk a)
  | |- szk (set_matches ?a ?v) = _ => change (szk (set_matches a v)) with (szk a)
  | |- szk (set_max_chain_length ?a ?v) = _ => change (szk (set_max_chain_length a v)) with (szk a)
  | |- szk (set_max_lazy_match ?a ?v) = _ => change (szk (set_max_lazy_match a v)) with (szk a)
  | |- szk (set_method ?a ?v) = _ => change (szk (set_method a v)) with (szk a)
  | |- szk (set_nice_match ?a ?v) = _ => change (szk (set_nice_match a v)) with (szk a)
  | |- szk (set_opt_len ?a ?v) = _ => change (szk (set_opt_len a v)) with (szk a)
  | |- szk (set_pending ?a ?v) = _ => change (szk (set_pending a v)) with (szk a)
  | |- szk (set_pending_buf ?a ?v) = _ => change (szk (set_pending_buf a v)) with (szk a)
  | |- szk (set_pending_out ?a ?v) = _ => change (szk (set_pending_out a v)) with (szk a)
  | |- szk (set_prev ?a ?v) = _ => change (szk (set_prev a v)) with (szk a)
  | |- szk (set_slid ?a ?v) = _ => change (szk (set_slid a v)) with (szk a)
  | |- szk (set_prev_length ?a ?v) = _ => change (szk (set_prev_length a v)) with (szk a)
  | |- szk (set_prev_match ?a ?v) = _ => change (szk (set_prev_match a v)) with (szk a)
  | |- szk (set_static_len ?a ?v) = _ => change (szk (set_static_len a v)) with (szk a)
  | |- szk (set_status ?a ?v) = _ => change (szk (set_status a v)) with (szk a)
  | |- szk (set_strategy ?a ?v) = _ => change (szk (set_strategy a v)) with (szk a)
  | |- szk (set_strm ?a ?v) = _ => change (szk (set_strm a v)) with (szk a)
  | |- szk (set_strstart ?a ?v) = _ => change (szk (set_strstart a v)) with (szk a)
  | |- szk (set_sym_end ?a ?v) = _ => change (szk (set_sym_end a v)) with (szk a)
  | |- szk (set_sym_next ?a ?v) = _ => change (szk (set_sym_next a v)) with (szk a)
  | |- szk (set_window ?a ?v) = _ => change (szk (set_window a v)) with (szk a)
  | |- szk (set_wrap ?a ?v) = _ => change (szk (set_wrap a v)) with (szk a)
  | |- szk (put_byte ?a ?v) = _ => change (szk (put_byte a v)) with (szk a)
  | |- szk (putShortMSB ?a ?v) = _ => change (szk (putShortMSB a v)) with (szk a)
  | |- szk (set_tree_fc ?a ?v ?w) = _ => change (szk (set_tree_fc a v w)) with (szk a)
  | |- szk (set_tree_dl ?a ?v ?w) = _ => change (szk (set_tree_dl a v w)) with (szk a)
  | |- szk (set_max_code ?a ?v ?w) = _ => change (szk (set_max_code a v w)) with (szk a)
  | |- szk (sym_buf_set ?a ?v ?w) = _ => change (szk (sym_buf_set a v w)) with (szk a)
  | |- szk (set_Freq ?a ?v ?w ?x) = _ => change (szk (set_Freq a v w x)) with (szk a)
  | |- szk (tr_flush_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (szk_tr_flush_block a x0 x1 x2))
  | |- szk (tr_stored_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (szk_tr_stored_block a x0 x1 x2))
  | |- szk (tr_align ?a ) = _ => apply (eq_trans (szk_tr_align a ))
  | |- szk (flush_pending ?a ) = _ => apply (eq_trans (szk_flush_pending a ))
  | |- szk (bi_flush ?a ) = _ => apply (eq_trans (szk_bi_flush a ))
  | |- szk (clear_hash ?a ) = _ => apply (eq_trans (szk_clear_hash a ))
  | |- szk (slide_hash ?a ) = _ => apply (eq_trans (szk_slide_hash a ))
  | |- szk (fill_window ?a ) = _ => apply (eq_trans (szk_fill_window a ))
  | |- szk (flush_block_only ?a ?x0) = _ => apply (eq_trans (szk_flush_block_only a x0))
  | |- szk (fst (tr_tally_lit ?a ?x0)) = _ => apply (eq_trans (szk_tr_tally_lit a x0))
  | |- szk (fst (tr_tally_dist ?a ?x0 ?x1)) = _ => apply (eq_trans (szk_tr_tally_dist a x0 x1))
  | |- szk (fst (insert_string ?a ?x0)) = _ => apply (eq_trans (szk_insert_string a x0))
  | |- szk (fst (read_buf ?a ?x0 ?x1)) = _ => apply (eq_trans (szk_read_buf a x0 x1))
  | |- szk (fst (longest_match ?a ?x0)) = _ => apply (eq_trans (szk_longest_match a x0))
  | |- szk (fill_window_insert ?fu ?a ?x0) = _ => apply (eq_trans (szk_fill_window_insert fu a x0))
  | |- szk (fst (flush_block ?a ?x0)) = _ => apply (eq_trans (szk_flush_block a x0))
  | |- szk (fst (deflate_tail ?a ?x0)) = _ => apply (eq_trans (szk_deflate_tail a x0))
  | |- szk (deflate_stored_used ?a ?x0) = _ => apply (eq_trans (szk_deflate_stored_used a x0))
  | |- szk (fst (deflate_stored_fin ?a ?x0)) = _ => apply (eq_trans (szk_deflate_stored_fin a x0))
  | |- szk (fst (deflate_stored_slide ?a ?x0)) = _ => apply (eq_trans (szk_deflate_stored_slide a x0))
  | |- szk (fst (deflate_stored_loop ?fu ?a ?x0 ?x1)) = _ => apply (eq_trans (szk_deflate_stored_loop fu a x0 x1))
  | |- szk (deflate_fast_insert ?fu ?a) = _ => apply (eq_trans (szk_deflate_fast_insert fu a))
  | |- szk (deflate_slow_insert ?fu ?a ?x0) = _ => apply (eq_trans (szk_deflate_slow_insert fu a x0))
  | |- szk (fst (deflate_fast_loop ?fu ?a ?x0)) = _ => apply (eq_trans (szk_deflate_fast_loop fu a x0))
  | |- szk (fst (deflate_slow_loop ?fu ?a ?x0)) = _ => apply (eq_trans (szk_deflate_slow_loop fu a x0))
  | |- szk (fst (deflate_huff_loop ?fu ?a ?x0)) = _ => apply (eq_trans (szk_deflate_huff_loop fu a x0))
  | |- szk (fst (deflate_rle_loop ?fu ?a ?x0)) = _ => apply (eq_trans (szk_deflate_rle_loop fu a x0))
  | |- szk (fst (deflate_stored ?a ?x0)) = _ => apply (eq_trans (szk_deflate_stored a x0))
  | |- szk (match ?t with pair _ _ => _ end) = szk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hszk" in assert (H : szk (fst t) = szk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- szk (fst (match ?t with pair _ _ => _ end)) = szk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hszk" in assert (H : szk (fst t) = szk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- szk (match ?o with Some _ => _ | None => _ end) = _ => destruct o; cbv beta iota
  | |- szk (fst (match ?o with Some _ => _ | None => _ end)) = _ => destruct o; cbv beta iota
  | |- szk (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end) = _ => destruct o; cbv beta iota
  | |- szk (fst (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end)) = _ => destruct o; cbv beta iota
  | |- szk (match ?o with RB_window _ => _ | RB_next_out => _ end) = _ => destruct o; cbv beta iota
  | |- szk (fst (match ?o with RB_window _ => _ | RB_next_out => _ end)) = _ => destruct o; cbv beta iota
  | |- szk (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end) = _ => destruct o; cbv beta iota
  | |- szk (fst (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end)) = _ => destruct o; cbv beta iota
  | |- szk (if ?c then _ else _) = _ => destruct c
  | |- szk (fst (if ?c then _ else _)) = _ => destruct c
  | |- szk ?y = szk _ => is_var y; assumption
  end.
Ltac szkgoG := repeat szkgoG1.

Lemma szk_deflate_fast : forall s flush, szk (fst (deflate_fast s flush)) = szk s.
Proof. intros. cbv beta delta [deflate_fast]. szkgoG. Qed.
Lemma szk_deflate_slow : forall s flush, szk (fst (deflate_slow s flush)) = szk s.
Proof. intros. cbv beta delta [deflate_slow]. szkgoG. Qed.
Lemma szk_deflate_huff : forall s flush, szk (fst (deflate_huff s flush)) = szk s.
Proof. intros. cbv beta delta [deflate_huff]. szkgoG. Qed.
Lemma szk_deflate_rle : forall s flush, szk (fst (deflate_rle s flush)) = szk s.
Proof. intros. cbv beta delta [deflate_rle]. szkgoG. Qed.
Lemma szk_run_compress_func : forall s flush, szk (fst (run_compress_func s flush)) = szk s.
Proof.
  intros. cbv beta delta [run_compress_func].
  destruct (_ =? 0); [apply szk_deflate_stored|]. destruct (_ =? _); [apply szk_deflate_huff|].
  destruct (_ =? _); [apply szk_deflate_rle|]. destruct (_ <=? _); [apply szk_deflate_fast | apply szk_deflate_slow].
Qed.
Lemma szk_err_return : forall s e, szk (fst (err_return s e)) = szk s.
Proof. reflexivity. Qed.
Lemma szk_deflate_zlib_header : forall s, szk (fst (deflate_zlib_header s)) = szk s.
Proof. intros. cbv beta delta [deflate_zlib_header]. szkgoG. Qed.
Lemma szk_deflate_gzip_header : forall s, szk (fst (deflate_gzip_header s)) = szk s.
Proof. intros. cbv beta delta [deflate_gzip_header]. szkgoG. Qed.
Lemma szk_deflate_trailer : forall s, szk (fst (deflate_trailer s)) = szk s.
Proof. intros. cbv beta delta [deflate_trailer]. szkgoG. Qed.

Ltac szkgoH1 :=
  lazymatch goal with
  | |- szk ?x = szk ?x => reflexivity
  | |- szk (let x := ?t in @?E x) = szk ?s0 =>
      first [ is_var t; change (szk (E t) = szk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hszk" in assert (H : szk t = szk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- szk (fst (let x := ?t in @?E x)) = szk ?s0 =>
      first [ is_var t; change (szk (fst (E t)) = szk s0); cbv beta
            | lazymatch type of t with
              | deflate_state => let H := fresh "Hszk" in assert (H : szk t = szk s0); [ | generalize H; generalize t; let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy ]
              | _ => generalize t; let y := fresh "v" in intros y
              end ]
  | |- szk (fst (?a, ?b)) = _ => change (szk (fst (a, b))) with (szk a)
  | |- szk (set_bi_buf ?a ?v) = _ => change (szk (set_bi_buf a v)) with (szk a)
  | |- szk (set_bi_valid ?a ?v) = _ => change (szk (set_bi_valid a v)) with (szk a)
  | |- szk (set_bl_count ?a ?v) = _ => change (szk (set_bl_count a v)) with (szk a)
  | |- szk (set_bl_max_code ?a ?v) = _ => change (szk (set_bl_max_code a v)) with (szk a)
  | |- szk (set_bl_tree_dl ?a ?v) = _ => change (szk (set_bl_tree_dl a v)) with (szk a)
  | |- szk (set_bl_tree_fc ?a ?v) = _ => change (szk (set_bl_tree_fc a v)) with (szk a)
  | |- szk (set_block_start ?a ?v) = _ => change (szk (set_block_start a v)) with (szk a)
  | |- szk (set_d_max_code ?a ?v) = _ => change (szk (set_d_max_code a v)) with (szk a)
  | |- szk (set_depth ?a ?v) = _ => change (szk (set_depth a v)) with (szk a)
  | |- szk (set_dyn_dtree_dl ?a ?v) = _ => change (szk (set_dyn_dtree_dl a v)) with (szk a)
  | |- szk (set_dyn_dtree_fc ?a ?v) = _ => change (szk (set_dyn_dtree_fc a v)) with (szk a)
  | |- szk (set_dyn_ltree_dl ?a ?v) = _ => change (szk (set_dyn_ltree_dl a v)) with (szk a)
  | |- szk (set_dyn_ltree_fc ?a ?v) = _ => change (szk (set_dyn_ltree_fc a v)) with (szk a)
  | |- szk (set_good_match ?a ?v) = _ => change (szk (set_good_match a v)) with (szk a)
  | |- szk (set_gzhead ?a ?v) = _ => change (szk (set_gzhead a v)) with (szk a)
  | |- szk (set_gzindex ?a ?v) = _ => change (szk (set_gzindex a v)) with (szk a)
  | |- szk (set_head ?a ?v) = _ => change (szk (set_head a v)) with (szk a)
  | |- szk (set_heap ?a ?v) = _ => change (szk (set_heap a v)) with (szk a)
  | |- szk (set_heap_len ?a ?v) = _ => change (szk (set_heap_len a v)) with (szk a)
  | |- szk (set_heap_max ?a ?v) = _ => change (szk (set_heap_max a v)) with (szk a)
  | |- szk (set_high_water ?a ?v) = _ => change (szk (set_high_water a v)) with (szk a)
  | |- szk (set_ins_h ?a ?v) = _ => change (szk (set_ins_h a v)) with (szk a)
  | |- szk (set_insert ?a ?v) = _ => change (szk (set_insert a v)) with (szk a)
  | |- szk (set_l_max_code ?a ?v) = _ => change (szk (set_l_max_code a v)) with (szk a)
  | |- szk (set_last_flush ?a ?v) = _ => change (szk (set_last_flush a v)) with (szk a)
  | |- szk (set_level ?a ?v) = _ => change (szk (set_level a v)) with (szk a)
  | |- szk (set_lookahead ?a ?v) = _ => change (szk (set_lookahead a v)) with (szk a)
  | |- szk (set_match_available ?a ?v) = _ => change (szk (set_match_available a v)) with (szk a)
  | |- szk (set_match_length ?a ?v) = _ => change (szk (set_match_length a v)) with (szk a)
  | |- szk (set_match_start ?a ?v) = _ => change (szk (set_match_start a v)) with (szk a)
  | |- szk (set_matches ?a ?v) = _ => change (szk (set_matches a v)) with (szk a)
  | |- szk (set_max_chain_length ?a ?v) = _ => change (szk (set_max_chain_length a v)) with (szk a)
  | |- szk (set_max_lazy_match ?a ?v) = _ => change (szk (set_max_lazy_match a v)) with (szk a)
  | |- szk (set_method ?a ?v) = _ => change (szk (set_method a v)) with (szk a)
  | |- szk (set_nice_match ?a ?v) = _ => change (szk (set_nice_match a v)) with (szk a)
  | |- szk (set_opt_len ?a ?v) = _ => change (szk (set_opt_len a v)) with (szk a)
  | |- szk (set_pending ?a ?v) = _ => change (szk (set_pending a v)) with (szk a)
  | |- szk (set_pending_buf ?a ?v) = _ => change (szk (set_pending_buf a v)) with (szk a)
  | |- szk (set_pending_out ?a ?v) = _ => change (szk (set_pending_out a v)) with (szk a)
  | |- szk (set_prev ?a ?v) = _ => change (szk (set_prev a v)) with (szk a)
  | |- szk (set_slid ?a ?v) = _ => change (szk (set_slid a v)) with (szk a)
  | |- szk (set_prev_length ?a ?v) = _ => change (szk (set_prev_length a v)) with (szk a)
  | |- szk (set_prev_match ?a ?v) = _ => change (szk (set_prev_match a v)) with (szk a)
  | |- szk (set_static_len ?a ?v) = _ => change (szk (set_static_len a v)) with (szk a)
  | |- szk (set_status ?a ?v) = _ => change (szk (set_status a v)) with (szk a)
  | |- szk (set_strategy ?a ?v) = _ => change (szk (set_strategy a v)) with (szk a)
  | |- szk (set_strm ?a ?v) = _ => change (szk (set_strm a v)) with (szk a)
  | |- szk (set_strstart ?a ?v) = _ => change (szk (set_strstart a v)) with (szk a)
  | |- szk (set_sym_end ?a ?v) = _ => change (szk (set_sym_end a v)) with (szk a)
  | |- szk (set_sym_next ?a ?v) = _ => change (szk (set_sym_next a v)) with (szk a)
  | |- szk (set_window ?a ?v) = _ => change (szk (set_window a v)) with (szk a)
  | |- szk (set_wrap ?a ?v) = _ => change (szk (set_wrap a v)) with (szk a)
  | |- szk (put_byte ?a ?v) = _ => change (szk (put_byte a v)) with (szk a)
  | |- szk (putShortMSB ?a ?v) = _ => change (szk (putShortMSB a v)) with (szk a)
  | |- szk (set_tree_fc ?a ?v ?w) = _ => change (szk (set_tree_fc a v w)) with (szk a)
  | |- szk (set_tree_dl ?a ?v ?w) = _ => change (szk (set_tree_dl a v w)) with (szk a)
  | |- szk (set_max_code ?a ?v ?w) = _ => change (szk (set_max_code a v w)) with (szk a)
  | |- szk (sym_buf_set ?a ?v ?w) = _ => change (szk (sym_buf_set a v w)) with (szk a)
  | |- szk (set_Freq ?a ?v ?w ?x) = _ => change (szk (set_Freq a v w x)) with (szk a)
  | |- szk (tr_flush_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (szk_tr_flush_block a x0 x1 x2))
  | |- szk (tr_stored_block ?a ?x0 ?x1 ?x2) = _ => apply (eq_trans (szk_tr_stored_block a x0 x1 x2))
  | |- szk (tr_align ?a ) = _ => apply (eq_trans (szk_tr_align a ))
  | |- szk (flush_pending ?a ) = _ => apply (eq_trans (szk_flush_pending a ))
  | |- szk (bi_flush ?a ) = _ => apply (eq_trans (szk_bi_flush a ))
  | |- szk (clear_hash ?a ) = _ => apply (eq_trans (szk_clear_hash a ))
  | |- szk (slide_hash ?a ) = _ => apply (eq_trans (szk_slide_hash a ))
  | |- szk (fill_window ?a ) = _ => apply (eq_trans (szk_fill_window a ))
  | |- szk (flush_block_only ?a ?x0) = _ => apply (eq_trans (szk_flush_block_only a x0))
  | |- szk (fst (tr_tally_lit ?a ?x0)) = _ => apply (eq_trans (szk_tr_tally_lit a x0))
  | |- szk (fst (tr_tally_dist ?a ?x0 ?x1)) = _ => apply (eq_trans (szk_tr_tally_dist a x0 x1))
  | |- szk (fst (insert_string ?a ?x0)) = _ => apply (eq_trans (szk_insert_string a x0))
  | |- szk (fst (read_buf ?a ?x0 ?x1)) = _ => apply (eq_trans (szk_read_buf a x0 x1))
  | |- szk (fst (longest_match ?a ?x0)) = _ => apply (eq_trans (szk_longest_match a x0))
  | |- szk (fill_window_insert ?fu ?a ?x0) = _ => apply (eq_trans (szk_fill_window_insert fu a x0))
  | |- szk (fst (flush_block ?a ?x0)) = _ => apply (eq_trans (szk_flush_block a x0))
  | |- szk (fst (deflate_tail ?a ?x0)) = _ => apply (eq_trans (szk_deflate_tail a x0))
  | |- szk (deflate_stored_used ?a ?x0) = _ => apply (eq_trans (szk_deflate_stored_used a x0))
  | |- szk (fst (deflate_stored_fin ?a ?x0)) = _ => apply (eq_trans (szk_deflate_stored_fin a x0))
  | |- szk (fst (deflate_stored_slide ?a ?x0)) = _ => apply (eq_trans (szk_deflate_stored_slide a x0))
  | |- szk (fst (deflate_stored_loop ?fu ?a ?x0 ?x1)) = _ => apply (eq_trans (szk_deflate_stored_loop fu a x0 x1))
  | |- szk (deflate_fast_insert ?fu ?a) = _ => apply (eq_trans (szk_deflate_fast_insert fu a))
  | |- szk (deflate_slow_insert ?fu ?a ?x0) = _ => apply (eq_trans (szk_deflate_slow_insert fu a x0))
  | |- szk (fst (deflate_fast_loop ?fu ?a ?x0)) = _ => apply (eq_trans (szk_deflate_fast_loop fu a x0))
  | |- szk (fst (deflate_slow_loop ?fu ?a ?x0)) = _ => apply (eq_trans (szk_deflate_slow_loop fu a x0))
  | |- szk (fst (deflate_huff_loop ?fu ?a ?x0)) = _ => apply (eq_trans (szk_deflate_huff_loop fu a x0))
  | |- szk (fst (deflate_rle_loop ?fu ?a ?x0)) = _ => apply (eq_trans (szk_deflate_rle_loop fu a x0))
  | |- szk (fst (deflate_stored ?a ?x0)) = _ => apply (eq_trans (szk_deflate_stored a x0))
  | |- szk (fst (run_compress_func ?a ?x0)) = _ => apply (eq_trans (szk_run_compress_func a x0))
  | |- szk (fst (err_return ?a ?x0)) = _ => apply (eq_trans (szk_err_return a x0))
  | |- szk (fst (deflate_zlib_header ?a)) = _ => apply (eq_trans (szk_deflate_zlib_header a))
  | |- szk (fst (deflate_gzip_header ?a)) = _ => apply (eq_trans (szk_deflate_gzip_header a))
  | |- szk (fst (deflate_trailer ?a)) = _ => apply (eq_trans (szk_deflate_trailer a))
  | |- szk (match ?t with pair _ _ => _ end) = szk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hszk" in assert (H : szk (fst t) = szk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- szk (fst (match ?t with pair _ _ => _ end)) = szk ?s0 =>
      lazymatch type of t with
      | (deflate_state * _)%type => let H := fresh "Hszk" in assert (H : szk (fst t) = szk s0); [ | let y := fresh "y" in let n := fresh "n" in destruct t as [y n]; cbn [fst] in H; cbv beta iota ]
      | _ => let y := fresh "v" in let n := fresh "v" in destruct t as [y n]; cbv beta iota
      end
  | |- szk (match ?o with Some _ => _ | None => _ end) = _ => destruct o; cbv beta iota
  | |- szk (fst (match ?o with Some _ => _ | None => _ end)) = _ => destruct o; cbv beta iota
  | |- szk (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end) = _ => destruct o; cbv beta iota
  | |- szk (fst (match ?o with LCont => _ | LBreak => _ | LRet _ => _ end)) = _ => destruct o; cbv beta iota
  | |- szk (match ?o with RB_window _ => _ | RB_next_out => _ end) = _ => destruct o; cbv beta iota
  | |- szk (fst (match ?o with RB_window _ => _ | RB_next_out => _ end)) = _ => destruct o; cbv beta iota
  | |- szk (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end) = _ => destruct o; cbv beta iota
  | |- szk (fst (match ?o with need_more => _ | block_done => _ | finish_started => _ | finish_done => _ end)) = _ => destruct o; cbv beta iota
  | |- szk (if ?c then _ else _) = _ => destruct c
  | |- szk (fst (if ?c then _ else _)) = _ => destruct c
  | |- szk ?y = szk _ => is_var y; assumption
  end.
Ltac szkgoH := repeat szkgoH1.

Lemma szk_deflate_blocks : forall s flush, szk (fst (deflate_blocks s flush)) = szk s.
Proof. intros. cbv beta delta [deflate_blocks]. szkgoH. Qed.
Lemma szk_deflate_core : forall s flush, szk (fst (deflate_core s flush)) = szk s.
Proof. intros. cbv beta delta [deflate_core]. szkgoH; apply (eq_trans (szk_deflate_blocks _ _)); szkgoH. Qed.


(** the seven fields one by one, after deflate() *)
Corollary szk_deflate_core_fields : forall s flush,
  let X := fst (deflate_core s flush) in
  ds_w_bits X = ds_w_bits s /\ ds_w_mask X = ds_w_mask s /\ ds_hash_bits X = ds_hash_bits s
  /\ ds_hash_mask X = ds_hash_mask s /\ ds_hash_shift X = ds_hash_shift s /\ ds_window_size X = ds_window_size s
  /\ ds_pending_buf_size X = ds_pending_buf_size s.
Proof.
  intros s flush X. pose proof (szk_deflate_core s flush) as E. fold X in E. unfold szk in E.
  injection E as E1 E2 E3 E4 E5 E6 E7. repeat split; assumption.
Qed.
