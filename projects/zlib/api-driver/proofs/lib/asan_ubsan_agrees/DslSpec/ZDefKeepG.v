(* [comment removed for export]










 *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface GzHeader DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvKeep DeflateSetters RefDeflatePost DeflInvBk
  DeflateGz DeflateParams DeflateApi2 DslModelEq.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DeflKeepSt ZDefStatus.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ZDefKeepG () := KReplay.lz_vm "##zmI:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00!t4l6ZIface5ZCall00I47Corelib4Init9Datatypes4list!sF/7Numbers7BinNums1Z!tdu4ZRet!tc45Logic2eq!t}?prod00C!t_k7!wS&F!wN&SetDictionary_mK!tVA1C9!tVZ7DslSpec:ZDefStatus4dleg!uOtAd!z+-CheckC!{/x8set_strm!t,y=cstrm_of_call!y5=bool!y5n!tR0:zret!tQ$sC!{wr>Z_STREAM_ERRORC!uV;3orbC56Stdlib6ZArith6BinInt1Z3eqb!upy7ds_wrapK!#3+>2!sD=8positive!sKI3!uv<4andb!sD=neg!uxz9ds_s!}]$!yrzINIT_STATE!t/y<ds_lookahead!x6@1!yw=le!v}~w_size!#4L}wrap!x+zcset_adler!}7}!#6[o9!t+&Lz;!u,$32_upd!wCzcs!v:r!#64%7zlength!xCzset_insert!t/y?set_block_sta!t4{<!#=/%!t1q!yV,:clear_hash!xNs6zskipn!#4><su!#4>yCset_match_availabl!#4Hy@!t8,!{3~!z&%prev!t4~te=set!#9\+!t2l!#FJ&=setdict_outer!y,<6to_nat!yM=add!#6Gvfill_window!v}z!#9]$vail_in!#35y!t2$next!t1|!#;t$input!#38r;arr_of_lis!#6My;!#<x$!#7W}9MIN_MATCH!u8zcs!yZ~!xO&!yX~!#?8%!yVx4Z_OK!#W=73an!#Vvn4Prog3blk!#R%;6option!tBn9DeflInvBk2bkC!u[77f_equal!sC86eq_indK!v<<1K!#Zn:1!#R/<fst!#Y;dDeflKeepSt2s!uP98!u3%_r!t;d9ZDefKeepG<bk_!#XD&'!s~vwrap'!xlv=bk_!#C;,!u/m@!v/,start!v3oC!t&&!#GV,!t,o>!t,&!#If$'!zQo;s!y=,!y<os!y</!t~n=s!y5{s!y5~s!y5~pG>s!y5q!t$,5lkeep!v$p!#GK-_!t,%!#3Kt>bk_!#Fo-!u7mA!}A&!#Jf'!#3Mv!#Ly,!t,oD!t,&!#O7-!t-oG!t-0!#QQ'!~^f!#nF+:dleg_of_sk!#3]n>s!yG|s!yG~!#3_&!yG{s!yG~epGGs!yG9".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(* ===================================================================== *)
(** ** Rewrite tables (NOT [change]: on a NESTED setter term [change (bk (set_X a v)) with (bk a)] makes conversion compare
    [set_X a v] with the compound [a] field by field through every record layer — measured 81 s at depth 2; the DeflInvBk
    tables avoid that by peeling [let]s into variables, this file meets zeta-expanded terms, so it REWRITES with per-setter
    equations proved once on a variable) *)
(* ===================================================================== *)
Lemma bk_set_strm' y v : bk (set_strm y v) = bk y.                         Proof. reflexivity. Qed.
Lemma bk_set_pending' y v : bk (set_pending y v) = bk y.                   Proof. reflexivity. Qed.
Lemma bk_set_pending_buf' y v : bk (set_pending_buf y v) = bk y.           Proof. reflexivity. Qed.
Lemma bk_set_gzindex' y v : bk (set_gzindex y v) = bk y.                   Proof. reflexivity. Qed.
Lemma bk_set_last_flush' y v : bk (set_last_flush y v) = bk y.             Proof. reflexivity. Qed.
Lemma bk_set_status' y v : bk (set_status y v) = bk y.                     Proof. reflexivity. Qed.
Lemma bk_set_gzhead' y v : bk (set_gzhead y v) = bk y.                     Proof. reflexivity. Qed.
Lemma bk_put_byte' y v : bk (put_byte y v) = bk y.                         Proof. reflexivity. Qed.
Lemma bk_set_matches' y v : bk (set_matches y v) = bk y.                   Proof. reflexivity. Qed.
Lemma bk_set_level' y v : bk (set_level y v) = bk y.                       Proof. reflexivity. Qed.
Lemma bk_set_max_lazy_match' y v : bk (set_max_lazy_match y v) = bk y.     Proof. reflexivity. Qed.
Lemma bk_set_good_match' y v : bk (set_good_match y v) = bk y.             Proof. reflexivity. Qed.
Lemma bk_set_nice_match' y v : bk (set_nice_match y v) = bk y.             Proof. reflexivity. Qed.
Lemma bk_set_max_chain_length' y v : bk (set_max_chain_length y v) = bk y. Proof. reflexivity. Qed.
Lemma bk_set_strategy' y v : bk (set_strategy y v) = bk y.                 Proof. reflexivity. Qed.
Lemma bk_set_wrap' y v : bk (set_wrap y v) = bk y.                         Proof. reflexivity. Qed.
Lemma bk_set_strstart' y v : bk (set_strstart y v) = bk y.                 Proof. reflexivity. Qed.
Lemma bk_set_block_start' y v : bk (set_block_start y v) = bk y.           Proof. reflexivity. Qed.
Lemma bk_set_insert' y v : bk (set_insert y v) = bk y.                     Proof. reflexivity. Qed.
Lemma bk_set_lookahead' y v : bk (set_lookahead y v) = bk y.               Proof. reflexivity. Qed.
Lemma bk_set_prev_length' y v : bk (set_prev_length y v) = bk y.           Proof. reflexivity. Qed.
Lemma bk_set_match_length' y v : bk (set_match_length y v) = bk y.         Proof. reflexivity. Qed.
Lemma bk_set_match_available' y v : bk (set_match_available y v) = bk y.   Proof. reflexivity. Qed.
Lemma bk_set_ins_h' y v : bk (set_ins_h y v) = bk y.                       Proof. reflexivity. Qed.
Lemma bk_set_prev' y v : bk (set_prev y v) = bk y.                         Proof. reflexivity. Qed.
Lemma bk_set_head' y v : bk (set_head y v) = bk y.                         Proof. reflexivity. Qed.
Lemma bk_crc_pending' y b : bk (crc_pending y b) = bk y.                   Proof. reflexivity. Qed.
Lemma bk_hcrc_update' g y b : bk (hcrc_update g y b) = bk y.               Proof. unfold hcrc_update. destruct (_ && _); reflexivity. Qed.
Lemma bk_copy_extra' g y n : bk (copy_extra g y n) = bk y.                 Proof. reflexivity. Qed.
Lemma bk_need_room' y : bk (fst (need_room y)) = bk y.                     Proof. reflexivity. Qed.

Lemma sk_set_pending' y v : sk (set_pending y v) = sk y.                   Proof. reflexivity. Qed.
Lemma sk_set_pending_buf' y v : sk (set_pending_buf y v) = sk y.           Proof. reflexivity. Qed.
Lemma sk_set_gzindex' y v : sk (set_gzindex y v) = sk y.                   Proof. reflexivity. Qed.
Lemma sk_set_last_flush' y v : sk (set_last_flush y v) = sk y.             Proof. reflexivity. Qed.
Lemma sk_set_status' y v : sk (set_status y v) = v.                        Proof. reflexivity. Qed.
Lemma sk_set_gzhead' y v : sk (set_gzhead y v) = sk y.                     Proof. reflexivity. Qed.
Lemma sk_put_byte' y v : sk (put_byte y v) = sk y.                         Proof. reflexivity. Qed.
Lemma sk_set_matches' y v : sk (set_matches y v) = sk y.                   Proof. reflexivity. Qed.
Lemma sk_set_level' y v : sk (set_level y v) = sk y.                       Proof. reflexivity. Qed.
Lemma sk_set_max_lazy_match' y v : sk (set_max_lazy_match y v) = sk y.     Proof. reflexivity. Qed.
Lemma sk_set_good_match' y v : sk (set_good_match y v) = sk y.             Proof. reflexivity. Qed.
Lemma sk_set_nice_match' y v : sk (set_nice_match y v) = sk y.             Proof. reflexivity. Qed.
Lemma sk_set_max_chain_length' y v : sk (set_max_chain_length y v) = sk y. Proof. reflexivity. Qed.
Lemma sk_set_strategy' y v : sk (set_strategy y v) = sk y.                 Proof. reflexivity. Qed.
Lemma sk_set_wrap' y v : sk (set_wrap y v) = sk y.                         Proof. reflexivity. Qed.
Lemma sk_set_strstart' y v : sk (set_strstart y v) = sk y.                 Proof. reflexivity. Qed.
Lemma sk_set_block_start' y v : sk (set_block_start y v) = sk y.           Proof. reflexivity. Qed.
Lemma sk_set_insert' y v : sk (set_insert y v) = sk y.                     Proof. reflexivity. Qed.
Lemma sk_set_lookahead' y v : sk (set_lookahead y v) = sk y.               Proof. reflexivity. Qed.
Lemma sk_set_prev_length' y v : sk (set_prev_length y v) = sk y.           Proof. reflexivity. Qed.
Lemma sk_set_match_length' y v : sk (set_match_length y v) = sk y.         Proof. reflexivity. Qed.
Lemma sk_set_match_available' y v : sk (set_match_available y v) = sk y.   Proof. reflexivity. Qed.
Lemma sk_set_ins_h' y v : sk (set_ins_h y v) = sk y.                       Proof. reflexivity. Qed.
Lemma sk_set_prev' y v : sk (set_prev y v) = sk y.                         Proof. reflexivity. Qed.
Lemma sk_set_head' y v : sk (set_head y v) = sk y.                         Proof. reflexivity. Qed.
Lemma sk_crc_pending' y b : sk (crc_pending y b) = sk y.                   Proof. reflexivity. Qed.
Lemma sk_hcrc_update' g y b : sk (hcrc_update g y b) = sk y.               Proof. unfold hcrc_update. destruct (_ && _); reflexivity. Qed.
Lemma sk_copy_extra' g y n : sk (copy_extra g y n) = sk y.                 Proof. reflexivity. Qed.
Lemma sk_need_room' y : sk (fst (need_room y)) = sk y.                     Proof. reflexivity. Qed.

#[export] Hint Rewrite bk_set_strm' bk_set_pending' bk_set_pending_buf' bk_set_gzindex' bk_set_last_flush' bk_set_status' bk_set_gzhead'
  bk_put_byte' bk_set_matches' bk_set_level' bk_set_max_lazy_match' bk_set_good_match' bk_set_nice_match' bk_set_max_chain_length'
  bk_set_strategy' bk_set_wrap' bk_set_strstart' bk_set_block_start' bk_set_insert' bk_set_lookahead' bk_set_prev_length'
  bk_set_match_length' bk_set_match_available' bk_set_ins_h' bk_set_prev' bk_set_head' bk_crc_pending' bk_hcrc_update'
  bk_copy_extra' bk_need_room' bk_flush_pending bk_clear_hash bk_slide_hash bk_fill_window bk_err_return : bkdb.
#[export] Hint Rewrite sk_set_strm sk_set_pending' sk_set_pending_buf' sk_set_gzindex' sk_set_last_flush' sk_set_status' sk_set_gzhead'
  sk_put_byte' sk_set_matches' sk_set_level' sk_set_max_lazy_match' sk_set_good_match' sk_set_nice_match' sk_set_max_chain_length'
  sk_set_strategy' sk_set_wrap' sk_set_strstart' sk_set_block_start' sk_set_insert' sk_set_lookahead' sk_set_prev_length'
  sk_set_match_length' sk_set_match_available' sk_set_ins_h' sk_set_prev' sk_set_head' sk_crc_pending' sk_hcrc_update'
  sk_copy_extra' sk_need_room' sk_flush_pending sk_clear_hash sk_slide_hash sk_fill_window sk_err_return : skdb.

(** the drivers: rewrite, split an [if] / [match] under the projection, close by reflexivity or a context equation *)
Ltac bkR1 :=
  first
    [ progress (autorewrite with bkdb)
    | lazymatch goal with
      | |- bk ?x = bk ?x => reflexivity
      | |- context [bk (fst (?a, ?b))] => cbn [fst]
      | |- context [bk (if ?c then _ else _)] => destruct c
      | |- context [bk (fst (if ?c then _ else _))] => destruct c
      | |- context [bk (match ?o with Some _ => _ | None => _ end)] => destruct o
      | |- context [bk (fst (match ?o with Some _ => _ | None => _ end))] => destruct o
      | |- bk ?y = bk _ => is_var y; first [assumption| symmetry; assumption]
      end ].
Ltac bkR := repeat bkR1.
Ltac skR1 :=
  first
    [ progress (autorewrite with skdb)
    | lazymatch goal with
      | |- sk ?x = sk ?x => reflexivity
      | |- context [sk (fst (?a, ?b))] => cbn [fst]
      | |- context [sk (if ?c then _ else _)] => destruct c
      | |- context [sk (fst (if ?c then _ else _))] => destruct c
      | |- context [sk (match ?o with Some _ => _ | None => _ end)] => destruct o
      | |- context [sk (fst (match ?o with Some _ => _ | None => _ end))] => destruct o
      | |- sk ?y = sk _ => is_var y; first [assumption| symmetry; assumption]
      end ].
Ltac skR := repeat skR1.
(** the old change-based tables stay available for LET-shaped goals (variables only under the setters) *)
Ltac bkX := bkR.
Ltac skX := skR.

(** [bk] equal to the caller's, status legal: the conjunction every state function passes on *)
Definition gk (s0 s : deflate_state) : Prop := bk s = bk s0 /\ dleg s.

Lemma gk_of_sk : forall s0 s s', bk s' = bk s -> sk s' = sk s -> gk s0 s -> gk s0 s'.
Proof. intros s0 s s' B K [B0 D0]. split; [rewrite B; exact B0| eapply dleg_of_sk; [exact K| exact D0]]. Qed.
Lemma gk_status : forall s0 s v, bk s = bk s0 -> legalb v = true -> gk s0 (set_status s v).
Proof. intros s0 s v B Hv. split; [exact B| apply dleg_status; exact Hv]. Qed.

(* ===================================================================== *)
(** ** The two header loops keep [bk] and [sk] *)
(* ===================================================================== *)
Definition lkeep (s0 s : deflate_state) : Prop := bk s = bk s0 /\ sk s = sk s0.
Lemma lkeep_refl : forall s, lkeep s s.  Proof. intros s; split; reflexivity. Qed.
Lemma lkeep_trans : forall s0 s1 s2, lkeep s0 s1 -> lkeep s1 s2 -> lkeep s0 s2.
Proof. intros s0 s1 s2 [B1 K1] [B2 K2]. split; congruence. Qed.

(** one [extra_loop] trip's state *)
Lemma lkeep_extra_step : forall gzh s beg copy,
  lkeep s (flush_pending (set_gzindex (hcrc_update gzh (set_pending (copy_extra gzh s copy) (ds_pending_buf_size (copy_extra gzh s copy))) beg)
                                     (ds_gzindex (hcrc_update gzh (set_pending (copy_extra gzh s copy) (ds_pending_buf_size (copy_extra gzh s copy))) beg) + copy))).
Proof. intros gzh s beg copy. split; [bkX| skX]. Qed.

Lemma extra_loop_keep : forall fuel gzh s beg lft,
  match extra_loop fuel gzh s beg lft with
  | inl (s', _, _) => lkeep s s'
  | inr s' => lkeep s s'
  end.
Proof.
  induction fuel as [|f IH]; intros gzh s beg lft; cbn [extra_loop]; [apply lkeep_refl|].
  destruct (ds_pending_buf_size s <? ds_pending s + lft); [| apply lkeep_refl].
  cbv zeta.
  (*                        (               , base P3 speed; proof-only): the trip's state named by generalize, its
     lkeep fact proved in the goal's own form (set + clearbody here cost 3.9 s at Qed;         's rule: never set) *)
  lazymatch goal with |- context [negb (ds_pending ?x =? 0)] =>
    assert (H1 : lkeep s x) by (split; [bkX| skX]); generalize H1; generalize x; intros s1 H1'
  end.
  destruct (negb (ds_pending s1 =? 0)).
  - eapply lkeep_trans; [exact H1'|]. split; reflexivity.
  - lazymatch goal with |- match extra_loop f ?g ?a ?b ?c with _ => _ end =>
      pose proof (IH g a b c) as H2; destruct (extra_loop f g a b c) as [[[s2 b2] l2]|s2] end;
    (eapply lkeep_trans; [exact H1'| exact H2]).
Qed.

(** one [str_loop] trip: the optional flush, then the byte *)
Lemma lkeep_str_flush : forall gzh s beg, lkeep s (flush_pending (hcrc_update gzh s beg)).
Proof. intros gzh s beg. split; [bkX| skX]. Qed.
Lemma lkeep_str_byte : forall s v, lkeep s (put_byte (set_gzindex s (ds_gzindex s + 1)) v).
Proof. intros s v. split; [bkX| skX]. Qed.
Lemma lkeep_set_last_flush : forall s v, lkeep s (set_last_flush s v).
Proof. intros s v. split; reflexivity. Qed.

Lemma str_loop_keep : forall fuel gzh str s beg,
  match str_loop fuel gzh str s beg with
  | inl (s', _) => lkeep s s'
  | inr s' => lkeep s s'
  end.
Proof.
  induction fuel as [|f IH]; intros gzh str s beg; cbn [str_loop]; [apply lkeep_refl|].
  (* the optional flush: name its outcome *)
  lazymatch goal with |- context [if ds_pending s =? ds_pending_buf_size s then ?A else ?B] =>
    assert (H1 : lkeep s (fst (fst (if ds_pending s =? ds_pending_buf_size s then A else B))));
    [| generalize H1; generalize (if ds_pending s =? ds_pending_buf_size s then A else B); intros [[s1 beg1] stop] H1']
  end.
  { destruct (ds_pending s =? ds_pending_buf_size s); [| cbn [fst]; apply lkeep_refl].
    cbv zeta. destruct (negb (ds_pending (flush_pending (hcrc_update gzh s beg)) =? 0)); cbn [fst];
      [eapply lkeep_trans; [apply lkeep_str_flush| apply lkeep_set_last_flush]| apply lkeep_str_flush]. }
  cbn [fst] in H1'. cbv beta iota zeta.
  destruct stop; [exact H1'|].
  pose proof (lkeep_str_byte s1 (buf_get str (ds_gzindex s1))) as H2.
  lazymatch goal with |- context [put_byte ?a ?v] => set (s2 := put_byte a v) in *; clearbody s2 end.
  destruct (buf_get str (ds_gzindex s1) =? 0).
  - eapply lkeep_trans; [exact H1'| exact H2].
  - pose proof (IH gzh str s2 beg1) as H3. destruct (str_loop f gzh str s2 beg1) as [[s3 b3]|s3];
      (eapply lkeep_trans; [exact H1'| eapply lkeep_trans; [exact H2| exact H3]]).
Qed.

(* ===================================================================== *)
(** ** The header state functions: same blocks, next (legal) status *)
(* ===================================================================== *)
Lemma gzip_header_g_gk : forall gzh s0 s, bk s = bk s0 -> gk s0 (fst (deflate_gzip_header_g gzh s)).
Proof.
  intros gzh s0 s B. unfold deflate_gzip_header_g.
  destruct (ds_gzhead s =? 0).
  { split; [rewrite bk_deflate_gzip_header; exact B| apply dleg_gzip_header]. }
  cbv zeta. cbn [fst]. split; [| apply dleg_status; reflexivity].
  (*                        (base P3 speed; proof-only): the two branch points first, then conversion (every bk table
     equation holds by reflexivity; bkX rewrote the zeta-expanded header 2.7 s) *)
  rewrite <- B. destruct (negb (gzh_hcrc gzh =? 0)); destruct (gzh_extra gzh); reflexivity.
Qed.

Lemma extra_state_gk : forall gzh s0 s, gk s0 s -> gk s0 (fst (deflate_extra_state gzh s)).
Proof.
  intros gzh s0 s G. pose proof G as [B D]. unfold deflate_extra_state.
  destruct (negb (ds_status s =? EXTRA_STATE)); [cbn [fst]; exact G|].
  destruct (gzh_extra gzh) as [ex|]; cycle 1.
  { cbn [fst]. apply gk_status; [exact B| reflexivity]. }
  cbv zeta.
  lazymatch goal with |- context [extra_loop ?fu ?g ?a ?b ?c] =>
    pose proof (extra_loop_keep fu g a b c) as HL; destruct (extra_loop fu g a b c) as [[[s1 b1] l1]|s1] end;
    destruct HL as [B1 K1]; cbn [fst].
  - apply gk_status; [| reflexivity]. rewrite <- B, <- B1. bkX.
  - eapply gk_of_sk; [exact B1| exact K1| exact G].
Qed.

Lemma name_state_gk : forall gzh s0 s, gk s0 s -> gk s0 (fst (deflate_name_state gzh s)).
Proof.
  intros gzh s0 s G. pose proof G as [B D]. unfold deflate_name_state.
  destruct (negb (ds_status s =? NAME_STATE)); [cbn [fst]; exact G|].
  destruct (gzh_name gzh) as [str|]; cycle 1.
  { cbn [fst]. apply gk_status; [exact B| reflexivity]. }
  lazymatch goal with |- context [str_loop ?fu ?g ?st ?a ?b] =>
    pose proof (str_loop_keep fu g st a b) as HL; destruct (str_loop fu g st a b) as [[s1 b1]|s1] end;
    destruct HL as [B1 K1]; cbv zeta; cbn [fst].
  - apply gk_status; [| reflexivity]. rewrite <- B, <- B1. bkX.
  - eapply gk_of_sk; [exact B1| exact K1| exact G].
Qed.

Lemma comment_state_gk : forall gzh s0 s, gk s0 s -> gk s0 (fst (deflate_comment_state gzh s)).
Proof.
  intros gzh s0 s G. pose proof G as [B D]. unfold deflate_comment_state.
  destruct (negb (ds_status s =? COMMENT_STATE)); [cbn [fst]; exact G|].
  destruct (gzh_comment gzh) as [str|]; cycle 1.
  { cbn [fst]. apply gk_status; [exact B| reflexivity]. }
  lazymatch goal with |- context [str_loop ?fu ?g ?st ?a ?b] =>
    pose proof (str_loop_keep fu g st a b) as HL; destruct (str_loop fu g st a b) as [[s1 b1]|s1] end;
    destruct HL as [B1 K1]; cbv zeta; cbn [fst].
  - apply gk_status; [| reflexivity]. rewrite <- B, <- B1. bkX.
  - eapply gk_of_sk; [exact B1| exact K1| exact G].
Qed.

(** [s->last_flush = -1; return Z_OK] after a flush that did not drain, else continue: both keep [bk] and [sk] of [x] *)
Lemma drain_lkeep : forall s x,
  lkeep s x -> lkeep s (fst (if negb (ds_pending (flush_pending x) =? 0) then need_room (flush_pending x) else (flush_pending x, None))).
Proof.
  intros s x [B K]. destruct (negb (ds_pending (flush_pending x) =? 0)); cbn [fst]; (split; [rewrite <- B; bkX| rewrite <- K; skX]).
Qed.

Lemma hcrc_state_gk : forall gzh s0 s, gk s0 s -> gk s0 (fst (deflate_hcrc_state gzh s)).
Proof.
  intros gzh s0 s G. pose proof G as [B D]. unfold deflate_hcrc_state.
  destruct (negb (ds_status s =? HCRC_STATE)); [cbn [fst]; exact G|].
  (* the optional CRC bytes: name the intermediate pair, it keeps bk and sk *)
  lazymatch goal with |- gk s0 (fst (let '(s2, r2) := (if negb (gzh_hcrc gzh =? 0) then ?A else ?E) in ?K)) =>
    assert (H1 : lkeep s (fst (if negb (gzh_hcrc gzh =? 0) then A else E)));
    [| generalize H1; generalize (if negb (gzh_hcrc gzh =? 0) then A else E); intros [s1 [r1|]] [B1 K1]; cbn [fst] in B1, K1 |- *]
  end.
  { destruct (negb (gzh_hcrc gzh =? 0)); [| cbn [fst]; apply lkeep_refl].
    lazymatch goal with |- lkeep s (fst (let '(s3, r3) := (if ?c then ?A else ?E) in ?K)) =>
      assert (H0 : lkeep s (fst (if c then A else E)));
      [| generalize H0; generalize (if c then A else E); intros [sa [ra|]] [Ba Ka]; cbn [fst] in Ba, Ka |- *]
    end.
    { destruct (ds_pending_buf_size s <? ds_pending s + 2); [| cbn [fst]; apply lkeep_refl]. cbv zeta. apply drain_lkeep. apply lkeep_refl. }
    - split; [exact Ba| exact Ka].
    - cbv zeta. split; [rewrite <- Ba; bkX| rewrite <- Ka; skX]. }
  - (* returned Z_OK from inside: nothing else changed *)
    eapply gk_of_sk; [exact B1| exact K1| exact G].
  - (* status = BUSY, then the final flush *)
    cbv zeta.
    pose proof (drain_lkeep (set_status s1 BUSY_STATE) (set_status s1 BUSY_STATE) (lkeep_refl _)) as [B2 K2].
    split; [rewrite B2; change (bk (set_status s1 BUSY_STATE)) with (bk s1); rewrite B1; exact B|].
    eapply dleg_of_sk; [exact K2| apply dleg_status; reflexivity].
Qed.

(* ===================================================================== *)
(** ** deflate() with the header states *)
(* ===================================================================== *)
(** the part of [deflate_core_g] before the header states is literally deflate_core's: reuse ZDefStatus's script shape *)
Theorem deflate_core_g_gk : forall gzh s flush, dleg s -> gk s (fst (deflate_core_g gzh s flush)).
Proof.
  intros gzh s flush D. unfold deflate_core_g.
  destruct (deflateStateCheck s || _ || _); [split; [reflexivity| exact D]|].
  destruct (Z.eqb (ds_status s) FINISH_STATE && _); [split; [apply bk_err_return| eapply dleg_of_sk; [apply sk_err_return| exact D]]|].
  destruct (Z.eqb (cs_avail_out (ds_strm s)) 0); [split; [apply bk_err_return| eapply dleg_of_sk; [apply sk_err_return| exact D]]|].
  cbv zeta.
  match goal with |- gk s (fst (let '(s0, r) := ?P in _)) => set (PR := P) end.
  assert (HP : lkeep s (fst PR)).
  { subst PR. destruct (negb (Z.eqb (ds_pending (set_last_flush s flush)) 0)).
    - destruct (Z.eqb (cs_avail_out (ds_strm (flush_pending (set_last_flush s flush)))) 0); cbn [fst]; (split; [bkX| skX]).
    - destruct (_ && _ && _); [unfold err_return; cbn [fst]| cbn [fst]]; (split; [bkX| skX]). }
  clearbody PR. destruct PR as [s1 [rc1|]]; [exact (gk_of_sk s s s1 (proj1 HP) (proj2 HP) (conj eq_refl D))|]. cbn [fst] in HP.
  pose proof (gk_of_sk s s s1 (proj1 HP) (proj2 HP) (conj eq_refl D)) as G1. clear HP.
  destruct (Z.eqb (ds_status s1) FINISH_STATE && _).
  { destruct G1 as [B1 D1]. split; [rewrite bk_err_return; exact B1| eapply dleg_of_sk; [apply sk_err_return| exact D1]]. }
  set (s2 := if Z.eqb (ds_status s1) INIT_STATE && Z.eqb (ds_wrap s1) 0 then set_status s1 BUSY_STATE else s1).
  assert (G2 : gk s s2) by (subst s2; destruct (_ && _); [apply gk_status; [exact (proj1 G1)| reflexivity]| exact G1]). clearbody s2.
  set (ZR := if Z.eqb (ds_status s2) INIT_STATE then deflate_zlib_header s2 else (s2, None)).
  assert (G3 : gk s (fst ZR)).
  { subst ZR; destruct (Z.eqb (ds_status s2) INIT_STATE); [| exact G2].
    split; [rewrite bk_deflate_zlib_header; exact (proj1 G2)| apply dleg_zlib_header]. }
  clearbody ZR. destruct ZR as [s3 [rc3|]]; [exact G3|]. cbn [fst] in G3.
  set (GR := if Z.eqb (ds_status s3) GZIP_STATE then deflate_gzip_header_g gzh s3 else (s3, None)).
  assert (G4 : gk s (fst GR)) by (subst GR; destruct (Z.eqb (ds_status s3) GZIP_STATE); [apply gzip_header_g_gk; exact (proj1 G3)| exact G3]).
  clearbody GR. destruct GR as [s4 [rc4|]]; [exact G4|]. cbn [fst] in G4.
  pose proof (extra_state_gk gzh s s4 G4) as G5. destruct (deflate_extra_state gzh s4) as [s5 [rc5|]]; [exact G5|]. cbn [fst] in G5.
  pose proof (name_state_gk gzh s s5 G5) as G6. destruct (deflate_name_state gzh s5) as [s6 [rc6|]]; [exact G6|]. cbn [fst] in G6.
  pose proof (comment_state_gk gzh s s6 G6) as G7. destruct (deflate_comment_state gzh s6) as [s7 [rc7|]]; [exact G7|]. cbn [fst] in G7.
  pose proof (hcrc_state_gk gzh s s7 G7) as G8. destruct (deflate_hcrc_state gzh s7) as [s8 [rc8|]]; [exact G8|]. cbn [fst] in G8.
  assert (G9 : gk s (fst (deflate_blocks s8 flush))).
  { split; [rewrite bk_deflate_blocks; exact (proj1 G8)| apply dleg_deflate_blocks; exact (proj2 G8)]. }
  destruct (deflate_blocks s8 flush) as [s9 [rc9|]]; [exact G9|]. cbn [fst] in G9.
  destruct (negb (Z.eqb flush Z_FINISH)); [exact G9|].
  destruct (Z.leb (ds_wrap s9) 0); [exact G9|].
  pose proof (sk_deflate_trailer s9) as EK. pose proof (bk_deflate_trailer s9) as EB.
  destruct (deflate_trailer s9) as [s10 rc10]. cbn [fst] in EK, EB |- *.
  eapply gk_of_sk; [exact EB| exact EK| exact G9].
Qed.

Lemma bk_set_strm_call : forall s zc, bk (set_strm s (cstrm_of_call zc)) = bk s.
Proof. intros s zc. reflexivity. Qed.
Lemma dleg_set_strm : forall s st, dleg s -> dleg (set_strm s st).
Proof. intros s st D. eapply dleg_of_sk; [apply sk_set_strm| exact D]. Qed.

(** deflate() as the arm calls it *)
Theorem deflate_gm_facts : forall gzh ds zc flush ds' zr,
  deflate_gm gzh ds zc flush = (ds', zr) -> dleg ds -> bk ds' = bk ds /\ dleg ds'.
Proof.
  intros gzh ds zc flush ds' zr E D. unfold deflate_gm in E.
  pose proof (deflate_core_g_gk gzh (set_strm ds (cstrm_of_call zc)) flush (dleg_set_strm _ _ D)) as [B' D'].
  destruct (deflate_core_g gzh _ flush) as [s1 rc]. injection E as <- _. cbn [fst] in B', D'.
  split; [rewrite B'; reflexivity| exact D'].
Qed.

(* ===================================================================== *)
(** ** deflateParams (PATCHED; gzip-header aware inner flush) *)
(* ===================================================================== *)
Lemma params_switch_lkeep : forall s level strategy, lkeep s (deflateParams_switch s level strategy).
Proof.
  intros s level strategy. unfold deflateParams_switch. cbv zeta.
  destruct (configuration_table level) as [[[good lazy] nice] chain]. cbv beta iota zeta. split; [bkR| skR].
Qed.

Theorem deflateParams_pcore_gk : forall gzh s level strategy, dleg s -> gk s (fst (deflateParams_pcore gzh s level strategy)).
Proof.
  intros gzh s level strategy D. unfold deflateParams_pcore.
  destruct (deflateStateCheck s); [split; [reflexivity| exact D]|].
  cbv zeta. destruct (_ || _ || _ || _); [split; [reflexivity| exact D]|].
  match goal with |- gk s (fst (let '(s0, r) := ?P in _)) => set (PR := P) end.
  assert (HP : gk s (fst PR)).
  { subst PR. destruct (_ && _); [| cbn [fst]; split; [reflexivity| exact D]].
    pose proof (deflate_core_g_gk gzh s Z_BLOCK D) as G1. destruct (deflate_core_g gzh s Z_BLOCK) as [s1 err]. cbn [fst] in G1.
    destruct (Z.eqb err Z_STREAM_ERROR); [exact G1|]. destruct (_ || _); exact G1. }
  clearbody PR. destruct PR as [s1 [rc1|]]; cbn [fst] in HP |- *; [exact HP|].
  lazymatch goal with |- gk s (deflateParams_switch ?a ?l ?st) => destruct (params_switch_lkeep a l st) as [B K] end.
  eapply gk_of_sk; [exact B| exact K| exact HP].
Qed.

Theorem deflateParams_pm_facts : forall gzh ds zc level strategy ds' zr,
  deflateParams_pm gzh ds zc level strategy = (ds', zr) -> dleg ds -> bk ds' = bk ds /\ dleg ds'.
Proof.
  intros gzh ds zc level strategy ds' zr E D. unfold deflateParams_pm in E.
  pose proof (deflateParams_pcore_gk gzh (set_strm ds (cstrm_of_call zc)) level strategy (dleg_set_strm _ _ D)) as [B' D'].
  destruct (deflateParams_pcore gzh _ level strategy) as [s1 rc]. injection E as <- _. cbn [fst] in B', D'.
  split; [rewrite B'; reflexivity| exact D'].
Qed.

(* ===================================================================== *)
(** ** deflateSetDictionary: hash insertion + fill_window over the same blocks, status untouched *)
(* ===================================================================== *)
Lemma setdict_inner_lkeep : forall fuel s str n, lkeep s (fst (setdict_inner fuel s str n)).
Proof.
  induction fuel as [|f IH]; intros s str n; cbn [setdict_inner]; [apply lkeep_refl|].
  cbv zeta.
  lazymatch goal with |- lkeep s (fst (if _ then setdict_inner f ?x ?a ?b else (?x, _))) =>
    assert (H1 : lkeep s x) by (split; [bkX| skX]); destruct (negb (Z.eqb b 0)); [| cbn [fst]; exact H1];
    eapply lkeep_trans; [exact H1| apply IH]
  end.
Qed.

Lemma setdict_outer_lkeep : forall fuel s, lkeep s (setdict_outer fuel s).
Proof.
  induction fuel as [|f IH]; intros s; cbn [setdict_outer]; [apply lkeep_refl|].
  destruct (Z.leb MIN_MATCH (ds_lookahead s)); [| apply lkeep_refl].
  cbv zeta.
  lazymatch goal with |- context [setdict_inner ?fu s ?a ?b] =>
    pose proof (setdict_inner_lkeep fu s a b) as H1; destruct (setdict_inner fu s a b) as [s1 str1]; cbn [fst] in H1 end.
  cbv beta iota.
  eapply lkeep_trans; [exact H1|]. eapply lkeep_trans; [| apply IH].
  destruct H1 as [B1 K1]. split; [bkX| skX].
Qed.

Theorem setdict_facts : forall ds zc dict ds' zr,
  deflateSetDictionary_m ds zc dict = (ds', zr) -> dleg ds -> bk ds' = bk ds /\ dleg ds'.
Proof.
  ltac2:(KReplay.run1z (kr_t_ZDefKeepG ()) [] "#$F%p%1p%2p%3p%4p'2g0000S10g001Vg002nS11g003NS12O1Q!s@$3lS13g005CS14g005]S15Q10Q13O2S16g006=S17f4f3f2O3g007eS18!sI%f1f0O4!s<$8ES19f5O1g009Vg00;9S1:f6g00<XS1;f5O1O2S1<O1S1=g00><S1>Q1>Q14Q16!s/$6f0Q!t%'Q1:f8Q1;f7!s^%?g00>\S1@!s:&g00@=S1AO2S1BO4S1C!si%g00A\S1DQ1Dg00B9S1Eg00BVS1FQ1?O1S1Gg00D4S1Hg00DRg00E7S1IO1O1S1JO2g00E\S1KQ1EQ1GQ1HQ!sC$2S1Lg00F:S1MQ!sz$FXS1N!sz$g00H8S1OO2O1O2O2Q!sI'IYS1P!sI'K<S1Q!sI%Q1CQ!w,&1Q!wS%!ux%!s:/O2S1Rg00KZS1Sg00L7S1Tg00MWS1U!sT$0Q1LQ1:Q!v;$O6S!xU$PWS1W!ua&Xg00R5S1Yg00STS1ZQ1XO1f6O2!tu%?n010!s#$20000Q1QO2S1[!t}$U3S1\Q12f6O2S1]O2S1^!wd'!u''!tR%!vF%Q!vY$VKS1_g00WlS1`g00YRS1ag00[5S1bQ1[O1!sP$!s'/[!tS-100S1cg00\SS1dQ12g00]jS1eQ1]Q1TQ1cO1O2f6O3O4!t[3[f6O4!sr3f!yg-UQ1:g00^GS1gg00`1S1hg00aXS1ig00c>S1jQ1_Q1`Q!u&$dbS1kg00fAS1lg00faS1mQ!v3%0O2S1nQ1JO2!vL$g>S1oQ1:f1g00h]S1pg00jAS1qg00kdS1rQ1Wf1!sR$mES1sf0!xw%!uy$n!wW$!x`$tQ1mg00naS1uQ1tO1Q1P!s-$O2O2S1vQ1uQ1v!sR%w!sB$w!so-eg010C!zs/xO2Q!s'%!xJ$yQ1rQ1qQ1pQ1WQ1yO1g011cS1z!tn&O1O2g013ES1{!s914fS1|!s9-O2S1}Q1FQ1:f:Q1;f9!t@%~O1S20O2S21Q1@Q1WQ2!un$16ES22O2O4i201xi211si224dictn20011!zC$121!s%$2!zZ01!s41!xD+f5f4O4S23O3g017ZS24Q14!|W$!s%3g0185S25g019GS26Q25!vX$!s0A12!s'/S27g019iS28f6O1Q28!ul$3Q19f6O1O2i231EpB1123f0!#51&!#5%,7Q1;!sP%S29!v=$!s5$Q1AO2!{9,3f4f3!#6W$1;?S2:!sm$3!s+$!#7D%Q13f0f0i241pi251di261z!vf&4!vf$0125126i271epB0127S2;Q1CQ23f0O6!tl$3Q1Bf4O3Q!t2&0!t210f0f1!s{7!sv'<!uT09Q1;f8!uT%=!uT&8!uT&S2>O4S2?!uZ,6f5O4S2@f1!t[&0Q2=f6O3!s3&1~f7O3S2Ag01;\S2B!s;$:f;Q1;f:!t4%C!s:$!u?%!t=$;!t=&f8O3S2DQ!x~%27Q28f1!wx%=!wx'!{,$pB1000i283ds'!uM$8!sw0:!sw'7!wU$<8S2E!sy+Q1:f<!tE&O2S2F!t0%<!t0&Q2F!{`$<SS2G!tS&<O!#4p$4i292_H!t@$9f8f0O6i2:1!s7%:f0O1pB2!s00!s@$3Q1D!s%$EQ1FQ29O1S2HQ1JO2Q!#:R$2H!~],!#:#$Q1N!sO$Q!#:@2Q1P!s?&!#:6'!#=$52?!#:J8RQ1SQ1TQ!#:'+!ta%=O1S2I!#42,2JQ1:Q2=Q1V!~l$!sG$KQ1YQ1ZQ2KO1f7!#:/%2=!#:/0S2L!#4f$2MO1!#6x%7O2S2NO2!#:&:2I!sY&O!#7r'Q1bQ!sh%!#9q02M!#8}12PQ1dQ12Q1eQ2NQ1TQ2P!wu$7O3O4S2Q!tC22Mf7O4S2R!sn3S!#9m0}!v7$CO1S2TO2S2U!#5o&UO1Q!#5j$!#5XDQ2@O3!{607!z+%:!{6'7!{6&!#4'/CQ23!~>,3Q2;Q2?Q2@!~a-2>f5!~a/!~40~!{n&9!#4T57f6O4!}u$2A!}x'Cf8O3Q!}c%2F!}U3<!|\'9!uB2!}R&>!}R6!}K&2DQ!}02=!sx&O2S2V!~:1Q!s7%!}''=!x4&4!|}&9f0O6!|xD!t=-g01<mS2W!z10fO3S2X!tG%8!tG%4Q12g01=JS2YQ!sB%Y!sB'^!|m,!u9%!su2>Q1R!#G$+!{>4!#B}$!{;0!}1/20!}%/ZQ1:!x&$!}%$!#=&$[!}%'[O1f8O2O2S2\O2S2]Q1~!}/3^!|T&_O1S2`!s3&a!s-&b!s-&cQ2_!{a3d!|Q,!}g%8O2S2e!|[$d!wM$8!#CD52_f8!#CD2O3S2f!{I-f0Q2O!vb3!uv$f0!v5=T!#5e-:Q2C!#45&!}E$g!v2'gO1f9!v2%hO2S2iQ2C!#GD62j!#3N5j!u{3k!u,%;!u,%g01>YS2l!xe'bO1S2mQ27!u=%f0!sR+!z7$4S2nQ!sT,aO1S2oQ!s:0`O1S2p!s:1!wp$q!s:1^O1!s7$Z!vU<:!}[$!v0%FO1S2r!v0'rO1f:!#7?&F!y63s!#;0,f0!tA-!vu$t!uS2<!uS/u!sT+f;O1Q2u!}^,;!wm$2tg01?7S2v!#>&,O6S2w!t0$iO1Q2vQ2CQ2hO2O6Q2wi2;1bn0112;01!wK$!~$%;Q2qg01@OS2xQ!{:&O6S2yQ2pg01Ag!vU$O6Q2og01CHS2zQ!{T&O6Q2mg01DdS2{Q!{a&O6!tP$cO1g01FCS2|Q!{s&O6Q2y!tP8!~M:2QO3S2}O!#Ds+e!vd-LO1!va2:!va,Q2J!x>;!zv6S2~!zL0!t4,!~u$30!yI/f:!yH&G!s6,O2Q30Q2v!#I\,O6S31!tw$]!wS%1~Q2\!u|$31!wN98!#<q$2xQ!#=k%!#9u$!v98RO3S32!v9/!vx9!#6P,12Q2YQ!#36$Y!#367!sH&!}Q$Y!v'/!s?&bO1S33Q12!sS%f0!sM+!w<$6S34!sT-aO1S35Q!s:0`O1S36!s:1_O1S37!s:1^O1!s7$Z!tk4!|d$Y!|d/!s?&CO1S38!tk2<!tk/9!sT+!|d$39Q2G!s6,O2Q38g01G]S3:!|d13;!t0$iO1Q3:!|d-3;!w;&!#5+%!w;&37g01I5S3<!|_-3=Q36g01JM!|_'35g01KgS3>!|_-33g01MCS3?!|_/Y!|_'NbS3@!|_-3=!|_;!v4&!|L$Y!|L-!s>&LO1!vI2!|L,6!|L0!sW&~!y':!|0%A!x,/!|0$34!v|,!|0&AQ3:!|02B!t&$]!vw%!|0-B!vw82Y!|0%3<!|01!tX%!{u%Y!{u>O4g01P<S3Cf8Q2XO2Q2SQ1R!#I313Cf;!|}1f0O3O!vK%6!#I`3f1!#FH51:f>Q1;!#B4$O1O2S3D!#FP%3DO!#FP>!#Di+9f8O4!#D21:O!#N^0:O!#FN'i2<2H1!s2$<f0!uG2>!#B$2!#?A-!#c&&!uY,!#[W/Q1gQ1hQ1iQ!#[C,Q1kQ1lQ!#[4'!uY$E!#[4%Q!#[/$2Q1pQ1qQ!#Zx$!s>$s!#F4$!#>S$3E!#Zs'3F!sq$uQ3FO1Q1P!s-$O2O2S3G!s=$G!sM%H!sB$H!sj,!#Z\13I!#Z\/3IO1Q!#ZW$2!#Z1$Q!#ZR$!s4+|!s4-O2!x%&?Q1;f>!x%,J!x%'J!x%+!wm,<f;O4O3S3K!#J`/!vbV!ue$L!vb13!vb03!vb%2!vb-L!vb,M!vb'M!vb&M!vb'N!s=$N!sM%O!sB$O!vb=P!vb1P!vb+3O1O1S3Q!ve+!s7&R!vh+!s7&S!vk-@Q1;f?!vk,T!vk'T!vk6=f<O4!#Yq-@!tZ1!~\$!un$RO2Q3SO2!si$f<!#N[;!wDL3O2S3U!wD14!wD04!wD%3!wD-U!wD,V!wD'V!wD&VO1S3WO2S3XO2S3Y!sC$Y!sS%Z!sH$Z!wJ=[!un1[!wJ+4!w$%\!wJ+!s7&]!wJ+!s7&^!wJ-AQ1;f@!wJ,_!wJ'_!wJ6>f=!#Qi%!#Qf$!va;3YQ3XO2Q3W!u;9!u81VO1Q!u+$!tx$!tl+fAO1O2f>!#]i+!wwL4O2S3`!ww15!ww05!ww%4!ww-`!ww,a!ww'a!ww&aO1S3bO2S3cO2Q!s'%b!uRGa!wd+5!#3l/5!#3l/5!#3l,fB!um$?!#U^'!umM5O2S3d!um16!um06!um%5!um-d!um,e!um'e!um&eO1S3fO2S3gO2Q!s'%f!umGe!um+6!um06!um0!s4&S3h!up%C!sB%0!~@9!uc,]!uY&S3i!u\&7!u\07!u\%6!|R-]!u\%S3jO2S3k!tm+7!tm07!tm0!s4'22O2f@!#Yi8EO!#Yi;!u;+3h!si%?O3g01QMQ3iQ3jO2Q3CQ3jQ3kO2!t%/!u_,2N!x:18!u\08!u\%7!u\,2N!u\'lO2S3m!tq$Q3lO!#YT'Q2YQ!s>%Y!s>'!tH0!z%F2e!tc19!tc09!tc%8!tc-e!yw,n!yw'n!yw&nO1S3oO2S3pO2Q!s'%o!ywGn!x0+9!x009!x009!|f/F!tR%q!x#%F!x#&Q3qO1O2!#a%$!wF2!|d%9O2S3r!uk1:!uk0:!uk%9!uk,3r!wP's!s\$28Q3s!wM1!t42:O2S3t!t41;!t40;!t4%:!t4-t!t4'u!t4%YQ3u!xC3f<!ug%I!tM0!s<%Y!s<&!xrS!u%%<O2S3v!u%1=!u%0=!u%%<!u%-v!x|,w!x|'w!x|&wO1S3xO2S3yO2Q!s'%x!x|Gw!x|+=!x|0=!x|0=!x|/J!tR%z!v;%J!x|+z!x|$:!v],>!sH%K!v]1?!v]%L!v]%E!v]W?O2S3{!v]1@!v]0@!v]%?!v]-{O2S3|O2S3}O1S3~O2S40!vf&40!vf%40O1S41O2S42O2S43Q!s-%4Q!s;%5!sr$S46!vm$S47!s-&8!s>&9!v{0!s|%z!t^&!v{-@!v{0!s4&S4:O2S4;Q1FfM!s7%<O1S4=Q28!s7$!w+$4!z<$!#Y@&4;O1S4>!#ZQ1N!#Q''4S4?!sT-9O1S4@Q!s:08O1S4A!s:17O1S4B!s:16O1S4C!s:15O1S4D!s:14O1S4E!s:13O1S4F!s:1!w0$G!s:03~O1S4H!s:1}O1S4I!s:/!xK$4?f1Q4IQ2vf@Q3|O2O6Q4Hg01Rl!sZ$O6Q4Gf5O6Q4FQ2zQ40!x9$O6Q4EQ2{Q!xI&O6Q4DQ2|Q!xQ&O6Q4Cg01TNQ!x[&O6Q4Bg01UkQ!xe&O6Q4Ag01WJQ!xo&O6Q4@g01XjQ!xy&O6Q4>Q2vQ49Q4:!s6%=Q2xQ!xN-O6g01ZMfMQ4<!#UQ+!xA%J!#VF1!xA,6S4K!sT-!xA$LQ!s:0!xA$M!s:1!xA$N!s:1!xA$O!s:1!xA$P!s:1!xA$Q!s:1!xA$R!s:1!xA$S!s:0!xA%T!s:1!xA$U!s:/!xA%Kf0Q4UQ3:!xA-Tg01[d!xA+Sf4O6Q4RQ3>!xA/QQ3?!xA/PQ3@!xA/Og01]?!xA/Ng01^\!xA/Mg01`;!xA/Lg01a[!xA/JQ3:!xA-2Y!}F%3<!xF1fGO4O4i2=2K1!w{$=i2>2B!s2%>f1f0O2n20!#d]$1012!#df%i2?2K2!sL$?i2@2B!s2%@!sX'11!sX3!#s>,9f@!#sdG3K!#;&/=!#7K$@!#Bl&=O!#XK'!$'D$<i2A5dict!u5%Ai2B2s!s2%B!tg%i2C1l!$'4'!tl$12512Cf1!tJ&4!s+$<!#\,6!#_Q;!#~H%Q1=!#Q/,<!#wv%5O!#xd&S4V!sO'!$$/,1<O1S4W!$$/-4W!#tW,4X!$$2+1<O!$$28!s?%!$$2&4V!$#vI4XQ1:!ty$!#u[$!tY$Y!#oE%4YO1f4O2!t8%<!#rI64ZO1Q3`O!$#Q;4W!#=_%!#t&,!s[$!s<%!s'+4Z!#r~14[!#u{+3`Q1TQ4[O1O2f4!#uq54Zf4!#uq2!#_{3GO2S4\!#RW%4\O!$#=L!$5o:3f!xC$]!#Bi14!ze%7!ze'4!x5%^!zh&!yH'7f6f5f4O3Q!sh$!sF+f1O1i2D1D!zv$!s+%3i2E2zr!s2$E!#K@$!s+$2i2F2zc!s2$Fi2G2ds!s2$Go").
Qed.

(* ===================================================================== *)
(** ** deflateSetHeader: the header id only *)
(* ===================================================================== *)
Theorem setheader_facts : forall ds hid ds' rc, deflateSetHeader_m ds hid = (ds', rc) -> dleg ds -> bk ds' = bk ds /\ dleg ds'.
Proof.
  intros ds hid ds' rc E D. unfold deflateSetHeader_m in E.
  destruct (_ || _); injection E as <- _; [split; [reflexivity| exact D]|].
  split; [reflexivity| eapply dleg_of_sk; [reflexivity| exact D]].
Qed.
