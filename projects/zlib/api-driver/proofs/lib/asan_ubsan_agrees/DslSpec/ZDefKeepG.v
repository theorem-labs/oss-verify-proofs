(* [comment removed for export]










 *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface GzHeader DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvKeep DeflateSetters RefDeflatePost DeflInvBk
  DeflateGz DeflateParams DeflateApi2 DslModelEq.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DeflKeepSt ZDefStatus.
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
  intros ds zc dict ds' zr E D. revert E. unfold deflateSetDictionary_m. cbv zeta.
  destruct (deflateStateCheck _); [intros E; injection E as <- _; split; [reflexivity| exact D]|].
  destruct (_ || _ || _); [intros E; injection E as <- _; split; [reflexivity| exact D]|].
  (* the state entering fill_window: a setter chain over ds, maybe through clear_hash *)
  lazymatch goal with |- (let '(a, b) := ?p in _) = _ -> _ =>
    assert (H1 : lkeep ds (fst p)) by (split; [bkR| skR]); destruct p as [s1 dict1]; cbn [fst] in H1 end.
  cbv beta iota. intros E. injection E as <- _.
  lazymatch goal with |- context [setdict_outer ?fu ?w] => pose proof (setdict_outer_lkeep fu w) as [B2 K2] end.
  destruct H1 as [B1 K1].
  split; [bkR; rewrite B2; bkR| eapply dleg_of_sk; [| exact D]; skR; rewrite K2; skR].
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
