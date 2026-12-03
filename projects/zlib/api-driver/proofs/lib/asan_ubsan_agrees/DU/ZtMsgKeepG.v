(*              (Part D E15 M5, E7g,           ): deflate_core_g leaves the msg as it was or sets one of its two
   error messages (ZtMsgKeepD.msk_deflate_core for the header record's model). The header states keep the msg:
   ZtKeepD's gzhead walk of the GZIP / EXTRA / NAME / COMMENT / HCRC states with the projection renamed to msk
   (                             counted renames; its base lemmas are ZtMsgKeepD's msk_X), then the whole call by
   hand. Model level: the imports are ZtKeepD's (a machine-level import shadows `fst`). *)
(*                     (claim                       ; the     's            speed ask): SUPERSEDES      's DU/ZtMsgKeepG.v
   312fea2d (cold 4.2 s u here, one 3.1 s sentence: mskg_gzip_header_g's mskgR after `cbv zeta`, rewriting over the
   zeta-expanded header chain). That one proof now closes by conversion after the two case splits it needs. Every other
   line, every name and every statement unchanged. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvKeep DeflateSetters.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import RefDeflatePost.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import GzHeader DeflateParams DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require Import ZtMsgKeepD.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(* the one row the rename cannot keep: msk reads the strm, so only an adler update keeps it (the header states'
   only set_strm) *)
Lemma mskg_set_strm' y v : msk (set_strm y (cset_adler (ds_strm y) v)) = msk y. Proof. reflexivity. Qed.
Lemma mskg_set_pending' y v : msk (set_pending y v) = msk y.                   Proof. reflexivity. Qed.
Lemma mskg_set_pending_buf' y v : msk (set_pending_buf y v) = msk y.           Proof. reflexivity. Qed.
Lemma mskg_set_gzindex' y v : msk (set_gzindex y v) = msk y.                   Proof. reflexivity. Qed.
Lemma mskg_set_last_flush' y v : msk (set_last_flush y v) = msk y.             Proof. reflexivity. Qed.
Lemma mskg_set_status' y v : msk (set_status y v) = msk y.                     Proof. reflexivity. Qed.
Lemma mskg_put_byte' y v : msk (put_byte y v) = msk y.                         Proof. reflexivity. Qed.
Lemma mskg_set_matches' y v : msk (set_matches y v) = msk y.                   Proof. reflexivity. Qed.
Lemma mskg_set_level' y v : msk (set_level y v) = msk y.                       Proof. reflexivity. Qed.
Lemma mskg_set_max_lazy_match' y v : msk (set_max_lazy_match y v) = msk y.     Proof. reflexivity. Qed.
Lemma mskg_set_good_match' y v : msk (set_good_match y v) = msk y.             Proof. reflexivity. Qed.
Lemma mskg_set_nice_match' y v : msk (set_nice_match y v) = msk y.             Proof. reflexivity. Qed.
Lemma mskg_set_max_chain_length' y v : msk (set_max_chain_length y v) = msk y. Proof. reflexivity. Qed.
Lemma mskg_set_strategy' y v : msk (set_strategy y v) = msk y.                 Proof. reflexivity. Qed.
Lemma mskg_set_wrap' y v : msk (set_wrap y v) = msk y.                         Proof. reflexivity. Qed.
Lemma mskg_set_strstart' y v : msk (set_strstart y v) = msk y.                 Proof. reflexivity. Qed.
Lemma mskg_set_block_start' y v : msk (set_block_start y v) = msk y.           Proof. reflexivity. Qed.
Lemma mskg_set_insert' y v : msk (set_insert y v) = msk y.                     Proof. reflexivity. Qed.
Lemma mskg_set_lookahead' y v : msk (set_lookahead y v) = msk y.               Proof. reflexivity. Qed.
Lemma mskg_set_prev_length' y v : msk (set_prev_length y v) = msk y.           Proof. reflexivity. Qed.
Lemma mskg_set_match_length' y v : msk (set_match_length y v) = msk y.         Proof. reflexivity. Qed.
Lemma mskg_set_match_available' y v : msk (set_match_available y v) = msk y.   Proof. reflexivity. Qed.
Lemma mskg_set_ins_h' y v : msk (set_ins_h y v) = msk y.                       Proof. reflexivity. Qed.
Lemma mskg_set_prev' y v : msk (set_prev y v) = msk y.                         Proof. reflexivity. Qed.
Lemma mskg_set_head' y v : msk (set_head y v) = msk y.                         Proof. reflexivity. Qed.
Lemma mskg_crc_pending' y b : msk (crc_pending y b) = msk y.                   Proof. reflexivity. Qed.
Lemma mskg_hcrc_update' g y b : msk (hcrc_update g y b) = msk y.               Proof. unfold hcrc_update. destruct (_ && _); reflexivity. Qed.
Lemma mskg_copy_extra' g y n : msk (copy_extra g y n) = msk y.                 Proof. reflexivity. Qed.
Lemma mskg_need_room' y : msk (fst (need_room y)) = msk y.                     Proof. reflexivity. Qed.

Create HintDb mskgdb.
#[export] Hint Rewrite mskg_set_strm' mskg_set_pending' mskg_set_pending_buf' mskg_set_gzindex' mskg_set_last_flush' mskg_set_status'
  mskg_put_byte' mskg_set_matches' mskg_set_level' mskg_set_max_lazy_match' mskg_set_good_match' mskg_set_nice_match'
  mskg_set_max_chain_length' mskg_set_strategy' mskg_set_wrap' mskg_set_strstart' mskg_set_block_start' mskg_set_insert'
  mskg_set_lookahead' mskg_set_prev_length' mskg_set_match_length' mskg_set_match_available' mskg_set_ins_h' mskg_set_prev'
  mskg_set_head' mskg_crc_pending' mskg_hcrc_update' mskg_copy_extra' mskg_need_room' msk_flush_pending msk_clear_hash
  msk_slide_hash msk_fill_window msk_err_return : mskgdb.

(** ZDefKeepG's [bkR] driver at [msk] *)
Ltac mskgR1 :=
  first
    [ progress (autorewrite with mskgdb)
    | lazymatch goal with
      | |- msk ?x = msk ?x => reflexivity
      | |- context [msk (fst (?a, ?b))] => cbn [fst]
      | |- context [msk (if ?c then _ else _)] => destruct c
      | |- context [msk (fst (if ?c then _ else _))] => destruct c
      | |- context [msk (match ?o with Some _ => _ | None => _ end)] => destruct o
      | |- context [msk (fst (match ?o with Some _ => _ | None => _ end))] => destruct o
      | |- msk ?y = msk _ => is_var y; first [assumption| symmetry; assumption]
      end ].
Ltac mskgR := repeat mskgR1.

(** the EXTRA copy loop *)
Lemma mskg_extra_loop : forall fuel gzh s beg lft,
  match extra_loop fuel gzh s beg lft with
  | inl (s', _, _) => msk s' = msk s
  | inr s' => msk s' = msk s
  end.
Proof.
  induction fuel as [|f IH]; intros gzh s beg lft; cbn [extra_loop]; [reflexivity|].
  destruct (ds_pending_buf_size s <? ds_pending s + lft); [| reflexivity].
  cbv zeta.
  lazymatch goal with |- context [negb (ds_pending ?x =? 0)] =>
    assert (H1 : msk x = msk s) by mskgR; set (s1 := x) in *; clearbody s1
  end.
  destruct (negb (ds_pending s1 =? 0)); [mskgR|].
  lazymatch goal with |- match extra_loop f ?g ?a ?b ?c with _ => _ end =>
    pose proof (IH g a b c) as H2; destruct (extra_loop f g a b c) as [[[s2 b2] l2]|s2] end;
    (rewrite H2; exact H1).
Qed.

(** the NAME / COMMENT loop *)
Lemma mskg_str_loop : forall fuel gzh str s beg,
  match str_loop fuel gzh str s beg with
  | inl (s', _) => msk s' = msk s
  | inr s' => msk s' = msk s
  end.
Proof.
  induction fuel as [|f IH]; intros gzh str s beg; cbn [str_loop]; [reflexivity|].
  lazymatch goal with |- context [if ds_pending s =? ds_pending_buf_size s then ?A else ?B] =>
    assert (H1 : msk (fst (fst (if ds_pending s =? ds_pending_buf_size s then A else B))) = msk s);
    [| generalize H1; generalize (if ds_pending s =? ds_pending_buf_size s then A else B); intros [[s1 beg1] stop] H1']
  end.
  { destruct (ds_pending s =? ds_pending_buf_size s); [| cbn [fst]; reflexivity].
    cbv zeta. destruct (negb (ds_pending (flush_pending (hcrc_update gzh s beg)) =? 0)); cbn [fst]; mskgR. }
  cbn [fst] in H1'. cbv beta iota zeta.
  destruct stop; [exact H1'|].
  lazymatch goal with |- context [put_byte ?a ?v] =>
    assert (H2 : msk (put_byte a v) = msk s) by (mskgR; exact H1'); set (s2 := put_byte a v) in *; clearbody s2 end.
  destruct (buf_get str (ds_gzindex s1) =? 0); [exact H2|].
  pose proof (IH gzh str s2 beg1) as H3. destruct (str_loop f gzh str s2 beg1) as [[s3 b3]|s3]; (rewrite H3; exact H2).
Qed.

(** the header states *)
Lemma mskg_gzip_header_g : forall gzh s, msk (fst (deflate_gzip_header_g gzh s)) = msk s.
Proof.
  intros gzh s. unfold deflate_gzip_header_g.
  destruct (ds_gzhead s =? 0); [apply msk_deflate_gzip_header|].
  (*     (        ): every step of the header's let chain keeps msk by conversion (the mskg_* rows above are all
     reflexivity); only the two conditionals need a case: no zeta expansion, no rewriting over the expanded chain *)
  destruct (negb (gzh_hcrc gzh =? 0)); destruct (gzh_extra gzh); reflexivity.
Qed.
Lemma mskg_extra_state : forall gzh s, msk (fst (deflate_extra_state gzh s)) = msk s.
Proof.
  intros gzh s. unfold deflate_extra_state.
  destruct (negb (ds_status s =? EXTRA_STATE)); [reflexivity|].
  destruct (gzh_extra gzh) as [ex|]; [| cbn [fst]; mskgR].
  cbv zeta.
  lazymatch goal with |- context [extra_loop ?fu ?g ?a ?b ?c] =>
    pose proof (mskg_extra_loop fu g a b c) as HL; destruct (extra_loop fu g a b c) as [[[s1 b1] l1]|s1] end;
    cbn [fst]; mskgR.
Qed.
Lemma mskg_name_state : forall gzh s, msk (fst (deflate_name_state gzh s)) = msk s.
Proof.
  intros gzh s. unfold deflate_name_state.
  destruct (negb (ds_status s =? NAME_STATE)); [reflexivity|].
  destruct (gzh_name gzh) as [str|]; [| cbn [fst]; mskgR].
  lazymatch goal with |- context [str_loop ?fu ?g ?st ?a ?b] =>
    pose proof (mskg_str_loop fu g st a b) as HL; destruct (str_loop fu g st a b) as [[s1 b1]|s1] end;
    cbv zeta; cbn [fst]; mskgR.
Qed.
Lemma mskg_comment_state : forall gzh s, msk (fst (deflate_comment_state gzh s)) = msk s.
Proof.
  intros gzh s. unfold deflate_comment_state.
  destruct (negb (ds_status s =? COMMENT_STATE)); [reflexivity|].
  destruct (gzh_comment gzh) as [str|]; [| cbn [fst]; mskgR].
  lazymatch goal with |- context [str_loop ?fu ?g ?st ?a ?b] =>
    pose proof (mskg_str_loop fu g st a b) as HL; destruct (str_loop fu g st a b) as [[s1 b1]|s1] end;
    cbv zeta; cbn [fst]; mskgR.
Qed.
Lemma mskg_hcrc_state : forall gzh s, msk (fst (deflate_hcrc_state gzh s)) = msk s.
Proof.
  intros gzh s. unfold deflate_hcrc_state.
  destruct (negb (ds_status s =? HCRC_STATE)); [reflexivity|].
  unfold need_room. cbv zeta.
  repeat (first [ progress cbv beta iota
                | match goal with |- context [match (if ?c then _ else _) with pair _ _ => _ end] => destruct c end
                | match goal with |- context [match (match (if ?c then _ else _) with pair _ _ => _ end) with pair _ _ => _ end] =>
                    destruct c end ]).
  all: cbn [fst]; mskgR.
Qed.

(** deflate() with the header record: ZDefKeepG.deflate_core_g_gk's walk, the gzhead only *)

(** deflate() with the header record leaves the msg as it was or sets one of its two error messages (the header
    states keep it: the walk above) *)
Theorem msk_deflate_core_g : forall gzh s flush,
  msk (fst (deflate_core_g gzh s flush)) = msk s \/ msk (fst (deflate_core_g gzh s flush)) = MSG_ERR Z_STREAM_ERROR
  \/ msk (fst (deflate_core_g gzh s flush)) = MSG_ERR Z_BUF_ERROR.
Proof.
  intros gzh s flush. unfold deflate_core_g.
  destruct (deflateStateCheck s || _ || _); [left; reflexivity|].
  destruct (Z.eqb (ds_status s) FINISH_STATE && _); [right; left; apply msk_err_return|].
  destruct (Z.eqb (cs_avail_out (ds_strm s)) 0); [right; right; apply msk_err_return|].
  cbv zeta.
  match goal with |- context [let '(s0, r) := ?P in _] => set (PR := P) end.
  assert (HP : msk (fst PR) = msk s \/ msk (fst PR) = MSG_ERR Z_BUF_ERROR).
  { subst PR. destruct (negb (Z.eqb (ds_pending (set_last_flush s flush)) 0)).
    - left. destruct (Z.eqb (cs_avail_out (ds_strm (flush_pending (set_last_flush s flush)))) 0); cbn [fst]; mskgR.
    - destruct (_ && _ && _).
      + right. destruct (err_return (set_last_flush s flush) Z_BUF_ERROR) as [e1 rc] eqn:ER. cbn [fst].
        rewrite <- (msk_err_return (set_last_flush s flush) Z_BUF_ERROR), ER. reflexivity.
      + left. cbn [fst]. mskgR. }
  clearbody PR. destruct PR as [s1 [rc1|]]; cbn [fst] in HP |- *.
  { destruct HP as [H|H]; [left | right; right]; exact H. }
  destruct (Z.eqb (ds_status s1) FINISH_STATE && _); [right; right; apply msk_err_return|].
  set (s2 := if Z.eqb (ds_status s1) INIT_STATE && Z.eqb (ds_wrap s1) 0 then set_status s1 BUSY_STATE else s1).
  assert (G2 : msk s2 = msk s1) by (subst s2; destruct (_ && _); reflexivity). clearbody s2.
  set (ZR := if Z.eqb (ds_status s2) INIT_STATE then deflate_zlib_header s2 else (s2, None)).
  assert (G3 : msk (fst ZR) = msk s1)
    by (subst ZR; destruct (Z.eqb (ds_status s2) INIT_STATE); [rewrite msk_deflate_zlib_header; exact G2| exact G2]).
  clearbody ZR.
  assert (FIN : forall x, msk x = msk s1 ->
            msk x = msk s \/ msk x = MSG_ERR Z_STREAM_ERROR \/ msk x = MSG_ERR Z_BUF_ERROR)
    by (intros x Hx; rewrite Hx; destruct HP as [H|H]; [left | right; right]; exact H).
  destruct ZR as [s3 [rc3|]]; cbn [fst] in G3 |- *; [exact (FIN s3 G3)|].
  set (GR := if Z.eqb (ds_status s3) GZIP_STATE then deflate_gzip_header_g gzh s3 else (s3, None)).
  assert (G4 : msk (fst GR) = msk s1)
    by (subst GR; destruct (Z.eqb (ds_status s3) GZIP_STATE); [rewrite mskg_gzip_header_g; exact G3| exact G3]).
  clearbody GR. destruct GR as [s4 [rc4|]]; cbn [fst] in G4 |- *; [exact (FIN s4 G4)|].
  pose proof (mskg_extra_state gzh s4) as G5. rewrite G4 in G5.
  destruct (deflate_extra_state gzh s4) as [s5 [rc5|]]; cbn [fst] in G5 |- *; [exact (FIN s5 G5)|].
  pose proof (mskg_name_state gzh s5) as G6. rewrite G5 in G6.
  destruct (deflate_name_state gzh s5) as [s6 [rc6|]]; cbn [fst] in G6 |- *; [exact (FIN s6 G6)|].
  pose proof (mskg_comment_state gzh s6) as G7. rewrite G6 in G7.
  destruct (deflate_comment_state gzh s6) as [s7 [rc7|]]; cbn [fst] in G7 |- *; [exact (FIN s7 G7)|].
  pose proof (mskg_hcrc_state gzh s7) as G8. rewrite G7 in G8.
  destruct (deflate_hcrc_state gzh s7) as [s8 [rc8|]]; cbn [fst] in G8 |- *; [exact (FIN s8 G8)|].
  pose proof (msk_deflate_blocks s8 flush) as G9. rewrite G8 in G9.
  destruct (deflate_blocks s8 flush) as [s9 [rc9|]]; cbn [fst] in G9 |- *; [exact (FIN s9 G9)|].
  destruct (negb (Z.eqb flush Z_FINISH)); [exact (FIN s9 G9)|].
  destruct (Z.leb (ds_wrap s9) 0); [exact (FIN s9 G9)|].
  apply FIN. rewrite msk_deflate_trailer. exact G9.
Qed.

(** ZtMsgKeepD.msg_deflate_core for deflate_core_g *)
Corollary msg_deflate_core_g : forall (zm : Z -> option Z) gzh s flush,
  (exists a, zm (cs_msg (ds_strm s)) = Some a) ->
  (exists a, zm (MSG_ERR Z_STREAM_ERROR) = Some a) -> (exists a, zm (MSG_ERR Z_BUF_ERROR) = Some a) ->
  exists a, zm (cs_msg (ds_strm (fst (deflate_core_g gzh s flush)))) = Some a.
Proof.
  intros zm gzh s flush H0 H1 H2.
  pose proof (msk_deflate_core_g gzh s flush) as [E|[E|E]]; unfold msk in E; rewrite E; assumption.
Qed.
