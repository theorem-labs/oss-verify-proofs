(*                     , claim                              SPEED EDITION, SUPERSEDES                                 
   (the     's        job via           ). One proof changed: szg_gzip_header_g (no `cbv zeta`; two destructs and
   reflexivity, see there). Every statement and name unchanged (checked lemma by lemma against the placed edition:
   `Definition eqchk_X : <type of OLD.X> := NEW.X`,         's                 ). *)
(*              (Part D E15 M5, E7g,           ): deflate_core_g keeps the seven size fields (ZtSizeKeepD's szk)
   through the header states too. ZtKeepD's gzhead walk of the GZIP / EXTRA / NAME / COMMENT / HCRC states with the
   projection renamed (                   counted renames; the nine base lemmas it cites are ZtSizeKeepD's szk_X).
   Model level: the imports are ZtKeepD's (a machine-level import shadows `fst`, and the walk's `cbn [fst]` then
   stalls). *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvKeep DeflateSetters.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import RefDeflatePost.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import GzHeader DeflateParams DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require Import ZtSizeKeepD.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Lemma szg_set_strm' y v : szk (set_strm y v) = szk y.                         Proof. reflexivity. Qed.
Lemma szg_set_pending' y v : szk (set_pending y v) = szk y.                   Proof. reflexivity. Qed.
Lemma szg_set_pending_buf' y v : szk (set_pending_buf y v) = szk y.           Proof. reflexivity. Qed.
Lemma szg_set_gzindex' y v : szk (set_gzindex y v) = szk y.                   Proof. reflexivity. Qed.
Lemma szg_set_last_flush' y v : szk (set_last_flush y v) = szk y.             Proof. reflexivity. Qed.
Lemma szg_set_status' y v : szk (set_status y v) = szk y.                     Proof. reflexivity. Qed.
Lemma szg_put_byte' y v : szk (put_byte y v) = szk y.                         Proof. reflexivity. Qed.
Lemma szg_set_matches' y v : szk (set_matches y v) = szk y.                   Proof. reflexivity. Qed.
Lemma szg_set_level' y v : szk (set_level y v) = szk y.                       Proof. reflexivity. Qed.
Lemma szg_set_max_lazy_match' y v : szk (set_max_lazy_match y v) = szk y.     Proof. reflexivity. Qed.
Lemma szg_set_good_match' y v : szk (set_good_match y v) = szk y.             Proof. reflexivity. Qed.
Lemma szg_set_nice_match' y v : szk (set_nice_match y v) = szk y.             Proof. reflexivity. Qed.
Lemma szg_set_max_chain_length' y v : szk (set_max_chain_length y v) = szk y. Proof. reflexivity. Qed.
Lemma szg_set_strategy' y v : szk (set_strategy y v) = szk y.                 Proof. reflexivity. Qed.
Lemma szg_set_wrap' y v : szk (set_wrap y v) = szk y.                         Proof. reflexivity. Qed.
Lemma szg_set_strstart' y v : szk (set_strstart y v) = szk y.                 Proof. reflexivity. Qed.
Lemma szg_set_block_start' y v : szk (set_block_start y v) = szk y.           Proof. reflexivity. Qed.
Lemma szg_set_insert' y v : szk (set_insert y v) = szk y.                     Proof. reflexivity. Qed.
Lemma szg_set_lookahead' y v : szk (set_lookahead y v) = szk y.               Proof. reflexivity. Qed.
Lemma szg_set_prev_length' y v : szk (set_prev_length y v) = szk y.           Proof. reflexivity. Qed.
Lemma szg_set_match_length' y v : szk (set_match_length y v) = szk y.         Proof. reflexivity. Qed.
Lemma szg_set_match_available' y v : szk (set_match_available y v) = szk y.   Proof. reflexivity. Qed.
Lemma szg_set_ins_h' y v : szk (set_ins_h y v) = szk y.                       Proof. reflexivity. Qed.
Lemma szg_set_prev' y v : szk (set_prev y v) = szk y.                         Proof. reflexivity. Qed.
Lemma szg_set_head' y v : szk (set_head y v) = szk y.                         Proof. reflexivity. Qed.
Lemma szg_crc_pending' y b : szk (crc_pending y b) = szk y.                   Proof. reflexivity. Qed.
Lemma szg_hcrc_update' g y b : szk (hcrc_update g y b) = szk y.               Proof. unfold hcrc_update. destruct (_ && _); reflexivity. Qed.
Lemma szg_copy_extra' g y n : szk (copy_extra g y n) = szk y.                 Proof. reflexivity. Qed.
Lemma szg_need_room' y : szk (fst (need_room y)) = szk y.                     Proof. reflexivity. Qed.

Create HintDb szgdb.
#[export] Hint Rewrite szg_set_strm' szg_set_pending' szg_set_pending_buf' szg_set_gzindex' szg_set_last_flush' szg_set_status'
  szg_put_byte' szg_set_matches' szg_set_level' szg_set_max_lazy_match' szg_set_good_match' szg_set_nice_match'
  szg_set_max_chain_length' szg_set_strategy' szg_set_wrap' szg_set_strstart' szg_set_block_start' szg_set_insert'
  szg_set_lookahead' szg_set_prev_length' szg_set_match_length' szg_set_match_available' szg_set_ins_h' szg_set_prev'
  szg_set_head' szg_crc_pending' szg_hcrc_update' szg_copy_extra' szg_need_room' szk_flush_pending szk_clear_hash
  szk_slide_hash szk_fill_window szk_err_return : szgdb.

(** ZDefKeepG's [bkR] driver at [szk] *)
Ltac szgR1 :=
  first
    [ progress (autorewrite with szgdb)
    | lazymatch goal with
      | |- szk ?x = szk ?x => reflexivity
      | |- context [szk (fst (?a, ?b))] => cbn [fst]
      | |- context [szk (if ?c then _ else _)] => destruct c
      | |- context [szk (fst (if ?c then _ else _))] => destruct c
      | |- context [szk (match ?o with Some _ => _ | None => _ end)] => destruct o
      | |- context [szk (fst (match ?o with Some _ => _ | None => _ end))] => destruct o
      | |- szk ?y = szk _ => is_var y; first [assumption| symmetry; assumption]
      end ].
Ltac szgR := repeat szgR1.

(** the EXTRA copy loop *)
Lemma szg_extra_loop : forall fuel gzh s beg lft,
  match extra_loop fuel gzh s beg lft with
  | inl (s', _, _) => szk s' = szk s
  | inr s' => szk s' = szk s
  end.
Proof.
  induction fuel as [|f IH]; intros gzh s beg lft; cbn [extra_loop]; [reflexivity|].
  destruct (ds_pending_buf_size s <? ds_pending s + lft); [| reflexivity].
  cbv zeta.
  lazymatch goal with |- context [negb (ds_pending ?x =? 0)] =>
    assert (H1 : szk x = szk s) by szgR; set (s1 := x) in *; clearbody s1
  end.
  destruct (negb (ds_pending s1 =? 0)); [szgR|].
  lazymatch goal with |- match extra_loop f ?g ?a ?b ?c with _ => _ end =>
    pose proof (IH g a b c) as H2; destruct (extra_loop f g a b c) as [[[s2 b2] l2]|s2] end;
    (rewrite H2; exact H1).
Qed.

(** the NAME / COMMENT loop *)
Lemma szg_str_loop : forall fuel gzh str s beg,
  match str_loop fuel gzh str s beg with
  | inl (s', _) => szk s' = szk s
  | inr s' => szk s' = szk s
  end.
Proof.
  induction fuel as [|f IH]; intros gzh str s beg; cbn [str_loop]; [reflexivity|].
  lazymatch goal with |- context [if ds_pending s =? ds_pending_buf_size s then ?A else ?B] =>
    assert (H1 : szk (fst (fst (if ds_pending s =? ds_pending_buf_size s then A else B))) = szk s);
    [| generalize H1; generalize (if ds_pending s =? ds_pending_buf_size s then A else B); intros [[s1 beg1] stop] H1']
  end.
  { destruct (ds_pending s =? ds_pending_buf_size s); [| cbn [fst]; reflexivity].
    cbv zeta. destruct (negb (ds_pending (flush_pending (hcrc_update gzh s beg)) =? 0)); cbn [fst]; szgR. }
  cbn [fst] in H1'. cbv beta iota zeta.
  destruct stop; [exact H1'|].
  lazymatch goal with |- context [put_byte ?a ?v] =>
    assert (H2 : szk (put_byte a v) = szk s) by (szgR; exact H1'); set (s2 := put_byte a v) in *; clearbody s2 end.
  destruct (buf_get str (ds_gzindex s1) =? 0); [exact H2|].
  pose proof (IH gzh str s2 beg1) as H3. destruct (str_loop f gzh str s2 beg1) as [[s3 b3]|s3]; (rewrite H3; exact H2).
Qed.

(** the header states *)
Lemma szg_gzip_header_g : forall gzh s, szk (fst (deflate_gzip_header_g gzh s)) = szk s.
Proof.
  intros gzh s. unfold deflate_gzip_header_g.
  destruct (ds_gzhead s =? 0); [apply szk_deflate_gzip_header|].
  (*     speed (         ,           , SUPERSEDES         ): `cbv zeta; cbn [fst]; szgR` inlined the header's let
     chain (a later put_byte's value reads ds_level / ds_strategy of the state before it) and rewrote / case-split the
     inlined term (G09 cold: 4.21 s, k53: 3.79 s u). Every step of the chain (set_strm, put_byte, crc_pending,
     set_gzindex, set_status) keeps szk by conversion, so the two branch points are destructed and each branch closed
     by reflexivity with the lets kept (        's ZtMsgKeepG form) *)
  destruct (negb (gzh_hcrc gzh =? 0)); destruct (gzh_extra gzh); reflexivity.
Qed.
Lemma szg_extra_state : forall gzh s, szk (fst (deflate_extra_state gzh s)) = szk s.
Proof.
  intros gzh s. unfold deflate_extra_state.
  destruct (negb (ds_status s =? EXTRA_STATE)); [reflexivity|].
  destruct (gzh_extra gzh) as [ex|]; [| cbn [fst]; szgR].
  cbv zeta.
  lazymatch goal with |- context [extra_loop ?fu ?g ?a ?b ?c] =>
    pose proof (szg_extra_loop fu g a b c) as HL; destruct (extra_loop fu g a b c) as [[[s1 b1] l1]|s1] end;
    cbn [fst]; szgR.
Qed.
Lemma szg_name_state : forall gzh s, szk (fst (deflate_name_state gzh s)) = szk s.
Proof.
  intros gzh s. unfold deflate_name_state.
  destruct (negb (ds_status s =? NAME_STATE)); [reflexivity|].
  destruct (gzh_name gzh) as [str|]; [| cbn [fst]; szgR].
  lazymatch goal with |- context [str_loop ?fu ?g ?st ?a ?b] =>
    pose proof (szg_str_loop fu g st a b) as HL; destruct (str_loop fu g st a b) as [[s1 b1]|s1] end;
    cbv zeta; cbn [fst]; szgR.
Qed.
Lemma szg_comment_state : forall gzh s, szk (fst (deflate_comment_state gzh s)) = szk s.
Proof.
  intros gzh s. unfold deflate_comment_state.
  destruct (negb (ds_status s =? COMMENT_STATE)); [reflexivity|].
  destruct (gzh_comment gzh) as [str|]; [| cbn [fst]; szgR].
  lazymatch goal with |- context [str_loop ?fu ?g ?st ?a ?b] =>
    pose proof (szg_str_loop fu g st a b) as HL; destruct (str_loop fu g st a b) as [[s1 b1]|s1] end;
    cbv zeta; cbn [fst]; szgR.
Qed.
Lemma szg_hcrc_state : forall gzh s, szk (fst (deflate_hcrc_state gzh s)) = szk s.
Proof.
  intros gzh s. unfold deflate_hcrc_state.
  destruct (negb (ds_status s =? HCRC_STATE)); [reflexivity|].
  unfold need_room. cbv zeta.
  repeat (first [ progress cbv beta iota
                | match goal with |- context [match (if ?c then _ else _) with pair _ _ => _ end] => destruct c end
                | match goal with |- context [match (match (if ?c then _ else _) with pair _ _ => _ end) with pair _ _ => _ end] =>
                    destruct c end ]).
  all: cbn [fst]; szgR.
Qed.

(** deflate() with the header record: ZDefKeepG.deflate_core_g_gk's walk, the gzhead only *)
Lemma szg_deflate_core_g : forall gzh s flush, szk (fst (deflate_core_g gzh s flush)) = szk s.
Proof.
  intros gzh s flush. unfold deflate_core_g.
  destruct (deflateStateCheck s || _ || _); [reflexivity|].
  destruct (Z.eqb (ds_status s) FINISH_STATE && _); [apply szk_err_return|].
  destruct (Z.eqb (cs_avail_out (ds_strm s)) 0); [apply szk_err_return|].
  cbv zeta.
  match goal with |- szk (fst (let '(s0, r) := ?P in _)) = _ => set (PR := P) end.
  assert (HP : szk (fst PR) = szk s).
  { subst PR. destruct (negb (Z.eqb (ds_pending (set_last_flush s flush)) 0)).
    - destruct (Z.eqb (cs_avail_out (ds_strm (flush_pending (set_last_flush s flush)))) 0); cbn [fst]; szgR.
    - destruct (_ && _ && _); [unfold err_return; cbn [fst]| cbn [fst]]; szgR. }
  clearbody PR. destruct PR as [s1 [rc1|]]; cbn [fst] in HP |- *; [exact HP|].
  destruct (Z.eqb (ds_status s1) FINISH_STATE && _); [rewrite szk_err_return; exact HP|].
  set (s2 := if Z.eqb (ds_status s1) INIT_STATE && Z.eqb (ds_wrap s1) 0 then set_status s1 BUSY_STATE else s1).
  assert (G2 : szk s2 = szk s) by (subst s2; destruct (_ && _); [rewrite szg_set_status'; exact HP| exact HP]). clearbody s2.
  set (ZR := if Z.eqb (ds_status s2) INIT_STATE then deflate_zlib_header s2 else (s2, None)).
  assert (G3 : szk (fst ZR) = szk s)
    by (subst ZR; destruct (Z.eqb (ds_status s2) INIT_STATE); [rewrite szk_deflate_zlib_header; exact G2| exact G2]).
  clearbody ZR. destruct ZR as [s3 [rc3|]]; cbn [fst] in G3 |- *; [exact G3|].
  set (GR := if Z.eqb (ds_status s3) GZIP_STATE then deflate_gzip_header_g gzh s3 else (s3, None)).
  assert (G4 : szk (fst GR) = szk s)
    by (subst GR; destruct (Z.eqb (ds_status s3) GZIP_STATE); [rewrite szg_gzip_header_g; exact G3| exact G3]).
  clearbody GR. destruct GR as [s4 [rc4|]]; cbn [fst] in G4 |- *; [exact G4|].
  pose proof (szg_extra_state gzh s4) as G5. rewrite G4 in G5.
  destruct (deflate_extra_state gzh s4) as [s5 [rc5|]]; cbn [fst] in G5 |- *; [exact G5|].
  pose proof (szg_name_state gzh s5) as G6. rewrite G5 in G6.
  destruct (deflate_name_state gzh s5) as [s6 [rc6|]]; cbn [fst] in G6 |- *; [exact G6|].
  pose proof (szg_comment_state gzh s6) as G7. rewrite G6 in G7.
  destruct (deflate_comment_state gzh s6) as [s7 [rc7|]]; cbn [fst] in G7 |- *; [exact G7|].
  pose proof (szg_hcrc_state gzh s7) as G8. rewrite G7 in G8.
  destruct (deflate_hcrc_state gzh s7) as [s8 [rc8|]]; cbn [fst] in G8 |- *; [exact G8|].
  pose proof (szk_deflate_blocks s8 flush) as G9. rewrite G8 in G9.
  destruct (deflate_blocks s8 flush) as [s9 [rc9|]]; cbn [fst] in G9 |- *; [exact G9|].
  destruct (negb (Z.eqb flush Z_FINISH)); [exact G9|].
  destruct (Z.leb (ds_wrap s9) 0); [exact G9|].
  rewrite szk_deflate_trailer. exact G9.
Qed.
