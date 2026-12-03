(*        (          ; "U-MODEL row 19",             's word of         the row is s5's): THE KEEPING of
   ZdRdiBlkDefU.r_symlo, the second conjunct of the predicate [dsk_blk] that rides beside ZdRdiDefU.dsk_rdi:
     r_symlo ds := ds_level ds <> 0 -> ds_sym_next ds <> 0 -> ds_block_start ds < ds_strstart ds
   ("pending symbols cover at least one window byte"), across deflate() at EVERY flush and across the small calls.
   Model level, image free: U, P and A share it. No text of another seat is edited;             's /       's built
   texts are read only.

   deflate().             's ZBLK0 family (ZdZbLzU / ZdZbCoreU) has the result at a flush other than Z_NO_FLUSH: no
   symbols, or strstart past block_start. Here the same walk carries one state fact from entry to exit,
     [SYG s]: 0 <= span s /\ (ds_sym_next s = 0 \/ 0 < span s)          (span = strstart - block_start, ZdCpPrimU),
   so the Z_NO_FLUSH early return (a short lookahead after fill_window: need_more with the entry's symbols) is covered:
   - fill_window keeps the span (ZdCpPrimU.FWK) and sym_next (DeflInvFw's frame);
   - every tally (the five places: fast match / literal, slow match / literal, rle, huff) is followed in the same
     body by a strstart advance, so the body ends with 0 < span, or by a flush (span 0, no symbols: FLK, sn_fb);
   - the slow strategy's end-of-loop literal is followed by deflate_tail, which leaves no symbols (ZdZbLzU.sn_tail):
     NO fact about match_available is needed (r_lz0s's 4th clause is not a premise after all);
   - a compress function returns with no symbols, or need_more with 0 < span ([cfunc_g]); so the block epilogue's
     Z_FULL_FLUSH reset (strstart := block_start := 0 at lookahead 0) runs with no symbols ([blocks_g], as blocks_z);
   - the front and the tail keep the fields (ZdZbFrontU's pf6); level 0 is vacuous (the level is kept: level_core_g).
   PREMISE of the deflate rows: block_start <= strstart (DI's di_bs; ZdZbTopU.bs_rdi from dsk_rdi).

   The small calls: tune / set-header / prime / copy keep the four fields; the keep-reset and the reset leave no
   symbols (tr_init); deflateParams' switch needs "level 0 holds no symbols" (DI's di_sn0; ZdZbTopU.sn0_rdi) because
   it can raise the level; deflateSetDictionary leaves block_start = strstart, so it needs no symbols at entry: at
   1.4 a raw stream that takes a dictionary is at a block boundary (the new refusal), and a wrapped one is at INIT or
   past FINISH (DI's di_init, di_negwrap + di_finlook: [wn_rdi]). At 1.3.1 the raw mid-block call broke the conjunct;
   that is why the driver carried patch 19.
   THE FEED: ZdRdiBlkDefU.symlo_c1_false.
   LAST SECTION: one row per call for the whole predicate [dsk_blk] (blk_tune, blk_sethdr, blk_prime14, blk_dcpy14,
   blk_reset14, blk_reset14_ok / blk_reset_ok and blk_init2 / blk_init2_14 (deflateInit2's row), blk_resetkeep14, blk_setdict14, blk_deflate_gm, blk_params_switch), each from dsk_rdi
   and dsk_blk of the input at most: what a carrier of dsk_blk beside dsk_rdi needs.
   No Admitted, no Axiom (Print Assumptions of the three _rdi rows: closed under the global context, build sy2p). *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSetters DeflateGz DeflateInvKeep DeflateInv
  RefDeflateHdr1 RefDeflateHdr2 RefDeflateHdr5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateApi2 DeflateParams Api14 DeflPend DeflInvFw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeqEarlyU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdCpPrimU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdCpLzU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdCpSlowU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdZbFrontU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdZbLzU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdZbCoreU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdHdrpApiU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflResGU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdCpTopU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdZbTopU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiDefU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRows14U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiDictU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiRkBaseU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRdiLf2U.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdRdiBlkDefU.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac ifs := repeat (cbv beta iota; match goal with |- context [if ?b then _ else _] =>
  lazymatch b with true => fail | false => fail | _ => destruct b end end).
Local Ltac setters := cbn [fst snd ds_strstart ds_block_start ds_lookahead ds_strm ds_match_length ds_prev_length
  ds_match_available ds_level ds_strategy ds_sym_next set_lookahead set_strstart set_block_start set_match_length
  set_match_start set_ins_h set_match_available set_prev_length set_prev_match set_insert set_sym_next set_matches
  set_window set_high_water set_head set_prev] in *.
Local Ltac fin := unfold PFE, FLK, FWK in *; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdCpPrimU.phi, span, ain in *; setters; lia.

(* ===================================================================== *)
(** ** the state fact, and what a body / a loop / a compress function returns *)
(* ===================================================================== *)

(** [SYG s]: block_start <= strstart, and pending symbols mean strstart is past block_start *)
Definition SYG (s : deflate_state) : Prop := 0 <= span s /\ (ds_sym_next s = 0 \/ 0 < span s).

(** a loop body: SYG at every exit, and a return has no symbols or is need_more *)
Definition SYB (r : deflate_state * loop_out) : Prop :=
  SYG (fst r) /\ (forall b, snd r = LRet b -> ds_sym_next (fst r) = 0 \/ b = need_more).

(** a loop *)
Definition SYL (r : deflate_state * option block_state) : Prop :=
  SYG (fst r) /\ (forall b, snd r = Some b -> ds_sym_next (fst r) = 0 \/ b = need_more).

(** a compress function: no symbols, or need_more with strstart past block_start *)
Definition SYR (r : deflate_state * block_state) : Prop :=
  ds_sym_next (fst r) = 0 \/ (snd r = need_more /\ 0 < span (fst r)).

Lemma SYG_pos : forall x, 0 < span x -> SYG x.
Proof. intros x P. split; [lia | right; exact P]. Qed.

Lemma sn_fill_window : forall s, ds_sym_next (fill_window s) = ds_sym_next s.
Proof. intros s. exact (DeflInvFw.fw_sym_next s (fill_window s) (DeflInvFw.fwz_fill_window s)). Qed.

(** a flush leaves block_start = strstart and no symbols *)
Lemma fb_SYG : forall x l, SYG (fst (flush_block x l)).
Proof.
  intros x l. pose proof (FLK_fb x l) as (A1 & A2 & _). pose proof (sn_fb x l) as SN.
  unfold SYG, span. split; [lia | left; exact SN].
Qed.

(** the early exit of a body: the state after the optional fill_window *)
Lemma early_SYB : forall s s0 o, 0 <= span s -> (ds_sym_next s = 0 \/ 0 < span s) ->
  span s0 = span s -> ds_sym_next s0 = ds_sym_next s -> (o = LRet need_more \/ o = LBreak) -> SYB (s0, o).
Proof.
  intros s s0 o S0 N0 FA1 FA2 FA3. unfold SYB, SYG. cbn [fst snd].
  split; [split; [lia | destruct N0 as [N|N]; [left; lia | right; lia]] |].
  intros b H. destruct FA3 as [E|E]; subst o; [injection H as <-; right; reflexivity | discriminate H].
Qed.

(** the two ways a body ends after its step: a flush, or strstart past block_start *)
Lemma flush_SYB : forall x,
  SYB (let '(s, r) := flush_block x 0 in match r with Some bs => (s, LRet bs) | None => (s, LCont) end).
Proof.
  intros x. pose proof (fb_SYG x 0) as GF. pose proof (sn_fb x 0) as SN.
  destruct (flush_block x 0) as [s5 r]. cbn [fst] in GF, SN.
  destruct r as [b0|]; unfold SYB; cbn [fst snd];
    (split; [exact GF | intros b H; first [discriminate H | left; exact SN]]).
Qed.

Lemma cont_SYB : forall x, 0 < span x -> SYB (x, LCont).
Proof. intros x P. unfold SYB. cbn [fst snd]. split; [exact (SYG_pos x P) | intros b H; discriminate H]. Qed.

(* ===================================================================== *)
(** ** fast *)
(* ===================================================================== *)

Lemma fast_body_g : forall s f, SYG s -> SYB (deflate_fast_body s f).
Proof.
  intros s f (S0 & N0). unfold deflate_fast_body.
  lazymatch goal with |- SYB (match ?e with pair _ _ => _ end) =>
    assert (FA : span (fst e) = span s /\ ds_sym_next (fst e) = ds_sym_next s
                 /\ (forall o, snd e = Some o -> o = LRet need_more \/ o = LBreak))
      by (destruct (_ <? _); cbv zeta;
          [ pose proof (FWK_fill_window s) as (F1 & _); pose proof (sn_fill_window s) as F3; ifs; cbn [fst snd];
            (split; [exact F1 | split; [exact F3 | intros o H;
               first [discriminate H | injection H as <-; first [left; reflexivity | right; reflexivity]]]])
          | cbn [fst snd]; split; [reflexivity | split; [reflexivity | intros o H; discriminate H]] ]);
    revert FA; destruct e as [s0 early]; cbv beta iota delta [fst snd]; intros (FA1 & FA2 & FA3)
  end.
  cbv beta iota. destruct early as [o|].
  { exact (early_SYB s s0 o S0 N0 FA1 FA2 (FA3 o eq_refl)). }
  cbv beta iota.
  lazymatch goal with |- SYB (match ?e with pair _ _ => _ end) =>
    assert (FB : PFE s0 (fst e)) by (destruct (_ <=? _); [apply PFE_insert_string | apply PFE_refl]);
    revert FB; destruct e as [s2 hh]; cbv beta iota delta [fst]; intros FB
  end.
  cbv beta iota zeta.
  lazymatch goal with |- context [if negb (hh =? NIL) && ?c then ?a else s2] =>
    assert (FC : PFE s2 (if negb (hh =? NIL) && c then a else s2))
      by (ifs; [ destruct (lm_facts s2 hh) as (L1 & _); destruct (longest_match s2 hh) as [x ml]; cbn [fst] in L1;
                 eapply PFE_trans; [exact L1 | unfold PFE, ain; destruct x; repeat split]
               | apply PFE_refl ]);
    remember (if negb (hh =? NIL) && c then a else s2) as s3 eqn:E3; clear E3
  end.
  (* one match or one literal: strstart moves by at least one *)
  lazymatch goal with |- SYB (match ?e with pair _ _ => _ end) =>
    assert (FD : span s3 + 1 <= span (fst e));
    [ destruct (MIN_MATCH <=? ds_match_length s3) eqn:M; cbv beta iota;
      [ apply Z.leb_le in M; unfold MIN_MATCH in M;
        pose proof (PFE_tally_dist s3 (wrap32 (ds_strstart s3 - ds_match_start s3)) (ds_match_length s3 - MIN_MATCH)) as T;
        pose proof (ml_tally_dist s3 (wrap32 (ds_strstart s3 - ds_match_start s3)) (ds_match_length s3 - MIN_MATCH)) as TM;
        match goal with |- context [tr_tally_dist s3 ?a ?b] => destruct (tr_tally_dist s3 a b) as [t1 bf] end;
        cbn [fst] in T, TM; cbv beta iota zeta;
        remember (set_lookahead t1 (ds_lookahead t1 - ds_match_length t1)) as t2 eqn:E2;
        assert (F2 : ds_strstart t2 = ds_strstart s3 /\ ds_block_start t2 = ds_block_start s3
                     /\ ds_lookahead t2 = ds_lookahead s3 - ds_match_length s3 /\ ain t2 = ain s3
                     /\ ds_match_length t2 = ds_match_length s3)
          by (subst t2; unfold PFE, ain in *; setters; lia);
        clear E2 T; destruct F2 as (G1 & G2 & G3 & G4 & G5);
        destruct (_ && _); cbv beta iota zeta;
        [ remember (set_match_length t2 (ds_match_length t2 - 1)) as t3 eqn:E3;
          assert (F3 : PFE t2 t3 /\ ds_match_length t3 = ds_match_length s3 - 1)
            by (subst t3; unfold PFE, ain; setters; repeat split; lia);
          clear E3; destruct F3 as (F3 & F3m);
          destruct (fast_insert_facts (Z.to_nat (ds_match_length t3)) t3 ltac:(rewrite Z2Nat.id by lia; reflexivity))
            as (H1 & H2 & H3 & H4);
          revert H1 H2 H3 H4; generalize (deflate_fast_insert (Z.to_nat (ds_match_length t3)) t3); intros t4 H1 H2 H3 H4;
          fin
        | fin ]
      | apply Z.leb_gt in M;
        pose proof (PFE_tally_lit s3 (arr_get (ds_window s3) (ds_strstart s3))) as T;
        match goal with |- context [tr_tally_lit s3 ?a] => destruct (tr_tally_lit s3 a) as [t1 bf] end;
        cbn [fst] in T; cbv beta iota zeta; fin ]
    | revert FD; destruct e as [s4 bflush]; cbv beta iota delta [fst]; intros FD ]
  end.
  unfold PFE in FB, FC.
  assert (S4 : 0 < span s4) by (unfold span in *; lia).
  destruct bflush; cbv beta iota; [apply flush_SYB | exact (cont_SYB s4 S4)].
Qed.

(** a loop of bodies that each keep the fact keeps it *)
Lemma loop_g : forall (body : deflate_state -> Z -> deflate_state * loop_out),
  (forall s f, SYG s -> SYB (body s f)) ->
  forall n s f, SYG s ->
  SYL ((fix L (fuel : nat) (s : deflate_state) (flush : Z) {struct fuel} : deflate_state * option block_state :=
          match fuel with
          | O => (s, None)
          | S k => let '(s, o) := body s flush in
                   match o with LCont => L k s flush | LBreak => (s, None) | LRet bs => (s, Some bs) end
          end) n s f).
Proof.
  intros body B. induction n as [|n IH]; intros s f G0.
  - unfold SYL. cbn [fst snd]. split; [exact G0 | intros b H; discriminate H].
  - cbv beta iota. pose proof (B s f G0) as B0. destruct (body s f) as [s1 o]. destruct B0 as (B1 & B2).
    cbn [fst snd] in B1, B2.
    destruct o as [| | bb]; cbv beta iota.
    + exact (IH s1 f B1).
    + unfold SYL. cbn [fst snd]. split; [exact B1 | intros b H; discriminate H].
    + unfold SYL. cbn [fst snd]. split; [exact B1 |]. intros b H. injection H as <-. exact (B2 bb eq_refl).
Qed.

Lemma SYL_SYR : forall s1 b, SYL (s1, Some b) -> SYR (s1, b).
Proof.
  intros s1 b ((_ & N) & R). cbn [fst snd] in N, R. unfold SYR. cbn [fst snd].
  destruct N as [N|N]; [left; exact N |].
  destruct (R b eq_refl) as [Z0|E]; [left; exact Z0 | right; split; [exact E | exact N]].
Qed.

Lemma fast_g : forall s f, SYG s -> SYR (deflate_fast s f).
Proof.
  intros s f G0. unfold deflate_fast.
  pose proof (loop_g deflate_fast_body fast_body_g (lz_fuel s) s f G0) as L.
  change (SYL (deflate_fast_loop (lz_fuel s) s f)) in L.
  destruct (deflate_fast_loop (lz_fuel s) s f) as [s1 [b|]]; cbv beta iota zeta.
  - exact (SYL_SYR s1 b L).
  - left. apply sn_tail.
Qed.

(* ===================================================================== *)
(** ** huff *)
(* ===================================================================== *)

Lemma huff_body_g : forall s f, SYG s -> SYB (deflate_huff_body s f).
Proof.
  intros s f (S0 & N0). unfold deflate_huff_body.
  lazymatch goal with |- SYB (match ?e with pair _ _ => _ end) =>
    assert (FA : span (fst e) = span s /\ ds_sym_next (fst e) = ds_sym_next s
                 /\ (forall o, snd e = Some o -> o = LRet need_more \/ o = LBreak))
      by (destruct (_ =? 0); cbv zeta;
          [ pose proof (FWK_fill_window s) as (F1 & _); pose proof (sn_fill_window s) as F3; ifs; cbn [fst snd];
            (split; [exact F1 | split; [exact F3 | intros o H;
               first [discriminate H | injection H as <-; first [left; reflexivity | right; reflexivity]]]])
          | cbn [fst snd]; split; [reflexivity | split; [reflexivity | intros o H; discriminate H]] ]);
    revert FA; destruct e as [s0 early]; cbv beta iota delta [fst snd]; intros (FA1 & FA2 & FA3)
  end.
  cbv beta iota. destruct early as [o|].
  { exact (early_SYB s s0 o S0 N0 FA1 FA2 (FA3 o eq_refl)). }
  cbv beta iota. cbv zeta.
  pose proof (PFE_tally_lit (set_match_length s0 0) (arr_get (ds_window (set_match_length s0 0))
                (ds_strstart (set_match_length s0 0)))) as T.
  match goal with |- context [tr_tally_lit (set_match_length s0 0) ?a] =>
    destruct (tr_tally_lit (set_match_length s0 0) a) as [t1 bf] end. cbn [fst] in T. cbv beta iota zeta.
  match goal with |- context [flush_block ?x 0] => remember x as t2 eqn:E2 end.
  assert (F2 : span t2 = span s + 1) by (subst t2; fin). clear E2 T.
  assert (S2 : 0 < span t2) by lia.
  destruct bf; cbv beta iota; [apply flush_SYB | exact (cont_SYB t2 S2)].
Qed.

Lemma huff_g : forall s f, SYG s -> SYR (deflate_huff s f).
Proof.
  intros s f G0. unfold deflate_huff.
  pose proof (loop_g deflate_huff_body huff_body_g (lz_fuel s) s f G0) as L.
  change (SYL (deflate_huff_loop (lz_fuel s) s f)) in L.
  destruct (deflate_huff_loop (lz_fuel s) s f) as [s1 [b|]]; cbv beta iota zeta.
  - exact (SYL_SYR s1 b L).
  - left. apply sn_tail.
Qed.

(* ===================================================================== *)
(** ** rle *)
(* ===================================================================== *)

Lemma rle_body_g : forall s f, SYG s -> SYB (deflate_rle_body s f).
Proof.
  intros s f (S0 & N0). unfold deflate_rle_body.
  lazymatch goal with |- SYB (match ?e with pair _ _ => _ end) =>
    assert (FA : span (fst e) = span s /\ ds_sym_next (fst e) = ds_sym_next s
                 /\ (forall o, snd e = Some o -> o = LRet need_more \/ o = LBreak))
      by (destruct (_ <=? _); cbv zeta;
          [ pose proof (FWK_fill_window s) as (F1 & _); pose proof (sn_fill_window s) as F3; ifs; cbn [fst snd];
            (split; [exact F1 | split; [exact F3 | intros o H;
               first [discriminate H | injection H as <-; first [left; reflexivity | right; reflexivity]]]])
          | cbn [fst snd]; split; [reflexivity | split; [reflexivity | intros o H; discriminate H]] ]);
    revert FA; destruct e as [s0 early]; cbv beta iota delta [fst snd]; intros (FA1 & FA2 & FA3)
  end.
  cbv beta iota. destruct early as [o|].
  { exact (early_SYB s s0 o S0 N0 FA1 FA2 (FA3 o eq_refl)). }
  cbv beta iota zeta.
  assert (FB : PFE s0 (set_match_length s0 0)) by (unfold PFE, ain; destruct s0; repeat split).
  remember (set_match_length s0 0) as s1 eqn:E1; clear E1.
  lazymatch goal with |- context [if (MIN_MATCH <=? ds_lookahead s1) && ?c then ?a else s1] =>
    assert (FC : PFE s1 (if (MIN_MATCH <=? ds_lookahead s1) && c then a else s1))
      by (ifs; [ cbv zeta; match goal with |- context [rle_cmpk ?k ?w ?p ?c] => destruct (rle_cmpk k w p c) as [sc ok] end;
                 cbv beta iota zeta; ifs; unfold PFE, ain; setters; repeat split
               | apply PFE_refl ]);
    remember (if (MIN_MATCH <=? ds_lookahead s1) && c then a else s1) as s3 eqn:E3; clear E3
  end.
  lazymatch goal with |- SYB (match ?e with pair _ _ => _ end) =>
    assert (FD : span s3 + 1 <= span (fst e));
    [ destruct (MIN_MATCH <=? ds_match_length s3) eqn:M; cbv beta iota;
      [ apply Z.leb_le in M; unfold MIN_MATCH in M;
        pose proof (PFE_tally_dist s3 1 (ds_match_length s3 - MIN_MATCH)) as T;
        pose proof (ml_tally_dist s3 1 (ds_match_length s3 - MIN_MATCH)) as TM;
        match goal with |- context [tr_tally_dist s3 ?a ?b] => destruct (tr_tally_dist s3 a b) as [t1 bf] end;
        cbn [fst] in T, TM; cbv beta iota zeta; fin
      | pose proof (PFE_tally_lit s3 (arr_get (ds_window s3) (ds_strstart s3))) as T;
        match goal with |- context [tr_tally_lit s3 ?a] => destruct (tr_tally_lit s3 a) as [t1 bf] end;
        cbn [fst] in T; cbv beta iota zeta; fin ]
    | revert FD; destruct e as [s4 bflush]; cbv beta iota delta [fst]; intros FD ]
  end.
  unfold PFE in FB, FC.
  assert (S4 : 0 < span s4) by (unfold span in *; lia).
  destruct bflush; cbv beta iota; [apply flush_SYB | exact (cont_SYB s4 S4)].
Qed.

Lemma rle_g : forall s f, SYG s -> SYR (deflate_rle s f).
Proof.
  intros s f G0. unfold deflate_rle.
  pose proof (loop_g deflate_rle_body rle_body_g (lz_fuel s) s f G0) as L.
  change (SYL (deflate_rle_loop (lz_fuel s) s f)) in L.
  destruct (deflate_rle_loop (lz_fuel s) s f) as [s1 [b|]]; cbv beta iota zeta.
  - exact (SYL_SYR s1 b L).
  - left. apply sn_tail.
Qed.

(* ===================================================================== *)
(** ** slow (            's slow_body_zs, with the Z_NO_FLUSH early return and the fact at every exit) *)
(* ===================================================================== *)

Lemma slow_body_g : forall s f, SYG s -> SYB (deflate_slow_body s f).
Proof.
  intros s f (S0 & N0). unfold deflate_slow_body.
  lazymatch goal with |- SYB (match ?e with pair _ _ => _ end) =>
    assert (FA : span (fst e) = span s /\ ds_sym_next (fst e) = ds_sym_next s
                 /\ (forall o, snd e = Some o -> o = LRet need_more \/ o = LBreak))
      by (destruct (_ <? _); cbv zeta;
          [ pose proof (FWK_fill_window s) as (F1 & _); pose proof (sn_fill_window s) as F3; ifs; cbn [fst snd];
            (split; [exact F1 | split; [exact F3 | intros o H;
               first [discriminate H | injection H as <-; first [left; reflexivity | right; reflexivity]]]])
          | cbn [fst snd]; split; [reflexivity | split; [reflexivity | intros o H; discriminate H]] ]);
    revert FA; destruct e as [s0 early]; cbv beta iota delta [fst snd]; intros (FA1 & FA2 & FA3)
  end.
  cbv beta iota. destruct early as [o|].
  { exact (early_SYB s s0 o S0 N0 FA1 FA2 (FA3 o eq_refl)). }
  cbv beta iota.
  lazymatch goal with |- SYB (match ?e with pair _ _ => _ end) =>
    assert (FB : PFE s0 (fst e)) by (destruct (_ <=? _); [apply PFE_insert_string | apply PFE_refl]);
    revert FB; destruct e as [s2 hh]; cbv beta iota delta [fst]; intros FB
  end.
  cbv beta iota zeta.
  lazymatch goal with |- context [set_match_length (set_prev_match (set_prev_length s2 (ds_match_length s2)) ?a) ?b] =>
    assert (FC : PFE s2 (set_match_length (set_prev_match (set_prev_length s2 (ds_match_length s2)) a) b))
      by (unfold PFE, ain; setters; repeat split);
    remember (set_match_length (set_prev_match (set_prev_length s2 (ds_match_length s2)) a) b) as s3 eqn:E3;
    clear E3
  end.
  lazymatch goal with |- context [if ?c then ?a else s3] =>
    assert (FD : PFE s3 (if c then a else s3))
      by (ifs; [ destruct (lm_shape s3 hh) as (v & EV); destruct (longest_match s3 hh) as [x ml];
                 cbn [fst] in EV; subst x; cbv beta iota zeta; ifs;
                 unfold PFE, ain; setters; repeat split
               | apply PFE_refl ]);
    remember (if c then a else s3) as s4 eqn:E4; clear E4
  end.
  unfold PFE in FB, FC, FD.
  assert (S4 : 0 <= span s4) by (unfold span in *; lia).
  destruct ((MIN_MATCH <=? ds_prev_length s4) && (ds_match_length s4 <=? ds_prev_length s4)) eqn:MB.
  - (* a match: strstart moves by prev_length - 1 >= 2 *)
    apply andb_true_iff in MB as (MB1 & _). apply Z.leb_le in MB1. unfold MIN_MATCH in MB1.
    cbv zeta.
    pose proof (PFE_tally_dist s4 (wrap32 (ds_strstart s4 - 1 - ds_prev_match s4)) (ds_prev_length s4 - MIN_MATCH)) as T.
    pose proof (pl_tally_dist s4 (wrap32 (ds_strstart s4 - 1 - ds_prev_match s4)) (ds_prev_length s4 - MIN_MATCH)) as TP.
    match goal with |- context [tr_tally_dist s4 ?a ?b] => destruct (tr_tally_dist s4 a b) as [t1 bf] end;
      cbn [fst] in T, TP; cbv beta iota zeta.
    unfold PFE in T.
    match goal with |- context [deflate_slow_insert _ ?x ?mi] =>
      remember x as t2 eqn:E2; remember mi as m2 eqn:EM end.
    assert (F2 : ds_strstart t2 = ds_strstart s4 /\ ds_block_start t2 = ds_block_start s4
                 /\ ds_prev_length t2 = ds_prev_length s4 - 2)
      by (subst t2; unfold ain in *; setters; lia).
    clear E2 EM. destruct F2 as (G1 & G2 & G5).
    destruct (slow_insert_facts (Z.to_nat (ds_prev_length t2)) t2 m2 ltac:(rewrite Z2Nat.id by lia; reflexivity))
      as (H1 & H2 & _ & _).
    revert H1 H2. generalize (deflate_slow_insert (Z.to_nat (ds_prev_length t2)) t2 m2). intros t3 H1 H2.
    match goal with |- context [flush_block ?x 0] => remember x as t4 eqn:E4 end.
    assert (F4 : span t4 = span s4 + (ds_prev_length s4 - 1)) by (subst t4; unfold span in *; setters; lia).
    clear E4.
    assert (P4 : 0 < span t4) by lia.
    destruct bf; cbv beta iota; [apply flush_SYB | exact (cont_SYB t4 P4)].
  - destruct (negb (ds_match_available s4 =? 0)); cbv beta iota zeta.
    + (* the pending literal: tallied, maybe flushed, then strstart moves by one *)
      pose proof (PFE_tally_lit s4 (arr_get (ds_window s4) (ds_strstart s4 - 1))) as T.
      match goal with |- context [tr_tally_lit s4 ?a] => destruct (tr_tally_lit s4 a) as [t1 bf] end;
        cbn [fst] in T; cbv beta iota zeta. unfold PFE in T.
      assert (FF : 0 <= span (if bf then flush_block_only t1 0 else t1)).
      { destruct bf.
        - pose proof (FLK_fbo t1 0) as LF. unfold FLK in LF. unfold span. lia.
        - unfold span in *. lia. }
      remember (if bf then flush_block_only t1 0 else t1) as t2 eqn:E2. clear E2.
      destruct (cs_avail_out _ =? 0); unfold SYB, SYG; cbn [fst snd]; unfold span in *; setters;
        (split; [split; [lia | right; lia]
                | intros b' H; first [discriminate H | injection H as <-; right; reflexivity]]).
    + (* the lazy step: strstart moves by one *)
      unfold SYB, SYG; cbn [fst snd]. unfold span in *. setters.
      split; [split; [lia | right; lia] | intros b' H; discriminate H].
Qed.

Lemma slow_g : forall s f, SYG s -> SYR (deflate_slow s f).
Proof.
  intros s f G0. unfold deflate_slow.
  pose proof (loop_g deflate_slow_body slow_body_g (lz_fuel s) s f G0) as L.
  change (SYL (deflate_slow_loop (lz_fuel s) s f)) in L.
  destruct (deflate_slow_loop (lz_fuel s) s f) as [s1 [b|]]; cbv beta iota zeta.
  - exact (SYL_SYR s1 b L).
  - left. apply sn_tail.
Qed.

(* ===================================================================== *)
(** ** the compress function, the blocks, deflate_core_g *)
(* ===================================================================== *)

Theorem cfunc_g : forall s f, ds_level s <> 0 -> SYG s -> SYR (run_compress_func s f).
Proof.
  intros s f L0 G0. unfold run_compress_func. rewrite (proj2 (Z.eqb_neq _ _) L0). cbv beta iota.
  destruct (ds_strategy s =? Z_HUFFMAN_ONLY); cbv beta iota; [apply huff_g; exact G0 |].
  destruct (ds_strategy s =? Z_RLE); cbv beta iota; [apply rle_g; exact G0 |].
  destruct (ds_level s <=? 3); cbv beta iota; [apply fast_g; exact G0 |].
  apply slow_g; exact G0.
Qed.

(** the blocks' epilogue, innermost first (ZdZbCoreU's skg1, word for word: its tactics are local there) *)
Local Ltac skgen T E := let H := fresh "K" in pose proof E as H; revert H; generalize T; intros ? ?.
Local Ltac skg1 := match goal with
  | |- context [set_insert (set_block_start (set_strstart ?x 0) 0) 0] => is_var x;
      skgen (set_insert (set_block_start (set_strstart x 0) 0) 0)
            (eq_refl : ds_sym_next (set_insert (set_block_start (set_strstart x 0) 0) 0) = ds_sym_next x)
  | |- context [flush_pending ?x] => is_var x; skgen (flush_pending x) (sn_fp x)
  | |- context [tr_align ?x] => is_var x; skgen (tr_align x) (sn_tr_align x)
  | |- context [tr_stored_block ?x ?a ?b ?c] => is_var x; skgen (tr_stored_block x a b c) (sn_tr_stored_block x a b c)
  | |- context [clear_hash ?x] => is_var x;
      skgen (clear_hash x) (eq_refl : ds_sym_next (clear_hash x) = ds_sym_next x)
  | |- context [set_status ?x ?v] => is_var x;
      skgen (set_status x v) (eq_refl : ds_sym_next (set_status x v) = ds_sym_next x)
  | |- context [set_last_flush ?x ?v] => is_var x;
      skgen (set_last_flush x v) (eq_refl : ds_sym_next (set_last_flush x v) = ds_sym_next x)
  end.
Local Ltac dnpcase := repeat (cbv beta iota; match goal with
  | |- context [if ?b then ?x else _] =>
      lazymatch b with true => fail | false => fail | _ =>
        lazymatch type of x with
        | deflate_state => destruct b
        | (_ * _)%type => destruct b
        end end
  end).

(** the blocks at a nonzero level, at every flush: no symbols, or strstart past block_start *)
Lemma blocks_g : forall t f, ds_level t <> 0 -> SYG t ->
  ds_sym_next (fst (blocks_body t f)) = 0 \/ 0 < span (fst (blocks_body t f)).
Proof.
  intros t f L0 G0. unfold blocks_body.
  pose proof (cfunc_g t f L0 G0) as C.
  destruct (run_compress_func t f) as [s1 bs]. unfold SYR in C. cbn [fst snd] in C.
  destruct C as [C | (C1 & C2)].
  - left. destruct bs; cbn [block_state_eqb orb]; cbv zeta; dnpcase; cbn [fst]; repeat skg1; congruence.
  - right. subst bs. cbn [block_state_eqb orb]. cbv zeta. destruct (_ =? 0); cbn [fst]; exact C2.
Qed.

(** deflate_core_g at a nonzero level, for every header record and every flush *)
Theorem symlo_core_g : forall gzh s f, ds_level s <> 0 -> SYG s ->
  ds_sym_next (fst (deflate_core_g gzh s f)) = 0 \/ 0 < span (fst (deflate_core_g gzh s f)).
Proof.
  intros gzh s f L0 (S0 & N0). rewrite deflate_core_g_front.
  pose proof (p6_front_g gzh s f) as QF.
  destruct (front_spec_g gzh s f) as [a rc | t | t].
  - cbn [fst]. destruct (pf6_parts _ _ QF) as (E1 & E2 & _ & _ & E5).
    unfold span in *. rewrite E1, E2, E5. exact N0.
  - destruct (pf6_parts _ _ QF) as (E1 & E2 & _ & E4 & E5).
    assert (Gt : SYG t) by (unfold SYG, span in *; rewrite E1, E2, E5; split; [exact S0 | exact N0]).
    pose proof (blocks_g t f ltac:(rewrite E4; exact L0) Gt) as B.
    destruct (blocks_body t f) as [s2 [rc|]]; cbn [fst] in B |- *; [exact B |].
    destruct (pf6_parts _ _ (p6_tail s2 f)) as (T1 & T2 & _ & _ & T5).
    unfold span in *. rewrite T1, T2, T5. exact B.
  - cbn [fst]. destruct (pf6_parts _ _ (eq_trans (p6_tail t f) QF)) as (E1 & E2 & _ & _ & E5).
    unfold span in *. rewrite E1, E2, E5. exact N0.
Qed.

(* ===================================================================== *)
(** ** ROW 19 ACROSS deflate() *)
(* ===================================================================== *)

Theorem symlo_deflate_core_g : forall gzh s f,
  ds_block_start s <= ds_strstart s -> r_symlo s -> r_symlo (fst (deflate_core_g gzh s f)).
Proof.
  intros gzh s f B0 SL. unfold r_symlo in *. intros L1 N1.
  rewrite ZdCpTopU.level_core_g in L1.
  assert (G0 : SYG s).
  { unfold SYG, span. split; [lia |].
    destruct (Z.eq_dec (ds_sym_next s) 0) as [Z0|Z0]; [left; exact Z0 | right]. pose proof (SL L1 Z0). lia. }
  destruct (symlo_core_g gzh s f L1 G0) as [K|K]; [exfalso; exact (N1 K) | unfold span in K; lia].
Qed.

Theorem symlo_deflate_gm : forall gzh ds zc f,
  ds_block_start ds <= ds_strstart ds -> r_symlo ds -> r_symlo (fst (deflate_gm gzh ds zc f)).
Proof.
  intros gzh ds zc f B0 SL. rewrite ZdDeflResGU.gm_fstG.
  exact (symlo_deflate_core_g gzh (set_strm ds (cstrm_of_call zc)) f B0 SL).
Qed.

Corollary symlo_deflate_gm_rdi : forall gzh ds z zc f,
  ZdRdiDefU.dsk_rdi ds z -> r_symlo ds -> r_symlo (fst (deflate_gm gzh ds zc f)).
Proof. intros gzh ds z zc f RD SL. exact (symlo_deflate_gm gzh ds zc f (ZdZbTopU.bs_rdi ds z RD) SL). Qed.

(* ===================================================================== *)
(** ** the small calls *)
(* ===================================================================== *)

(** the four fields r_symlo reads *)
Definition sl4 (s : deflate_state) : Z * Z * Z * Z :=
  (ds_level s, ds_sym_next s, ds_block_start s, ds_strstart s).

Lemma symlo_of_sl4 : forall s t, sl4 t = sl4 s -> r_symlo s -> r_symlo t.
Proof.
  intros s t E SL. unfold sl4 in E. injection E as E1 E2 E3 E4.
  unfold r_symlo in *. rewrite E1, E2, E3, E4. exact SL.
Qed.

Lemma symlo_sn0 : forall s, ds_sym_next s = 0 -> r_symlo s.
Proof. intros s Z0 _ N. exfalso. exact (N Z0). Qed.

Lemma symlo_set_strm : forall s c, r_symlo s -> r_symlo (set_strm s c).
Proof. intros s c. apply symlo_of_sl4. reflexivity. Qed.

Theorem symlo_tune : forall ds good lazy nice chain,
  r_symlo ds -> r_symlo (fst (DeflateApi2.deflateTune_m ds good lazy nice chain)).
Proof.
  intros ds good lazy nice chain. apply symlo_of_sl4. unfold DeflateApi2.deflateTune_m.
  destruct (deflateStateCheck ds); reflexivity.
Qed.

Theorem symlo_sethdr : forall ds hid, r_symlo ds -> r_symlo (fst (DeflateApi2.deflateSetHeader_m ds hid)).
Proof.
  intros ds hid. apply symlo_of_sl4. unfold DeflateApi2.deflateSetHeader_m.
  destruct (deflateStateCheck ds || negb (ds_wrap ds =? 2)); reflexivity.
Qed.

Lemma sl4_flush_bits : forall s, sl4 (tr_flush_bits s) = sl4 s.
Proof.
  intros s. unfold tr_flush_bits, bi_flush.
  destruct (ds_bi_valid s =? 16); [reflexivity|]. destruct (8 <=? ds_bi_valid s); reflexivity.
Qed.

Lemma sl4_prime_loop : forall fuel s bits value, sl4 (DeflateApi2.deflatePrime_loop fuel s bits value) = sl4 s.
Proof.
  induction fuel as [|f IH]; intros s bits value; [reflexivity|].
  cbn [DeflateApi2.deflatePrime_loop]. cbv zeta.
  match goal with |- sl4 (if ?c then _ else _) = _ => destruct c end.
  - rewrite sl4_flush_bits. reflexivity.
  - rewrite IH, sl4_flush_bits. reflexivity.
Qed.

Lemma sl4_pend_to_start : forall s, sl4 (Api14.pend_to_start s) = sl4 s.
Proof. intros s. unfold Api14.pend_to_start. destruct (negb (ds_pending_out s =? 0)); reflexivity. Qed.

Theorem symlo_prime14 : forall ds bits value, r_symlo ds -> r_symlo (fst (Api14.deflatePrime14_m ds bits value)).
Proof.
  intros ds bits value. apply symlo_of_sl4. unfold Api14.deflatePrime14_m.
  destruct (deflateStateCheck ds); [reflexivity|].
  destruct ((bits <? 0) || (16 <? bits)); [reflexivity|]. cbv zeta.
  match goal with |- sl4 (fst (if ?c then _ else _)) = _ => destruct c end; cbn [fst].
  - apply sl4_pend_to_start.
  - rewrite sl4_prime_loop. apply sl4_pend_to_start.
Qed.

Theorem symlo_dcpy14 : forall s b0 bw bp bh bb gw gp gb,
  r_symlo s -> r_symlo (DeflPend.dcpy14 s b0 bw bp bh bb gw gp gb).
Proof. intros s b0 bw bp bh bb gw gp gb. apply symlo_of_sl4. reflexivity. Qed.

(** the keep-reset (zlib 1.4): tr_init empties the symbols *)
Lemma symlo_resetkeep14_core : forall s, r_symlo s -> r_symlo (fst (Api14.deflateResetKeep14 s)).
Proof.
  intros s SL. destruct (deflateStateCheck s) eqn:CK.
  - unfold Api14.deflateResetKeep14. rewrite CK. exact SL.
  - rewrite (ZdRows14U.resetkeep14_eq s CK), (Api14.deflateResetKeep_prefix s CK). cbn [fst].
    destruct (ZdRows14U.rk14_end_f s (ZdRows14U.rk14_mt s) (ds_strstart s mod 2 ^ 32))
      as (_ & _ & _ & _ & _ & _ & _ & _ & Esn & _).
    exact (symlo_sn0 _ Esn).
Qed.

Theorem symlo_resetkeep14 : forall ds zc, r_symlo ds -> r_symlo (fst (Api14.deflateResetKeep14_m ds zc)).
Proof.
  intros ds zc SL. unfold Api14.deflateResetKeep14_m.
  pose proof (symlo_resetkeep14_core (set_strm ds (cstrm_of_call zc)) (symlo_set_strm ds _ SL)) as H.
  destruct (Api14.deflateResetKeep14 (set_strm ds (cstrm_of_call zc))) as [s rc]. exact H.
Qed.

(** the reset (zlib 1.4): lm_init14 keeps sym_next *)
Lemma sn_lm_init14 : forall s, ds_sym_next (Api14.lm_init14 s) = ds_sym_next s.
Proof.
  intros s. unfold Api14.lm_init14, Api14.lm_init14_c.
  destruct (configuration_table (ds_level s)) as [[[g l] n] c]. reflexivity.
Qed.

(** a reset that passes the state check leaves no symbols (deflateInit2's piece) *)
Lemma symlo_reset14_ok : forall s, deflateStateCheck s = false -> r_symlo (fst (Api14.deflateReset14 s)).
Proof.
  intros s CK. unfold Api14.deflateReset14.
  rewrite (ZdRows14U.resetkeep14_eq s CK), (Api14.deflateResetKeep_prefix s CK).
  destruct (ZdRows14U.rk14_end_f s (ZdRows14U.rk14_mt s) (ds_strstart s mod 2 ^ 32))
    as (_ & _ & _ & _ & _ & _ & _ & _ & Esn & _).
  apply symlo_sn0. exact (eq_trans (sn_lm_init14 _) Esn).
Qed.

(** the same for 1.3.1's reset, the one Deflate.deflateInit2_m runs on the fresh state *)
Lemma symlo_reset_ok : forall s, deflateStateCheck s = false -> r_symlo (fst (deflateReset s)).
Proof.
  intros s CK.
  assert (E : deflateReset s = (lm_init (tr_init (Api14.rk_prefix s)), Z_OK))
    by (unfold deflateReset; rewrite (Api14.deflateResetKeep_prefix s CK); reflexivity).
  rewrite E. cbn [fst].
  destruct (ZdRdiRkBaseU.lm_fields (tr_init (Api14.rk_prefix s)))
    as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Lsn & _).
  apply symlo_sn0. rewrite Lsn. reflexivity.
Qed.

Lemma symlo_reset14_core : forall s, r_symlo s -> r_symlo (fst (Api14.deflateReset14 s)).
Proof.
  intros s SL. destruct (deflateStateCheck s) eqn:CK; [| exact (symlo_reset14_ok s CK)].
  unfold Api14.deflateReset14, Api14.deflateResetKeep14. rewrite CK. exact SL.
Qed.

Theorem symlo_reset14 : forall ds zc, r_symlo ds -> r_symlo (fst (Api14.deflateReset14_m ds zc)).
Proof.
  intros ds zc SL. unfold Api14.deflateReset14_m.
  pose proof (symlo_reset14_core (set_strm ds (cstrm_of_call zc)) (symlo_set_strm ds _ SL)) as H.
  destruct (Api14.deflateReset14 (set_strm ds (cstrm_of_call zc))) as [s rc]. exact H.
Qed.

(** deflateParams' switch can raise the level: level 0 must hold no symbols (DI's di_sn0) *)
Lemma sb3_switch : forall s level strategy,
  ds_sym_next (DeflateParams.deflateParams_switch s level strategy) = ds_sym_next s
  /\ ds_block_start (DeflateParams.deflateParams_switch s level strategy) = ds_block_start s
  /\ ds_strstart (DeflateParams.deflateParams_switch s level strategy) = ds_strstart s.
Proof.
  intros s level strategy. unfold DeflateParams.deflateParams_switch. cbv zeta.
  destruct (negb (ds_level s =? level)); [| repeat split].
  destruct (configuration_table level) as [[[g l] n] c].
  destruct ((ds_level s =? 0) && negb (ds_matches s =? 0)); [| repeat split].
  destruct (ds_matches s =? 1); repeat split.
Qed.

Theorem symlo_params_switch : forall ds level strategy,
  (ds_level ds = 0 -> ds_sym_next ds = 0) -> r_symlo ds ->
  r_symlo (DeflateParams.deflateParams_switch ds level strategy).
Proof.
  intros ds level strategy Z0 SL _ N1. destruct (sb3_switch ds level strategy) as (E1 & E2 & E3).
  rewrite E1 in N1. rewrite E2, E3.
  destruct (Z.eq_dec (ds_level ds) 0) as [L0|L0]; [exfalso; exact (N1 (Z0 L0)) | exact (SL L0 N1)].
Qed.

Corollary symlo_params_switch_rdi : forall ds z level strategy,
  ZdRdiDefU.dsk_rdi ds z -> r_symlo ds -> r_symlo (DeflateParams.deflateParams_switch ds level strategy).
Proof.
  intros ds z level strategy RD SL. exact (symlo_params_switch ds level strategy (ZdZbTopU.sn0_rdi ds z RD) SL).
Qed.

(** deflateSetDictionary (1.3.1's row): a run leaves block_start = strstart and keeps sym_next, so a run must start
    with no symbols at a nonzero level *)
Theorem symlo_setdict : forall ds zc d, r_symlo ds ->
  (ds_wrap ds <> 2 -> (ds_wrap ds = 1 -> ds_status ds = INIT_STATE) -> ds_lookahead ds = 0 ->
   ds_level ds <> 0 -> ds_sym_next ds = 0) ->
  r_symlo (fst (deflateSetDictionary_m ds zc d)).
Proof.
  intros ds zc d SL RUN0.
  destruct (deflateSetDictionary_m ds zc d) as [s' zr] eqn:E. cbn [fst].
  destruct (ZdRdiDictU.dict_cases ds zc d s' zr E) as [(-> & _) | (_ & W2 & W1 & LA & -> & _)].
  - exact (symlo_set_strm ds _ SL).
  - set (s0 := set_strm ds (cstrm_of_call zc)).
    pose proof (f_equal ds_sym_next (ZdRdiDictU.dict_rest_run s0 d)) as ESN.
    pose proof (f_equal ds_level (ZdRdiDictU.dict_rest_run s0 d)) as ELV.
    change (ds_sym_next (ZdRdiDictU.dict_run s0 d) = ds_sym_next ds) in ESN.
    change (ds_level (ZdRdiDictU.dict_run s0 d) = ds_level ds) in ELV.
    intros L1 N1. exfalso. apply N1. rewrite ESN. apply (RUN0 W2 W1 LA). rewrite <- ELV. exact L1.
Qed.

(** zlib 1.4's row: a raw stream that takes a dictionary is at a block boundary (the new refusal); a wrapped one
    must hold no symbols *)
Theorem symlo_setdict14 : forall ds zc d, r_symlo ds ->
  (ds_wrap ds <> 0 -> ds_wrap ds <> 2 -> (ds_wrap ds = 1 -> ds_status ds = INIT_STATE) -> ds_sym_next ds = 0) ->
  r_symlo (fst (Api14.deflateSetDictionary14_m ds zc d)).
Proof.
  intros ds zc d SL WN. unfold Api14.deflateSetDictionary14_m.
  destruct ((ds_wrap ds =? 0) && negb (ds_strstart ds =? ds_block_start ds)) eqn:C;
    [exact (symlo_set_strm ds _ SL) |].
  apply symlo_setdict; [exact SL |]. intros W2 W1 _ L1.
  destruct (Z.eq_dec (ds_wrap ds) 0) as [W0|W0]; [| exact (WN W0 W2 W1)].
  apply andb_false_iff in C. destruct C as [C|C]; [apply Z.eqb_neq in C; exfalso; exact (C W0) |].
  apply negb_false_iff, Z.eqb_eq in C.
  destruct (Z.eq_dec (ds_sym_next ds) 0) as [Z0|Z0]; [exact Z0 |].
  exfalso. pose proof (SL L1 Z0) as H. rewrite C in H. exact (Z.lt_irrefl _ H).
Qed.

(** a represented wrapped stream that can take a dictionary holds no symbols: it is at INIT (wrap 1), or past FINISH
    (wrap < 0); DI's di_init, di_negwrap and di_finlook, read through the header normalization as ZdZbTopU.sn0_rdi *)
Lemma wn_rdi : forall r z, ZdRdiDefU.dsk_rdi r z ->
  ds_wrap r <> 0 -> ds_wrap r <> 2 -> (ds_wrap r = 1 -> ds_status r = INIT_STATE) -> ds_sym_next r = 0.
Proof.
  intros r z (_ & D0 & DG & _) W0 W2 W1.
  destruct (Z.eq_dec (ds_gzhead r) 0) as [G | G].
  - destruct (D0 G) as (C & I).
    assert (E : ds_wrap (zin r) = ds_wrap r /\ ds_status (zin r) = ds_status r
                /\ ds_sym_next (zin r) = ds_sym_next r) by (destruct r; repeat split).
    destruct E as (E1 & E2 & E3). rewrite <- E3.
    pose proof (cf_wrap _ C) as WR.
    destruct (Z.eq_dec (ds_wrap r) 1) as [X1 | X1].
    + assert (ES : ds_status (zin r) = INIT_STATE) by (rewrite E2; exact (W1 X1)).
      destruct (di_init _ _ _ _ I (or_introl ES)) as (_ & _ & N). exact N.
    + assert (WN : ds_wrap (zin r) < 0) by (rewrite E1; lia).
      destruct (di_negwrap _ _ _ _ I WN) as (FS & _).
      exact (proj2 (di_finlook _ _ _ _ I FS)).
  - destruct (DG G) as ((DI1 & _) & _ & WH). destruct DI1 as (_ & I).
    assert (E : ds_wrap (zin (ZdRdiDefU.r_hn r)) = ds_wrap r
                /\ ds_sym_next (zin (ZdRdiDefU.r_hn r)) = ds_sym_next r)
      by (unfold zin, ZdRdiDefU.r_hn, ZdRdiDefU.r_zb, ZdRdiDefU.r_hs, ZdRdiDefU.r_sg;
          destruct (ZdRdiDefU.r_hz r); destruct r; split; reflexivity).
    destruct E as (E1 & E3). rewrite <- E3.
    assert (WN : ds_wrap (zin (ZdRdiDefU.r_hn r)) < 0) by (rewrite E1; destruct WH as [X|X]; [exfalso; exact (W2 X) | lia]).
    destruct (di_negwrap _ _ _ _ I WN) as (FS & _).
    exact (proj2 (di_finlook _ _ _ _ I FS)).
Qed.

Corollary symlo_setdict14_rdi : forall ds z zc d,
  ZdRdiDefU.dsk_rdi ds z -> r_symlo ds -> r_symlo (fst (Api14.deflateSetDictionary14_m ds zc d)).
Proof.
  intros ds z zc d RD SL. apply symlo_setdict14; [exact SL |]. exact (wn_rdi ds z RD).
Qed.

(* ===================================================================== *)
(** ** ONE ROW PER CALL for the predicate [dsk_blk] = r_lf2 /\ r_symlo (r_lf2's half is ZdRdiLf2U's) *)
(* ===================================================================== *)

Theorem blk_tune : forall ds good lazy nice chain,
  dsk_blk ds -> dsk_blk (fst (DeflateApi2.deflateTune_m ds good lazy nice chain)).
Proof.
  intros ds good lazy nice chain (LF & SL).
  split; [exact (ZdRdiLf2U.lf2_tune ds good lazy nice chain LF) | exact (symlo_tune ds good lazy nice chain SL)].
Qed.

Theorem blk_sethdr : forall ds hid, dsk_blk ds -> dsk_blk (fst (DeflateApi2.deflateSetHeader_m ds hid)).
Proof. intros ds hid (LF & SL). split; [exact (ZdRdiLf2U.lf2_sethdr ds hid LF) | exact (symlo_sethdr ds hid SL)]. Qed.

Theorem blk_prime14 : forall ds bits value, dsk_blk ds -> dsk_blk (fst (Api14.deflatePrime14_m ds bits value)).
Proof.
  intros ds bits value (LF & SL).
  split; [exact (ZdRdiLf2U.lf2_prime14 ds bits value LF) | exact (symlo_prime14 ds bits value SL)].
Qed.

Theorem blk_dcpy14 : forall s b0 bw bp bh bb gw gp gb,
  dsk_blk s -> dsk_blk (DeflPend.dcpy14 s b0 bw bp bh bb gw gp gb).
Proof.
  intros s b0 bw bp bh bb gw gp gb (LF & SL).
  split; [exact (ZdRdiLf2U.lf2_dcpy14 s b0 bw bp bh bb gw gp gb LF) | exact (symlo_dcpy14 s b0 bw bp bh bb gw gp gb SL)].
Qed.

Theorem blk_reset14 : forall ds zc, dsk_blk ds -> dsk_blk (fst (Api14.deflateReset14_m ds zc)).
Proof. intros ds zc (LF & SL). split; [exact (ZdRdiLf2U.lf2_reset14 ds zc LF) | exact (symlo_reset14 ds zc SL)]. Qed.

(** deflateInit2's row: a reset that passes the state check gives the predicate from nothing (the fresh state's
    state-check fact is the init texts'); 1.4's reset, and 1.3.1's (Deflate.deflateInit2_m's) *)
Lemma blk_reset14_ok : forall s, deflateStateCheck s = false -> dsk_blk (fst (Api14.deflateReset14 s)).
Proof. intros s CK. split; [exact (ZdRdiLf2U.lf2_reset14_ok s CK) | exact (symlo_reset14_ok s CK)]. Qed.
Lemma blk_reset_ok : forall s, deflateStateCheck s = false -> dsk_blk (fst (deflateReset s)).
Proof. intros s CK. split; [exact (ZdRdiLf2U.lf2_reset_ok s CK) | exact (symlo_reset_ok s CK)]. Qed.

(** the same in the init texts' own shapes (the     's word of       ): the stream a successful deflateInit2 hands out
    is the reset of [s_fin s5 level strategy method] (ZdInitModelU.di_res: Deflate's reset; Api14.dinit14_k5: 1.4's) *)
Corollary blk_init2 : forall s5 lvl strategy method,
  deflateStateCheck (s_fin s5 lvl strategy method) = false ->
  dsk_blk (fst (deflateReset (s_fin s5 lvl strategy method))).
Proof. intros s5 lvl strategy method CK. exact (blk_reset_ok _ CK). Qed.
Corollary blk_init2_14 : forall s5 lvl strategy method,
  deflateStateCheck (s_fin s5 lvl strategy method) = false ->
  dsk_blk (fst (Api14.deflateReset14 (s_fin s5 lvl strategy method))).
Proof. intros s5 lvl strategy method CK. exact (blk_reset14_ok _ CK). Qed.

Theorem blk_resetkeep14 : forall ds z zc,
  ZdRdiDefU.dsk_rdi ds z -> dsk_blk ds -> dsk_blk (fst (Api14.deflateResetKeep14_m ds zc)).
Proof.
  intros ds z zc RD (LF & SL).
  split; [exact (ZdRdiLf2U.lf2_resetkeep14_rdi ds z zc RD LF) | exact (symlo_resetkeep14 ds zc SL)].
Qed.

Theorem blk_setdict14 : forall ds z zc d,
  ZdRdiDefU.dsk_rdi ds z -> dsk_blk ds -> dsk_blk (fst (Api14.deflateSetDictionary14_m ds zc d)).
Proof.
  intros ds z zc d RD (LF & SL).
  split; [exact (ZdRdiLf2U.lf2_setdict14 ds zc d LF) | exact (symlo_setdict14_rdi ds z zc d RD SL)].
Qed.

Theorem blk_deflate_gm : forall gzh ds z zc f, 0 <= f ->
  ZdRdiDefU.dsk_rdi ds z -> dsk_blk ds -> dsk_blk (fst (deflate_gm gzh ds zc f)).
Proof.
  intros gzh ds z zc f F0 RD (LF & SL).
  split; [exact (ZdRdiLf2U.lf2_deflate_gm gzh ds zc f F0 LF) | exact (symlo_deflate_gm_rdi gzh ds z zc f RD SL)].
Qed.

(** deflateParams' switch (its inner deflate(Z_BLOCK) is [blk_deflate_gm]'s, on the flush's result) *)
Theorem blk_params_switch : forall ds z level strategy,
  ZdRdiDefU.dsk_rdi ds z -> dsk_blk ds -> dsk_blk (DeflateParams.deflateParams_switch ds level strategy).
Proof.
  intros ds z level strategy RD (LF & SL).
  split; [exact (ZdRdiLf2U.lf2_params_switch ds level strategy LF)
         | exact (symlo_params_switch_rdi ds z level strategy RD SL)].
Qed.
